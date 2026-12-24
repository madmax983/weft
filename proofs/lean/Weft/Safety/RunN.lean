/-
Weft Track M, stage M10 part 2 (step 2d.4): the scheduler with N tasks.

Between two rounds of the scheduler each task has the invariant of its state
(`TaskInv`): ready, woken, asleep or done. The run queues hold each ready task once,
and each task that sleeps has a timer. A round picks a ready task, switches to its stack
(`swState`), and runs its quantum. The steps of the quantum keep the invariants of the
other tasks (`taskInv_step`). The quantum ends with a preempt (the task is ready again,
in its run queue), a `sleep` (the task is asleep, with a timer) or the end of the task.
-/
import Weft.Safety.Run
import Weft.Safety.Sched
import Weft.Safety.Spawn
import Weft.Safety.Join

namespace Weft.Safety
open Weft.Sem Weft.IR

/-! ## States that differ only in the scheduler part -/

/-- `s'` differs from `s` only in the parts of the scheduler and in the fields of the
task records other than their frames: each task has the same stack. -/
structure SchedEq (s s' : State) : Prop where
  heap : s'.heap = s.heap
  kept : s'.kept = s.kept
  capture : s'.capture = s.capture
  frames : s'.frames = s.frames
  lins : s'.lins = s.lins
  conts : s'.conts = s.conts
  nextId : s'.nextId = s.nextId
  cur : s'.cur = s.cur
  size : s'.tasks.size = s.tasks.size
  stk : ∀ k : Nat, StackOf s' k = StackOf s k
  scopes : s'.scopes = s.scopes
  /-- The record of the running task has the same bottom frame, or the bottom frame of
  the stack (M10 part 3, step 3f). -/
  root : RootOf s' = RootOf s ∨ RootOf s' = lastBody s.frames
  /-- Each task record keeps its scope (M10 part 3, step 3f). -/
  tsc : ∀ k : Nat, (s'.tasks[k]?).map (fun x : Weft.Sem.Task => x.scope) =
    (s.tasks[k]?).map (fun x : Weft.Sem.Task => x.scope)
  /-- The expired timeout ids (U5b.2c). -/
  expired : s'.expired = s.expired
  /-- The number of simulations (stage S). -/
  simsz : s'.sims.size = s.sims.size

theorem SchedEq.refl (s : State) : SchedEq s s :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, rfl, .inl rfl, fun _ => rfl, rfl, rfl⟩

theorem SchedEq.trans {s1 s2 s3 : State} (h1 : SchedEq s1 s2) (h2 : SchedEq s2 s3) :
    SchedEq s1 s3 := by
  refine ⟨h2.heap.trans h1.heap, h2.kept.trans h1.kept, h2.capture.trans h1.capture,
    h2.frames.trans h1.frames, h2.lins.trans h1.lins, h2.conts.trans h1.conts,
    h2.nextId.trans h1.nextId, h2.cur.trans h1.cur, h2.size.trans h1.size,
    fun j => (h2.stk j).trans (h1.stk j), h2.scopes.trans h1.scopes, ?_,
    fun k => (h2.tsc k).trans (h1.tsc k), h2.expired.trans h1.expired, h2.simsz.trans h1.simsz⟩
  rcases h2.root with e2 | e2
  · rcases h1.root with e1 | e1
    · exact .inl (e2.trans e1)
    · exact .inr (e2.trans e1)
  · exact .inr (by rw [e2, h1.frames])

theorem SchedEq.taskFrames {s s' : State} (h : SchedEq s s') : taskFrames s' = taskFrames s := by
  unfold Weft.Safety.taskFrames otherTaskFrames
  rw [h.size, h.cur, templFrames_of_conts h.conts]
  congr 2
  funext i
  split
  · rfl
  · rename_i hi
    have e := h.stk i
    rw [stackOf_ne (h.cur ▸ hi), stackOf_ne hi] at e
    exact congrArg flatU e

theorem SchedEq.contsSame {s s' : State} (h : SchedEq s s') : ContsSame s s' :=
  ⟨by rw [h.conts], fun k r hk => ⟨r, by rw [h.conts]; exact hk, contSame_refl r⟩, h.taskFrames⟩

theorem SchedEq.stackOf {s s' : State} (h : SchedEq s s') (j : Nat) :
    StackOf s' j = StackOf s j := h.stk j

/-- The view of task `j` has the stacks of the state. -/
theorem stackOf_view {s : State} (hc : s.cur < s.tasks.size) (j k : Nat) :
    StackOf (TaskView s j) k = StackOf s k := by
  unfold TaskView
  split
  · rfl
  · rename_i e; exact stackOf_sw e hc k

section
variable (S : State) (j : Nat)
theorem tv_heap : (TaskView S j).heap = S.heap := by unfold TaskView; split <;> rfl
theorem tv_kept : (TaskView S j).kept = S.kept := by unfold TaskView; split <;> rfl
theorem tv_capture : (TaskView S j).capture = S.capture := by unfold TaskView; split <;> rfl
theorem tv_lins : (TaskView S j).lins = S.lins := by unfold TaskView; split <;> rfl
theorem tv_conts : (TaskView S j).conts = S.conts := by unfold TaskView; split <;> rfl
theorem tv_nextId : (TaskView S j).nextId = S.nextId := by unfold TaskView; split <;> rfl
theorem tv_scopes : (TaskView S j).scopes = S.scopes := by unfold TaskView; split <;> rfl
theorem tv_expired : (TaskView S j).expired = S.expired := by unfold TaskView; split <;> rfl
theorem tv_sims : (TaskView S j).sims = S.sims := by unfold TaskView; split <;> rfl
theorem SchedEq.tvLe {s s' : State} {k : Nat} (h : SchedEq (TaskView s k) (TaskView s' k)) :
    s.sims.size ≤ s'.sims.size := by
  have := h.simsz; rw [tv_sims, tv_sims] at this; exact Nat.le_of_eq this.symm

theorem tv_cur : (TaskView S j).cur = j := by
  unfold TaskView; split
  · rename_i e; exact e.symm
  · rfl
theorem tv_size : (TaskView S j).tasks.size = S.tasks.size := by
  unfold TaskView; split
  · rfl
  · simp [swState, swTasks_size]
end

theorem tv_scope (S : State) (j k : Nat) :
    ((TaskView S j).tasks[k]?).map (fun x : Weft.Sem.Task => x.scope) =
      (S.tasks[k]?).map (fun x : Weft.Sem.Task => x.scope) := by
  unfold TaskView; split
  · rfl
  · show ((swTasks S)[k]?).map _ = _
    rw [swTasks_get]; split
    · cases S.tasks[k]? <;> rfl
    · rfl

/-- The views of task `j` in two states with the same stacks and the same heap. -/
theorem viewEq {S S' : State} (hh : S'.heap = S.heap) (hk : S'.kept = S.kept)
    (hcp : S'.capture = S.capture) (hli : S'.lins = S.lins) (hct : S'.conts = S.conts)
    (hn : S'.nextId = S.nextId) (hsz : S'.tasks.size = S.tasks.size)
    (hc : S.cur < S.tasks.size) (hc' : S'.cur < S'.tasks.size)
    (hstk : ∀ k, StackOf S' k = StackOf S k) (hsc : S'.scopes = S.scopes)
    (htsc : ∀ k : Nat, (S'.tasks[k]?).map (fun x : Weft.Sem.Task => x.scope) =
      (S.tasks[k]?).map (fun x : Weft.Sem.Task => x.scope)) (hex : S'.expired = S.expired)
    (hsm : S'.sims.size = S.sims.size) (j : Nat)
    (hro : j = S'.cur → RootOf S' = RootOf (TaskView S j) ∨ RootOf S' = lastBody (StackOf S j)) :
    SchedEq (TaskView S j) (TaskView S' j) := by
  refine ⟨by rw [tv_heap, tv_heap, hh], by rw [tv_kept, tv_kept, hk], by rw [tv_capture, tv_capture, hcp],
    by rw [taskView_frames, taskView_frames, hstk], by rw [tv_lins, tv_lins, hli],
    by rw [tv_conts, tv_conts, hct], by rw [tv_nextId, tv_nextId, hn], by rw [tv_cur, tv_cur],
    by rw [tv_size, tv_size, hsz], fun k => by rw [stackOf_view hc', stackOf_view hc, hstk],
    by rw [tv_scopes, tv_scopes, hsc], ?_, fun k => by rw [tv_scope, tv_scope, htsc],
    by rw [tv_expired, tv_expired, hex], by rw [tv_sims, tv_sims, hsm]⟩
  rw [taskView_frames]
  by_cases e : j = S'.cur
  · have hv : TaskView S' j = S' := by simp [TaskView, e]
    rw [hv]; exact hro e
  · have hv : TaskView S' j = swState S' j := by simp [TaskView, e]
    refine .inr ?_
    rw [hv, rootOf_sw, ← hv, taskView_frames, hstk]

theorem SchedEq.view {s s' : State} (h : SchedEq s s') (hc : s.cur < s.tasks.size) (j : Nat) :
    SchedEq (TaskView s j) (TaskView s' j) :=
  viewEq h.heap h.kept h.capture h.lins h.conts h.nextId h.size hc (by rw [h.cur, h.size]; exact hc)
    h.stk h.scopes h.tsc h.expired h.simsz j fun e => by
      have hj : j = s.cur := e.trans h.cur
      have hv : TaskView s j = s := by simp [TaskView, hj]
      rw [hv, hj, stackOf_cur]; exact h.root

theorem SchedEq.own {s s' : State} (h : SchedEq s s') (ho : OwnInv s) : OwnInv s' :=
  own_eq ho h.heap h.kept h.capture h.frames (linsUp_of_eq h.lins) h.contsSame

theorem SchedEq.ownF {s s' : State} (h : SchedEq s s') (ho : OwnInvF s) : OwnInvF s' :=
  own_eq ho h.heap h.kept h.capture (congrArg flatU h.frames) (linsUp_of_eq h.lins)
    h.contsSame

theorem SchedEq.sep {s s' : State} (h : SchedEq s s') (hs : Sep s) : Sep s' :=
  ⟨fun j k hjk w hw w' hw' => hs.1 j k hjk w (h.stackOf j ▸ hw) w' (h.stackOf k ▸ hw'),
    fun j hj w hw l a ha => by
      rw [h.heap]; exact hs.2.1 j (h.cur ▸ hj) w (h.stackOf j ▸ hw) l a ha,
    hs.2.2.1.of_eq h.stackOf h.nextId h.contsSame.frames h.cur,
    hs.2.2.2.of_same h.stackOf (templFrames_of_conts h.conts) h.contsSame.frames (by rw [h.heap])⟩

theorem stackInv0_seq {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {S S' : State} (h : StackInv0 env tys B ann S)
    (e : SchedEq S S') : StackInv0 env tys B ann S' :=
  stackInv0_congr h e.heap e.kept e.capture e.frames e.lins e.contsSame (Nat.le_of_eq e.nextId.symm)
    (ScopesKeep.of_eqT e.scopes e.cur (.of_map e.tsc)) e.root (Nat.le_of_eq e.simsz.symm)

theorem unwS_seq {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {S S' : State} (h : UnwS env tys B ann S)
    (e : SchedEq S S') : UnwS env tys B ann S' := by
  have hsc : ScopesKeep S S' := ScopesKeep.of_eqT e.scopes e.cur (.of_map e.tsc)
  rcases h with ⟨after, rest, hU, h2⟩ | ⟨g, fs, b, after, hU, hW, hC, haf, hty⟩
  · exact .inl ⟨after, rest, hU.keep e.frames (fun _ _ _ _ _ => ⟨keeps_of_eq (by rw [e.heap]),
      linKeepAt_of_eq e.lins⟩) (Nat.le_of_eq (by rw [e.conts])) (.of hsc (Nat.le_of_eq e.simsz.symm)), h2⟩
  obtain ⟨_, _, _, _, _, _, _, _, -, -, -, -, -, -, -, -, -, -, -, hinv⟩ := hW.pos
  have hown : OwnInv (atG S' g fs) :=
    own_eq hinv.own e.heap e.kept e.capture rfl (by apply linsUp_of_eq; rw [e.lins]) e.contsSame
  obtain ⟨hW', hC'⟩ := wc_move (S' := atG S' g fs) hW hC e.heap e.kept e.capture e.lins
    e.contsSame (Nat.le_of_eq e.nextId.symm) hsc
    (e.root.imp id (fun h => h.trans hU.last)) hown (fun w hw => .inl hw)
    (by simpa [atG] using Nat.le_of_eq e.simsz.symm)
  exact .inr ⟨g, fs, b, after, hU.keep e.frames (fun _ _ _ _ _ => ⟨keeps_of_eq (by rw [e.heap]),
      linKeepAt_of_eq e.lins⟩)
    (Nat.le_of_eq (by rw [e.conts])) (.of hsc (Nat.le_of_eq e.simsz.symm)), hW', hC',
    haf.mono (Nat.le_of_eq e.nextId.symm), hty⟩

theorem sleepInv0_seq {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {S S' : State} (h : SleepInv0 env tys B ann S)
    (e : SchedEq S S') : SleepInv0 env tys B ann S' := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hinv, -⟩ := id h
  exact sleepInv0_keep h e.frames
    (fun _ _ _ _ _ => ⟨keeps_of_eq (by rw [e.heap]), by rw [e.kept], linKeepAt_of_eq e.lins⟩)
    (fun _ hc => ⟨keeps_of_eq (by rw [e.heap]), by rw [e.capture]; exact hc⟩)
    (e.own hinv.own) (by rw [e.kept, e.heap]; exact hinv.ksz) (Nat.le_of_eq (by rw [e.conts]))
    (Nat.le_of_eq e.nextId.symm) (fun _ _ hc => hc.keep e.contsSame)
    (ScopesKeep.of_eqT e.scopes e.cur (.of_map e.tsc)) e.root (Nat.le_of_eq e.simsz.symm)

theorem noFresh_seq {S S' : State} (h : NoFresh S) (e : SchedEq S S') : NoFresh S' :=
  h.keep e.contsSame

/-- The one task sleeps in a clause whose continuation is fresh (U5g.7 part 2). -/
def FreshSl (env : Env) (tys : Tys) (B : BodyId → Prop) (ann : BodyId → CellAnn × CellAnn)
    (s : State) : Prop :=
  s.tasks.size = 1 ∧ SleepF env tys B ann s

theorem sleepF_seq {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {S S' : State} (h : SleepF env tys B ann S)
    (e : SchedEq S S') : SleepF env tys B ann S' :=
  sleepF_congr h e.heap e.kept e.capture e.frames e.lins e.contsSame (Nat.le_of_eq e.nextId.symm)
    (ScopesKeep.of_eqT e.scopes e.cur (.of_map e.tsc)) e.root (Nat.le_of_eq e.simsz.symm)

theorem SleepAny0.seq {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {S S' : State} (h : SleepAny0 env tys B ann S)
    (e : SchedEq S S') : SleepAny0 env tys B ann S' :=
  h.imp (fun h => sleepInv0_seq h e) fun h => sleepF_seq h e

/-- `Sep` gives `TemplSepO`: the templates have no cell in common with the frames of the
other tasks. -/
theorem Sep.templO {s : State} (h : Sep s) : TemplSepO s := by
  intro w hw w' hw'
  unfold otherTaskFrames at hw'
  obtain ⟨i, -, hi⟩ := List.mem_flatMap.mp hw'
  by_cases e : i = s.cur
  · simp only [e, ↓reduceIte] at hi; cases hi
  · simp only [e, ↓reduceIte] at hi
    exact (h.2.2.2 w hw).2.1 i w' (by unfold StackOf; simp only [e, ↓reduceIte]; exact hi)

/-- `NoFresh` or `FreshSl` in a state with the same view. -/
theorem TemplsOk.seq {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {S S' : State} (h : TemplsOk env tys B ann S)
    (e : SchedEq S S') : TemplsOk env tys B ann S' := by
  refine ⟨?_, by rw [templFrames_of_conts e.conts]; exact h.2.1,
    by rw [templFrames_of_conts e.conts]; exact h.2.2.1,
    h.2.2.2.keep (.of_conts e.conts) (fun _ _ _ _ a _ => ⟨keeps_of_eq (by rw [e.heap]), by rw [e.kept]⟩)
      (Nat.le_of_eq e.nextId.symm)⟩
  rw [templRs_of_conts e.conts]; exact h.1.congr e.heap

theorem nf_seq {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {S S' : State}
    (h : NoFresh S ∨ FreshSl env tys B ann S) (e : SchedEq S S') :
    NoFresh S' ∨ FreshSl env tys B ann S' :=
  h.imp (fun h => noFresh_seq h e) fun ⟨h1, h2⟩ => ⟨e.size.trans h1, sleepF_seq h2 e⟩

theorem OneTask.seq {env : Env} {S S' : State} (h : OneTask env S) (e : SchedEq S S') :
    OneTask env S' := fun hn => e.size.trans (h hn)

/-! ## The run queues and the timers -/

/-- An entry at the end of one queue. -/
theorem perm_set_append (j : Nat) : ∀ (L : List (List Nat)) (w : Nat) (hw : w < L.length),
    (L.set w (L[w] ++ [j])).flatten.Perm (L.flatten ++ [j])
  | [], _, hw => absurd hw (Nat.not_lt_zero _)
  | q :: L, 0, _ => by
    simp only [List.set_cons_zero, List.getElem_cons_zero, List.flatten_cons, List.append_assoc]
    exact List.Perm.append_left q List.perm_append_comm
  | q :: L, w + 1, hw => by
    simp only [List.set_cons_succ, List.getElem_cons_succ, List.flatten_cons, List.append_assoc]
    exact List.Perm.append_left q (perm_set_append j L w (by simp at hw; omega))

/-- The front of one queue goes away. -/
theorem perm_modify_tail (t : Nat) (q : List Nat) : ∀ (L : List (List Nat)) (w : Nat),
    L[w]? = some (t :: q) → L.flatten.Perm (t :: (L.modify w List.tail).flatten)
  | [], _, h => by simp at h
  | x :: L, 0, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    simp
  | x :: L, w + 1, h => by
    simp only [List.getElem?_cons_succ] at h
    simp only [List.flatten_cons, List.modify_succ_cons]
    exact (List.Perm.append_left x (perm_modify_tail t q L w h)).trans List.perm_middle

/-- One part of a flattened list loses its front (stage S). -/
theorem perm_set_cons (t : Nat) : ∀ (M : List (List Nat)) (i : Nat) (x y : List Nat),
    M[i]? = some x → x.Perm (t :: y) → M.flatten.Perm (t :: (M.set i y).flatten)
  | [], _, _, _, h, _ => by simp at h
  | z :: M, 0, x, y, h, hp => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    simp only [List.flatten_cons, List.set_cons_zero]
    exact hp.append_right _
  | z :: M, i + 1, x, y, h, hp => by
    simp only [List.getElem?_cons_succ] at h
    simp only [List.flatten_cons, List.set_cons_succ]
    exact (List.Perm.append_left z (perm_set_cons t M i x y h hp)).trans List.perm_middle

/-- The entries of the run queues of the simulations (stage S). -/
def simQ (ss : Array SimSt) : List Nat := (ss.toList.map fun sm => sm.queues.toList.flatten).flatten

/-- The entries of all run queues: the global queues, then the queues of each
simulation (stage S). -/
def qAll (s : State) : List Nat := s.queues.toList.flatten ++ simQ s.sims

theorem mem_flat_queues {qs : Array (List Nat)} {x : Nat} :
    x ∈ qs.toList.flatten ↔ ∃ (w : Nat) (q : List Nat), qs[w]? = some q ∧ x ∈ q := by
  simp only [List.mem_flatten, Array.mem_toList_iff]
  constructor
  · rintro ⟨q, hq, hx⟩
    obtain ⟨w, hw, e⟩ := Array.getElem_of_mem hq
    exact ⟨w, q, by rw [Array.getElem?_eq_getElem hw, e], hx⟩
  · rintro ⟨w, q, hq, hx⟩
    exact ⟨q, Array.mem_of_getElem? hq, hx⟩

theorem mem_simQ {ss : Array SimSt} {x : Nat} :
    x ∈ simQ ss ↔ ∃ (si : Nat) (sm : SimSt) (w : Nat) (q : List Nat), ss[si]? = some sm ∧
      sm.queues[w]? = some q ∧ x ∈ q := by
  unfold simQ
  simp only [List.mem_flatten, List.mem_map, Array.mem_toList_iff]
  constructor
  · rintro ⟨_, ⟨sm, hsm, rfl⟩, hx⟩
    obtain ⟨si, hsi, e⟩ := Array.getElem_of_mem hsm
    obtain ⟨w, q, hq, hx⟩ := mem_flat_queues.mp hx
    exact ⟨si, sm, w, q, by rw [Array.getElem?_eq_getElem hsi, e], hq, hx⟩
  · rintro ⟨si, sm, w, q, hsm, hq, hx⟩
    exact ⟨_, ⟨sm, Array.mem_of_getElem? hsm, rfl⟩, mem_flat_queues.mpr ⟨w, q, hq, hx⟩⟩

theorem mem_qAll {s : State} {x : Nat} :
    x ∈ qAll s ↔ (∃ (w : Nat) (q : List Nat), s.queues[w]? = some q ∧ x ∈ q) ∨
      ∃ (si : Nat) (sm : SimSt) (w : Nat) (q : List Nat), s.sims[si]? = some sm ∧
        sm.queues[w]? = some q ∧ x ∈ q := by
  unfold qAll
  rw [List.mem_append, mem_flat_queues, mem_simQ]

/-- `qAll` depends only on the queues (stage S). -/
theorem qAll_congr {s s' : State} (hq : s'.queues = s.queues)
    (hsm : s'.sims.map (·.queues) = s.sims.map (·.queues)) : qAll s' = qAll s := by
  unfold qAll simQ
  rw [hq]
  congr 2
  have := congrArg Array.toList hsm
  simp only [Array.toList_map] at this
  have e : ∀ ss : Array SimSt, ss.toList.map (fun sm => sm.queues.toList.flatten) =
      (ss.toList.map (·.queues)).map fun qs => qs.toList.flatten := fun ss => by
    simp [List.map_map]
  rw [e, e, this]

/-- Each simulation has a queue (stage S): `enqueue` puts a task of a simulation in one
of its queues. -/
def SimsOk (ss : Array SimSt) : Prop := ∀ sm ∈ ss, 0 < sm.queues.size

theorem simsOk_nil : SimsOk #[] := fun _ hm => by cases hm; contradiction

/-- The simulations stay the same, or a step adds one simulation with run queues that are
all empty (`sim.run`, stage S). -/
def SimsGrow (ss ss' : Array SimSt) : Prop :=
  ss' = ss ∨ ∃ sm : SimSt, ss' = ss.push sm ∧ 0 < sm.queues.size ∧ ∀ q ∈ sm.queues.toList, q = []

theorem SimsGrow.le {ss ss' : Array SimSt} (h : SimsGrow ss ss') : ss.size ≤ ss'.size := by
  rcases h with rfl | ⟨sm, rfl, -, -⟩
  · exact Nat.le_refl _
  · rw [Array.size_push]; exact Nat.le_succ _

/-- An equation of two arrays of simulations from a hypothesis. -/
syntax "sims_hyp" : tactic
macro_rules
  | `(tactic| sims_hyp) => `(tactic| first | assumption | (apply Eq.symm; assumption))

macro_rules
  | `(tactic| sims_le) => `(tactic| first
    | exact SchedEq.tvLe ‹_›
    | exact SimsGrow.le ‹_›
    | (apply Nat.le_of_eq; simp only [enqSims_size]; done)
    | (apply Nat.le_of_eq; simp only [enqSims_size]; congr 1; sims_hyp)
    | (apply Nat.le_of_eq; congr 1; sims_hyp)
    | (apply Nat.le_of_eq; sims_hyp))

theorem SimsGrow.ok {ss ss' : Array SimSt} (h : SimsGrow ss ss') (ho : SimsOk ss) : SimsOk ss' := by
  rcases h with rfl | ⟨sm, rfl, hz, -⟩
  · exact ho
  · intro x hx
    rcases Array.mem_push.mp hx with hx | rfl
    · exact ho x hx
    · exact hz

theorem SimsGrow.simQ_eq {ss ss' : Array SimSt} (h : SimsGrow ss ss') : simQ ss' = simQ ss := by
  rcases h with rfl | ⟨sm, rfl, -, he⟩
  · rfl
  · have hf : sm.queues.toList.flatten = [] := List.flatten_eq_nil_iff.mpr he
    unfold simQ
    rw [Array.toList_push, List.map_append, List.flatten_append]
    simp [hf]

/-- The state of the simulations after a pick: one record changes (stage S). -/
theorem pick_sims_eq (ss : Array SimSt) (si : Nat) (sm : SimSt) (w : Nat) (r2 : UInt64) :
    ((ss.set! si { sm with sched := r2 }).modify si fun sm =>
      { sm with queues := sm.queues.modify w List.tail }) =
      ss.set! si { sm with sched := r2, queues := sm.queues.modify w List.tail } := by
  apply Array.ext
  · simp
  · intro k h1 h2
    simp only [Array.set!_eq_setIfInBounds, Array.getElem_modify]
    by_cases hk : si = k
    · subst hk; simp
    · rw [Array.getElem_setIfInBounds, Array.getElem_setIfInBounds] <;> simp_all

theorem simsOk_set {ss : Array SimSt} (h : SimsOk ss) (i : Nat) (a : SimSt)
    (ha : 0 < a.queues.size) : SimsOk (ss.set! i a) := fun x hx => by
  obtain ⟨k, hk, e⟩ := Array.getElem_of_mem hx
  simp only [Array.set!_eq_setIfInBounds] at hk e
  rw [Array.getElem_setIfInBounds] at e
  · split at e
    · subst e; exact ha
    · rw [← e]; exact h _ (Array.getElem_mem _)
  · simpa using hk

/-- The pick of the front of a queue of a simulation (stage S). -/
theorem simQ_pick (ss : Array SimSt) (si : Nat) (sm : SimSt) (w t : Nat) (q : List Nat) (r2 : UInt64)
    (hsm : ss[si]? = some sm) (hq : sm.queues[w]? = some (t :: q)) :
    (simQ ss).Perm (t :: simQ ((ss.set! si { sm with sched := r2 }).modify si fun sm =>
      { sm with queues := sm.queues.modify w List.tail })) := by
  rw [pick_sims_eq]
  unfold simQ
  simp only [Array.set!_eq_setIfInBounds, Array.toList_setIfInBounds, List.map_set]
  refine perm_set_cons t _ si (sm.queues.toList.flatten) _ ?_ ?_
  · rw [List.getElem?_map, Array.getElem?_toList, hsm]; rfl
  · simp only [Array.toList_modify]
    exact perm_modify_tail t q _ w (by rw [Array.getElem?_toList]; exact hq)


/-- The run queues: each entry is a ready task, no task is in them twice, and each ready
task is in them. -/
structure QInv (s : State) : Prop where
  ready : ∀ x ∈ qAll s, ∃ t : Weft.Sem.Task, s.tasks[x]? = some t ∧ t.st = .ready
  nodup : (qAll s).Nodup
  cover : ∀ (j : Nat) (t : Weft.Sem.Task), s.tasks[j]? = some t → t.st = .ready → j ∈ qAll s

/-- The timers: each timer wakes a task with `()`, and each task that sleeps has a
timer with its wait number. The wait number of a timer is not more than the wait number
of its task, and it is equal only while the task sleeps (M10 part 3: a timer of an old
`sleep` does not wake a task that waits for a scope). -/
structure TmInv (s : State) : Prop where
  /-- Each timer wakes a sleep with the unit, or is a timeout (U5b.2c). -/
  wake : ∀ e ∈ s.timers, (∃ j seq, e.2 = .wake j seq .unit) ∨ ∃ j id, e.2 = .timeout j id
  cover : ∀ (j : Nat) (t : Weft.Sem.Task), s.tasks[j]? = some t → t.st = .blocked →
    t.wait = some .sleep → ∃ k, (k, Timer.wake j t.waitSeq .unit) ∈ s.timers
  fresh : ∀ k j seq v, (k, Timer.wake j seq v) ∈ s.timers → ∃ t : Weft.Sem.Task,
    s.tasks[j]? = some t ∧ seq ≤ t.waitSeq ∧ (seq = t.waitSeq → t.st = .blocked ∧ t.wait = some .sleep)

theorem TmInv.congr {s s' : State} (h : TmInv s) (ht : s'.tasks = s.tasks)
    (htm : s'.timers = s.timers) : TmInv s' :=
  ⟨fun e he => h.wake e (htm ▸ he), fun k t hk hb => htm ▸ h.cover k t (ht ▸ hk) hb,
    fun k0 j seq v hm => by rw [ht]; exact h.fresh k0 j seq v (htm ▸ hm)⟩

/-- `TmInv` after a removal of timeouts (U5b): the wake timers stay. -/
theorem TmInv.dels {s s' : State} (h : TmInv s) (ht : s'.tasks = s.tasks) (hd : TmD s s') :
    TmInv s' := by
  obtain ⟨ids, xs, htm, -⟩ := hd
  have hsub : ∀ e ∈ s'.timers, e ∈ s.timers := fun e he => by
    rw [htm] at he; exact (List.mem_filter.mp he).1
  refine ⟨fun e he => h.wake e (hsub e he), fun k t hk hb hw => ?_,
    fun k0 j seq v hm => by rw [ht]; exact h.fresh k0 j seq v (hsub _ hm)⟩
  obtain ⟨k', hk'⟩ := h.cover k t (ht ▸ hk) hb hw
  exact ⟨k', by rw [htm]; exact List.mem_filter.mpr ⟨hk', rfl⟩⟩

/-- How a task record changes for the timers: it keeps its wait; or it was not blocked
and keeps its wait number, and it does not sleep; or it is not blocked with a new wait
number. -/
def TmStep (t t' : Weft.Sem.Task) : Prop :=
  (t'.waitSeq = t.waitSeq ∧ t'.st = t.st ∧ t'.wait = t.wait) ∨
    (t'.waitSeq = t.waitSeq ∧ t.st ≠ .blocked ∧ (t'.st = .blocked → t'.wait ≠ some .sleep)) ∨
    (t'.waitSeq = t.waitSeq + 1 ∧ t'.st ≠ .blocked)

theorem TmStep.refl (t : Weft.Sem.Task) : TmStep t t := .inl ⟨rfl, rfl, rfl⟩

/-- `TmInv` after a change of the task records of `TmStep`, with the same timers. -/
theorem TmInv.mono {s s' : State} (h : TmInv s) (htm : s'.timers = s.timers)
    (hT : ∀ (k : Nat) (t' : Weft.Sem.Task), s'.tasks[k]? = some t' →
      ∃ t : Weft.Sem.Task, s.tasks[k]? = some t ∧ TmStep t t')
    (hT' : ∀ (k : Nat) (t : Weft.Sem.Task), s.tasks[k]? = some t →
      ∃ t' : Weft.Sem.Task, s'.tasks[k]? = some t') :
    TmInv s' := by
  refine ⟨fun e he => h.wake e (htm ▸ he), fun k t' hk hb hsl => ?_, fun k0 j seq v hm => ?_⟩
  · obtain ⟨t, ht, hst⟩ := hT k t' hk
    rcases hst with ⟨e1, e2, e3⟩ | ⟨-, -, h3⟩ | ⟨-, h2⟩
    · rw [htm, e1]; exact h.cover k t ht (e2 ▸ hb) (e3 ▸ hsl)
    · exact absurd hsl (h3 hb)
    · exact absurd hb h2
  · obtain ⟨t, ht, hle, heq⟩ := h.fresh k0 j seq v (htm ▸ hm)
    obtain ⟨t', ht'⟩ := hT' j t ht
    obtain ⟨t0, ht0, hst⟩ := hT j t' ht'
    rw [ht] at ht0; cases ht0
    refine ⟨t', ht', ?_, fun e => ?_⟩
    · rcases hst with ⟨e1, -⟩ | ⟨e1, -⟩ | ⟨e1, -⟩ <;> omega
    · rcases hst with ⟨e1, e2, e3⟩ | ⟨e1, h2, -⟩ | ⟨e1, -⟩
      · rw [e2, e3]; exact heq (e1 ▸ e)
      · exact absurd (heq (e1 ▸ e)).1 h2
      · omega

/-- Each child of a scope has a record with a scope: no child is a root task (stage X).
The owner of a scope is a task (stage X4: the failure of a child reads its record). -/
def KidsOk (s : State) : Prop :=
  ∀ (x : Nat) (sc : Weft.Sem.ScopeRec), s.scopes[x]? = some sc → sc.owner < s.tasks.size ∧
    ∀ c ∈ sc.children, ∃ t : Weft.Sem.Task, s.tasks[c]? = some t ∧ t.scope ≠ none

theorem KidsOk.keep {s s' : State} (h : KidsOk s)
    (hs : s'.scopes = s.scopes ∨ (ScopesUp s.cur s.scopes s'.scopes ∧ s.cur < s.tasks.size))
    (ht : ∀ k : Nat, (s'.tasks[k]?).map (fun x : Weft.Sem.Task => x.scope) =
      (s.tasks[k]?).map (fun x : Weft.Sem.Task => x.scope)) : KidsOk s' := by
  have hrec : ∀ (k : Nat) (t0 : Weft.Sem.Task), s.tasks[k]? = some t0 →
      ∃ t : Weft.Sem.Task, s'.tasks[k]? = some t ∧ t.scope = t0.scope := by
    intro k t0 h1
    have e := ht k
    rw [h1] at e
    cases h2 : s'.tasks[k]? with
    | none => rw [h2] at e; cases e
    | some t => rw [h2] at e; exact ⟨t, rfl, Option.some.inj e⟩
  have hlt : ∀ k, k < s.tasks.size → k < s'.tasks.size := fun k hk => by
    obtain ⟨t, h1, -⟩ := hrec k _ (Array.getElem?_eq_getElem hk)
    exact lt_of_getElem? h1
  intro x sc hx
  have hc' : (∃ sc0 : Weft.Sem.ScopeRec, s.scopes[x]? = some sc0 ∧ sc.owner = sc0.owner ∧
      sc.children = sc0.children) ∨ (sc.owner < s.tasks.size ∧ sc.children = []) := by
    rcases hs with e | ⟨⟨-, hn⟩, hcs⟩
    · exact .inl ⟨sc, e ▸ hx, rfl, rfl⟩
    · rcases hn x sc hx with ⟨sc0, p, e0, rfl, -⟩ | ⟨-, hcl, ho⟩
      · exact .inl ⟨sc0, e0, rfl, rfl⟩
      · exact .inr ⟨ho ▸ hcs, hcl.2⟩
  rcases hc' with ⟨sc0, h0, e1, e2⟩ | ⟨ho, e2⟩
  · refine ⟨e1 ▸ hlt _ (h x sc0 h0).1, fun c hc => ?_⟩
    obtain ⟨t0, h1, hs0⟩ := (h x sc0 h0).2 c (e2 ▸ hc)
    obtain ⟨t, h2, e⟩ := hrec c t0 h1
    exact ⟨t, h2, e ▸ hs0⟩
  · exact ⟨hlt _ ho, fun c hc => by rw [e2] at hc; cases hc⟩

theorem KidsOk.seq {s s' : State} (h : KidsOk s) (e : SchedEq s s') : KidsOk s' :=
  h.keep (.inl e.scopes) e.tsc

/-- Each task that waits for a scope owns the scope, and a child of the scope is not done
(M10 part 3). Each task that waits for a join waits for a task with a larger id that
is not done (step 3f). -/
structure WaitHeld (s : State) : Prop where
  scope : ∀ (i : Nat) (t : Weft.Sem.Task) (sid : Nat), s.tasks[i]? = some t →
    t.st = .blocked → t.wait = some (.scope sid) →
    ∃ sc, s.scopes[sid]? = some sc ∧ sc.owner = i ∧ ¬ ChildrenDone s sc
  join : ∀ (i : Nat) (t : Weft.Sem.Task) (j : Nat), s.tasks[i]? = some t →
    t.st = .blocked → t.wait = some (.join j) →
    i < j ∧ ∃ tj : Weft.Sem.Task, s.tasks[j]? = some tj ∧ tj.st ≠ .done
  /-- An unwinding that waits for tasks waits for a task with a larger id that is not done
  (stage X). -/
  children : ∀ (i : Nat) (t : Weft.Sem.Task) (ks : List Nat), s.tasks[i]? = some t →
    t.st = .blocked → t.wait = some (.children ks) →
    ∃ j ∈ ks, i < j ∧ ∃ tj : Weft.Sem.Task, s.tasks[j]? = some tj ∧ tj.st ≠ .done
  childLt : ∀ (i : Nat) (t : Weft.Sem.Task) (ks : List Nat), s.tasks[i]? = some t →
    t.st = .blocked → t.wait = some (.children ks) → ∀ j ∈ ks, i < j
  /-- A child of a scope has a scope in its record (stage X). -/
  kids : KidsOk s

/-- `WaitHeld` after a change of the task records and the scopes: each task that waits
waited for the same thing before, the scopes keep their owners and children, and a task that is done was
done before. -/
theorem WaitHeld.mono {s s' : State} (h : WaitHeld s)
    (hsc : ∀ (x : Nat) (sc : ScopeRec), s.scopes[x]? = some sc →
      ∃ sc' : ScopeRec, s'.scopes[x]? = some sc' ∧ sc'.owner = sc.owner ∧ sc'.children = sc.children)
    (hT : ∀ (i : Nat) (t' : Weft.Sem.Task) (w : Weft.Sem.Wait), s'.tasks[i]? = some t' →
      t'.st = .blocked → t'.wait = some w → ((∃ sid, w = .scope sid) ∨ (∃ j, w = .join j) ∨
        ∃ ks, w = .children ks) →
      ∃ t : Weft.Sem.Task, s.tasks[i]? = some t ∧ t.st = .blocked ∧ t.wait = some w)
    (hD : ∀ (c : Nat) (tc : Weft.Sem.Task), s.tasks[c]? = some tc →
      ∃ tc' : Weft.Sem.Task, s'.tasks[c]? = some tc' ∧ (tc'.st = .done → tc.st = .done))
    (hK : KidsOk s → KidsOk s') :
    WaitHeld s' := by
  refine ⟨fun i t' sid hi hb hw => ?_, fun i t' j hi hb hw => ?_, fun i t' ks hi hb hw => ?_,
    fun i t' ks hi hb hw => ?_, hK h.kids⟩
  rotate_right
  · obtain ⟨t, ht, hb0, hw0⟩ := hT i t' _ hi hb hw (.inr (.inr ⟨ks, rfl⟩))
    exact h.childLt i t ks ht hb0 hw0
  rotate_right
  · obtain ⟨t, ht, hb0, hw0⟩ := hT i t' _ hi hb hw (.inr (.inr ⟨ks, rfl⟩))
    obtain ⟨j, hj, hij, tj, htj, hnd⟩ := h.children i t ks ht hb0 hw0
    obtain ⟨tj', htj', himp⟩ := hD j tj htj
    exact ⟨j, hj, hij, tj', htj', fun e => hnd (himp e)⟩
  · obtain ⟨t, ht, hb0, hw0⟩ := hT i t' _ hi hb hw (.inl ⟨sid, rfl⟩)
    obtain ⟨sc, hsc0, how, hnd⟩ := h.scope i t sid ht hb0 hw0
    obtain ⟨sc', h1, h2, h3⟩ := hsc sid sc hsc0
    refine ⟨sc', h1, h2.trans how, fun hcd => hnd fun c hc tc htc => ?_⟩
    obtain ⟨tc', htc', himp⟩ := hD c tc htc
    exact himp (hcd c (h3 ▸ hc) tc' htc')
  · obtain ⟨t, ht, hb0, hw0⟩ := hT i t' _ hi hb hw (.inr (.inl ⟨j, rfl⟩))
    obtain ⟨hij, tj, htj, hnd⟩ := h.join i t j ht hb0 hw0
    obtain ⟨tj', htj', himp⟩ := hD j tj htj
    exact ⟨hij, tj', htj', fun e => hnd (himp e)⟩

theorem WaitHeld.congr {s s' : State} (h : WaitHeld s) (ht : s'.tasks = s.tasks)
    (hsc : s'.scopes = s.scopes) : WaitHeld s' :=
  WaitHeld.mono h (fun _ sc e => ⟨sc, hsc ▸ e, rfl, rfl⟩) (fun _ t' _ hi hb hw _ => ⟨t', ht ▸ hi, hb, hw⟩)
    (fun _ tc htc => ⟨tc, ht ▸ htc, id⟩) fun h => h.keep (.inl hsc) fun k => by rw [ht]

theorem linSt_bne {a : LinSt} (h : a ≠ .aborted) : (a != .aborted) = true := by
  cases a <;> first | rfl | exact absurd rfl h

/-- The state of the scheduler between two rounds (M10 part 2): no task runs, and each
task has the invariant of its state. -/
structure SchedN (env : Env) (tys : Tys) (B : BodyId → Prop) (ann : BodyId → CellAnn × CellAnn)
    (s : State) : Prop where
  cur : s.cur < s.tasks.size
  sims : SimsOk s.sims
  qsize : 0 < s.queues.size
  /-- No continuation is fresh, or the one task sleeps in a clause whose continuation is
  fresh (U5g.7 part 2). -/
  nf : NoFresh s ∨ FreshSl env tys B ann s
  sep : Sep s
  /-- The templates of the `multi` continuations (stage MM). -/
  templ : TemplsOk env tys B ann s
  /-- The cells, with the frames of an unwinding on the stack (U5b.2a). -/
  own : OwnInvF s
  ksz : s.kept.size ≤ s.heap.size
  task : ∀ j, j < s.tasks.size → TaskInv env tys B ann s j
  q : QInv s
  tm : TmInv s
  /-- No scope has a failure (M10 part 3). -/
  scopes : ScopesOk env tys B s
  held : WaitHeld s
  one : OneTask env s

/-- `SchedN` without `held`: the state in the loop of the wakes at the end of a task. -/
structure SchedN0 (env : Env) (tys : Tys) (B : BodyId → Prop) (ann : BodyId → CellAnn × CellAnn)
    (s : State) : Prop where
  cur : s.cur < s.tasks.size
  sims : SimsOk s.sims
  qsize : 0 < s.queues.size
  nf : NoFresh s ∨ FreshSl env tys B ann s
  sep : Sep s
  /-- The templates of the `multi` continuations (stage MM). -/
  templ : TemplsOk env tys B ann s
  /-- The cells, with the frames of an unwinding on the stack (U5b.2a). -/
  own : OwnInvF s
  ksz : s.kept.size ≤ s.heap.size
  task : ∀ j, j < s.tasks.size → TaskInv env tys B ann s j
  q : QInv s
  tm : TmInv s
  scopes : ScopesOk env tys B s
  one : OneTask env s

theorem SchedN.of0 {env : Env} {tys : Tys} {B : BodyId → Prop} {ann : BodyId → CellAnn × CellAnn}
    {s : State} (h : SchedN0 env tys B ann s) (hh : WaitHeld s) : SchedN env tys B ann s :=
  ⟨h.cur, h.sims, h.qsize, h.nf, h.sep, h.templ, h.own, h.ksz, h.task, h.q, h.tm, h.scopes, hh, h.one⟩

/-! ## The machine functions of the scheduler -/

/-- The record of a task that a timer wakes with the value `v`. -/
def wokeTask (v : Val) (x : Weft.Sem.Task) : Weft.Sem.Task :=
  { x with st := .ready, wait := none, waitSeq := x.waitSeq + 1, wake := some v }

theorem run_wake (s : State) (j : Nat) (t : Weft.Sem.Task) (v : Val) (ht : s.tasks[j]? = some t)
    (hst : t.st = .blocked)
    (hk : ∀ si, enqKey { s with tasks := s.tasks.modify j (wokeTask v) } j (wokeTask v t) = some si →
      si < s.sims.size) :
    StateT.run (ExceptT.run (wake j (some v))) s =
      (.ok (), enqState { s with tasks := s.tasks.modify j (wokeTask v) } j (wokeTask v t)) := by
  have hb : (t.st != TState.blocked) = false := by rw [hst]; rfl
  unfold wake taskOf setTask
  simp only [run_bind, run_get, ht, run_pure, hb, Bool.false_eq_true, ↓reduceIte, run_modify]
  exact run_enqueueS { s with tasks := s.tasks.modify j (wokeTask v) } j (wokeTask v t)
    (by simp [Array.getElem?_modify, ht]) hk

/-- `fireTimers` keeps an invariant `I` that each fired `sleep` timer keeps. -/
theorem fireTimers_safe (I : State → Prop) (s : State) (h : I s)
    (hw : ∀ s, I s → ∀ e ∈ s.timers, (∃ j seq, e.2 = .wake j seq .unit) ∨ ∃ j id, e.2 = .timeout j id)
    (hstep : ∀ s, I s → ∀ at_ sq j seq rest, s.timers = ((at_, sq), .wake j seq .unit) :: rest →
      at_ ≤ s.now →
      (((({ s with timers := rest } : State).tasks[j]?).any fun x =>
          x.st == .blocked && x.waitSeq == seq) = true →
        Safe (wake j (some .unit)) { s with timers := rest } fun _ s' => I s') ∧
      (((({ s with timers := rest } : State).tasks[j]?).any fun x =>
          x.st == .blocked && x.waitSeq == seq) = false → I { s with timers := rest }))
    (hto : ∀ s, I s → ∀ at_ sq j id rest, s.timers = ((at_, sq), .timeout j id) :: rest →
      at_ ≤ s.now →
      (s.tasks[j]? = none → I { s with timers := rest }) ∧
      ∀ t, s.tasks[j]? = some t →
        (t.st = .done → I { s with timers := rest }) ∧
        (t.st ≠ .done →
          (((StackOf s j).takeWhile (fun w => !isUnwind w)).any (fun f => match f with
              | .timeout x _ => x == id
              | _ => false) && t.st == .blocked) = true →
            Safe (wake j none) { s with timers := rest, expired := s.expired ++ [id] }
              fun _ s' => I s') ∧
        (t.st ≠ .done →
          (((StackOf s j).takeWhile (fun w => !isUnwind w)).any (fun f => match f with
              | .timeout x _ => x == id
              | _ => false) && t.st == .blocked) = false →
            I { s with timers := rest, expired := s.expired ++ [id] })) :
    Safe fireTimers s fun _ s' => I s' := by
  unfold fireTimers
  refine safe_bind _ _ s _ (fun r s' => s' = s ∧ r = s) ⟨rfl, rfl⟩ ?_
  rintro _ _ ⟨rfl, rfl⟩
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  refine safe_bind _ _ _ _ _ (safe_forIn_loop _ _ (fun _ s => I s) (fun _ s => I s) _ _ h ?_) ?_
  · intro x _ b s1 hI
    refine safe_bind _ _ s1 _ (fun r s' => s' = s1 ∧ r = s1) ⟨rfl, rfl⟩ ?_
    rintro r s2 ⟨hs, hr⟩
    subst hr; subst hs
    cases hts : s2.timers with
    | nil => exact safe_pure _ _ _ hI
    | cons e rest =>
      obtain ⟨⟨at_, sq⟩, tm⟩ := e
      rcases hw s2 hI _ (by rw [hts]; exact List.mem_cons_self ..) with ⟨j, seq, htm⟩ | ⟨j, id, htm⟩
      rotate_right
      · simp only at htm
        subst htm
        refine safe_bind _ _ s2 _ (fun r s' => s' = s2 ∧ r = s2) ⟨rfl, rfl⟩ ?_
        rintro r s3 ⟨hs, hr⟩
        rw [hs, hr]
        split
        · exact safe_pure _ _ _ hI
        rename_i hle
        refine safe_bind _ _ s2 _ (fun _ s' => s' = { s2 with timers := rest }) rfl ?_
        rintro _ s4 hs4
        rw [hs4]
        dsimp only
        obtain ⟨h1, h2⟩ := hto s2 hI at_ sq j id rest hts (Nat.not_lt.mp hle)
        refine safe_bind _ _ _ _ (fun r s' => s' = { s2 with timers := rest } ∧
          r = ((s2.tasks[j]?).map (·.st == .done)).getD true) ⟨rfl, rfl⟩ ?_
        rintro r s5 ⟨hs5, hr5⟩
        subst hs5; subst hr5
        cases htj : s2.tasks[j]? with
        | none =>
          simp only [Option.map_none, Option.getD_none, ↓reduceIte]
          exact safe_pure _ _ _ (h1 htj)
        | some t =>
          obtain ⟨hd1, hd2, hd3⟩ := h2 t htj
          by_cases hdn : t.st = .done
          · simp only [Option.map_some, Option.getD_some, hdn]
            exact safe_pure _ _ _ (hd1 hdn)
          have hb : (t.st == TState.done) = false := by
            cases e : t.st <;> first | exact absurd e hdn | rfl
          simp only [Option.map_some, Option.getD_some, hb, Bool.false_eq_true, ↓reduceIte]
          let S2 : State := { s2 with timers := rest, expired := s2.expired ++ [id] }
          refine safe_bind _ _ _ _ (fun _ s' => s' = S2) rfl ?_
          rintro _ s6 hs6
          subst hs6
          have hlive : Safe (liveFrames j) S2 fun r s' =>
              s' = S2 ∧ r = (StackOf s2 j).takeWhile (fun w => !isUnwind w) := by
            unfold liveFrames framesOf
            simp only [Safe, run_bind, run_get, run_pure]
            by_cases e : j = s2.cur
            · have e' : (j == S2.cur) = true := by simp [S2, e]
              simp only [e', ↓reduceIte]
              exact ⟨rfl, by rw [e, stackOf_cur]⟩
            · have e' : (j == S2.cur) = false := by simp [S2, e]
              simp only [e', Bool.false_eq_true, ↓reduceIte]
              exact ⟨rfl, by rw [stackOf_ne e]⟩
          refine safe_bind _ _ _ _ _ hlive ?_
          rintro r s7 ⟨hs7, hr7⟩
          subst hs7; subst hr7
          have htk : Safe (taskOf j) S2 fun r s' => s' = S2 ∧ r = t := by
            unfold taskOf
            simp only [Safe, run_bind, run_get]
            have : S2.tasks[j]? = some t := htj
            simp only [this, run_pure]
            exact ⟨trivial, trivial⟩
          refine safe_bind _ _ _ _ _ htk ?_
          rintro r s8 ⟨hs8, hr8⟩
          subst hs8; subst hr8
          split
          · rename_i hhas
            exact safe_bind _ _ _ _ _ (hd2 hdn hhas) fun _ s' hs' => safe_pure _ _ _ hs'
          · rename_i hhas
            exact safe_pure _ _ _ (hd3 hdn (Bool.eq_false_iff.mpr hhas))
      simp only at htm
      subst htm
      refine safe_bind _ _ s2 _ (fun r s' => s' = s2 ∧ r = s2) ⟨rfl, rfl⟩ ?_
      rintro r s3 ⟨hs, hr⟩
      rw [hs, hr]
      split
      · exact safe_pure _ _ _ hI
      rename_i hle
      obtain ⟨h1, h2⟩ := hstep s2 hI at_ sq j seq rest hts (Nat.not_lt.mp hle)
      refine safe_bind _ _ s2 _ (fun _ s' => s' = { s2 with timers := rest }) rfl ?_
      rintro _ s4 hs4
      rw [hs4]
      refine safe_bind _ _ _ _ (fun r s' => s' = { s2 with timers := rest } ∧
        r = { s2 with timers := rest }) ⟨rfl, rfl⟩ ?_
      rintro r s5 ⟨hs, hr⟩
      rw [hs, hr]
      dsimp only
      split
      · rename_i hok
        exact safe_bind _ _ _ _ _ (h1 hok) fun _ s' hs' => safe_pure _ _ _ hs'
      · rename_i hok
        exact safe_pure _ _ _ (h2 (by simpa using hok))
  · rintro ⟨r, ⟨⟩⟩ s1 hs1
    rcases r with _ | ⟨⟩ <;> exact safe_pure _ _ _ (hs1.elim id id)

/-- `advanceToNextTimer` moves the clock and fires the timers that are due. It gives
`false` only with no timer. -/
theorem advance_safe (I : State → Prop) (s : State) (h : I s)
    (hnow : ∀ s n, I s → I { s with now := n })
    (hw : ∀ s, I s → ∀ e ∈ s.timers, (∃ j seq, e.2 = .wake j seq .unit) ∨ ∃ j id, e.2 = .timeout j id)
    (hstep : ∀ s, I s → ∀ at_ sq j seq rest, s.timers = ((at_, sq), .wake j seq .unit) :: rest →
      at_ ≤ s.now →
      (((({ s with timers := rest } : State).tasks[j]?).any fun x =>
          x.st == .blocked && x.waitSeq == seq) = true →
        Safe (wake j (some .unit)) { s with timers := rest } fun _ s' => I s') ∧
      (((({ s with timers := rest } : State).tasks[j]?).any fun x =>
          x.st == .blocked && x.waitSeq == seq) = false → I { s with timers := rest }))
    (hto : ∀ s, I s → ∀ at_ sq j id rest, s.timers = ((at_, sq), .timeout j id) :: rest →
      at_ ≤ s.now →
      (s.tasks[j]? = none → I { s with timers := rest }) ∧
      ∀ t, s.tasks[j]? = some t →
        (t.st = .done → I { s with timers := rest }) ∧
        (t.st ≠ .done →
          (((StackOf s j).takeWhile (fun w => !isUnwind w)).any (fun f => match f with
              | .timeout x _ => x == id
              | _ => false) && t.st == .blocked) = true →
            Safe (wake j none) { s with timers := rest, expired := s.expired ++ [id] }
              fun _ s' => I s') ∧
        (t.st ≠ .done →
          (((StackOf s j).takeWhile (fun w => !isUnwind w)).any (fun f => match f with
              | .timeout x _ => x == id
              | _ => false) && t.st == .blocked) = false →
            I { s with timers := rest, expired := s.expired ++ [id] }))
    :
    Safe advanceToNextTimer s fun r s' => I s' ∧ (r = false → s.timers = []) := by
  unfold advanceToNextTimer
  refine safe_bind _ _ s _ (fun r s' => s' = s ∧ r = s) ⟨rfl, rfl⟩ ?_
  rintro r s1 ⟨hs, hr⟩
  rw [hs, hr]
  cases hts : s.timers with
  | nil => exact safe_pure _ _ _ ⟨h, fun _ => rfl⟩
  | cons e rest =>
    obtain ⟨⟨at_, sq⟩, tm⟩ := e
    refine safe_bind _ _ s _ (fun r s' => s' = s ∧ r = s) ⟨rfl, rfl⟩ ?_
    rintro r s2 ⟨hs, hr⟩
    rw [hs, hr]
    have hf : ∀ s0, I s0 → Safe (fireTimers >>= fun _ => (pure true : M Bool)) s0
        fun r s' => I s' ∧ (r = false → ((at_, sq), tm) :: rest = []) := fun s0 h0 =>
      safe_bind _ _ s0 _ _ (fireTimers_safe I s0 h0 hw hstep hto) fun _ s' hs' =>
        safe_pure _ _ _ ⟨hs', fun e => by cases e⟩
    dsimp only
    split
    · exact safe_bind _ _ s _ (fun _ s' => s' = { s with now := at_ }) rfl fun _ s' hs' => by
        rw [hs']; exact hf _ (hnow s at_ h)
    · exact hf s h

/-! ## Records, queues and the wake of a task -/

/-- Two task records with the same fields for the invariant of a task. -/
structure RecEq (t t' : Weft.Sem.Task) : Prop where
  st : t'.st = t.st
  suspended : t'.suspended = t.suspended
  wake : t'.wake = t.wake
  wait : t'.wait = t.wait
  result : t'.result = t.result
  handle : t'.handle = t.handle
  cancel : t'.cancel = t.cancel
  sim : t'.sim = t.sim
  scope : t'.scope = t.scope
  waitSeq : t'.waitSeq = t.waitSeq
  simWorker : t'.simWorker = t.simWorker

theorem TaskOkN.rec_eq {env : Env} {tys : Tys} {B : BodyId → Prop} {n : Nat}
    {t t' : Weft.Sem.Task} (h : TaskOkN env tys B n t) (hr : RecEq t t') : TaskOkN env tys B n t' :=
  ⟨by rw [hr.handle, hr.scope]; exact h.1, by rw [hr.cancel, hr.scope]; exact h.2.1,
    ⟨hr.sim ▸ h.2.2.1.1, hr.simWorker ▸ h.2.2.1.2⟩, hr.scope ▸ h.2.2.2.1,
    by unfold ResFits; rw [hr.scope, hr.result]; exact h.2.2.2.2⟩

/-- The fields of a task record that `TaskSt` reads. A cancel may come (stage X). -/
structure RecSt (t t' : Weft.Sem.Task) : Prop where
  st : t'.st = t.st
  suspended : t'.suspended = t.suspended
  wake : t'.wake = t.wake
  wait : t'.wait = t.wait
  result : t'.result = t.result
  scope : t'.scope = t.scope
  cancel : t.cancel = true → t'.cancel = true

theorem RecEq.toSt {t t' : Weft.Sem.Task} (h : RecEq t t') : RecSt t t' :=
  ⟨h.st, h.suspended, h.wake, h.wait, h.result, h.scope, fun e => h.cancel.trans e⟩

theorem taskSt_rec {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {S S' : State} {t t' : Weft.Sem.Task}
    (hst : TaskSt env tys B ann S t) (ev : SchedEq S S') (hr : RecSt t t') :
    TaskSt env tys B ann S' t' := by
  rcases hst with ⟨h1, h3, h4, h5, h6⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3⟩ |
    ⟨h1, h2, h3, h4, h5, h6, h7⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4, h5, h6⟩
  rotate_right
  rotate_right
  · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨hr.st.trans h1, hr.wake.trans h2, unwS_seq h3 ev,
      fun hs => by rw [ev.frames]; exact h4 (hr.suspended.symm.trans hs)⟩)))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr ⟨hr.st.trans h1, by rw [hr.wait]; exact h2,
      hr.suspended.trans h3, hr.wake.trans h4, unwS_seq h5 ev, by rw [ev.frames]; exact h6⟩)))))
  · exact .inl ⟨hr.st.trans h1, hr.wake.trans h3, stackInv0_seq h4 ev,
      h5.frames ev.frames, fun hs => by rw [ev.frames]; exact h6 (hr.suspended.symm.trans hs)⟩
  · exact .inr (.inl ⟨hr.st.trans h1, hr.suspended.trans h2,
      h3.imp (fun h => by rw [hr.wake]; exact h.congr ev.frames ev.expired)
        (fun h => h.imp (fun h => ⟨hr.wake.trans h.1, hr.cancel h.2.1, by rw [ev.frames]; exact h.2.2⟩)
          fun h => ⟨hr.wake.trans h.1, h.2.keep ev.frames ev.cur fun x sc e _ => ev.scopes ▸ e⟩),
      h4.seq ev⟩)
  · exact .inr (.inr (.inl ⟨hr.st.trans h1, hr.wait.trans h2, hr.suspended.trans h3,
      hr.wake.trans h4, h5.seq ev⟩))
  · exact .inr (.inr (.inr (.inl ⟨hr.st.trans h1, by rw [hr.scope, hr.result]; exact h2,
      ev.frames.trans h3⟩)))
  · exact .inr (.inr (.inr (.inr (.inl ⟨hr.st.trans h1, by rw [hr.wait]; exact h2,
      hr.suspended.trans h3, hr.wake.trans h4, stackInv0_seq h5 ev, h6.frames ev.frames,
      by rw [ev.frames]; exact h7⟩))))

theorem taskInv_rec {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s s' : State} {k : Nat}
    (h : TaskInv env tys B ann s k) (ev : SchedEq (TaskView s k) (TaskView s' k))
    (ht : ∀ t, s.tasks[k]? = some t → ∃ t', s'.tasks[k]? = some t' ∧ RecEq t t') :
    TaskInv env tys B ann s' k := by
  obtain ⟨t, ht0, ⟨o1, o2, o3, o4, o5⟩, hst⟩ := h
  obtain ⟨t', ht', hr⟩ := ht t ht0
  refine ⟨t', ht', ⟨by rw [hr.handle, hr.scope]; exact o1, by rw [hr.cancel, hr.scope]; exact o2, ⟨hr.sim ▸ o3.1.mono (by sims_le), hr.simWorker ▸ o3.2⟩, hr.scope ▸ o4,
    by unfold ResFits; rw [hr.scope, hr.result]; exact o5⟩, taskSt_rec hst ev hr.toSt⟩

theorem tf_modify (a : Array Weft.Sem.Task) (j : Nat) (g : Weft.Sem.Task → Weft.Sem.Task)
    (hg : ∀ x, (g x).frames = x.frames) (k : Nat) :
    ((a.modify j g)[k]?).map (fun x : Weft.Sem.Task => x.frames) =
      (a[k]?).map (fun x : Weft.Sem.Task => x.frames) := by
  rw [Array.getElem?_modify]
  split
  · cases a[k]? <;> simp [hg]
  · rfl

theorem ts_modify (a : Array Weft.Sem.Task) (j : Nat) (g : Weft.Sem.Task → Weft.Sem.Task)
    (hg : ∀ x, (g x).scope = x.scope) (k : Nat) :
    ((a.modify j g)[k]?).map (fun x : Weft.Sem.Task => x.scope) =
      (a[k]?).map (fun x : Weft.Sem.Task => x.scope) := by
  rw [Array.getElem?_modify]
  split
  · cases a[k]? <;> simp [hg]
  · rfl

/-- `StackOf` reads the running task, its frames and the frames of the task records. -/
theorem stackOf_tasks {s s' : State} (hc : s'.cur = s.cur) (hf : s'.frames = s.frames)
    (ht : ∀ k : Nat, (s'.tasks[k]?).map (fun x : Weft.Sem.Task => x.frames) =
      (s.tasks[k]?).map (fun x : Weft.Sem.Task => x.frames)) (k : Nat) :
    StackOf s' k = StackOf s k := by
  unfold StackOf; rw [hc, hf, ht k]

/-- `RootOf` reads the running task and the frames of its record. -/
theorem rootOf_tasks {s s' : State} (hc : s'.cur = s.cur)
    (ht : ∀ k : Nat, (s'.tasks[k]?).map (fun x : Weft.Sem.Task => x.frames) =
      (s.tasks[k]?).map (fun x : Weft.Sem.Task => x.frames)) :
    RootOf s' = RootOf s := by
  unfold RootOf; rw [hc, ht]

theorem enqState_seq (s : State) (j : Nat) (t : Weft.Sem.Task) : SchedEq s (enqG s j t) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp [enqG],
    stackOf_tasks rfl rfl (tf_modify _ _ _ fun _ => rfl), rfl,
      .inl (rootOf_tasks rfl (tf_modify _ _ _ fun _ => rfl)), ts_modify _ _ _ fun _ => rfl, rfl,
      (by first | rfl | (simp [P]; done) | (simp; done))⟩

theorem enqState_task (s : State) (j : Nat) (t : Weft.Sem.Task) (k : Nat) :
    (enqG s j t).tasks[k]? =
      (s.tasks[k]?).map fun x => if j = k then { x with worker := t.worker % max s.queues.size 1 } else x := by
  simp only [enqG, Array.getElem?_modify]
  split
  · rfl
  · cases s.tasks[k]? <;> simp_all

theorem qAll_enq (s : State) (j : Nat) (t : Weft.Sem.Task) (hq : 0 < s.queues.size) :
    (qAll (enqG s j t)).Perm (qAll s ++ [j]) := by
  have hw : t.worker % max s.queues.size 1 < s.queues.toList.length := by
    simp only [Array.length_toList]
    exact Nat.lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (by omega)
  unfold qAll enqG
  simp only [Array.set!_eq_setIfInBounds, Array.toList_setIfInBounds, Array.getD_eq_getD_getElem?]
  have e : (s.queues[t.worker % max s.queues.size 1]?).getD [] =
      s.queues.toList[t.worker % max s.queues.size 1] := by
    rw [Array.getElem?_eq_getElem (by simpa using hw)]; simp
  rw [e]
  refine ((perm_set_append j _ _ hw).append_right _).trans ?_
  rw [List.append_assoc, List.append_assoc]
  exact List.Perm.append_left _ List.perm_append_comm

theorem perm_set_app (j : Nat) : ∀ (M : List (List Nat)) (i : Nat) (x y : List Nat),
    M[i]? = some x → y.Perm (x ++ [j]) → (M.set i y).flatten.Perm (M.flatten ++ [j])
  | [], _, _, _, h, _ => by simp at h
  | z :: M, 0, x, y, h, hp => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    simp only [List.flatten_cons, List.set_cons_zero, List.append_assoc]
    exact (hp.append_right _).trans (by
      rw [List.append_assoc]; exact List.Perm.append_left _ List.perm_append_comm)
  | z :: M, i + 1, x, y, h, hp => by
    simp only [List.getElem?_cons_succ] at h
    simp only [List.flatten_cons, List.set_cons_succ, List.append_assoc]
    exact List.Perm.append_left z (perm_set_app j M i x y h hp)

/-- `enqueue` into a queue of a simulation adds the task to the entries of the
simulations (stage S). -/
theorem simQ_enq (ss : Array SimSt) (si : Nat) (sm : SimSt) (w j : Nat)
    (hsm : ss[si]? = some sm) (hw : w < sm.queues.size) :
    (simQ (ss.set! si { sm with queues := sm.queues.set! w (sm.queues.getD w [] ++ [j]) })).Perm
      (simQ ss ++ [j]) := by
  unfold simQ
  simp only [Array.set!_eq_setIfInBounds, Array.toList_setIfInBounds, List.map_set]
  refine perm_set_app j _ si (sm.queues.toList.flatten) _ ?_ ?_
  · rw [List.getElem?_map, Array.getElem?_toList, hsm]; rfl
  · have hw' : w < sm.queues.toList.length := by simpa using hw
    have e : sm.queues.getD w [] = sm.queues.toList[w] := by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hw]; simp
    rw [e]
    exact perm_set_append j _ w hw'

theorem enqS_qAll (s : State) (j : Nat) (t : Weft.Sem.Task) (hq : 0 < s.queues.size)
    (hk : ∀ si, enqKey s j t = some si → si < s.sims.size) (hso : SimsOk s.sims) :
    (qAll (enqState s j t)).Perm (qAll s ++ [j]) := by
  cases e : enqKey s j t with
  | none => rw [enqState_none e]; exact qAll_enq s j t hq
  | some si =>
    have hsi := hk si e
    obtain ⟨sm, hsm⟩ : ∃ sm, s.sims[si]? = some sm := ⟨_, Array.getElem?_eq_getElem hsi⟩
    have hn : 0 < sm.queues.size := hso sm (Array.mem_of_getElem? hsm)
    have hw : enqW s j t < sm.queues.size := by
      simp only [enqW, e, hsm, Option.map_some, Option.getD_some]
      exact Nat.lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (by omega)
    unfold qAll
    simp only [enqState, enqQs, enqSims, e, hsm, List.append_assoc]
    exact List.Perm.append_left _ (simQ_enq s.sims si sm _ j hsm hw)


theorem enqS_seq (s : State) (j : Nat) (t : Weft.Sem.Task) : SchedEq s (enqState s j t) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp [enqState],
    stackOf_tasks rfl rfl (tf_modify _ _ _ fun x => enqRec_frames s j t x), rfl,
      .inl (rootOf_tasks rfl (tf_modify _ _ _ fun x => enqRec_frames s j t x)),
      ts_modify _ _ _ (fun x => enqRec_scope s j t x), rfl, ?_⟩
  show (enqSims s j t).size = s.sims.size
  unfold enqSims
  split
  · split <;> simp
  · rfl

theorem enqS_task (s : State) (j : Nat) (t : Weft.Sem.Task) (k : Nat) :
    (enqState s j t).tasks[k]? =
      (s.tasks[k]?).map fun x => if j = k then enqRec s j t x else x := by
  simp only [enqState, Array.getElem?_modify]
  split
  · rfl
  · cases s.tasks[k]? <;> simp_all

theorem enqS_qsize (s : State) (j : Nat) (t : Weft.Sem.Task) :
    (enqState s j t).queues.size = s.queues.size := by
  show (enqQs s j t).size = _
  unfold enqQs
  split
  · rfl
  · simp

theorem enqS_simsOk (s : State) (j : Nat) (t : Weft.Sem.Task) (h : SimsOk s.sims) :
    SimsOk (enqState s j t).sims := by
  show SimsOk (enqSims s j t)
  unfold enqSims
  split
  · split
    · rename_i sm hsm
      exact simsOk_set h _ _ (by simpa using h sm (Array.mem_of_getElem? hsm))
    · exact h
  · exact h

/-- The record after `enqueue` changes only its worker or its simulated worker; the
simulated worker stays 0 (stage S). -/
theorem enqRec_eq (s : State) (j : Nat) (t x : Weft.Sem.Task) :
    ∃ A B, enqRec s j t x = { x with worker := A, simWorker := B } ∧
      (t.simWorker = 0 → x.simWorker = 0 → B = 0) := by
  unfold enqRec enqW
  split
  · rename_i si e
    refine ⟨x.worker, _, rfl, fun ht _ => ?_⟩
    simp [ht]
  · exact ⟨_, x.simWorker, rfl, fun _ h => h⟩

/-- The record after `enqueue` keeps the simulated worker 0 (stage S). -/
theorem enqRec_simWorker (s : State) (j : Nat) (t x : Weft.Sem.Task) (ht : t.simWorker = 0)
    (hx : x.simWorker = 0) : (enqRec s j t x).simWorker = 0 := by
  unfold enqRec enqW
  split
  · simp [ht]
  · exact hx

theorem TaskOkN.enqRec {env : Env} {tys : Tys} {B : BodyId → Prop} {n : Nat} {t : Weft.Sem.Task}
    (h : TaskOkN env tys B n t) (s : State) (j : Nat) :
    TaskOkN env tys B n (Weft.Safety.enqRec s j t t) := by
  obtain ⟨h1, h2, ⟨h3, h4⟩, h5, h6⟩ := h
  refine ⟨by simpa using h1, by simpa using h2, ⟨by simpa using h3, enqRec_simWorker s j t t h4 h4⟩,
    by simpa using h5, ?_⟩
  unfold ResFits at h6 ⊢
  simpa using h6

/-- The key of `enqueue` of task `j` names a simulation when the frames of `j` have a bound
on their marks and the record names no simulation (stage S). -/
theorem enqKey_lt {s : State} {j : Nat} {t : Weft.Sem.Task} (hsim : SimTo s.sims.size t.sim)
    (hf : UnwFlat (StackOf s j)) (hb : SimBD s.sims.size (StackOf s j)) :
    ∀ si, enqKey s j t = some si → si < s.sims.size := by
  intro si e
  unfold enqKey at e
  cases hc : simIn (StackOf s j) with
  | some x => rw [hc] at e; cases e; exact simIn_lt hf hb hc
  | none => rw [hc, Option.orElse] at e; exact hsim si e

/-- The frames of a stack that waits for the result of `sleep` are code frames. -/
theorem sleep_code0 {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} (h : SleepInv0 env tys B ann s) :
    AllCode s.frames ∨ OnAbShape env s.frames :=
  sleepInv0_code h

/-- The state of task `j` after its timer woke it. -/
abbrev wokeState' (s : State) (rest : List ((Nat × Nat) × Timer)) (j : Nat) (t : Weft.Sem.Task) :
    State :=
  enqState { s with timers := rest, tasks := s.tasks.modify j (wokeTask .unit) } j (wokeTask .unit t)

theorem wokeState'_task (s : State) (rest : List ((Nat × Nat) × Timer)) (j : Nat)
    (t : Weft.Sem.Task) (ht : s.tasks[j]? = some t) :
    ∃ A B, (∀ k, (wokeState' s rest j t).tasks[k]? = if j = k then
      some { wokeTask .unit t with worker := A, simWorker := B }
      else s.tasks[k]?) ∧ (t.simWorker = 0 → B = 0) := by
  obtain ⟨A, B, hR, hB⟩ := enqRec_eq { s with timers := rest, tasks := s.tasks.modify j (wokeTask .unit) } j
    (wokeTask .unit t) (wokeTask .unit t)
  refine ⟨A, B, fun k => ?_, fun h => hB h h⟩
  rw [enqS_task]
  simp only [Array.getElem?_modify]
  split
  · rename_i e; subst e; simp [ht, hR]
  · rename_i e; simp

/-- Each ready task is suspended (U5e). This holds while the timers fire: no task is
ready then, and a wake makes a ready task of a blocked task, which is suspended. A task
preempted in an unwinding is not suspended, so its stack does not get more expired ids. -/
abbrev SusRd (s : State) : Prop :=
  ∀ (k : Nat) (t : Weft.Sem.Task), s.tasks[k]? = some t → t.st = .ready → t.suspended = true

/-- A blocked task is suspended. -/
theorem SchedN.blockedSus {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} (hS : SchedN env tys B ann s) (j : Nat)
    (t : Weft.Sem.Task) (ht : s.tasks[j]? = some t) (hb : t.st = .blocked) :
    t.suspended = true := by
  obtain ⟨t0, ht0, -, hst0⟩ := hS.task j (lt_of_getElem? ht)
  rw [ht] at ht0; cases ht0
  rcases hst0 with ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨-, -, h3, -⟩ | ⟨h1, -⟩ | ⟨-, -, h3, -⟩ | ⟨h1, -⟩ | ⟨-, -, h3, -⟩
  all_goals first | exact h3 | (rw [hb] at h1; cases h1)

/-- A timer wakes task `j`, which sleeps: the scheduler invariant holds after the
wake. -/
theorem sched_wake {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} (hS : SchedN env tys B ann s) (j : Nat)
    (t : Weft.Sem.Task) (ht : s.tasks[j]? = some t) (hst : t.st = .blocked)
    (hsl : t.wait = some .sleep)
    (rest : List ((Nat × Nat) × Timer))
    (hw : ∀ e ∈ rest, (∃ j seq, e.2 = .wake j seq .unit) ∨ ∃ j id, e.2 = .timeout j id)
    (hsub : ∀ e ∈ rest, e ∈ s.timers)
    (htm : ∀ (k : Nat) (t' : Weft.Sem.Task), s.tasks[k]? = some t' → t'.st = .blocked →
      t'.wait = some .sleep → k ≠ j → ∃ key, (key, Timer.wake k t'.waitSeq .unit) ∈ rest) :
    Safe (wake j (some .unit)) { s with timers := rest } fun _ s' =>
      SchedN env tys B ann s' ∧ (SusRd s → SusRd s') := by
  obtain ⟨t0, ht0, hok, hst0⟩ := hS.task j (lt_of_getElem? ht)
  rw [ht] at ht0; cases ht0
  have hasl : t.suspended = true ∧ SleepAny0 env tys B ann (TaskView s j) := by
    rcases hst0 with ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨-, -, h3, -, h5⟩ | ⟨h1, -⟩ | ⟨-, ⟨sid, h2⟩ | ⟨j', h2⟩, -⟩ |
      ⟨h1, -⟩ | ⟨-, ⟨ks, h2⟩, -⟩
    · rw [hst] at h1; cases h1
    · rw [hst] at h1; cases h1
    · exact ⟨h3, h5⟩
    · rw [hst] at h1; cases h1
    · rw [hsl] at h2; cases h2
    · rw [hsl] at h2; cases h2
    · rw [hst] at h1; cases h1
    · rw [hsl] at h2; cases h2
  have hsim : ∀ si, enqKey { s with timers := rest, tasks := s.tasks.modify j (wokeTask .unit) } j
      (wokeTask .unit t) = some si → si < s.sims.size := by
    have hc := hasl.2.flat
    have hn := hasl.2.simB
    rw [taskView_frames] at hc hn
    rw [tv_sims] at hn
    have e1 : StackOf { s with timers := rest, tasks := s.tasks.modify j (wokeTask .unit) } j =
        StackOf s j := stackOf_modify { s with timers := rest } j j _ (fun _ => rfl)
    refine enqKey_lt (by simpa [wokeTask] using hok.2.2.1.1) ?_ ?_
    · rw [e1]; exact hc
    · rw [e1]; exact hn
  unfold Safe
  rw [run_wake { s with timers := rest } j t .unit ht hst hsim]
  have e : SchedEq s (wokeState' s rest j t) :=
    SchedEq.trans (s2 := { s with timers := rest, tasks := s.tasks.modify j (wokeTask .unit) })
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp, stackOf_tasks rfl rfl (tf_modify _ _ _ fun _ => rfl), rfl,
      .inl (rootOf_tasks rfl (tf_modify _ _ _ fun _ => rfl)), ts_modify _ _ _ fun _ => rfl, rfl,
      (by first | rfl | (simp [P]; done) | (simp; done))⟩
      (enqS_seq _ _ _)
  obtain ⟨A, B, hT, hB⟩ := wokeState'_task s rest j t ht
  have hjq : j ∉ qAll s := fun hm => by
    obtain ⟨t1, ht1, hr⟩ := hS.q.ready j hm
    rw [ht] at ht1; cases ht1; rw [hst] at hr; cases hr
  have hP := enqS_qAll { s with timers := rest, tasks := s.tasks.modify j (wokeTask .unit) } j
    (wokeTask .unit t) hS.qsize hsim hS.sims
  have hq1 : qAll { s with timers := rest, tasks := s.tasks.modify j (wokeTask .unit) } = qAll s := rfl
  rw [hq1] at hP
  have hfr : ∀ k0 j' seq v, (k0, Timer.wake j' seq v) ∈ rest → ∃ t1 : Weft.Sem.Task,
      (wokeState' s rest j t).tasks[j']? = some t1 ∧ seq ≤ t1.waitSeq ∧
        (seq = t1.waitSeq → t1.st = .blocked ∧ t1.wait = some .sleep) := by
    intro k0 j' seq v hm
    obtain ⟨t0, ht0, hle, heq⟩ := hS.tm.fresh k0 j' seq v (hsub _ hm)
    by_cases ej : j = j'
    · subst ej; rw [ht] at ht0; cases ht0
      refine ⟨{ wokeTask .unit t with worker := A, simWorker := B }, by rw [hT]; simp, ?_, fun e => ?_⟩
      · simp only [wokeTask]; omega
      · simp only [wokeTask] at e; omega
    · exact ⟨t0, by rw [hT]; simp [ej, ht0], hle, heq⟩
  have hhd : WaitHeld (wokeState' s rest j t) := by
    refine WaitHeld.mono hS.held (fun _ sc e => ⟨sc, e, rfl, rfl⟩) (fun i t' _ hi hb hwt hw5 => ?_)
      (fun c tc htc => ?_) fun h => h.seq e
    · rw [hT] at hi
      by_cases ej : j = i
      · subst ej; simp only [↓reduceIte, Option.some.injEq] at hi; subst hi; cases hb
      · simp only [ej, ↓reduceIte] at hi; exact ⟨t', hi, hb, hwt⟩
    · by_cases ej : j = c
      · subst ej; rw [ht] at htc; cases htc
        refine ⟨{ wokeTask .unit t with worker := A, simWorker := B }, by rw [hT]; simp, fun e => ?_⟩
        simp [wokeTask] at e
      · exact ⟨tc, by rw [hT]; simp [ej, htc], id⟩
  refine ⟨⟨e.cur ▸ e.size ▸ hS.cur, enqS_simsOk _ _ _ hS.sims, by
      rw [show (wokeState' s rest j t).queues.size = s.queues.size from enqS_qsize _ _ _]
      exact hS.qsize,
    nf_seq hS.nf e, e.sep hS.sep, hS.templ.seq e, e.ownF hS.own, by rw [e.kept, e.heap]; exact hS.ksz,
    fun k hk => ?_, ⟨fun x hx => ?_, ?_, fun k t' hk ht' => ?_⟩, ⟨hw, fun k t' hk ht' hsk => ?_,
      hfr⟩, fun x sc e => hS.scopes x sc e, hhd, hS.one.seq e⟩, fun hsr k t' hk hr => ?_⟩
  rotate_right
  · rw [hT] at hk
    by_cases ejk : j = k
    · subst ejk; simp only [↓reduceIte, Option.some.injEq] at hk; subst hk
      exact hS.blockedSus j t ht hst
    · simp only [ejk, ↓reduceIte] at hk; exact hsr k t' hk hr
  · by_cases ejk : j = k
    · subst ejk
      refine ⟨{ wokeTask .unit t with worker := A, simWorker := B },
        by rw [hT]; simp, ?_, .inr (.inl ⟨rfl, hasl.1, .inl (.inl rfl), hasl.2.seq (e.view hS.cur j)⟩)⟩
      obtain ⟨h1, h2, ⟨h3, h4⟩, h5, h6⟩ := hok
      exact ⟨h1, h2, ⟨h3.mono (by sims_le), hB h4⟩, h5, h6⟩
    · refine taskInv_rec (hS.task k (e.size ▸ hk)) (e.view hS.cur k) fun t1 ht1 => ⟨t1, ?_, ⟨rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
      rw [hT]; simp [ejk, ht1]
  · rcases List.mem_append.mp (hP.mem_iff.mp hx) with hx | hx
    · have hne : x ≠ j := fun e => hjq (e ▸ hx)
      rw [hT]; simp only [Ne.symm hne, ↓reduceIte]
      exact hS.q.ready x hx
    · rw [List.mem_singleton.mp hx, hT]; simp [wokeTask]
  · exact hP.nodup_iff.mpr (List.nodup_append.mpr ⟨hS.q.nodup, by simp,
      fun a ha b hb e => hjq (by rw [List.mem_singleton.mp hb] at e; exact e ▸ ha)⟩)
  · refine hP.mem_iff.mpr ?_
    by_cases ejk : j = k
    · subst ejk; exact List.mem_append_right _ (List.mem_singleton_self _)
    · rw [hT] at hk; simp only [ejk, ↓reduceIte] at hk
      exact List.mem_append_left _ (hS.q.cover k t' hk ht')
  · by_cases ejk : j = k
    · subst ejk; rw [hT] at hk; simp only [↓reduceIte, Option.some.injEq] at hk
      subst hk; cases ht'
    · rw [hT] at hk; simp only [ejk, ↓reduceIte] at hk
      exact htm k t' hk ht' hsk (Ne.symm ejk)

/-- The scheduler invariant does not read the clock, the seed or the other parts that do
not hold tasks, queues or timers. -/
theorem SchedN.congr {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s s' : State} (hS : SchedN env tys B ann s)
    (e : SchedEq s s') (ht : s'.tasks = s.tasks) (hq : s'.queues = s.queues)
    (htm : TmInv s') (hsm : s'.sims = s.sims) (_hx : s'.expired = s.expired)
    (hsc : s'.scopes = s.scopes) :
    SchedN env tys B ann s' := by
  have hqa : qAll s' = qAll s := qAll_congr hq (by rw [hsm])
  refine ⟨e.cur ▸ e.size ▸ hS.cur, hsm ▸ hS.sims, hq ▸ hS.qsize,
    nf_seq hS.nf e, e.sep hS.sep, hS.templ.seq e, e.ownF hS.own, by rw [e.kept, e.heap]; exact hS.ksz,
    fun k hk => taskInv_rec (hS.task k (e.size ▸ hk)) (e.view hS.cur k) fun t1 h1 =>
      ⟨t1, by rw [ht]; exact h1, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩,
    ⟨fun x hx => by rw [ht]; exact hS.q.ready x (hqa ▸ hx), hqa ▸ hS.q.nodup,
      fun k t hk h => hqa ▸ hS.q.cover k t (ht ▸ hk) h⟩, htm, fun x sc e => hS.scopes x sc (hsc ▸ e),
    WaitHeld.congr hS.held ht hsc, hS.one.seq e⟩

/-- A fired timer keeps the scheduler invariant: it wakes its task, or the task does not
wait for it. -/
theorem sched_timer {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} (s : State) (hS : SchedN env tys B ann s)
    (at_ sq j seq : Nat) (rest : List ((Nat × Nat) × Timer))
    (hts : s.timers = ((at_, sq), .wake j seq .unit) :: rest) (hsr : SusRd s) :
    (((({ s with timers := rest } : State).tasks[j]?).any fun x =>
        x.st == .blocked && x.waitSeq == seq) = true →
      Safe (wake j (some .unit)) { s with timers := rest } fun _ s' =>
        SchedN env tys B ann s' ∧ SusRd s') ∧
    (((({ s with timers := rest } : State).tasks[j]?).any fun x =>
        x.st == .blocked && x.waitSeq == seq) = false →
      SchedN env tys B ann { s with timers := rest } ∧ SusRd { s with timers := rest }) := by
  have hw : ∀ e ∈ rest, (∃ j seq, e.2 = .wake j seq .unit) ∨ ∃ j id, e.2 = .timeout j id :=
    fun e he => hS.tm.wake e (by rw [hts]; exact List.mem_cons_of_mem _ he)
  have hsub : ∀ e ∈ rest, e ∈ s.timers := fun e he => by rw [hts]; exact List.mem_cons_of_mem _ he
  have hcov : ∀ (k : Nat) (t' : Weft.Sem.Task), s.tasks[k]? = some t' → t'.st = .blocked →
      t'.wait = some .sleep →
      (k = j ∧ t'.waitSeq = seq) ∨ ∃ key, (key, Timer.wake k t'.waitSeq .unit) ∈ rest := by
    intro k t' hk hb hsk
    obtain ⟨key, hm⟩ := hS.tm.cover k t' hk hb hsk
    rw [hts] at hm
    rcases List.mem_cons.mp hm with e | hm
    · simp only [Prod.mk.injEq, Timer.wake.injEq] at e
      exact .inl ⟨e.2.1, e.2.2.1⟩
    · exact .inr ⟨key, hm⟩
  refine ⟨fun hok => ?_, fun hok => ?_⟩
  · cases hj : s.tasks[j]? with
    | none => simp [hj] at hok
    | some t =>
      simp only [hj, Option.any_some, Bool.and_eq_true, beq_iff_eq] at hok
      have hb : t.st = .blocked := by
        cases e : t.st <;> rw [e] at hok <;> first | rfl | exact absurd hok.1 (by decide)
      have hsl : t.wait = some .sleep := by
        obtain ⟨t0, ht0, -, heq⟩ := hS.tm.fresh _ j seq .unit (by rw [hts]; exact List.mem_cons_self ..)
        simp only [hj] at ht0; cases ht0
        exact (heq hok.2.symm).2
      refine safe_mono _ _ _ _ (sched_wake hS j t hj hb hsl rest hw hsub fun k t' hk hb hsk hkj => ?_)
        fun _ _ h => ⟨h.1, h.2 hsr⟩
      rcases hcov k t' hk hb hsk with ⟨e, -⟩ | h
      · exact absurd e hkj
      · exact h
  · refine ⟨?_, hsr⟩
    refine hS.congr ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, rfl, .inl rfl, fun _ => rfl, rfl,
      (by first | rfl | (simp [P]; done) | (simp; done))⟩ rfl rfl
      ⟨hw, fun k t' hk hb hsk => ?_, fun k0 j' sq' v hm => hS.tm.fresh k0 j' sq' v (hsub _ hm)⟩
      rfl rfl rfl
    rcases hcov k t' hk hb hsk with ⟨rfl, rfl⟩ | h
    · have hb' : (t'.st == TState.blocked) = true := by rw [hb]; rfl
      simp [hk, hb'] at hok
    · exact h

/-! ## The quantum of a task -/

/-- The cells of a stack with `SleepInv0` are addresses of the heap. -/
theorem sleepInv0_lt {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} (h : SleepInv0 env tys B ann s) :
    ∀ w ∈ s.frames, ∀ (l : LocalId) (a : Addr), w.cellOf l = some a → a < s.heap.size := by
  obtain ⟨f, ws, _, _, _, _, _, _, _, _, _, _, _, hfr, _, _, _, _, _, _, _, _, _, _, _, _, hinv,
    hc, _⟩ := h
  intro w hw l a ha
  rw [hfr] at hw
  rcases List.mem_cons.mp hw with rfl | hw
  · exact addr_lt hinv ((cellOf_code f l a).mp ha)
  · exact chain_lt ws f.body hc w hw l a ha

/-- The cells of the frames of a stack with `SleepInv0`, with the frames of its unwinding,
are addresses of the heap. -/
theorem sleepInv0_ltF {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} (h : SleepInv0 env tys B ann s) :
    ∀ w ∈ flatU s.frames, ∀ (l : LocalId) (a : Addr), w.cellOf l = some a → a < s.heap.size :=
  fun _ hw _ _ ha => by
    obtain ⟨w', hw', l', hl'⟩ := (sleepInv0_flat h).cell hw ha
    exact sleepInv0_lt h w' hw' l' _ hl'

theorem SleepAny0.ltF {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} (h : SleepAny0 env tys B ann s) :
    ∀ w ∈ flatU s.frames, ∀ (l : LocalId) (a : Addr), w.cellOf l = some a → a < s.heap.size :=
  h.elim sleepInv0_ltF sleepF_ltF

/-- Between two rounds, the cells of each stack are addresses of the heap. -/
theorem SchedN.lt {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} (hS : SchedN env tys B ann s) (j : Nat) :
    ∀ w ∈ flatU (StackOf s j), ∀ (l : LocalId) (a : Addr), w.cellOf l = some a →
      a < s.heap.size := by
  by_cases ej : j = s.cur
  · subst ej
    rw [stackOf_cur]
    obtain ⟨t, -, -, hst⟩ := hS.task s.cur hS.cur
    have hv : TaskView s s.cur = s := by simp [TaskView]
    rw [hv] at hst
    rcases hst with ⟨-, -, h4, -⟩ | ⟨-, -, -, h4⟩ | ⟨-, -, -, -, h4⟩ | ⟨-, -, h3⟩ | ⟨-, -, -, -, h4, -⟩ |
      ⟨-, -, h4, -⟩ | ⟨-, -, -, -, h4, -⟩
    rotate_right
    rotate_right
    · exact h4.lt
    · exact h4.lt
    · exact stackInv0_ltF h4
    · exact h4.ltF
    · exact h4.ltF
    · rw [h3]; intro w hw; cases hw
    · exact stackInv0_ltF h4
  · exact hS.sep.2.1 j ej

/-- `Sep` holds in a state with the stacks and the heap of a state with `Sep` where the
cells of each stack are addresses of the heap. -/
theorem sep_of {s s' : State} (hs : Sep s)
    (hlt : ∀ j, ∀ w ∈ flatU (StackOf s j), ∀ (l : LocalId) (a : Addr), w.cellOf l = some a →
      a < s.heap.size)
    (hstk : ∀ k, StackOf s' k = StackOf s k) (hh : s'.heap.size = s.heap.size)
    (hn : s.nextId ≤ s'.nextId) (hcf : contFrames s' = [])
    (htm : templFrames s' = templFrames s) : Sep s' :=
  ⟨fun j k hjk w hw w' hw' => hs.1 j k hjk w (hstk j ▸ hw) w' (hstk k ▸ hw'),
    fun j _ w hw l a ha => hh ▸ hlt j w (hstk j ▸ hw) l a ha, hs.2.2.1.of_stacks hstk hn hcf,
    fun w hw => by
      rw [htm] at hw
      obtain ⟨h1, h2, -⟩ := hs.2.2.2 w hw
      exact ⟨fun l a ha => hh ▸ h1 l a ha, fun j w' hw' => h2 j w' (hstk j ▸ hw'),
        fun w' hw' => by rw [hcf] at hw'; cases hw'⟩⟩

/-- The task records of a view: the record of the running task gets its frames. -/
theorem tv_rec (S : State) (j k : Nat) (t : Weft.Sem.Task) (h : S.tasks[k]? = some t) :
    ∃ t', (TaskView S j).tasks[k]? = some t' ∧ RecEq t t' := by
  unfold TaskView
  split
  · exact ⟨t, h, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  · show ∃ t', (swTasks S)[k]? = some t' ∧ RecEq t t'
    rw [swTasks_get]
    split
    · exact ⟨{ t with frames := S.frames }, by rw [h]; rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
    · exact ⟨t, h, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

/-- `pick` (stage S): no task when no queue has one, the front of a global queue, or the
front of a queue of a simulation. -/
theorem pick_safe (s : State) :
    Safe pick s fun r s' =>
      (r = none ∧ candidates s.queues = [] ∧
        (∀ (si : Nat) (sm : SimSt), s.sims[si]? = some sm → candidates sm.queues = []) ∧ s' = s) ∨
      (∃ w t q, r = some (none, w, t) ∧ s.queues[w]? = some (t :: q) ∧
        ∃ r1 : UInt64, s' = { s with sched := r1 }) ∨
      ∃ si sm w t q, r = some (some si, w, t) ∧ s.sims[si]? = some sm ∧
        sm.queues[w]? = some (t :: q) ∧
        ∃ r1 r2 : UInt64, s' = { s with sched := r1, sims := s.sims.set! si { sm with sched := r2 } } := by
  unfold pick
  simp only [Safe, run_bind, run_get]
  generalize hS : (List.range s.sims.size).filter (fun si =>
    !(candidates ((s.sims[si]?.map (·.queues)).getD #[])).isEmpty) = L
  by_cases h0 : (candidates s.queues).length + L.length = 0
  · have hc : candidates s.queues = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hL : L = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp only [h0, beq_self_eq_true, ↓reduceIte, run_pure]
    refine .inl ⟨by trivial, hc, fun si sm hsm => ?_, by trivial⟩
    have hsi : si < s.sims.size := lt_of_getElem? hsm
    have hn : si ∉ L := by rw [hL]; simp
    cases hce : candidates sm.queues with
    | nil => rfl
    | cons p ps =>
      exfalso; apply hn; rw [← hS]
      simp only [List.mem_filter, List.mem_range, hsi, hsm, hce, true_and, Option.map_some,
        Option.getD_some, List.isEmpty_cons, Bool.not_false]
  have hpos : 0 < (candidates s.queues).length + L.length := Nat.pos_of_ne_zero h0
  have hlt := below_lt s.sched _ hpos
  have hb : ((candidates s.queues).length + L.length == 0) = false := beq_false_of_ne h0
  simp only [hb, Bool.false_eq_true, ↓reduceIte]
  generalize hi : below s.sched ((candidates s.queues).length + L.length) = bi at hlt
  obtain ⟨r1, i⟩ := bi
  dsimp only at hlt ⊢
  cases hci : (candidates s.queues)[i]? with
  | some p =>
    obtain ⟨w', t'⟩ := p
    obtain ⟨q', hq', hh⟩ := mem_candidates s.queues (w', t') (List.mem_of_getElem? hci)
    cases q' with
    | nil => cases hh
    | cons x q =>
      simp only [List.head?_cons, Option.some.injEq] at hh
      subst hh
      exact .inr (.inl ⟨w', x, q, rfl, hq', r1, rfl⟩)
  | none =>
    have hge : (candidates s.queues).length ≤ i := by
      rcases Nat.lt_or_ge i (candidates s.queues).length with h | h
      · rw [List.getElem?_eq_getElem h] at hci; cases hci
      · exact h
    have hiL : i - (candidates s.queues).length < L.length := by omega
    obtain ⟨si, hsi⟩ : ∃ si, L[i - (candidates s.queues).length]? = some si :=
      ⟨_, List.getElem?_eq_getElem hiL⟩
    have hmem : si ∈ L := List.mem_of_getElem? hsi
    rw [← hS] at hmem
    simp only [List.mem_filter, List.mem_range] at hmem
    obtain ⟨hsz, hne⟩ := hmem
    obtain ⟨sm, hsm⟩ : ∃ sm, s.sims[si]? = some sm := ⟨_, Array.getElem?_eq_getElem hsz⟩
    simp only [hsm, Option.map_some, Option.getD_some, Bool.not_eq_true',
      List.isEmpty_eq_false_iff] at hne
    simp only [hsi, run_bind, run_get, hsm, run_modify]
    have hpos2 : 0 < (candidates sm.queues).length := List.length_pos_iff.mpr hne
    have hlt2 := below_lt sm.sched _ hpos2
    generalize hj : below sm.sched (candidates sm.queues).length = bj at hlt2
    obtain ⟨r2, j⟩ := bj
    dsimp only at hlt2 ⊢
    obtain ⟨p, hp⟩ : ∃ p, (candidates sm.queues)[j]? = some p := ⟨_, List.getElem?_eq_getElem hlt2⟩
    obtain ⟨w', t'⟩ := p
    simp only [hp, run_pure]
    obtain ⟨q', hq', hh⟩ := mem_candidates sm.queues (w', t') (List.mem_of_getElem? hp)
    cases q' with
    | nil => cases hh
    | cons x q =>
      simp only [List.head?_cons, Option.some.injEq] at hh
      subst hh
      exact .inr (.inr ⟨si, sm, w', x, q, rfl, hsm, hq', r1, r2, rfl⟩)

/-- The scheduler facts while task `s.cur` runs a quantum (M10 part 2), all but its
stack: the other tasks have their invariants. -/
structure RunBase (env : Env) (tys : Tys) (B : BodyId → Prop) (ann : BodyId → CellAnn × CellAnn)
    (s : State) : Prop where
  cur : s.cur < s.tasks.size
  sims : SimsOk s.sims
  qsize : 0 < s.queues.size
  sep : Sep s
  oth : Others s
  /-- The templates of the `multi` continuations (stage MM). -/
  templ : TemplsOk env tys B ann s
  task : ∀ j, j < s.tasks.size → j ≠ s.cur → TaskInv env tys B ann s j
  q : QInv s
  tm : TmInv s
  /-- No scope has a failure (M10 part 3). -/
  scopes : ScopesOk env tys B s
  held : WaitHeld s
  one : OneTask env s
  run : ∃ t : Weft.Sem.Task, s.tasks[s.cur]? = some t ∧ TaskOkN env tys B s.sims.size t ∧ t.suspended = false ∧
    t.wake = none ∧ t.st = .running

/-- The invariant while task `s.cur` runs: also its stack is a stack of the fragment. A
flow of `preempt` comes with the stack of a ready task. -/
structure RunInv (env : Env) (tys : Tys) (B : BodyId → Prop) (ann : BodyId → CellAnn × CellAnn)
    (s : State) : Prop extends RunBase env tys B ann s where
  stk : StackInv env tys B ann s
  fl : s.flow = .cont ∨ (s.flow = .preempt ∧ StackInv0 env tys B ann s ∧ NoFresh s ∧
    PreMoveS env tys s) ∨
    /- A preempt in an unwinding after a timeout (U5b.2a, stage X). -/
    (s.flow = .preempt ∧ UnwI env tys B ann s)

/-- An unwinding has no fresh continuation. -/
theorem unwInvR_nf {env : Env} {after : After} {rest : List SFrame} {s : State}
    (h : UnwInvR env after rest s) : NoFresh s := by
  obtain ⟨W, -, hU⟩ := h
  exact hU.nf

/-- The record of the running task after a preempt. -/
def readyTask (x : Weft.Sem.Task) : Weft.Sem.Task := { x with st := .ready }

/-- The end of a quantum with a preempt: the task is ready again, at the end of its run
queue. -/
theorem sched_preempt {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} (s : State) (hR : RunInv env tys B ann s)
    (t : Weft.Sem.Task) (ht : s.tasks[s.cur]? = some t) (hok : TaskOkN env tys B s.sims.size t)
    (hwk : t.wake = none) (hst : t.st = .running)
    (hkk : (StackInv0 env tys B ann s ∧ NoFresh s ∧ PreMoveS env tys s) ∨ UnwI env tys B ann s)
    (hk : ∀ si, enqKey { s with tasks := s.tasks.modify s.cur readyTask } s.cur (readyTask t) = some si →
      si < s.sims.size) :
    SchedN env tys B ann (enqState { s with tasks := s.tasks.modify s.cur readyTask } s.cur
      (readyTask t)) := by
  have hnf : NoFresh s := by
    rcases hkk with ⟨-, h, -⟩ | hU
    · exact h
    · obtain ⟨_, _, hU⟩ := hU.unw
      exact unwInvR_nf hU
  let R := enqState { s with tasks := s.tasks.modify s.cur readyTask } s.cur (readyTask t)
  obtain ⟨A, B, htR, hB⟩ := enqRec_eq { s with tasks := s.tasks.modify s.cur readyTask } s.cur
    (readyTask t) (readyTask t)
  have e : SchedEq s R :=
    SchedEq.trans (s2 := { s with tasks := s.tasks.modify s.cur readyTask })
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp, stackOf_tasks rfl rfl (tf_modify _ _ _ fun _ => rfl), rfl,
      .inl (rootOf_tasks rfl (tf_modify _ _ _ fun _ => rfl)), ts_modify _ _ _ fun _ => rfl, rfl,
      (by first | rfl | (simp [P]; done) | (simp; done))⟩
      (enqS_seq _ _ _)
  have hT : ∀ k, R.tasks[k]? = if s.cur = k then some { readyTask t with worker := A, simWorker := B } else s.tasks[k]? := by
    intro k
    show (enqState _ _ _).tasks[k]? = _
    rw [enqS_task]
    simp only [Array.getElem?_modify]
    split
    · rename_i e; subst e; simp [ht, htR]
    · simp
  have hcq : s.cur ∉ qAll s := fun hm => by
    obtain ⟨t1, ht1, hr⟩ := hR.q.ready _ hm
    rw [ht] at ht1; cases ht1; rw [hst] at hr; cases hr
  have hP := enqS_qAll { s with tasks := s.tasks.modify s.cur readyTask } s.cur (readyTask t) hR.qsize
    hk hR.sims
  have hq1 : qAll { s with tasks := s.tasks.modify s.cur readyTask } = qAll s := rfl
  rw [hq1] at hP
  have hown := stackInv_own hR.stk
  refine ⟨e.cur ▸ e.size ▸ hR.cur, enqS_simsOk _ _ _ hR.sims, by
      rw [show R.queues.size = s.queues.size from enqS_qsize _ _ _]; exact hR.qsize,
    .inl (noFresh_seq hnf e), e.sep hR.sep, hR.templ.seq e, e.ownF (stackInv_ownF hR.stk), by rw [e.kept, e.heap]; exact hown.2,
    fun k hk => ?_, ⟨fun x hx => ?_, ?_, fun k t' hk ht' => ?_⟩, ?_,
    fun x sc e => hR.scopes x sc e, ?_, hR.one.seq e⟩
  rotate_right 2
  · refine TmInv.mono hR.tm rfl (fun k t' hk => ?_) fun k t1 hk => ?_
    · rw [hT] at hk
      by_cases ejk : s.cur = k
      · subst ejk; simp only [↓reduceIte, Option.some.injEq] at hk; subst hk
        exact ⟨t, ht, .inr (.inl ⟨rfl, (fun e => by rw [hst] at e; cases e), fun e => by cases e⟩)⟩
      · simp only [ejk, ↓reduceIte] at hk; exact ⟨t', hk, .refl _⟩
    · by_cases ejk : s.cur = k
      · subst ejk; rw [hT]; simp
      · exact ⟨t1, by rw [hT]; simp [ejk, hk]⟩
  · refine WaitHeld.mono hR.held (fun _ sc e => ⟨sc, e, rfl, rfl⟩) (fun i t' _ hi hb hwt hw5 => ?_)
      (fun c tc htc => ?_) fun h => h.seq e
    · rw [hT] at hi
      by_cases ej : s.cur = i
      · subst ej; simp only [↓reduceIte, Option.some.injEq] at hi; subst hi; cases hb
      · simp only [ej, ↓reduceIte] at hi; exact ⟨t', hi, hb, hwt⟩
    · rw [hT]
      by_cases ej : s.cur = c
      · subst ej; rw [ht] at htc; cases htc
        exact ⟨{ readyTask t with worker := A, simWorker := B }, (by simp),
          fun e => by simp [readyTask] at e⟩
      · exact ⟨tc, by simp [ej, htc], id⟩
  · by_cases ejk : s.cur = k
    · subst ejk
      have hv : TaskView R s.cur = R := by simp [TaskView, R, enqState]
      refine ⟨{ readyTask t with worker := A, simWorker := B }, by rw [hT]; simp, ?_, ?_⟩
      · obtain ⟨h1, h2, ⟨h3, h4⟩, h5, h6⟩ := hok
        exact ⟨h1, h2, ⟨h3.mono (by sims_le), hB h4 h4⟩, h5, h6⟩
      rcases hkk with ⟨h0, -, hpm⟩ | hU
      · refine .inl ⟨rfl, hwk, ?_, ?_, fun hs => ?_⟩
        · rw [hv]; exact stackInv0_seq h0 e
        · rw [hv]; exact hpm.frames e.frames
        · obtain ⟨t2, ht2, -, hsus2, -⟩ := hR.run
          have e2 : t2 = t := Option.some.inj (ht2.symm.trans ht)
          rw [e2] at hsus2
          simp [readyTask, hsus2] at hs
      · -- A preempt in an unwinding after a timeout (U5b.2a, stage X).
        obtain ⟨t2, ht2, -, hsus2, -⟩ := hR.run
        have e2 : t2 = t := Option.some.inj (ht2.symm.trans ht)
        rw [e2] at hsus2
        refine .inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, hwk, ?_, fun hs => ?_⟩)))))
        · rw [hv]; exact unwS_seq hU.toS e
        · simp [readyTask, hsus2] at hs
    · refine taskInv_rec (hR.task k (e.size ▸ hk) (Ne.symm ejk)) (e.view hR.cur k) fun t1 ht1 =>
        ⟨t1, ?_, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
      rw [hT]; simp [ejk, ht1]
  · rcases List.mem_append.mp (hP.mem_iff.mp hx) with hx | hx
    · have hne : x ≠ s.cur := fun e => hcq (e ▸ hx)
      rw [hT]; simp only [Ne.symm hne, ↓reduceIte]
      exact hR.q.ready x hx
    · rw [List.mem_singleton.mp hx, hT]; simp [readyTask]
  · exact hP.nodup_iff.mpr (List.nodup_append.mpr ⟨hR.q.nodup, by simp,
      fun a ha b hb e => hcq (by rw [List.mem_singleton.mp hb] at e; exact e ▸ ha)⟩)
  · refine hP.mem_iff.mpr ?_
    by_cases ejk : s.cur = k
    · subst ejk; exact List.mem_append_right _ (List.mem_singleton_self _)
    · rw [hT] at hk; simp only [ejk, ↓reduceIte] at hk
      exact List.mem_append_left _ (hR.q.cover k t' hk ht')

theorem QInv.congrQ {s s' : State} (h : QInv s) (ht : s'.tasks = s.tasks)
    (hq : s'.queues = s.queues) (hsm : simQ s'.sims = simQ s.sims) : QInv s' := by
  have hqa : qAll s' = qAll s := by unfold qAll; rw [hq, hsm]
  exact ⟨fun x hx => by rw [ht]; exact h.ready x (hqa ▸ hx), hqa ▸ h.nodup,
    fun k t hk hr => hqa ▸ h.cover k t (ht ▸ hk) hr⟩

theorem QInv.congr {s s' : State} (h : QInv s) (ht : s'.tasks = s.tasks)
    (hq : s'.queues = s.queues) (hsm : s'.sims = s.sims) : QInv s' := by
  have hqa : qAll s' = qAll s := qAll_congr hq (by rw [hsm])
  exact ⟨fun x hx => by rw [ht]; exact h.ready x (hqa ▸ hx), hqa ▸ h.nodup,
    fun k t hk hr => hqa ▸ h.cover k t (ht ▸ hk) hr⟩


/-- A step that keeps the scheduler view keeps the stacks of the other tasks. -/
theorem stackOf_of_view {s s' : State} (h : schedView s' = schedView s) (j : Nat)
    (hj : j ≠ s.cur) : StackOf s' j = StackOf s j := by
  simp only [schedView, Prod.mk.injEq] at h
  rw [stackOf_ne (h.2.1 ▸ hj), stackOf_ne hj, h.1]

/-- The state at the start of a round of a quantum. -/
theorem RunInv.ticked {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} (h : RunInv env tys B ann s) :
    RunInv env tys B ann (tick s) := by
  have e : SchedEq s (tick s) :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, rfl, .inl rfl, fun _ => rfl, rfl,
      (by first | rfl | (simp [P]; done) | (simp; done))⟩
  obtain ⟨t, ht, hok, hsus, hwk, hst⟩ := h.run
  exact ⟨⟨h.cur, h.sims, h.qsize, e.sep h.sep, h.oth, h.templ.seq e,
    fun j hj hjc => taskInv_rec (h.task j hj hjc) (e.view h.cur j) fun t1 h1 =>
      ⟨t1, h1, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩,
    h.q.congr rfl rfl rfl, h.tm.congr rfl rfl, h.scopes, WaitHeld.congr h.held rfl rfl, h.one.seq e,
    t, ht, hok, hsus, hwk, hst⟩,
    stackInv_congr h.stk rfl rfl rfl rfl, .inl rfl⟩

/-- The task records after a change of the fields that the scheduler does not read
(`g` keeps the state, the wait and the wait number). -/
structure RecMap (s s' : State) (g : Nat → Weft.Sem.Task → Weft.Sem.Task) : Prop where
  get : ∀ k, s'.tasks[k]? = (s.tasks[k]?).map (g k)
  st : ∀ k u, (g k u).st = u.st
  wait : ∀ k u, (g k u).wait = u.wait
  waitSeq : ∀ k u, (g k u).waitSeq = u.waitSeq

theorem RecMap.back {s s' : State} {g : Nat → Weft.Sem.Task → Weft.Sem.Task} (h : RecMap s s' g)
    {k : Nat} {t' : Weft.Sem.Task} (hk : s'.tasks[k]? = some t') :
    ∃ u, s.tasks[k]? = some u ∧ t' = g k u := by
  rw [h.get] at hk
  cases hu : s.tasks[k]? with
  | none => rw [hu] at hk; cases hk
  | some u => rw [hu] at hk; cases hk; exact ⟨u, rfl, rfl⟩

theorem QInv.mapQ {s s' : State} {g : Nat → Weft.Sem.Task → Weft.Sem.Task} (h : QInv s)
    (hm : RecMap s s' g) (hq : s'.queues = s.queues) (hsm : simQ s'.sims = simQ s.sims) :
    QInv s' := by
  have hqa : qAll s' = qAll s := by unfold qAll; rw [hq, hsm]
  refine ⟨fun y hy => ?_, hqa ▸ h.nodup, fun k t' hk hr => ?_⟩
  · obtain ⟨u, hu, hr⟩ := h.ready y (hqa ▸ hy)
    exact ⟨g y u, by rw [hm.get, hu]; rfl, (hm.st y u).trans hr⟩
  · obtain ⟨u, hu, rfl⟩ := hm.back hk
    exact hqa ▸ h.cover k u hu ((hm.st k u).symm.trans hr)

theorem TmInv.map {s s' : State} {g : Nat → Weft.Sem.Task → Weft.Sem.Task} (h : TmInv s)
    (hm : RecMap s s' g) (htm : s'.timers = s.timers) : TmInv s' :=
  TmInv.mono h htm (fun k t' hk => by
      obtain ⟨u, hu, rfl⟩ := hm.back hk
      exact ⟨u, hu, .inl ⟨hm.waitSeq k u, hm.st k u, hm.wait k u⟩⟩)
    fun k u hu => ⟨g k u, by rw [hm.get, hu]; rfl⟩

theorem QInv.map {s s' : State} {g : Nat → Weft.Sem.Task → Weft.Sem.Task} (h : QInv s)
    (hm : RecMap s s' g) (hq : s'.queues = s.queues) (hsm : s'.sims = s.sims) : QInv s' :=
  h.mapQ hm hq (by rw [hsm])

/-- The end of task handles is a change of the records of `RecMap` (stage X3). -/
theorem HdlAb.recMap {s s' : State} (h : HdlAb s s'.tasks) : ∃ g, RecMap s s' g := by
  classical
  refine ⟨fun k u => if s'.tasks[k]? = s.tasks[k]? then u else { u with handle := .aborted },
    fun k => ?_, fun k u => ?_, fun k u => ?_, fun k u => ?_⟩
  · by_cases e : s'.tasks[k]? = s.tasks[k]?
    · simp only [e, ↓reduceIte, Option.map_id']
    · simp only [e, ↓reduceIte]
      exact ((h k).resolve_left e).2
  all_goals (split <;> rfl)

/-- A step of the running task that keeps the parts of the scheduler view that the
other tasks read: the timers can change only as `TmInv` allows (`Steady`, or a new
timeout timer, U5d). -/
structure VStep (s s' : State) : Prop where
  tasks : HdlAb s s'.tasks
  cur : s'.cur = s.cur
  queues : s'.queues = s.queues
  sims : SimsGrow s.sims s'.sims
  tm : TmInv s → TmInv s'
  scopes : ScopesUp s.cur s.scopes s'.scopes
  flow : s'.flow = s.flow ∨ s'.flow = .preempt
  /-- No id becomes expired (U5e). -/
  exp : ∀ z ∈ s'.expired, z ∈ s.expired

theorem Steady.vstep {s s' : State} (h : Steady s s') : VStep s s' := by
  obtain ⟨htk, hcur, hq, hsm, htm, -, -, -, hsc⟩ := h.view
  obtain ⟨g, hm⟩ := htk.recMap
  exact ⟨htk, hcur, hq, .inl hsm, fun hT => (hT.map (s' := { s with tasks := s'.tasks })
    ⟨hm.get, hm.st, hm.wait, hm.waitSeq⟩ rfl).dels rfl htm, hsc, h.2, htm.sub⟩

/-- A step that adds a timeout timer (U5d) keeps `TmInv`: the new timer is not a wake
timer. -/
theorem TimerAdd.vstep {s s' : State} (h : TimerAdd s s') : VStep s s' := by
  obtain ⟨W, ms, hW, htm, hv, -, -, hfl, -, -⟩ := h
  have e1 := hW.1
  simp only [schedView, Prod.mk.injEq] at hv e1
  obtain ⟨a1, a2, a3, a4, -, a6, -, -, a9⟩ := hv
  obtain ⟨b1, b2, b3, b4, b5, b6, -, -, b9⟩ := e1
  have hmem : ∀ e, e ∈ s'.timers → e ∈ s.timers ∨ ∃ j id, e.2 = .timeout j id := by
    intro e he
    rw [htm] at he
    rcases mem_insTimer.mp he with rfl | he
    · exact .inr ⟨_, _, rfl⟩
    · exact .inl (b5 ▸ he)
  have hsub : ∀ e, e ∈ s.timers → e ∈ s'.timers := fun e he => by
    rw [htm]; exact mem_insTimer.mpr (.inr (b5.symm ▸ he))
  have htk : s'.tasks = s.tasks := a1.trans b1
  refine ⟨.of_eq htk, a2.trans b2, a3.trans b3, .inl (a4.trans b4), fun hT => ⟨fun e he => ?_,
    fun k t hk hb hsl => ?_, fun k0 j seq v hm => ?_⟩, ?_, .inl (hfl.trans hW.2.1), ?_⟩
  · rcases hmem e he with he | he
    · exact hT.wake e he
    · exact .inr he
  · obtain ⟨k', hk'⟩ := hT.cover k t (htk ▸ hk) hb hsl
    exact ⟨k', hsub _ hk'⟩
  · rcases hmem _ hm with hm | ⟨_, _, e⟩
    · rw [htk]; exact hT.fresh k0 j seq v hm
    · cases e
  · rw [a6, b6]; exact .refl _
  · intro z hz; rw [a9, b9] at hz; exact hz

/-- A step that adds a simulation (`sim.run`, stage S) keeps the tasks, the queues and the
timers. -/
theorem SimAdd.vstep {s s' : State} (h : SimAdd s s') : VStep s s' := by
  obtain ⟨W, seed, w, hW, hsm, hv, -, -, hfl, -, -⟩ := h
  have e1 := hW.1
  simp only [schedView, Prod.mk.injEq] at hv e1
  obtain ⟨a1, a2, a3, -, a5, a6, -, -, a9⟩ := hv
  obtain ⟨b1, b2, b3, b4, b5, b6, -, -, b9⟩ := e1
  have htk : s'.tasks = s.tasks := a1.trans b1
  refine ⟨.of_eq htk, a2.trans b2, a3.trans b3, .inr ⟨simNew W.now seed w, by rw [hsm, b4],
    (simNew_ok W.now seed w).1, (simNew_ok W.now seed w).2⟩,
    fun hT => hT.congr htk (a5.trans b5), ?_, .inl (hfl.trans hW.2.1), ?_⟩
  · rw [a6, b6]; exact .refl _
  · intro z hz; rw [a9, b9] at hz; exact hz

/-- `RunBase` after a step of the running task that keeps the scheduler view. -/
theorem runBase_after_vstepG {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s s' : State} (h : RunBase env tys B ann s)
    (hsd : VStep s s') (hOK : OthersKept s s') (hO' : Others s') (hOF : OthersF s')
    {T : State → State → Prop} (hbg : BgKeepG T s s') (hTo : TemplsOk env tys B ann s')
    (hTF : TemplFrom s s') (hmf : MarkFrom s s') (hown : OwnInvF s') (hks : s'.kept.size ≤ s'.heap.size) :
    RunBase env tys B ann s' := by
  have htk := hsd.tasks
  have hcur := hsd.cur
  have hq := hsd.queues
  have hsm := hsd.sims
  obtain ⟨t, ht, hok, hsus, hwk, hst⟩ := h.run
  have hc' : s'.cur < s'.tasks.size := by rw [htk.size, hcur]; exact h.cur
  obtain ⟨g, hm⟩ := htk.recMap
  exact ⟨hc', hsm.ok h.sims, hq ▸ h.qsize,
    Sep.step h.sep hOF hcur (fun j hj => by rw [stackOf_ne (hcur ▸ hj), stackOf_ne hj,
      htk.map (fun x => x.frames) fun _ => rfl]) hmf
      hbg.2.2.1 h.oth hTF, hO', hTo,
    fun j hj hjc => taskInv_step (h.task j (htk.size ▸ hj) (hcur ▸ hjc)) (hcur ▸ hjc) hcur hc'
      (htk j) hOK hbg hmf h.sep.2.2.1 hown hks (fun hn => h.one.none h.cur hn (hcur ▸ hjc))
      (fun _ _ e ho => hsd.scopes.other e ho),
    h.q.mapQ hm hq hsm.simQ_eq, hsd.tm h.tm, ScopesUp.ok hsd.scopes h.scopes,
    WaitHeld.mono h.held (fun x sc e => (hsd.scopes.get e).elim fun _ h => ⟨_, h, rfl, rfl⟩)
      (fun i t' _ hi hb hw _ => by
        obtain ⟨u, hu, rfl⟩ := hm.back hi
        exact ⟨u, hu, (hm.st i u).symm.trans hb, (hm.wait i u).symm.trans hw⟩)
      (fun c tc htc => ⟨g c tc, by rw [hm.get, htc]; rfl, fun e => (hm.st c tc).symm.trans e⟩)
      (fun hk => hk.keep (.inr ⟨hsd.scopes, h.cur⟩) htk.keep),
    fun hn => htk.size.trans (h.one hn),
    t, by rw [hcur, htk.cur]; exact ht, hok.mono (by sims_le), hsus, hwk, hst⟩

/-- `RunBase` after a step of the running task that keeps the scheduler view. -/
theorem runBase_after_vstep {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s s' : State} (h : RunBase env tys B ann s)
    (hsd : VStep s s') (hOK : OthersKept s s') (hO' : Others s') (hOF : OthersF s')
    (hbg : BgKeep s s') (hmf : MarkFrom s s') (hown : OwnInvF s') (hks : s'.kept.size ≤ s'.heap.size) :
    RunBase env tys B ann s' :=
  runBase_after_vstepG h hsd hOK hO' hOF hbg (h.templ.keep hbg hOK) (.of_eq (TemplEq.fr hbg.2.2.2.2.2.2)) hmf hown hks

/-- `RunBase` after a step of the running task that keeps the scheduler view. -/
theorem runBase_after_step {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s s' : State} (h : RunBase env tys B ann s)
    (hsd : Steady s s') (hOK : OthersKept s s') (hO' : Others s') (hOF : OthersF s')
    (hbg : BgKeep s s') (hmf : MarkFrom s s') (hown : OwnInvF s') (hks : s'.kept.size ≤ s'.heap.size) :
    RunBase env tys B ann s' :=
  runBase_after_vstep h hsd.vstep hOK hO' hOF hbg hmf hown hks

/-- A step of the running task that keeps the scheduler view keeps `RunInv`. -/
theorem run_after_vstep {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s s' : State} (h : RunBase env tys B ann s)
    (hfl : s.flow = .cont) (hS' : StackInv env tys B ann s') (hsd : VStep s s')
    (hOK : OthersKept s s') (hO' : Others s') {T : State → State → Prop} (hbg : BgKeepG T s s')
    (hTo : TemplsOk env tys B ann s') (hTF : TemplFrom s s') (hmf : MarkFrom s s')
    (hpf : s'.flow = s.flow ∨ (StackInv0 env tys B ann s' ∧ NoFresh s' ∧ PreMoveS env tys s') ∨
      UnwI env tys B ann s') :
    RunInv env tys B ann s' := by
  have hown := stackInv_own hS'
  refine ⟨runBase_after_vstepG h hsd hOK hO' (stackInv_othersF hS' hO') hbg hTo hTF hmf (stackInv_ownF hS')
    hown.2, hS', ?_⟩
  rcases hpf with e | ⟨h0, hnf, hpm⟩ | hT
  · exact .inl (e.trans hfl)
  · rcases hsd.flow with e | e
    · exact .inl (e.trans hfl)
    · exact .inr (.inl ⟨e, h0, hnf, hpm⟩)
  · rcases hsd.flow with e | e
    · exact .inl (e.trans hfl)
    · exact .inr (.inr ⟨e, hT⟩)

/-- A step of the running task that keeps the scheduler view keeps `RunInv`. -/
theorem run_after_stepG {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s s' : State} (h : RunBase env tys B ann s)
    (hfl : s.flow = .cont) (hS' : StackInv env tys B ann s') (hsd : Steady s s')
    (hOK : OthersKept s s') (hO' : Others s') {T : State → State → Prop} (hbg : BgKeepG T s s')
    (hTo : TemplsOk env tys B ann s') (hTF : TemplFrom s s') (hmf : MarkFrom s s')
    (hpf : s'.flow = s.flow ∨ (StackInv0 env tys B ann s' ∧ NoFresh s' ∧ PreMoveS env tys s') ∨
      UnwI env tys B ann s') :
    RunInv env tys B ann s' :=
  run_after_vstep h hfl hS' hsd.vstep hOK hO' hbg hTo hTF hmf hpf

/-- `run_after_stepG` with `BgKeep`. -/
theorem run_after_step {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s s' : State} (h : RunBase env tys B ann s)
    (hfl : s.flow = .cont) (hS' : StackInv env tys B ann s') (hsd : Steady s s')
    (hOK : OthersKept s s') (hO' : Others s') (hbg : BgKeep s s') (hmf : MarkFrom s s')
    (hpf : s'.flow = s.flow ∨ (StackInv0 env tys B ann s' ∧ NoFresh s' ∧ PreMoveS env tys s') ∨
      UnwI env tys B ann s') :
    RunInv env tys B ann s' :=
  run_after_stepG h hfl hS' hsd hOK hO' hbg (h.templ.keep hbg hOK) (.of_eq (TemplEq.fr hbg.2.2.2.2.2.2)) hmf hpf

/-- The end of the running task, before the wakes: the task is done, and the other
tasks have their invariants. -/
theorem sched_done0 {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s s' : State} (h : RunInv env tys B ann s)
    (hfr : s'.frames = []) (hev : endView s' = endView s) (r : TaskRes)
    (htk : s'.tasks = s.tasks.modify s.cur (doneTask r))
    (hOK : OthersKept s s') (hbg : BgKeep s s') (hown : OwnInv s') (hks : s'.kept.size ≤ s'.heap.size)
    (hnf : NoFresh s') (hrf : ResFitsR env tys B s r) :
    SchedN0 env tys B ann s' := by
  simp only [endView, Prod.mk.injEq] at hev
  obtain ⟨hcur, hq, hsm, htm, hsco, -, -, hex, -⟩ := hev
  obtain ⟨t, ht, hok, hsus, hwk, hst⟩ := h.run
  have hsz : s'.tasks.size = s.tasks.size := by rw [htk]; simp
  have hc' : s'.cur < s'.tasks.size := by rw [hsz, hcur]; exact h.cur
  have hT : ∀ k, s'.tasks[k]? = if s.cur = k then some (doneTask r t) else s.tasks[k]? := by
    intro k
    rw [htk, Array.getElem?_modify]
    split
    · rename_i e; subst e; rw [ht]; rfl
    · rfl
  have hstk : ∀ j, j ≠ s.cur → StackOf s' j = StackOf s j := by
    intro j hj
    rw [stackOf_ne (hcur ▸ hj), stackOf_ne hj, hT j]
    simp [Ne.symm hj]
  have hTF : taskFrames s' = taskFrames s := by
    rw [taskFrames_congr (s := { s with tasks := s.tasks.modify s.cur (doneTask r) }) htk hcur
      (TemplEq.fr hbg.2.2.2.2.2.2), taskFrames_modify_cur]
  have hO' : Others s' := h.oth.step' hOK
    (fun w hw => by rw [hfr, hnf.frames] at hw; cases hw) hTF
  have hcq : s.cur ∉ qAll s := fun hm => by
    obtain ⟨t1, ht1, hr⟩ := h.q.ready _ hm
    rw [ht] at ht1; cases ht1; rw [hst] at hr; cases hr
  have hqa : qAll s' = qAll s := qAll_congr hq (by rw [hsm])
  have hnu' : ∀ w ∈ s'.frames, isUnwind w = false := by rw [hfr]; intro w hw; cases hw
  have hmf0 : MarkFrom s s' :=
    markFrom_of (fun x th h => by rw [hfr, hnf.frames] at h; cases h) (fun x hx => .inl (hex ▸ hx))
  refine ⟨hc', hsm ▸ h.sims, hq ▸ h.qsize, .inl hnf, Sep.step h.sep (hO'.toF hnu') hcur hstk hmf0 hbg.2.2.1 h.oth (.of_eq (TemplEq.fr hbg.2.2.2.2.2.2)), h.templ.keep hbg hOK,
    OwnInvF.of_own hown hnu', hks, fun j hj => ?_, ⟨fun x hx => ?_, hqa ▸ h.q.nodup, fun k t' hk hr => ?_⟩, ?_,
    fun x sc e => h.scopes x sc (hsco ▸ e), fun hn => hsz.trans (h.one hn)⟩
  rotate_right
  · refine TmInv.mono h.tm htm (fun k t' hk => ?_) fun k t1 hk => ?_
    · rw [hT] at hk
      by_cases e : s.cur = k
      · subst e; simp only [↓reduceIte, Option.some.injEq] at hk; subst hk
        exact ⟨t, ht, .inr (.inl ⟨rfl, (fun e => by rw [hst] at e; cases e), fun e => by cases e⟩)⟩
      · simp only [e, ↓reduceIte] at hk; exact ⟨t', hk, .refl _⟩
    · by_cases e : s.cur = k
      · subst e; rw [hT]; simp
      · exact ⟨t1, by rw [hT]; simp [e, hk]⟩
  · by_cases ej : j = s'.cur
    · subst ej
      have hv : TaskView s' s'.cur = s' := by simp [TaskView]
      refine ⟨doneTask r t, by rw [hT, hcur]; simp, ⟨hok.1, hok.2.1, ⟨hok.2.2.1.1.mono (by sims_le), hok.2.2.1.2⟩, hok.2.2.2.1, ?_⟩, ?_⟩
      · rcases hrf with ⟨x, hx, hsc⟩ | hf | hf
        · rw [ht] at hx; cases hx; exact .inl hsc
        · exact .inr (.inr (.inl ⟨fun k hk => by
            obtain ⟨v, hv, hvk⟩ := hf.1 k hk
            exact ⟨v, by rw [hv]; rfl, hvk⟩, fun v e => hf.2 v (Option.some.inj e)⟩))
        · exact .inr (.inr (.inr ⟨hf.1.imp (fun ⟨m, e⟩ => ⟨m, congrArg some e⟩) (congrArg some), hf.2⟩))
      rw [hv]
      exact .inr (.inr (.inr (.inl ⟨rfl, fun _ => ⟨r, rfl⟩, hfr⟩)))
    · exact taskInv_step (h.task j (hsz ▸ hj) (hcur ▸ ej)) (hcur ▸ ej) hcur hc'
        (by rw [hT]; simp [Ne.symm (hcur ▸ ej : j ≠ s.cur)]) hOK hbg hmf0 h.sep.2.2.1
        (OwnInvF.of_own hown hnu') hks (fun hn => h.one.none h.cur hn (hcur ▸ ej)) fun x sc e _ => hsco.symm ▸ e
  · have hne : x ≠ s.cur := fun e => hcq (e ▸ hqa ▸ hx)
    rw [hT]; simp only [Ne.symm hne, ↓reduceIte]
    exact h.q.ready x (hqa ▸ hx)
  · by_cases e : s.cur = k
    · subst e; rw [hT] at hk; simp only [↓reduceIte, Option.some.injEq] at hk
      subst hk; cases hr
    · rw [hT] at hk; simp only [e, ↓reduceIte] at hk
      exact hqa ▸ h.q.cover k t' hk hr


theorem readyList_congr {s s' : State} (ht : s'.tasks = s.tasks) (hsc : s'.scopes = s.scopes) :
    readyList s' = readyList s := by
  unfold readyList readyB waitDone; rw [ht, hsc]

/-- `enqueue` reads the task records, the run queues, the simulations, the frames and the
running task. -/
theorem enqS_congr {s s' : State} (ht : s'.tasks = s.tasks) (hq : s'.queues = s.queues)
    (hsm : s'.sims = s.sims) (hf : s'.frames = s.frames) (hc : s'.cur = s.cur) (j : Nat)
    (t : Weft.Sem.Task) :
    (enqState s' j t).tasks = (enqState s j t).tasks ∧ (enqState s' j t).queues = (enqState s j t).queues ∧
      (enqState s' j t).sims = (enqState s j t).sims := by
  have hk : enqKey s' j t = enqKey s j t := by unfold enqKey StackOf; rw [ht, hf, hc]
  have hw : enqW s' j t = enqW s j t := by unfold enqW; rw [hk, hq, hsm]
  have hr : enqRec s' j t = enqRec s j t := by funext x; unfold enqRec; rw [hk, hw]
  refine ⟨?_, ?_, ?_⟩
  · show s'.tasks.modify j (enqRec s' j t) = s.tasks.modify j (enqRec s j t); rw [ht, hr]
  · show enqQs s' j t = enqQs s j t; unfold enqQs; rw [hk, hw, hq]
  · show enqSims s' j t = enqSims s j t; unfold enqSims; rw [hk, hw, hsm]

/-- A run of the wakes from a state with the same task records, run queues, simulations,
frames and running task. -/
theorem WakeRun.transport {X Y : State} {L : List Nat} (h : WakeRun X L Y) (X' : State)
    (ht : X'.tasks = X.tasks) (hq : X'.queues = X.queues) (hsm : X'.sims = X.sims)
    (hf : X'.frames = X.frames) (hc : X'.cur = X.cur) :
    WakeRun X' L { X' with tasks := Y.tasks, queues := Y.queues, sims := Y.sims } := by
  induction h generalizing X' with
  | nil X =>
    have e : { X' with tasks := X.tasks, queues := X.queues, sims := X.sims } = X' := by
      rw [← ht, ← hq, ← hsm]
    rw [e]; exact .nil X'
  | skip t h1 h2 _ ih => exact .skip t (ht ▸ h1) h2 (ih X' ht hq hsm hf hc)
  | @wake X0 Y0 j L t h1 h2 _ ih =>
    refine .wake t (ht ▸ h1) h2 ?_
    have hE := enqS_congr (s := { X0 with tasks := X0.tasks.modify j wokeTaskN })
      (s' := { X' with tasks := X'.tasks.modify j wokeTaskN }) (by simp [ht]) hq hsm hf hc j (wokeTaskN t)
    exact ih (enqState { X' with tasks := X'.tasks.modify j wokeTaskN } j (wokeTaskN t))
      hE.1 hE.2.1 hE.2.2 hf hc

/-- The parts of the scheduler invariants that a wake or a cancel of a task changes, for
the tasks of `X` (stage X). -/
structure QCore (env : Env) (tys : Tys) (B : BodyId → Prop) (ann : BodyId → CellAnn × CellAnn)
    (s : State) (X : Nat → Prop) : Prop where
  cur : s.cur < s.tasks.size
  sims : SimsOk s.sims
  qsize : 0 < s.queues.size
  task : ∀ j, j < s.tasks.size → X j → TaskInv env tys B ann s j
  q : QInv s
  tm : TmInv s

/-- The state after the wake of the blocked task `j` with no value. -/
abbrev wokeN (s : State) (j : Nat) (t : Weft.Sem.Task) : State :=
  enqState { s with tasks := s.tasks.modify j wokeTaskN } j (wokeTaskN t)

/-- The wake of a blocked task with no value keeps the invariants of the scheduler: the
task is ready. -/
theorem wake_core {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} {X : Nat → Prop} (hS : QCore env tys B ann s X) (j : Nat) (hj : X j)
    (t : Weft.Sem.Task) (ht : s.tasks[j]? = some t) (hst : t.st = .blocked)
    (hsl : t.wait ≠ some .sleep ∨ WokeT (TaskView s j) { t with wake := none }) :
    SchedEq s (wokeN s j t) ∧ QCore env tys B ann (wokeN s j t) X ∧
      ∀ si, enqKey { s with tasks := s.tasks.modify j wokeTaskN } j (wokeTaskN t) = some si →
        si < s.sims.size := by
  obtain ⟨t0, ht0, hok, hst0⟩ := hS.task j (lt_of_getElem? ht) hj
  rw [ht] at ht0; cases ht0
  have hw5 : t.wake = none ∧ ((StackInv0 env tys B ann (TaskView s j) ∧
      PreMoveS env tys (TaskView s j) ∧ ∀ w ∈ (TaskView s j).frames, isUnwind w = false) ∨
      (t.suspended = true ∧ WokeT (TaskView s j) { t with wake := none } ∧
      SleepAny0 env tys B ann (TaskView s j)) ∨
      (UnwS env tys B ann (TaskView s j) ∧ TopU (TaskView s j).frames)) := by
    rcases hst0 with ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨-, h2, h3, h4, h5⟩ | ⟨h1, -⟩ |
      ⟨-, -, -, h4, h5, h6, h7⟩ | ⟨h1, -⟩ | ⟨-, -, -, h4, h5, h6⟩
    · rw [hst] at h1; cases h1
    · rw [hst] at h1; cases h1
    · rcases hsl with hsl | hv
      · exact absurd h2 hsl
      · exact ⟨h4, .inr (.inl ⟨h3, hv, h5⟩)⟩
    · rw [hst] at h1; cases h1
    · exact ⟨h4, .inl ⟨h5, h6, h7⟩⟩
    · rw [hst] at h1; cases h1
    · exact ⟨h4, .inr (.inr ⟨h5, h6⟩)⟩
  have hsim : ∀ si, enqKey { s with tasks := s.tasks.modify j wokeTaskN } j (wokeTaskN t) = some si →
      si < s.sims.size := by
    have e1 : StackOf { s with tasks := s.tasks.modify j wokeTaskN } j = StackOf s j :=
      stackOf_modify s j j _ (fun _ => rfl)
    have hfb : UnwFlat (StackOf s j) ∧ SimBD s.sims.size (StackOf s j) := by
      rw [← taskView_frames, ← tv_sims (S := s) (j := j)]
      rcases hw5.2 with ⟨h5, -, -⟩ | ⟨-, -, h5⟩ | ⟨h5, -⟩
      · exact ⟨(stackInv0_code h5).elim AllCode.flat OnAbShape.flat, stackInv0_simB h5⟩
      · exact ⟨h5.flat, h5.simB⟩
      · exact h5.simB
    refine enqKey_lt (by simpa [wokeTaskN] using hok.2.2.1.1) ?_ ?_
    · rw [e1]; exact hfb.1
    · rw [e1]; exact hfb.2
  let R := enqState { s with tasks := s.tasks.modify j wokeTaskN } j (wokeTaskN t)
  obtain ⟨A, B', htR, hB⟩ := enqRec_eq { s with tasks := s.tasks.modify j wokeTaskN } j
    (wokeTaskN t) (wokeTaskN t)
  have e : SchedEq s R :=
    SchedEq.trans (s2 := { s with tasks := s.tasks.modify j wokeTaskN })
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp, stackOf_tasks rfl rfl (tf_modify _ _ _ fun _ => rfl), rfl,
      .inl (rootOf_tasks rfl (tf_modify _ _ _ fun _ => rfl)), ts_modify _ _ _ fun _ => rfl, rfl,
      (by first | rfl | (simp [P]; done) | (simp; done))⟩
      (enqS_seq _ _ _)
  have hT : ∀ k, R.tasks[k]? = if j = k then
      some { wokeTaskN t with worker := A, simWorker := B' }
      else s.tasks[k]? := by
    intro k
    show (enqState _ _ _).tasks[k]? = _
    rw [wake_tasks]
    split
    · rename_i e; subst e; simp [ht, htR]
    · simp
  have hjq : j ∉ qAll s := fun hm => by
    obtain ⟨t1, ht1, hr⟩ := hS.q.ready j hm
    rw [ht] at ht1; cases ht1; rw [hst] at hr; cases hr
  have hP := enqS_qAll { s with tasks := s.tasks.modify j wokeTaskN } j (wokeTaskN t) hS.qsize hsim
    hS.sims
  have hq1 : qAll { s with tasks := s.tasks.modify j wokeTaskN } = qAll s := rfl
  rw [hq1] at hP
  refine ⟨e, ⟨e.cur ▸ e.size ▸ hS.cur, enqS_simsOk _ _ _ hS.sims, by
      rw [show R.queues.size = s.queues.size from enqS_qsize _ _ _]; exact hS.qsize,
    fun k hk hX => ?_, ⟨fun x hx => ?_, ?_, fun k t' hk ht' => ?_⟩, ?_⟩, hsim⟩
  · by_cases ejk : j = k
    · subst ejk
      refine ⟨{ wokeTaskN t with worker := A, simWorker := B' },
        by rw [hT]; simp, ?_, ?_⟩
      · obtain ⟨h1, h2, ⟨h3, h4⟩, h5, h6⟩ := hok
        exact ⟨h1, h2, ⟨h3.mono (by sims_le), hB h4 h4⟩, h5, h6⟩
      rcases hw5.2 with ⟨h5, h6, h7⟩ | ⟨h3, hv, h5⟩ | ⟨h5, h6⟩
      · exact .inl ⟨rfl, hw5.1, stackInv0_seq h5 (e.view hS.cur j), h6.frames (e.view hS.cur j).frames,
          fun _ => by rw [(e.view hS.cur j).frames]; exact h7⟩
      · refine .inr (.inl ⟨rfl, h3, ?_, h5.seq (e.view hS.cur j)⟩)
        exact hv.imp (fun h => by
            show WokeVal _ t.wake
            rw [hw5.1]; exact h.congr (e.view hS.cur j).frames (e.view hS.cur j).expired)
          fun h => h.imp (fun h => ⟨hw5.1, h.2.1, by rw [(e.view hS.cur j).frames]; exact h.2.2⟩)
            fun h => ⟨hw5.1, h.2.keep (e.view hS.cur j).frames (e.view hS.cur j).cur
              fun x sc h _ => (e.view hS.cur j).scopes ▸ h⟩
      · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, hw5.1, unwS_seq h5 (e.view hS.cur j),
          fun _ => by rw [(e.view hS.cur j).frames]; exact h6⟩)))))
    · refine taskInv_rec (hS.task k (e.size ▸ hk) hX) (e.view hS.cur k) fun t1 ht1 => ⟨t1, ?_, ⟨rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
      rw [hT]; simp [ejk, ht1]
  · rcases List.mem_append.mp (hP.mem_iff.mp hx) with hx | hx
    · have hne : x ≠ j := fun e => hjq (e ▸ hx)
      rw [hT]; simp only [Ne.symm hne, ↓reduceIte]
      exact hS.q.ready x hx
    · rw [List.mem_singleton.mp hx, hT]; simp [wokeTaskN]
  · exact hP.nodup_iff.mpr (List.nodup_append.mpr ⟨hS.q.nodup, by simp,
      fun a ha b hb e => hjq (by rw [List.mem_singleton.mp hb] at e; exact e ▸ ha)⟩)
  · refine hP.mem_iff.mpr ?_
    by_cases ejk : j = k
    · subst ejk; exact List.mem_append_right _ (List.mem_singleton_self _)
    · rw [hT] at hk; simp only [ejk, ↓reduceIte] at hk
      exact List.mem_append_left _ (hS.q.cover k t' hk ht')
  · refine TmInv.mono hS.tm rfl (fun k t' hk => ?_) fun k t1 hk => ?_
    · rw [hT] at hk
      by_cases e : j = k
      · subst e; simp only [↓reduceIte, Option.some.injEq] at hk; subst hk
        exact ⟨t, ht, .inr (.inr ⟨rfl, fun e => by cases e⟩)⟩
      · simp only [e, ↓reduceIte] at hk; exact ⟨t', hk, .refl _⟩
    · by_cases e : j = k
      · subst e; rw [hT]; simp
      · exact ⟨t1, by rw [hT]; simp [e, hk]⟩

/-- `SchedN0` after wakes and cancels of tasks: `QCore` has the parts that change. -/
theorem SchedN0.ofCore {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s s' : State} (hS : SchedN0 env tys B ann s)
    (h : QCore env tys B ann s' fun _ => True) (e : SchedEq s s') : SchedN0 env tys B ann s' :=
  ⟨h.cur, h.sims, h.qsize, nf_seq hS.nf e, e.sep hS.sep,
    hS.templ.congr e.heap e.kept e.conts e.nextId, e.ownF hS.own,
    by rw [e.kept, e.heap]; exact hS.ksz, fun k hk => h.task k hk trivial, h.q, h.tm,
    fun x sc hx => hS.scopes x sc (e.scopes ▸ hx), hS.one.seq e⟩

/-- The wake of a task that waits for a scope keeps `SchedN0`: the task is ready. -/
theorem wake_sched0 {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} (hS : SchedN0 env tys B ann s) (j : Nat)
    (t : Weft.Sem.Task) (ht : s.tasks[j]? = some t) (hst : t.st = .blocked)
    (hsl : t.wait ≠ some .sleep ∨ WokeT (TaskView s j) { t with wake := none }) :
    SchedN0 env tys B ann (wokeN s j t) := by
  obtain ⟨e, h, -⟩ := wake_core (X := fun _ => True)
    ⟨hS.cur, hS.sims, hS.qsize, fun j hj _ => hS.task j hj, hS.q, hS.tm⟩ j trivial t ht hst hsl
  exact hS.ofCore h e

theorem run_wakeN (s : State) (j : Nat) (t : Weft.Sem.Task) (ht : s.tasks[j]? = some t)
    (hb : t.st = .blocked)
    (hk : ∀ si, enqKey { s with tasks := s.tasks.modify j wokeTaskN } j (wokeTaskN t) = some si →
      si < s.sims.size) :
    StateT.run (ExceptT.run (wake j none)) s =
      (.ok (), enqState { s with tasks := s.tasks.modify j wokeTaskN } j (wokeTaskN t)) := by
  have hb' : (t.st != TState.blocked) = false := by rw [hb]; rfl
  unfold wake taskOf setTask
  simp only [run_bind, run_get, ht, run_pure, hb', Bool.false_eq_true, ↓reduceIte, run_modify]
  exact run_enqueueS { s with tasks := s.tasks.modify j wokeTaskN } j (wokeTaskN t)
    (by simp [Array.getElem?_modify, ht]) hk

/-- The record of a task that is cancelled (stage X). -/
def flagRec (x : Weft.Sem.Task) : Weft.Sem.Task := { x with cancel := true }

/-- The state after the mark of a cancel on the record of the task `j`. -/
def flagS (s : State) (j : Nat) : State := { s with tasks := s.tasks.modify j flagRec }

/-- The mark of a cancel on the record of the task `j` keeps the invariants of the
scheduler: the task is a child, and the program can abort. -/
theorem flag_core {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} {X : Nat → Prop} (hS : QCore env tys B ann s X)
    (j : Nat) (t : Weft.Sem.Task) (ht : s.tasks[j]? = some t)
    (ha : AllAbort env tys B ∧ t.scope ≠ none) :
    SchedEq s (flagS s j) ∧
      QCore env tys B ann (flagS s j) X := by
  have e : SchedEq s (flagS s j) :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp [flagS], stackOf_tasks rfl rfl (tf_modify _ _ _ fun _ => rfl), rfl,
      .inl (rootOf_tasks rfl (tf_modify _ _ _ fun _ => rfl)), ts_modify _ _ _ fun _ => rfl, rfl,
      (by first | rfl | (simp [P]; done) | (simp; done))⟩
  have hm : RecMap s (flagS s j)
      (fun k u => if j = k then flagRec u else u) :=
    ⟨fun k => by
        show (s.tasks.modify j flagRec)[k]? = _
        rw [Array.getElem?_modify]
        split <;> cases s.tasks[k]? <;> simp_all,
      fun k u => by split <;> rfl, fun k u => by split <;> rfl,
      fun k u => by split <;> rfl⟩
  refine ⟨e, e.cur ▸ e.size ▸ hS.cur, hS.sims, hS.qsize, fun k hk hX => ?_, hS.q.map hm rfl rfl,
    hS.tm.map hm rfl⟩
  by_cases ejk : j = k
  · subst ejk
    obtain ⟨t0, ht0, ⟨o1, o2, o3, o4, o5⟩, hst⟩ := hS.task j (lt_of_getElem? ht) hX
    rw [ht] at ht0; cases ht0
    exact ⟨flagRec t, by rw [hm.get, ht]; simp, ⟨o1, fun _ => ha, o3, o4, o5⟩,
      taskSt_rec hst (e.view hS.cur j) ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩⟩
  · refine taskInv_rec (hS.task k (e.size ▸ hk) hX) (e.view hS.cur k) fun t1 ht1 => ⟨t1, ?_, ⟨rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
    rw [hm.get, ht1]; simp [ejk]

/-- The change of a task record by a cancel (stage X): the task is done if and only if it
was done, and a blocked task was blocked with the same wait. -/
structure CRec (t t' : Weft.Sem.Task) : Prop where
  done : t'.st = .done ↔ t.st = .done
  blk : t'.st = .blocked → t.st = .blocked ∧ t'.wait = t.wait
  scope : t'.scope = t.scope
  result : t'.result = t.result
  handle : t'.handle = t.handle

theorem CRec.refl (t : Weft.Sem.Task) : CRec t t := ⟨.rfl, fun h => ⟨h, rfl⟩, rfl, rfl, rfl⟩

theorem CRec.trans {a b c : Weft.Sem.Task} (h1 : CRec a b) (h2 : CRec b c) : CRec a c :=
  ⟨h2.done.trans h1.done, fun h => ⟨(h1.blk (h2.blk h).1).1, (h2.blk h).2.trans (h1.blk (h2.blk h).1).2⟩,
    h2.scope.trans h1.scope, h2.result.trans h1.result, h2.handle.trans h1.handle⟩

/-- The state after the cancel of tasks of the list `ks` (stage X): only the queues, the
simulations and the records of these tasks change. -/
structure Canc (ks : List Nat) (s s' : State) : Prop where
  seq : SchedEq s s'
  rest : s' = { s with queues := s'.queues, sims := s'.sims, tasks := s'.tasks }
  rcd : ∀ (k : Nat) (t : Weft.Sem.Task), s.tasks[k]? = some t →
    ∃ t', s'.tasks[k]? = some t' ∧ CRec t t'
  out : ∀ k, k ∉ ks → s'.tasks[k]? = s.tasks[k]?

theorem Canc.refl (ks : List Nat) (s : State) : Canc ks s s :=
  ⟨.refl s, rfl, fun _ t h => ⟨t, h, .refl t⟩, fun _ _ => rfl⟩

theorem Canc.trans {ks1 ks2 ks : List Nat} {a b c : State} (h1 : Canc ks1 a b) (h2 : Canc ks2 b c)
    (i1 : ∀ k ∈ ks1, k ∈ ks) (i2 : ∀ k ∈ ks2, k ∈ ks) : Canc ks a c := by
  refine ⟨h1.seq.trans h2.seq, ?_, fun k t h => ?_, fun k hk => ?_⟩
  · have e1 := h1.rest; have e2 := h2.rest
    rw [e1] at e2; exact e2
  · obtain ⟨t1, ht1, c1⟩ := h1.rcd k t h
    obtain ⟨t2, ht2, c2⟩ := h2.rcd k t1 ht1
    exact ⟨t2, ht2, c1.trans c2⟩
  · exact (h2.out k fun h => hk (i2 k h)).trans (h1.out k fun h => hk (i1 k h))

/-- A task record after a cancel comes from a record before it. -/
theorem Canc.back {ks : List Nat} {s s' : State} (h : Canc ks s s') {k : Nat} {t' : Weft.Sem.Task}
    (hk : s'.tasks[k]? = some t') : ∃ t, s.tasks[k]? = some t ∧ CRec t t' := by
  have hlt : k < s.tasks.size := by rw [← h.seq.size]; exact lt_of_getElem? hk
  obtain ⟨t1, h1, c⟩ := h.rcd k _ (Array.getElem?_eq_getElem hlt)
  rw [hk] at h1; cases h1
  exact ⟨_, Array.getElem?_eq_getElem hlt, c⟩

/-- The wake of a blocked task, as a change of task records (`Canc`). -/
theorem canc_wakeN {s : State} {j : Nat} {t : Weft.Sem.Task} (ht : s.tasks[j]? = some t)
    (hb : t.st = .blocked) (e : SchedEq s (wokeN s j t)) : Canc [j] s (wokeN s j t) := by
  refine ⟨e, rfl, fun k t1 h1 => ?_, fun k hk => ?_⟩
  · obtain ⟨A, B', hr, -⟩ := enqRec_eq { s with tasks := s.tasks.modify j wokeTaskN } j
      (wokeTaskN t) (wokeTaskN t1)
    refine ⟨_, by rw [wake_tasks, h1]; rfl, ?_⟩
    split
    · rename_i ejk; subst ejk; rw [ht] at h1; cases h1
      dsimp only
      rw [hr]
      exact ⟨⟨fun h => (by cases h), fun h => (by rw [hb] at h; cases h)⟩, fun h => (by cases h),
        rfl, rfl, rfl⟩
    · exact .refl _
  · rw [wake_tasks]
    have : ¬ j = k := fun e => hk (by simp [e])
    simp [this]

/-- `cancel` of a child (stage X): the mark, and a wake if the task is blocked with no
unwinding on its stack. -/
theorem cancel_core {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} {X : Nat → Prop} (hS : QCore env tys B ann s X)
    (j : Nat) (hj : X j) (t : Weft.Sem.Task) (ht : s.tasks[j]? = some t)
    (ha : AllAbort env tys B ∧ t.scope ≠ none) :
    ∃ s', StateT.run (ExceptT.run (cancel j)) s = (.ok (), s') ∧ QCore env tys B ann s' X ∧
      Canc [j] s s' := by
  unfold cancel defers
  have e1 : StateT.run (ExceptT.run (taskOf j)) s = (.ok t, s) := by
    unfold taskOf; simp only [run_bind, run_get, ht, run_pure]
  simp only [run_bind, e1]
  split
  · exact ⟨s, by simp only [run_pure], hS, .refl _ s⟩
  rename_i hnd
  have hnd' : t.st ≠ .done := fun e => hnd (by rw [e]; rfl)
  obtain ⟨e, hQ⟩ := flag_core hS j t ht ha
  have hF : (flagS s j).tasks[j]? = some (flagRec t) := by
    show (s.tasks.modify j flagRec)[j]? = _
    rw [Array.getElem?_modify, ht]; simp
  have hO : ∀ k, k ∉ [j] →
      (flagS s j).tasks[k]? = s.tasks[k]? := fun k hk => by
    show (s.tasks.modify j flagRec)[k]? = _
    rw [Array.getElem?_modify]
    simp [show ¬ j = k from fun e => hk (by simp [e])]
  have hC : Canc [j] s (flagS s j) := by
    refine ⟨e, rfl, fun k t1 h1 => ?_, hO⟩
    by_cases ejk : j = k
    · subst ejk; rw [ht] at h1; cases h1
      exact ⟨_, hF, .rfl, fun h => ⟨h, rfl⟩, rfl, rfl, rfl⟩
    · exact ⟨t1, by rw [hO k (by simpa using Ne.symm ejk)]; exact h1, .refl _⟩
  have hset : StateT.run (ExceptT.run (setTask j fun x => { x with cancel := true })) s =
      (.ok (), (flagS s j)) := by
    unfold setTask; simp only [run_modify]; rfl
  simp only [run_bind, hset]
  by_cases hb : t.st = .blocked
  case neg =>
    have hb' : (t.st == TState.blocked) = false := by
      cases h : t.st <;> first | rfl | exact absurd h hb
    exact ⟨_, (by simp [hb', run_framesOf]; rfl), hQ, hC⟩
  have hb' : (t.st == TState.blocked) = true := by rw [hb]; rfl
  simp only [hb', run_framesOf, run_pure]
  by_cases hu : (StackOf (flagS s j) j).any isUnwind = true
  · exact ⟨_, (by simp [hu]; rfl), hQ, hC⟩
  obtain ⟨e2, hQ2, hsim⟩ := wake_core hQ j hj (flagRec t) hF hb (.inr (.inr (.inl ⟨rfl, rfl, fun w hw => by
    rw [taskView_frames] at hw
    cases hw' : isUnwind w with
    | false => rfl
    | true => exact absurd (List.any_eq_true.mpr ⟨w, hw, hw'⟩) hu⟩)))
  refine ⟨wokeN (flagS s j) j (flagRec t), ?_, hQ2,
    hC.trans (canc_wakeN hF hb e2) (fun _ h => h) fun _ h => h⟩
  simp only [hu, Bool.not_false, Bool.true_and]
  exact run_wakeN _ j (flagRec t) hF hb hsim

/-- The cancel of a list of children (stage X). -/
theorem cancels_core {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {X : Nat → Prop} (ha : AllAbort env tys B) :
    ∀ (ks : List Nat) (s : State), QCore env tys B ann s X →
      (∀ k ∈ ks, X k ∧ ∃ t : Weft.Sem.Task, s.tasks[k]? = some t ∧ t.scope ≠ none) →
      ∃ s', StateT.run (ExceptT.run (forIn ks PUnit.unit fun t _ => do
          cancel t; pure (ForInStep.yield PUnit.unit))) s = (.ok PUnit.unit, s') ∧
        QCore env tys B ann s' X ∧ Canc ks s s'
  | [], s, hS, _ => ⟨s, by simp only [List.forIn_nil, run_pure], hS, .refl _ s⟩
  | k :: ks, s, hS, hk => by
    obtain ⟨hX, t, ht, hsc⟩ := hk k (by simp)
    obtain ⟨s1, h1, hQ1, hC1⟩ := cancel_core hS k hX t ht ⟨ha, hsc⟩
    obtain ⟨s2, h2, hQ2, hC2⟩ := cancels_core ha ks s1 hQ1 fun x hx => by
      obtain ⟨hX, t, ht, hsc⟩ := hk x (by simp [hx])
      obtain ⟨t', ht', c⟩ := hC1.rcd x t ht
      exact ⟨hX, t', ht', by rw [c.scope]; exact hsc⟩
    refine ⟨s2, ?_, hQ2, hC1.trans hC2 (by simp) fun x hx => by simp [hx]⟩
    simp only [List.forIn_cons, run_bind, h1, run_pure]
    exact h2

/-- The wakes of the end of a task keep `SchedN0`. -/
theorem wakeRun_sched0 {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {X Y : State} {L : List Nat} (hW : WakeRun X L Y)
    (h0 : SchedN0 env tys B ann X)
    (hL : ∀ j ∈ L, ∀ t : Weft.Sem.Task, X.tasks[j]? = some t → t.st = .blocked →
      t.wait ≠ some .sleep) :
    SchedN0 env tys B ann Y := by
  induction hW with
  | nil => exact h0
  | skip t _ _ _ ih => exact ih h0 fun j hj => hL j (List.mem_cons_of_mem _ hj)
  | @wake X0 _ j L t h1 h2 _ ih =>
    refine ih (wake_sched0 h0 j t h1 h2 (.inl (hL j (List.mem_cons_self ..) t h1 h2))) fun k hk t' hk' hb => ?_
    rw [wake_tasks] at hk'
    by_cases e : j = k
    · subst e; rw [h1] at hk'; simp only [Option.map_some, ↓reduceIte, Option.some.injEq] at hk'
      subst hk'; simp [wokeTaskN] at hb
    · cases hx : X0.tasks[k]? with
      | none => rw [hx] at hk'; cases hk'
      | some x =>
        rw [hx] at hk'; simp only [Option.map_some, e, ↓reduceIte, Option.some.injEq] at hk'
        subst hk'; exact hL k (List.mem_cons_of_mem _ hk) _ hx hb

/-- `wake` with no value of a blocked task with no simulation: the task is ready and in
a run queue, and it keeps its wake value. -/
theorem SchedN.to0 {env : Env} {tys : Tys} {B : BodyId → Prop} {ann : BodyId → CellAnn × CellAnn}
    {s : State} (h : SchedN env tys B ann s) : SchedN0 env tys B ann s :=
  ⟨h.cur, h.sims, h.qsize, h.nf, h.sep, h.templ, h.own, h.ksz, h.task, h.q, h.tm, h.scopes, h.one⟩

/-- A timeout timer goes from the front of the timers: the scheduler invariant holds
(the timer of a sleep is a wake timer, so it stays). -/
theorem SchedN.dropTimeout {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} (hS : SchedN env tys B ann s) {key : Nat × Nat}
    {j id : Nat} {rest : List ((Nat × Nat) × Timer)} (hts : s.timers = (key, .timeout j id) :: rest) :
    SchedN env tys B ann { s with timers := rest } := by
  have hsub : ∀ e ∈ rest, e ∈ s.timers := fun e he => by rw [hts]; exact List.mem_cons_of_mem _ he
  refine hS.congr ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, rfl, .inl rfl, fun _ => rfl, rfl,
      (by first | rfl | (simp [P]; done) | (simp; done))⟩
    rfl rfl ⟨fun e he => hS.tm.wake e (hsub e he), fun k t' hk hb hsk => ?_,
      fun k0 j' sq' v hm => hS.tm.fresh k0 j' sq' v (hsub _ hm)⟩ rfl rfl rfl
  obtain ⟨k0, hm⟩ := hS.tm.cover k t' hk hb hsk
  rw [hts] at hm
  rcases List.mem_cons.mp hm with e | hm
  · simp only [Prod.mk.injEq] at e; cases e.2
  · exact ⟨k0, hm⟩

/-- The scopes `b` are the scopes `a`, where some scopes that had no failure have one, and
perhaps more scopes (stage X4). -/
def ScUpd (a b : Array Weft.Sem.ScopeRec) : Prop :=
  a.size ≤ b.size ∧ ∀ (x : Nat) (sc : Weft.Sem.ScopeRec), a[x]? = some sc →
    ∃ fl, b[x]? = some { sc with failure := fl } ∧ (sc.failure ≠ none → fl ≠ none)

theorem ScUpd.refl (a : Array Weft.Sem.ScopeRec) : ScUpd a a :=
  ⟨Nat.le_refl _, fun _ sc h => ⟨sc.failure, h, id⟩⟩

theorem ScUpd.keep {a b : Array Weft.Sem.ScopeRec} (h : ScUpd a b) {s s' : State}
    (ha : s.scopes = a) (hb : s'.scopes = b) (hc : s'.cur = s.cur)
    (ht : s'.tasks = s.tasks := by rfl) : ScopesKeep s s' :=
  ⟨by rw [ha, hb]; exact h.1, hc, fun x sc hx => by
    obtain ⟨fl, h1, -⟩ := h.2 x sc (ha ▸ hx)
    exact ⟨{ sc with failure := fl }, hb ▸ h1, rfl, rfl⟩, (TasksKeep.of_eq ht).old⟩

/-- A failure that a task did not see stays. -/
theorem ScUpd.live {a b : Array Weft.Sem.ScopeRec} (h : ScUpd a b) {s s' : State}
    (hl : LiveFail s) (ha : s.scopes = a) (hb : s'.scopes = b) (hf : s'.frames = s.frames)
    (hc : s'.cur = s.cur := by rfl) : LiveFail s' := by
  obtain ⟨sid, sc, h1, h2, h3, h4, h5⟩ := hl
  obtain ⟨fl, h6, h7⟩ := h.2 sid sc (ha ▸ h2)
  exact ⟨sid, { sc with failure := fl }, by rw [hf]; exact h1, hb ▸ h6, h7 h3, h4, h5.trans hc.symm⟩

/-- The view of task `j` after a change of the expired ids. -/
theorem taskView_exp (s : State) (E : List Nat) (A : Array Weft.Sem.ScopeRec) (j : Nat) :
    TaskView { s with expired := E, scopes := A } j = { TaskView s j with expired := E, scopes := A } := by
  unfold TaskView
  by_cases e : j = s.cur
  · have e' : j = ({ s with expired := E, scopes := A } : State).cur := e
    simp only [e', ↓reduceIte]
  · have e' : ¬ j = ({ s with expired := E, scopes := A } : State).cur := e
    simp only [e, ↓reduceIte]; rfl

/-- `UnwS` does not read the expired ids. -/
theorem unwS_exp {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {S : State} (h : UnwS env tys B ann S) (E : List Nat)
    {A : Array Weft.Sem.ScopeRec} (hA : ScUpd S.scopes A) :
    UnwS env tys B ann { S with expired := E, scopes := A } := by
  have hcs : ContsSame S { S with expired := E, scopes := A } := ⟨rfl, fun _ r h => ⟨r, h, contSame_refl r⟩, rfl⟩
  rcases h with ⟨after, rest, hU, h2⟩ | ⟨g, fs, b, after, hU, hW, hC, haf, hty⟩
  · exact .inl ⟨after, rest, hU.keep rfl (fun _ _ _ _ _ => ⟨keeps_of_eq rfl,
      linKeepAt_of_eq rfl⟩) (Nat.le_refl _) (.of (hA.keep rfl rfl rfl) (Nat.le_refl _)), h2⟩
  obtain ⟨_, _, _, _, _, _, _, _, -, -, -, -, -, -, -, -, -, -, -, hinv⟩ := hW.pos
  obtain ⟨hW', hC'⟩ := wc_move (S' := atG { S with expired := E, scopes := A } g fs) hW hC rfl rfl rfl rfl
    hcs (Nat.le_refl _) (hA.keep rfl rfl rfl) (.inl rfl)
    (own_eq hinv.own rfl rfl rfl rfl (linsUp_of_eq rfl) hcs) (fun w hw => .inl hw) (Nat.le_refl _)
  exact .inr ⟨g, fs, b, after, hU.keep rfl (fun _ _ _ _ _ => ⟨keeps_of_eq rfl,
      linKeepAt_of_eq rfl⟩) (Nat.le_refl _) (.of (hA.keep rfl rfl rfl) (Nat.le_refl _)), hW', hC', haf, hty⟩

theorem sleepF_exp {env : Env} {tys : Tys} {B : BodyId → Prop} {ann : BodyId → CellAnn × CellAnn}
    {S : State} (h : SleepF env tys B ann S) (E : List Nat)
    {A : Array Weft.Sem.ScopeRec} (hA : ScUpd S.scopes A) :
    SleepF env tys B ann { S with expired := E, scopes := A } :=
  sleepF_congr h rfl rfl rfl rfl rfl ⟨rfl, fun _ r h => ⟨r, h, contSame_refl r⟩, rfl⟩ (Nat.le_refl _)
    (hA.keep rfl rfl rfl) (.inl rfl) (Nat.le_refl _)

/-- The state of a task that does not run does not read the expired ids, but a woken
task needs its expired id: more ids keep the state. -/
theorem taskSt_exp {env : Env} {tys : Tys} {B : BodyId → Prop} {ann : BodyId → CellAnn × CellAnn}
    {S : State} {t : Weft.Sem.Task} (h : TaskSt env tys B ann S t) (E : List Nat)
    (hE : ∀ x ∈ S.expired, x ∈ E) {A : Array Weft.Sem.ScopeRec} (hA : ScUpd S.scopes A) :
    TaskSt env tys B ann { S with expired := E, scopes := A } t := by
  have hcs : ContsSame S { S with expired := E, scopes := A } := ⟨rfl, fun _ r h => ⟨r, h, contSame_refl r⟩, rfl⟩
  have hsl : SleepInv0 env tys B ann S → SleepInv0 env tys B ann { S with expired := E, scopes := A } :=
    fun h => by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hinv, -⟩ := id h
      exact sleepInv0_keep h rfl
        (fun _ _ _ _ _ => ⟨keeps_of_eq rfl, rfl, linKeepAt_of_eq rfl⟩)
        (fun _ hc => ⟨keeps_of_eq rfl, hc⟩)
        (own_eq hinv.own rfl rfl rfl rfl (linsUp_of_eq rfl) ⟨rfl, fun _ r h => ⟨r, h, contSame_refl r⟩, rfl⟩) hinv.ksz (Nat.le_refl _) (Nat.le_refl _)
        (fun _ _ hc => hc.keep ⟨rfl, fun _ r h => ⟨r, h, contSame_refl r⟩, rfl⟩)
        (hA.keep rfl rfl rfl) (.inl rfl)
  have hsl' : SleepAny0 env tys B ann S →
      SleepAny0 env tys B ann { S with expired := E, scopes := A } :=
    fun h => h.imp hsl fun h => sleepF_exp h E hA
  rcases h with ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3⟩ |
    ⟨h1, h2, h3, h4, h5, h6, h7⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4, h5, h6⟩
  rotate_right
  · exact .inr (.inr (.inr (.inr (.inr (.inr ⟨h1, h2, h3, h4,
      unwS_exp h5 E hA, h6⟩)))))
  · exact .inl ⟨h1, h2, stackInv0_congr h3 rfl rfl rfl rfl rfl hcs (Nat.le_refl _) (hA.keep rfl rfl rfl) (.inl rfl) (Nat.le_refl _), h4.frames rfl, h5⟩
  · exact .inr (.inl ⟨h1, h2, h3.imp (fun h3 => h3.imp id
      fun ⟨hv, x, hx, hm⟩ => ⟨hv, x, hE x hx, hm⟩) fun h => h.imp id fun ⟨h, hl⟩ => ⟨h, hA.live hl rfl rfl rfl⟩, hsl' h4⟩)
  · exact .inr (.inr (.inl ⟨h1, h2, h3, h4, hsl' h5⟩))
  · exact .inr (.inr (.inr (.inl ⟨h1, h2, h3⟩)))
  · exact .inr (.inr (.inr (.inr (.inl ⟨h1, h2, h3, h4, stackInv0_congr h5 rfl rfl rfl rfl rfl hcs (Nat.le_refl _) (hA.keep rfl rfl rfl) (.inl rfl) (Nat.le_refl _), h6.frames rfl, h7⟩))))
  · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨h1, h2,
      unwS_exp h3 E hA, h4⟩)))))

/-- More expired ids keep the scheduler invariant when each ready task is suspended. -/
theorem SchedN.exp {env : Env} {tys : Tys} {B : BodyId → Prop} {ann : BodyId → CellAnn × CellAnn}
    {s : State} (hS : SchedN env tys B ann s) (E : List Nat) (hE : ∀ x ∈ s.expired, x ∈ E) :
    SchedN env tys B ann { s with expired := E } := by
  refine ⟨hS.cur, hS.sims, hS.qsize, hS.nf.imp id fun h => ⟨h.1, sleepF_exp h.2 E (.refl _)⟩, hS.sep, hS.templ.congr rfl rfl rfl rfl,
    own_eq hS.own rfl rfl rfl rfl (linsUp_of_eq rfl) ⟨rfl, fun _ r h => ⟨r, h, contSame_refl r⟩, rfl⟩,
    hS.ksz, fun k hk => ?_, ⟨fun x hx => hS.q.ready x hx, hS.q.nodup, fun k t hk h => hS.q.cover k t hk h⟩,
    ⟨hS.tm.wake, hS.tm.cover, hS.tm.fresh⟩, fun x sc e => hS.scopes x sc e, WaitHeld.congr hS.held rfl rfl,
    hS.one⟩
  obtain ⟨t, ht, hok, hst⟩ := hS.task k hk
  refine ⟨t, ht, hok, ?_⟩
  rw [show TaskView { s with expired := E } k = _ from taskView_exp s E s.scopes k]
  exact taskSt_exp hst E (fun x hx => hE x (by rw [tv_expired] at hx; exact hx))
    (by rw [tv_scopes]; exact .refl _)

/-- A timeout wakes task `j`, which is blocked and has a mark with an expired id: the
scheduler invariant holds after the wake. A task that sleeps is woken with no value and
must fire its timeout; a task that waits is ready again. -/
theorem sched_wakeN {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {X : State} (hX : SchedN env tys B ann X) (j : Nat)
    (t : Weft.Sem.Task) (ht : X.tasks[j]? = some t) (hb : t.st = .blocked)
    (hmk : ∃ x ∈ X.expired, TmIn x ((StackOf X j).takeWhile (fun w => !isUnwind w))) :
    Safe (wake j none) X fun _ s' => SchedN env tys B ann s' ∧ (SusRd X → SusRd s') := by
  obtain ⟨t0, ht0, hok, hst0⟩ := hX.task j (lt_of_getElem? ht)
  rw [ht] at ht0; cases ht0
  have hf : (UnwFlat (StackOf X j) ∧ SimBD X.sims.size (StackOf X j)) ∧
      (t.wait ≠ some .sleep ∨ WokeT (TaskView X j) { t with wake := none }) := by
    rcases hst0 with ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨-, -, -, -, h5⟩ | ⟨h1, -⟩ | ⟨-, hw, -, -, h5, -⟩ | ⟨h1, -⟩ |
      ⟨-, ⟨ks, hw⟩, -, -, h5, -⟩
    rotate_right
    · refine ⟨?_, .inl (by rw [hw]; intro h; cases h)⟩
      have hc := h5.simB
      rw [taskView_frames, tv_sims] at hc; exact hc
    · rw [hb] at h1; cases h1
    · rw [hb] at h1; cases h1
    · refine ⟨?_, .inr (.inl (.inr ⟨rfl, ?_⟩))⟩
      · have hc := h5.flat; have hn := h5.simB
        rw [taskView_frames] at hc hn; rw [tv_sims] at hn; exact ⟨hc, hn⟩
      · rw [tv_expired, taskView_frames]; exact hmk
    · rw [hb] at h1; cases h1
    · refine ⟨?_, .inl ?_⟩
      · have hc := (stackInv0_code h5).elim AllCode.flat OnAbShape.flat; have hn := stackInv0_simB h5
        rw [taskView_frames] at hc hn; rw [tv_sims] at hn; exact ⟨hc, hn⟩
      · rcases hw with ⟨_, e⟩ | ⟨_, e⟩ <;> rw [e] <;> intro h <;> cases h
    · rw [hb] at h1; cases h1
  have e1 : StackOf { X with tasks := X.tasks.modify j wokeTaskN } j = StackOf X j :=
    stackOf_modify X j j _ (fun _ => rfl)
  unfold Safe
  rw [run_wakeN X j t ht hb (enqKey_lt (by simpa [wokeTaskN] using hok.2.2.1.1) (by rw [e1]; exact hf.1.1)
    (by rw [e1]; exact hf.1.2))]
  refine ⟨SchedN.of0 (wake_sched0 hX.to0 j t ht hb hf.2) ?_, fun hsr k t' hk hr => ?_⟩
  rotate_right
  · rw [wake_tasks] at hk
    cases hx : X.tasks[k]? with
    | none => rw [hx] at hk; cases hk
    | some x =>
      rw [hx] at hk
      by_cases e : j = k
      · subst e; rw [ht] at hx; cases hx
        simp only [Option.map_some, ↓reduceIte, Option.some.injEq] at hk; subst hk
        simpa [wokeTaskN] using hX.blockedSus j t ht hb
      · simp only [Option.map_some, e, ↓reduceIte, Option.some.injEq] at hk
        subst hk; exact hsr k _ hx hr
  refine WaitHeld.mono hX.held (fun _ sc e => ⟨sc, e, rfl, rfl⟩) (fun i t' w hi hb' hw _ => ?_) (fun c tc htc => ?_)
    fun h => h.keep (.inl rfl) fun k => ?_
  rotate_right
  · rw [wake_tasks]
    cases hxk : X.tasks[k]? with
    | none => rfl
    | some x =>
      by_cases ejk : j = k
      · subst ejk; rw [ht] at hxk; cases hxk; simp [wokeTaskN]
      · simp [ejk]
  · rw [wake_tasks] at hi
    cases hx : X.tasks[i]? with
    | none => rw [hx] at hi; cases hi
    | some x =>
      rw [hx] at hi
      by_cases e : j = i
      · subst e; simp only [Option.map_some, ↓reduceIte, Option.some.injEq] at hi
        subst hi; simp [wokeTaskN] at hb'
      · simp only [Option.map_some, e, ↓reduceIte, Option.some.injEq] at hi
        subst hi; exact ⟨_, rfl, hb', hw⟩
  · rw [wake_tasks, htc]
    by_cases e : j = c
    · subst e; rw [ht] at htc; cases htc
      exact ⟨_, rfl, fun e => by simp [wokeTaskN] at e⟩
    · exact ⟨tc, by simp [e], id⟩

/-- A fired timeout timer keeps the scheduler invariant: it adds its id to the expired
ids, and it wakes its task when the task is blocked with the mark of the id. -/
theorem sched_timeout {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} (s : State) (hS : SchedN env tys B ann s)
    (at_ sq j id : Nat) (rest : List ((Nat × Nat) × Timer))
    (hts : s.timers = ((at_, sq), .timeout j id) :: rest) (hsr : SusRd s) :
    (s.tasks[j]? = none → SchedN env tys B ann { s with timers := rest } ∧
        SusRd { s with timers := rest }) ∧
      ∀ t, s.tasks[j]? = some t →
        (t.st = .done → SchedN env tys B ann { s with timers := rest } ∧
          SusRd { s with timers := rest }) ∧
        (t.st ≠ .done →
          (((StackOf s j).takeWhile (fun w => !isUnwind w)).any (fun f => match f with
              | .timeout x _ => x == id
              | _ => false) && t.st == .blocked) = true →
            Safe (wake j none) { s with timers := rest, expired := s.expired ++ [id] }
              fun _ s' => SchedN env tys B ann s' ∧ SusRd s') ∧
        (t.st ≠ .done →
          (((StackOf s j).takeWhile (fun w => !isUnwind w)).any (fun f => match f with
              | .timeout x _ => x == id
              | _ => false) && t.st == .blocked) = false →
            SchedN env tys B ann { s with timers := rest, expired := s.expired ++ [id] } ∧
              SusRd { s with timers := rest, expired := s.expired ++ [id] }) := by
  have hR := hS.dropTimeout hts
  have hX := hR.exp (s.expired ++ [id]) (fun x hx => List.mem_append_left _ hx)
  refine ⟨fun _ => ⟨hR, hsr⟩, fun t ht => ⟨fun _ => ⟨hR, hsr⟩, fun _ hhas => ?_,
    fun _ _ => ⟨hX, hsr⟩⟩⟩
  simp only [Bool.and_eq_true] at hhas
  obtain ⟨hA, hb⟩ := hhas
  obtain ⟨f, hf, hfx⟩ := List.any_eq_true.mp hA
  split at hfx
  · rename_i x th
    simp only [beq_iff_eq] at hfx
    subst hfx
    have hb' : t.st = .blocked := by
      cases e : t.st <;> rw [e] at hb <;> first | rfl | cases hb
    exact safe_mono _ _ _ _ (sched_wakeN hX j t ht hb' ⟨x,
      List.mem_append_right _ (List.mem_singleton_self _), th, mem_flatU.mpr (.inl hf)⟩)
      fun _ _ h => ⟨h.1, h.2 hsr⟩
  · cases hfx

/-- `advanceToNextTimer` keeps the scheduler invariant, and gives `false` only with no
timer. -/
theorem sched_advance {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} (s : State) (hS : SchedN env tys B ann s)
    (hsr : SusRd s) :
    Safe advanceToNextTimer s fun r s' => SchedN env tys B ann s' ∧ (r = false → s.timers = []) :=
  safe_mono _ _ _ _ (advance_safe (fun s => SchedN env tys B ann s ∧ SusRd s) s ⟨hS, hsr⟩
    (fun _ _ h => ⟨h.1.congr ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, rfl, .inl rfl, fun _ => rfl, rfl,
      (by first | rfl | (simp [P]; done) | (simp; done))⟩ rfl rfl
      ⟨h.1.tm.wake, h.1.tm.cover, h.1.tm.fresh⟩ rfl rfl rfl, h.2⟩)
    (fun _ h => h.1.tm.wake) (fun s h at_ sq j seq rest hts _ => sched_timer s h.1 at_ sq j seq rest hts h.2)
    (fun s h at_ sq j id rest hts _ => sched_timeout s h.1 at_ sq j id rest hts h.2))
    fun _ _ h => ⟨h.1.1, h.2⟩

/-- The record of task `x` after the wake of task `j` with record `t` in state `X`. -/
def wokeW (X : State) (j : Nat) (t x : Weft.Sem.Task) : Weft.Sem.Task :=
  enqRec { X with tasks := X.tasks.modify j wokeTaskN } j (wokeTaskN t) (wokeTaskN x)

/-- After the wakes, a blocked task was blocked before, with the same record, and it is
not in the list. A task that is done was done before. -/
theorem wakeRun_blocked {X Y : State} {L : List Nat} (hW : WakeRun X L Y) :
    (∀ (k : Nat) (t' : Weft.Sem.Task), Y.tasks[k]? = some t' → t'.st = .blocked →
      X.tasks[k]? = some t' ∧ k ∉ L) ∧
    (∀ (c : Nat) (tc : Weft.Sem.Task), X.tasks[c]? = some tc →
      ∃ tc' : Weft.Sem.Task, Y.tasks[c]? = some tc' ∧ (tc'.st = .done → tc.st = .done)) := by
  induction hW with
  | nil => exact ⟨fun k t' h _ => ⟨h, by simp⟩, fun c tc h => ⟨tc, h, id⟩⟩
  | @skip X0 _ j L t h1 h2 _ ih =>
    refine ⟨fun k t' hk hb => ?_, ih.2⟩
    obtain ⟨hx, hn⟩ := ih.1 k t' hk hb
    refine ⟨hx, fun hm => ?_⟩
    rcases List.mem_cons.mp hm with e | hm
    · subst e; rw [h1] at hx; cases hx; exact h2 hb
    · exact hn hm
  | @wake X0 _ j L t h1 h2 _ ih =>
    refine ⟨fun k t' hk hb => ?_, fun c tc hc => ?_⟩
    · obtain ⟨hx, hn⟩ := ih.1 k t' hk hb
      rw [wake_tasks] at hx
      by_cases e : j = k
      · subst e; rw [h1] at hx; simp only [Option.map_some, ↓reduceIte, Option.some.injEq] at hx
        subst hx; simp [wokeTaskN] at hb
      · cases hx0 : X0.tasks[k]? with
        | none => rw [hx0] at hx; cases hx
        | some x =>
          rw [hx0] at hx; simp only [Option.map_some, e, ↓reduceIte, Option.some.injEq] at hx
          subst hx
          refine ⟨rfl, fun hm => ?_⟩
          rcases List.mem_cons.mp hm with e' | hm
          · exact e e'.symm
          · exact hn hm
    · have hc1 : (enqState { X0 with tasks := X0.tasks.modify j wokeTaskN } j (wokeTaskN t)).tasks[c]? =
          some (if j = c then wokeW X0 j t tc else tc) := by
        rw [wake_tasks, hc]; rfl
      obtain ⟨tc', h3, h4⟩ := ih.2 c _ hc1
      refine ⟨tc', h3, fun hd => ?_⟩
      have := h4 hd
      by_cases e : j = c
      · simp [e, wokeW, wokeTaskN] at this
      · simpa [e] using this

/-- What `wakeWaiters` needs of the tasks that wait to give `WaitHeld` (stage X4): the parts of
`WaitHeld` that say nothing of the tasks that are done. -/
structure WaitPre (s : State) : Prop where
  scope : ∀ (i : Nat) (t : Weft.Sem.Task) (sid : Nat), s.tasks[i]? = some t →
    t.st = .blocked → t.wait = some (.scope sid) →
    ∃ sc, s.scopes[sid]? = some sc ∧ sc.owner = i
  join : ∀ (i : Nat) (t : Weft.Sem.Task) (j : Nat), s.tasks[i]? = some t →
    t.st = .blocked → t.wait = some (.join j) → i < j
  childLt : ∀ (i : Nat) (t : Weft.Sem.Task) (ks : List Nat), s.tasks[i]? = some t →
    t.st = .blocked → t.wait = some (.children ks) → ∀ j ∈ ks, i < j
  kids : KidsOk s

/-- `wakeWaiters` gives the scheduler invariant: it woke the tasks whose wait is over, so
each task that waits still has something to wait for. -/
theorem sched_wakes {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {S Y : State} (h0 : SchedN0 env tys B ann S)
    (hW : WakeRun S (readyList S) Y) (hp : WaitPre S) : SchedN env tys B ann Y := by
  have hL : ∀ j ∈ readyList S, ∀ t : Weft.Sem.Task, S.tasks[j]? = some t → t.st = .blocked →
      t.wait ≠ some .sleep := by
    intro j hj t ht _ hw
    have hb := (List.mem_filter.mp hj).2
    unfold readyB at hb; rw [ht] at hb
    simp [waitDone, hw] at hb
  have e := hW.eq
  refine SchedN.of0 (wakeRun_sched0 hW h0 hL) ?_
  -- The tasks that still wait: their scope has a child that is not done, or the task
  -- they join is not done.
  obtain ⟨hB, hDn⟩ := wakeRun_blocked hW
  have hold : ∀ (i : Nat) (t' : Weft.Sem.Task), Y.tasks[i]? = some t' → t'.st = .blocked →
      S.tasks[i]? = some t' ∧ readyB S i = false := by
    intro i t' hi hb
    obtain ⟨hS, hn⟩ := hB i t' hi hb
    refine ⟨hS, ?_⟩
    cases e : readyB S i
    · rfl
    · exact absurd (List.mem_filter.mpr ⟨List.mem_range.mpr (lt_of_getElem? hS), e⟩) hn
  have hb' : ∀ t' : Weft.Sem.Task, t'.st = .blocked → (t'.st == TState.blocked) = true := by
    intro t' hb; rw [hb]; rfl
  refine ⟨fun i t' sid hi hb hw => ?_, fun i t' j hi hb hw => ?_, fun i t' ks hi hb hw => ?_,
    fun i t' ks hi hb hw => ?_, hp.kids.keep (.inl e.scopes) e.sc⟩
  rotate_right
  · exact hp.childLt i t' ks (hold i t' hi hb).1 hb hw
  rotate_right
  · obtain ⟨hS, hnr⟩ := hold i t' hi hb
    unfold readyB at hnr
    rw [hS] at hnr
    simp only [hb' t' hb, Bool.true_and, waitDone, hw] at hnr
    obtain ⟨c, hcm, hcd⟩ := List.all_eq_false.mp hnr
    cases htj : S.tasks[c]? with
    | none => rw [htj] at hcd; exact absurd rfl hcd
    | some tj =>
      rw [htj] at hcd
      obtain ⟨tj', h3, h4⟩ := hDn c tj htj
      refine ⟨c, hcm, hp.childLt i t' ks hS hb hw c hcm, tj', h3, fun hd => hcd ?_⟩
      have := h4 hd
      simp only [Option.map_some, this, Option.getD_some]; rfl
  · obtain ⟨hS, hnr⟩ := hold i t' hi hb
    obtain ⟨sc, hsc, how⟩ := hp.scope i t' sid hS hb hw
    refine ⟨sc, by rw [e.scopes]; exact hsc, how, fun hcd => ?_⟩
    unfold readyB at hnr
    rw [hS] at hnr
    simp only [hb' t' hb, Bool.true_and, waitDone, hw, hsc] at hnr
    have hcd' : ChildrenDone S sc := fun c hc tc htc => by
      obtain ⟨tc', h3, h4⟩ := hDn c tc htc
      exact h4 (hcd c hc tc' h3)
    rw [all_isDone hcd'] at hnr
    cases hnr
  · obtain ⟨hS, hnr⟩ := hold i t' hi hb
    refine ⟨hp.join i t' j hS hb hw, ?_⟩
    unfold readyB at hnr
    rw [hS] at hnr
    simp only [hb' t' hb, Bool.true_and, waitDone, hw] at hnr
    cases htj : S.tasks[j]? with
    | none => rw [htj] at hnr; cases hnr
    | some tj =>
      rw [htj] at hnr
      obtain ⟨tj', h3, h4⟩ := hDn j tj htj
      refine ⟨tj', h3, fun hd => ?_⟩
      have := h4 hd
      simp only [Option.map_some, Option.getD_some, this] at hnr
      cases hnr

/-- The end of the running task keeps the waits of the other tasks. -/
theorem waitPre_done {s S : State} {r : TaskRes} (h : WaitHeld s)
    (hsco : S.scopes = s.scopes) (ht : S.tasks = s.tasks.modify s.cur (doneTask r)) :
    WaitPre S := by
  have hold : ∀ (i : Nat) (t' : Weft.Sem.Task), S.tasks[i]? = some t' → t'.st = .blocked →
      s.tasks[i]? = some t' := by
    intro i t' hi hb
    rw [ht, Array.getElem?_modify] at hi
    split at hi
    · obtain ⟨t, -, rfl⟩ := Option.map_eq_some_iff.mp hi
      cases hb
    · exact hi
  refine ⟨fun i t sid hi hb hw => ?_, fun i t j hi hb hw => (h.join i t j (hold i t hi hb) hb hw).1,
    fun i t ks hi hb hw => h.childLt i t ks (hold i t hi hb) hb hw,
    h.kids.keep (.inl hsco) fun k => ?_⟩
  · obtain ⟨sc, h1, h2, -⟩ := h.scope i t sid (hold i t hi hb) hb hw
    exact ⟨sc, hsco ▸ h1, h2⟩
  · rw [ht, Array.getElem?_modify]
    split
    · cases s.tasks[k]? <;> rfl
    · rfl

/-- The end of the running task gives the scheduler invariant: the task is done, and
`wakeWaiters` woke the tasks that wait for a scope with all children done. -/
theorem sched_after_end {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s s' : State} (h : RunInv env tys B ann s)
    (hE : Ended (ResFitsR env tys B s) s s') (hK : EndKeep s s') :
    SchedN env tys B ann s' ∧ s'.flow = .done := by
  obtain ⟨r, D, s3, hrf, hDf, hDv, hDt, hW, rfl⟩ := hE
  obtain ⟨hOK, hbg, hown, hks, hnf⟩ := hK
  have e3 := hW.eq
  let S : State := { s3 with tasks := D.tasks, queues := D.queues, sims := D.sims, flow := .done }
  have hDv' := hDv
  simp only [endView, Prod.mk.injEq] at hDv'
  obtain ⟨hc, hq, hsm, htm, hsco, hst, hsch, hex, -⟩ := hDv'
  have hev : endView S = endView s := by
    simp only [endView, S, e3.cur, e3.timers, e3.scopes, e3.steps, e3.sched, e3.expired, e3.conts]
    exact hDv
  have eS : SchedEq { s3 with flow := .done } S :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp [S, e3.size],
      stackOf_tasks rfl rfl (fun k => (e3.tf k).symm), rfl,
      .inl (rootOf_tasks rfl (fun k => (e3.tf k).symm)), fun k => (e3.sc k).symm, rfl,
      (by show D.sims.size = s3.sims.size; exact e3.simsz.symm)⟩
  have h0 : SchedN0 env tys B ann S :=
    sched_done0 h (by simp [S, e3.frames, hDf]) hev r hDt
      (fun w hw hw' => hOK w hw (by rw [← eS.taskFrames]; exact hw'))
      ⟨hbg.1, hbg.2.1, hbg.2.2.1, hbg.2.2.2.1, ⟨hbg.2.2.2.2.1.1, hbg.2.2.2.2.1.2.1,
        hbg.2.2.2.2.1.2.2.1, hbg.2.2.2.2.1.2.2.2.trans (TasksKeep.of_map eS.tsc).old⟩,
        by rw [eS.simsz]; exact hbg.2.2.2.2.2⟩ (eS.own hown)
      (by simpa [S] using hks) (noFresh_seq hnf eS) hrf
  have hR : readyList S = readyList D := readyList_congr rfl e3.scopes
  have hW' : WakeRun S (readyList S) { s3 with flow := .done } := by
    rw [hR]; exact hW.transport S rfl rfl rfl e3.frames e3.cur
  exact ⟨sched_wakes h0 hW' (waitPre_done h.held (e3.scopes.trans hsco) hDt), rfl⟩

theorem sleepInv0_own {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} (h : SleepInv0 env tys B ann s) :
    OwnInv s ∧ s.kept.size ≤ s.heap.size := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hinv, -⟩ := h
  exact ⟨hinv.own, hinv.ksz⟩

/-- The record of a task that blocks at `sleep`. -/
def sleptTask (x : Weft.Sem.Task) : Weft.Sem.Task :=
  { x with st := .blocked, wait := some .sleep, suspended := true }

/-- A `sleep` of the running task gives the scheduler invariant: the task is asleep
with a timer. -/
theorem sched_after_sleep {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s s' : State} (h : RunInv env tys B ann s)
    (hsl : Slept env tys B ann s s') :
    SchedN env tys B ann s' ∧ s'.flow = .block := by
  obtain ⟨W, ms, t, hWA, ht, rfl, hv, hOS⟩ := hsl
  have hW : SleepAny0 env tys B ann W := hWA.imp (·.1) id
  have hv' := hv
  simp only [schedView, Prod.mk.injEq] at hv'
  obtain ⟨htk, hcur, hq, hsm, htm, hsco, -, -, hex⟩ := hv'
  obtain ⟨t0, ht0, hok, hsus, hwk, hst⟩ := h.run
  rw [ht] at ht0; cases ht0
  have hown := hW.own
  have hcW : W.cur < W.tasks.size := by rw [htk, hcur]; exact h.cur
  have hOW : Others W := h.oth.step' hOS.1 hOS.2.1 (taskFrames_of_view hv hOS.2.2.1.templ)
  have hflW := hW.flat
  have hsepW : Sep W := Sep.step h.sep (hOW.toF' hflW) hcur (fun j hj => stackOf_of_view hv j hj)
    hOS.2.2.2 hOS.2.2.1.2.2.1 h.oth (.of_eq hOS.2.2.1.templ)
  have e : SchedEq W (sleptState W t.waitSeq ms) :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp [sleptState],
      stackOf_tasks rfl rfl (tf_modify _ _ _ fun _ => rfl), rfl,
      .inl (rootOf_tasks rfl (tf_modify _ _ _ fun _ => rfl)), ts_modify _ _ _ fun _ => rfl, rfl,
      (by first | rfl | (simp [P]; done) | (simp; done))⟩
  have hT : ∀ k, (sleptState W t.waitSeq ms).tasks[k]? =
      if W.cur = k then some (sleptTask t) else s.tasks[k]? := by
    intro k
    show (W.tasks.modify W.cur _)[k]? = _
    rw [Array.getElem?_modify, htk]
    split
    · rename_i e; subst e; rw [hcur, ht]; rfl
    · rfl
  have hcq : s.cur ∉ qAll s := fun hm => by
    obtain ⟨t1, ht1, hr⟩ := h.q.ready _ hm
    rw [ht] at ht1; cases ht1; rw [hst] at hr; cases hr
  have hqa : qAll (sleptState W t.waitSeq ms) = qAll s := by
    exact qAll_congr hq (by rw [show (sleptState W t.waitSeq ms).sims = W.sims from rfl, hsm])
  have hone : OneTask env (sleptState W t.waitSeq ms) := fun hn => by
    rw [e.size, htk]; exact h.one hn
  refine ⟨⟨e.cur ▸ e.size ▸ hcW, hsm ▸ h.sims, hq ▸ h.qsize,
    hWA.imp (fun hW => noFresh_seq hW.2 e) (fun hW => ⟨hone hW.noSpawn, sleepF_seq hW e⟩), e.sep hsepW,
    (h.templ.keep hOS.2.2.1 hOS.1).seq e,
    e.ownF (OwnInvF.of_own' hown.1 hflW), by rw [e.kept, e.heap]; exact hown.2,
    fun j hj => ?_, ⟨fun x hx => ?_, hqa ▸ h.q.nodup, fun k t' hk hr => ?_⟩,
    ⟨fun x hx => ?_, fun k t' hk hb _ => ?_, fun k0 j' seq v hm => ?_⟩,
    fun x sc e => h.scopes x sc (hsco ▸ e), ?_, hone⟩, rfl⟩
  rotate_right 2
  · rcases mem_insTimer.mp hm with e1 | hm
    · simp only [Prod.mk.injEq, Timer.wake.injEq] at e1
      obtain ⟨-, rfl, rfl, -⟩ := e1
      exact ⟨sleptTask t, by rw [hT]; simp, Nat.le_refl _, fun _ => ⟨rfl, rfl⟩⟩
    · obtain ⟨t0, ht0, hle, heq⟩ := h.tm.fresh k0 j' seq v (htm ▸ hm)
      by_cases ek : W.cur = j'
      · subst ek; rw [hcur, ht] at ht0; cases ht0
        refine ⟨sleptTask t, by rw [hT]; simp, hle, fun e => ?_⟩
        have := (heq e).1; rw [hst] at this; cases this
      · exact ⟨t0, by rw [hT]; simp only [ek, ↓reduceIte]; exact ht0, hle, heq⟩
  · have hsc2 : (sleptState W t.waitSeq ms).scopes = s.scopes := hsco
    refine WaitHeld.mono h.held (fun x sc e => ⟨sc, (hsc2 ▸ e : (sleptState W t.waitSeq ms).scopes[x]? = some sc), rfl, rfl⟩)
      (fun i t' _ hi hb hwt hw5 => ?_) (fun c tc htc => ?_)
      fun h => h.keep (.inl hsc2) fun k => ?_
    rotate_right
    · rw [hT]
      by_cases ej : W.cur = k
      · subst ej; rw [hcur, ht]; simp [sleptTask]
      · simp only [ej, ↓reduceIte]
    · rw [hT] at hi
      by_cases ej : W.cur = i
      · subst ej; simp only [↓reduceIte, Option.some.injEq] at hi; subst hi
        simp only [sleptTask, Option.some.injEq] at hwt
        rcases hw5 with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases hwt
      · simp only [ej, ↓reduceIte] at hi; exact ⟨t', hi, hb, hwt⟩
    · rw [hT]
      by_cases ej : W.cur = c
      · subst ej; rw [hcur, ht] at htc; cases htc
        exact ⟨sleptTask t, (by simp), fun e => by simp [sleptTask] at e⟩
      · exact ⟨tc, by simp [ej, htc], id⟩
  · by_cases ej : W.cur = j
    · subst ej
      have hvv : TaskView (sleptState W t.waitSeq ms) W.cur = sleptState W t.waitSeq ms := by
        simp [TaskView, sleptState]
      refine ⟨sleptTask t, by rw [hT]; simp, hok.mono (by sims_le), ?_⟩
      rw [hvv]
      exact .inr (.inr (.inl ⟨rfl, rfl, rfl, hwk, hW.seq e⟩))
    · have hj' : j < W.tasks.size := by rw [← e.size]; exact hj
      have hW' := taskInv_step (h.task j (htk ▸ hj') (hcur ▸ Ne.symm ej)) (hcur ▸ Ne.symm ej)
        hcur hcW (.inl (by rw [htk])) hOS.1 hOS.2.2.1 hOS.2.2.2 h.sep.2.2.1 (OwnInvF.of_own' hown.1 hflW) hown.2
        (fun hn => h.one.none h.cur hn (hcur ▸ Ne.symm ej)) fun x sc e _ => hsco.symm ▸ e
      refine taskInv_rec hW' (e.view hcW j) fun t1 h1 => ⟨t1, ?_, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl⟩⟩
      rw [hT]; simp only [ej, ↓reduceIte]; rw [htk] at h1; exact h1
  · have hx' := hqa ▸ hx
    have hne : x ≠ s.cur := fun e => hcq (e ▸ hx')
    rw [hT]; simp only [hcur, Ne.symm hne, ↓reduceIte]
    exact h.q.ready x hx'
  · by_cases ek : W.cur = k
    · subst ek; rw [hT] at hk; simp only [↓reduceIte, Option.some.injEq] at hk
      subst hk; cases hr
    · rw [hT] at hk; simp only [ek, ↓reduceIte] at hk
      exact hqa ▸ h.q.cover k t' hk hr
  · rcases mem_insTimer.mp hx with rfl | hx
    · exact .inl ⟨_, _, rfl⟩
    · exact h.tm.wake x (htm ▸ hx)
  · by_cases ek : W.cur = k
    · subst ek; rw [hT] at hk; simp only [↓reduceIte, Option.some.injEq] at hk
      subst hk
      exact ⟨_, mem_insTimer.mpr (.inl rfl)⟩
    · rw [hT] at hk; simp only [ek, ↓reduceIte] at hk
      obtain ⟨key, hm⟩ := h.tm.cover k t' hk hb (by assumption)
      exact ⟨key, mem_insTimer.mpr (.inr (htm ▸ hm))⟩

/-- The record of the running task that blocks on wait `w` (a `ScopeWait` or a `join`). -/
def blkTask (w : Weft.Sem.Wait) (x : Weft.Sem.Task) : Weft.Sem.Task :=
  { x with st := .blocked, wait := some w, suspended := true }

/-- The state after the running task blocks on wait `w`. -/
def blkState (s : State) (w : Weft.Sem.Wait) : State :=
  { s with tasks := s.tasks.modify s.cur (blkTask w), flow := .block }

/-- A block of the running task gives the scheduler invariant: the task waits for a scope
that it owns and that has a child that is not done, for a task with a larger id that is not
done, or in an unwinding for tasks with larger ids, one of which is not done. -/
theorem sched_blk {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} (h : RunBase env tys B ann s)
    (w : Weft.Sem.Wait) (hnf : NoFresh s) (hoF : OwnInvF s) (hks : s.kept.size ≤ s.heap.size)
    (hsl : w ≠ .sleep)
    (hTS : ∀ t, t.wake = none → SchedEq s (blkState s w) →
      TaskSt env tys B ann (blkState s w) (blkTask w t))
    (hws : ∀ sid, w = .scope sid →
      ∃ sc, s.scopes[sid]? = some sc ∧ sc.owner = s.cur ∧ ¬ ChildrenDone s sc)
    (hwj : ∀ j, w = .join j → s.cur < j ∧ ∃ x : Weft.Sem.Task, s.tasks[j]? = some x ∧ x.st ≠ .done)
    (hwc : ∀ ks, w = .children ks → (∀ j ∈ ks, s.cur < j) ∧
      ∃ j ∈ ks, ∃ x : Weft.Sem.Task, s.tasks[j]? = some x ∧ x.st ≠ .done) :
    SchedN env tys B ann (blkState s w) ∧ (blkState s w).flow = .block := by
  obtain ⟨t, ht, hok, hsus, hwk, hst⟩ := h.run
  let R := blkState s w
  have e : SchedEq s R :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp [R, blkState],
      stackOf_tasks rfl rfl (tf_modify _ _ _ fun _ => rfl), rfl,
      .inl (rootOf_tasks rfl (tf_modify _ _ _ fun _ => rfl)), ts_modify _ _ _ fun _ => rfl, rfl,
      (by first | rfl | (simp [P]; done) | (simp; done))⟩
  have hT : ∀ k, R.tasks[k]? = if s.cur = k then some (blkTask w t) else s.tasks[k]? := by
    intro k
    show (s.tasks.modify s.cur (blkTask w))[k]? = _
    rw [Array.getElem?_modify]
    split
    · rename_i e; subst e; rw [ht]; rfl
    · rfl
  have hcq : s.cur ∉ qAll s := fun hm => by
    obtain ⟨t1, ht1, hr⟩ := h.q.ready _ hm
    rw [ht] at ht1; cases ht1; rw [hst] at hr; cases hr
  have hqa : qAll R = qAll s := rfl
  have hdn : ∀ (c : Nat) (tc : Weft.Sem.Task), s.tasks[c]? = some tc →
      ∃ tc' : Weft.Sem.Task, R.tasks[c]? = some tc' ∧
      (tc'.st = .done → tc.st = .done) := by
    intro c tc htc
    rw [hT]
    by_cases ej : s.cur = c
    · subst ej; rw [ht] at htc; cases htc
      exact ⟨blkTask w t, (by simp), fun e => by simp [blkTask] at e⟩
    · exact ⟨tc, by simp [ej, htc], id⟩
  refine ⟨⟨e.cur ▸ e.size ▸ h.cur, h.sims, h.qsize,
    .inl (noFresh_seq hnf e), e.sep h.sep, h.templ.seq e, e.ownF hoF, by rw [e.kept, e.heap]; exact hks,
    fun k hk => ?_, ⟨fun x hx => ?_, hqa ▸ h.q.nodup, fun k t' hk hr => ?_⟩, ?_,
    fun x sc e => h.scopes x sc e, ?_, h.one.seq e⟩, rfl⟩
  · by_cases ejk : s.cur = k
    · subst ejk
      have hv : TaskView R s.cur = R := by simp [TaskView, R, blkState]
      exact ⟨blkTask w t, by rw [hT]; simp, hok, by rw [hv]; exact hTS t hwk e⟩
    · refine taskInv_rec (h.task k (e.size ▸ hk) (Ne.symm ejk)) (e.view h.cur k) fun t1 ht1 =>
        ⟨t1, ?_, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
      rw [hT]; simp [ejk, ht1]
  · have hne : x ≠ s.cur := fun e => hcq (e ▸ hx)
    rw [hT]; simp only [Ne.symm hne, ↓reduceIte]
    exact h.q.ready x hx
  · by_cases ejk : s.cur = k
    · subst ejk; rw [hT] at hk; simp only [↓reduceIte, Option.some.injEq] at hk
      subst hk; cases hr
    · rw [hT] at hk; simp only [ejk, ↓reduceIte] at hk
      exact h.q.cover k t' hk hr
  · refine TmInv.mono h.tm rfl (fun k t' hk => ?_) fun k t1 hk => ?_
    · rw [hT] at hk
      by_cases ejk : s.cur = k
      · subst ejk; simp only [↓reduceIte, Option.some.injEq] at hk; subst hk
        exact ⟨t, ht, .inr (.inl ⟨rfl, (fun e => by rw [hst] at e; cases e),
          fun _ e => by
            simp only [blkTask, Option.some.injEq] at e
            exact absurd e hsl⟩)⟩
      · simp only [ejk, ↓reduceIte] at hk; exact ⟨t', hk, .refl _⟩
    · by_cases ejk : s.cur = k
      · subst ejk; rw [hT]; simp
      · exact ⟨t1, by rw [hT]; simp [ejk, hk]⟩
  · refine ⟨fun i t' sid' hi hb hwt => ?_, fun i t' j hi hb hwt => ?_, fun i t' ks hi hb hwt => ?_,
      fun i t' ks hi hb hwt => ?_, h.held.kids.seq e⟩
    rotate_right
    · rw [hT] at hi
      by_cases ej : s.cur = i
      · subst ej; simp only [↓reduceIte, Option.some.injEq] at hi; subst hi
        simp only [blkTask, Option.some.injEq] at hwt
        exact (hwc ks hwt).1
      · simp only [ej, ↓reduceIte] at hi; exact h.held.childLt i t' ks hi hb hwt
    rotate_right
    · obtain ⟨j, hj, hij, x, hx, hxd⟩ : ∃ j ∈ ks, i < j ∧
          ∃ x : Weft.Sem.Task, s.tasks[j]? = some x ∧ x.st ≠ .done := by
        rw [hT] at hi
        by_cases ej : s.cur = i
        · subst ej; simp only [↓reduceIte, Option.some.injEq] at hi; subst hi
          simp only [blkTask, Option.some.injEq] at hwt
          obtain ⟨h1, j, hj, h2⟩ := hwc ks hwt
          exact ⟨j, hj, h1 j hj, h2⟩
        · simp only [ej, ↓reduceIte] at hi; exact h.held.children i t' ks hi hb hwt
      obtain ⟨x', hx', himp⟩ := hdn j x hx
      exact ⟨j, hj, hij, x', hx', fun e => hxd (himp e)⟩
    · rw [hT] at hi
      by_cases ej : s.cur = i
      · subst ej; simp only [↓reduceIte, Option.some.injEq] at hi; subst hi
        simp only [blkTask, Option.some.injEq] at hwt
        obtain ⟨sc, hsc, how, hnd⟩ := hws sid' hwt
        exact ⟨sc, hsc, how, fun hcd => hnd fun c hc tc htc => by
          obtain ⟨tc', h3, h4⟩ := hdn c tc htc
          exact h4 (hcd c hc tc' h3)⟩
      · simp only [ej, ↓reduceIte] at hi
        obtain ⟨sc', h1, h2, h3⟩ := h.held.scope i t' sid' hi hb hwt
        exact ⟨sc', h1, h2, fun hcd => h3 fun c hc tc htc => by
          obtain ⟨tc', h4, h5⟩ := hdn c tc htc
          exact h5 (hcd c hc tc' h4)⟩
    · rw [hT] at hi
      by_cases ej : s.cur = i
      · subst ej; simp only [↓reduceIte, Option.some.injEq] at hi; subst hi
        simp only [blkTask, Option.some.injEq] at hwt
        obtain ⟨hlt, x, hx, hxd⟩ := hwj j hwt
        obtain ⟨x', hx', himp⟩ := hdn j x hx
        exact ⟨hlt, x', hx', fun e => hxd (himp e)⟩
      · simp only [ej, ↓reduceIte] at hi
        obtain ⟨hlt, x, hx, hxd⟩ := h.held.join i t' j hi hb hwt
        obtain ⟨x', hx', himp⟩ := hdn j x hx
        exact ⟨hlt, x', hx', fun e => hxd (himp e)⟩

/-- A block of the running task at a `ScopeWait` or a `join` gives the scheduler
invariant: the stack waits for a value (`sched_blk`). -/
theorem sched_after_blk {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} (h : RunInv env tys B ann s)
    (w : Weft.Sem.Wait) (h0 : StackInv0 env tys B ann s) (hnf : NoFresh s)
    (hpm : PreMoveS env tys s) (hnu : ∀ w ∈ s.frames, isUnwind w = false)
    (hw5 : (∃ sid, w = .scope sid) ∨ ∃ j, w = .join j)
    (hws : ∀ sid, w = .scope sid →
      ∃ sc, s.scopes[sid]? = some sc ∧ sc.owner = s.cur ∧ ¬ ChildrenDone s sc)
    (hwj : ∀ j, w = .join j → s.cur < j ∧ ∃ x : Weft.Sem.Task, s.tasks[j]? = some x ∧ x.st ≠ .done) :
    SchedN env tys B ann (blkState s w) ∧ (blkState s w).flow = .block := by
  refine sched_blk h.toRunBase w hnf (stackInv_ownF (.inl ⟨h0, hnf⟩))
    (stackInv_own (.inl ⟨h0, hnf⟩ : StackInv env tys B ann s)).2 ?_ (fun t hwk e => ?_) hws hwj ?_
  · rintro rfl; rcases hw5 with ⟨_, e⟩ | ⟨_, e⟩ <;> cases e
  · refine .inr (.inr (.inr (.inr (.inl ⟨rfl, ?_, rfl, hwk, stackInv0_seq h0 e,
      hpm.frames e.frames, by rw [e.frames]; exact hnu⟩))))
    rcases hw5 with ⟨sid, rfl⟩ | ⟨j, rfl⟩
    · exact .inl ⟨sid, rfl⟩
    · exact .inr ⟨j, rfl⟩
  · rintro ks rfl; rcases hw5 with ⟨_, e⟩ | ⟨_, e⟩ <;> cases e

/-- A block of the running task at a `ScopeWait` gives the scheduler invariant: the task
waits for the scope, which it owns, and a child of the scope is not done. -/
theorem sched_after_wait {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s s' : State} (h : RunInv env tys B ann s)
    (hw : Waited env tys B ann s s') :
    SchedN env tys B ann s' ∧ s'.flow = .block := by
  obtain ⟨sid, sc, h0, hnf, hpm, rfl, hsc, how, hnd, hnu⟩ := hw
  exact sched_after_blk h (.scope sid) h0 hnf hpm hnu (.inl ⟨sid, rfl⟩)
    (fun _ e => by cases e; exact ⟨sc, hsc, how, hnd⟩) fun _ e => by cases e

/-- A block of the running task at a `join` gives the scheduler invariant: the task
waits for a task with a larger id that is not done (step 3f). -/
theorem sched_after_jwait {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s s' : State} (h : RunInv env tys B ann s)
    (hw : JWaited env tys B ann s s') :
    SchedN env tys B ann s' ∧ s'.flow = .block := by
  obtain ⟨j, x, h0, hnf, hpm, rfl, hx, hxd, hlt, hnu⟩ := hw
  exact sched_after_blk h (.join j) h0 hnf hpm hnu (.inr ⟨j, rfl⟩) (fun _ e => by cases e)
    fun _ e => by cases e; exact ⟨hlt, x, hx, hxd⟩

/-- A blocked task names a simulation of the state, and so do the `sim` marks of its
stack. -/
theorem blocked_simLt {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} {i : Nat} {x : Weft.Sem.Task}
    (h : TaskInv env tys B ann s i) (hx : s.tasks[i]? = some x) (hb : x.st = .blocked) :
    SimTo s.sims.size x.sim ∧ SimLt s i := by
  obtain ⟨t1, ht1, hok, hst1⟩ := h
  rw [hx] at ht1; cases ht1
  refine ⟨hok.2.2.1.1, fun si hs => ?_⟩
  rw [← taskView_frames] at hs
  rw [← tv_sims (S := s) (j := i)]
  rcases hst1 with ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨-, -, -, -, h5⟩ | ⟨h1, -⟩ | ⟨-, -, -, -, h5, -⟩ |
    ⟨h1, -⟩ | ⟨-, -, -, -, h5, -⟩
  rotate_right
  · exact simIn_lt h5.simB.1 h5.simB.2 hs
  rotate_right
  · rw [hb] at h1; cases h1
  · rw [hb] at h1; cases h1
  · rw [hb] at h1; cases h1
  · exact simIn_lt h5.flat h5.simB hs
  · rw [hb] at h1; cases h1
  · exact simIn_lt ((stackInv0_code h5).elim AllCode.flat OnAbShape.flat) (stackInv0_simB h5) hs

/-- Wakes and cancels keep the waits of the tasks that still wait. -/
theorem WaitPre.canc {ks : List Nat} {s s' : State} (h : WaitPre s) (hC : Canc ks s s') :
    WaitPre s' := by
  have e := hC.seq
  have hold : ∀ (i : Nat) (t' : Weft.Sem.Task) (w : Weft.Sem.Wait), s'.tasks[i]? = some t' →
      t'.st = .blocked → t'.wait = some w →
      ∃ t : Weft.Sem.Task, s.tasks[i]? = some t ∧ t.st = .blocked ∧ t.wait = some w := by
    intro i t' w hi hb hw
    obtain ⟨t, ht, c⟩ := hC.back hi
    exact ⟨t, ht, (c.blk hb).1, (c.blk hb).2 ▸ hw⟩
  refine ⟨fun i t sid hi hb hw => ?_, fun i t j hi hb hw => ?_, fun i t ks hi hb hw => ?_, h.kids.seq e⟩
  · obtain ⟨t0, h1, h2, h3⟩ := hold i t _ hi hb hw
    obtain ⟨sc, h4, h5⟩ := h.scope i t0 sid h1 h2 h3
    exact ⟨sc, e.scopes ▸ h4, h5⟩
  · obtain ⟨t0, h1, h2, h3⟩ := hold i t _ hi hb hw
    exact h.join i t0 j h1 h2 h3
  · obtain ⟨t0, h1, h2, h3⟩ := hold i t _ hi hb hw
    exact h.childLt i t0 ks h1 h2 h3

/-- The cancel of the siblings of the child `c` that failed (stage X4). -/
theorem cancels_ne_core {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {X : Nat → Prop} (ha : AllAbort env tys B) (c : Nat) :
    ∀ (ks : List Nat) (s : State), QCore env tys B ann s X →
      (∀ k ∈ ks, X k ∧ ∃ t : Weft.Sem.Task, s.tasks[k]? = some t ∧ t.scope ≠ none) →
      ∃ s', StateT.run (ExceptT.run (forIn ks PUnit.unit fun t _ =>
          if (t != c) = true then do
            cancel t; pure (ForInStep.yield PUnit.unit)
          else pure (ForInStep.yield PUnit.unit))) s = (.ok PUnit.unit, s') ∧
        QCore env tys B ann s' X ∧ Canc ks s s'
  | [], s, hS, _ => ⟨s, by simp only [List.forIn_nil, run_pure], hS, .refl _ s⟩
  | k :: ks, s, hS, hk => by
    obtain ⟨hX, t, ht, hsc⟩ := hk k (by simp)
    by_cases hkc : (k != c) = true
    · obtain ⟨s1, h1, hQ1, hC1⟩ := cancel_core hS k hX t ht ⟨ha, hsc⟩
      obtain ⟨s2, h2, hQ2, hC2⟩ := cancels_ne_core ha c ks s1 hQ1 fun x hx => by
        obtain ⟨hX, t, ht, hsc⟩ := hk x (by simp [hx])
        obtain ⟨t', ht', c⟩ := hC1.rcd x t ht
        exact ⟨hX, t', ht', by rw [c.scope]; exact hsc⟩
      refine ⟨s2, ?_, hQ2, hC1.trans hC2 (by simp) fun x hx => by simp [hx]⟩
      simp only [List.forIn_cons, hkc, ↓reduceIte, run_bind, h1, run_pure]
      exact h2
    · obtain ⟨s2, h2, hQ2, hC2⟩ := cancels_ne_core ha c ks s hS fun x hx => hk x (by simp [hx])
      refine ⟨s2, ?_, hQ2, (Canc.refl ks s).trans hC2 (fun x hx => by simp [hx]) fun x hx => by simp [hx]⟩
      simp only [List.forIn_cons, hkc, Bool.false_eq_true, ↓reduceIte, run_bind, run_pure]
      exact h2

/-- The run of an `if`, from the runs of its branches. -/
theorem run_ite_ex {c : Prop} [Decidable c] {a b : M Unit} {s : State} {Q : State → Prop}
    (h1 : c → ∃ s', StateT.run (ExceptT.run a) s = (.ok (), s') ∧ Q s')
    (h2 : ¬ c → ∃ s', StateT.run (ExceptT.run b) s = (.ok (), s') ∧ Q s') :
    ∃ s', StateT.run (ExceptT.run (if c then a else b)) s = (.ok (), s') ∧ Q s' := by
  split
  · exact h1 ‹_›
  · exact h2 ‹_›

/-- `childFailed` after it wrote the failure: it cancels the siblings `ks` of the child `c`,
and it wakes the owner `o` of the scope `sid` if the owner does not wait for the scope. -/
def failTell (sid c o : Nat) (ks : List Nat) : M Unit := do
  for k in ks do
    if k != c then cancel k
  let owner ← taskOf o
  let waitsHere := match owner.wait with
    | some (.scope x) => x == sid
    | some (.join j) => ks.contains j
    | some (.children _) => true
    | _ => false
  if owner.st == .done || waitsHere then return
  let live ← liveFrames o
  let hasFrame := live.any fun f => match f with
    | .scope x | .fork x _ _ => x == sid
    | _ => false
  let propagated := (((← get).scopes[sid]?).map (·.propagated)).getD false
  if owner.st == .blocked && !propagated && hasFrame then wake o none

/-- `childFailed` after it wrote the failure keeps the invariants of the scheduler (stage
X4): the siblings get a cancel, and an owner that sleeps gets a wake with no value. Such an
owner has `LiveFail`, so its unwinding starts at its next quantum. -/
theorem failTell_run {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} (hS : SchedN0 env tys B ann s)
    (ha : AllAbort env tys B) (hk : KidsOk s) {sid : Nat} (c : Nat) {sc : ScopeRec}
    (hsc : s.scopes[sid]? = some sc) (hfl : sc.failure ≠ none) :
    ∃ s', StateT.run (ExceptT.run (failTell sid c sc.owner sc.children)) s = (.ok (), s') ∧
      SchedN0 env tys B ann s' ∧ ∃ ks, Canc ks s s' := by
  obtain ⟨hol, hkc⟩ := hk sid sc hsc
  obtain ⟨s1, h1, hQ1, hC1⟩ := cancels_ne_core (X := fun _ => True) ha c sc.children s
    ⟨hS.cur, hS.sims, hS.qsize, fun j hj _ => hS.task j hj, hS.q, hS.tm⟩ fun k hkm => ⟨trivial, hkc k hkm⟩
  have hS1 := hS.ofCore hQ1 hC1.seq
  have hsc1 : s1.scopes[sid]? = some sc := by rw [hC1.seq.scopes]; exact hsc
  obtain ⟨t, ht⟩ : ∃ t, s1.tasks[sc.owner]? = some t :=
    ⟨_, Array.getElem?_eq_getElem (by rw [hC1.seq.size]; exact hol)⟩
  have e1 : StateT.run (ExceptT.run (taskOf sc.owner)) s1 = (.ok t, s1) := by
    unfold taskOf; simp only [run_bind, run_get, ht, run_pure]
  have e2 : StateT.run (ExceptT.run (liveFrames sc.owner)) s1 =
      (.ok ((StackOf s1 sc.owner).takeWhile (!isUnwind ·)), s1) := by
    unfold liveFrames; simp only [run_bind, run_framesOf, run_pure]
  unfold failTell
  simp only [run_bind, h1, e1]
  refine run_ite_ex (fun _ => ⟨s1, by simp only [run_pure], hS1, _, hC1⟩) fun _ => ?_
  simp only [run_bind, e2, run_get, hsc1, Option.map_some, Option.getD_some]
  refine run_ite_ex (fun hc => ?_) fun _ => ⟨s1, by simp only [run_pure], hS1, _, hC1⟩
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
  obtain ⟨⟨hb, hpr⟩, hany⟩ := hc
  have hb' : t.st = .blocked := by revert hb; cases t.st <;> intro hb <;> first | rfl | cases hb
  have hsl : t.wait ≠ some .sleep ∨ WokeT (TaskView s1 sc.owner) { t with wake := none } := by
    refine (Classical.em (t.wait = some .sleep)).symm.imp id fun hw => .inr (.inr ⟨rfl, ?_⟩)
    -- The owner sleeps: its live frames have the mark of the scope.
    obtain ⟨t0, ht0, -, hst⟩ := hS1.task sc.owner (lt_of_getElem? ht)
    rw [ht] at ht0; cases ht0
    have hcode : AllCode (TaskView s1 sc.owner).frames ∨ OnAbShape env (TaskView s1 sc.owner).frames := by
      rcases hst with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, -, -, -, h | h⟩ | ⟨h, -⟩ | ⟨-, h, -⟩ | ⟨h, -⟩ | ⟨-, ⟨_, h⟩, -⟩
      · rw [hb'] at h; cases h
      · rw [hb'] at h; cases h
      · exact sleepInv0_code h
      · exact .inl (sleepF_code h)
      · rw [hb'] at h; cases h
      · rw [hw] at h; rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
      · rw [hb'] at h; cases h
      · rw [hw] at h; cases h
    rw [taskView_frames] at hcode
    obtain ⟨w, hwm, hwf⟩ := List.any_eq_true.mp hany
    have hwe : w = .scope sid := by
      have hwc : AllCode [w] := by
        intro w' hw'
        cases List.mem_singleton.mp hw'
        rcases hcode with h | ⟨f, W, ab, af, p, k, rest, h, -⟩
        · exact h w ((List.takeWhile_sublist _).subset hwm)
        · rw [h] at hwm
          simp only [List.takeWhile_cons, isUnwind, Bool.not_false, Bool.not_true, ↓reduceIte,
            Bool.false_eq_true, List.mem_singleton] at hwm
          exact .inl ⟨f, hwm⟩
      rcases hwc w (List.mem_singleton_self _) with ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ | ⟨x, rfl⟩ |
        ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
      rotate_left 3
      · simp only [beq_iff_eq] at hwf; rw [hwf]
      all_goals cases hwf
    refine ⟨sid, sc, ?_, by rw [tv_scopes]; exact hsc1, hfl, hpr, (tv_cur ..).symm⟩
    rw [taskView_frames, ← hwe]; exact hwm
  obtain ⟨e, hQ2, hsim⟩ := wake_core hQ1 sc.owner trivial t ht hb' hsl
  have hC2 := canc_wakeN ht hb' e
  exact ⟨_, run_wakeN s1 sc.owner t ht hb' hsim, hS1.ofCore hQ2 e, sc.children ++ [sc.owner],
    hC1.trans hC2 (fun x hx => List.mem_append_left _ hx) fun x hx => List.mem_append_right _ hx⟩

/-- A scope of a program that can abort gets a failure: the invariants of the scheduler stay
(stage X4). -/
theorem sched0_fail {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} (hS : SchedN0 env tys B ann s)
    (hw : WaitPre s) (ha : AllAbort env tys B ∧ ¬ NoScopes env B ∧ ¬ NoSpawnE env) {sid : Nat}
    {sc : ScopeRec} (hsc : s.scopes[sid]? = some sc) (m : String) :
    let S : State := { s with scopes := s.scopes.set! sid { sc with failure := some m } }
    SchedN0 env tys B ann S ∧ WaitPre S ∧ S.scopes[sid]? = some { sc with failure := some m } := by
  intro S
  have hg : ∀ x, S.scopes[x]? = if sid = x then some { sc with failure := some m } else s.scopes[x]? := by
    intro x
    show (s.scopes.set! sid _)[x]? = _
    rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
    split
    · simp [lt_of_getElem? hsc]
    · rfl
  have hA : ScUpd s.scopes S.scopes := by
    refine ⟨by simp [S], fun x sx hx => ?_⟩
    rw [hg]
    by_cases ex : sid = x
    · subst ex; rw [hsc] at hx; cases hx
      exact ⟨some m, by simp, fun _ h => by cases h⟩
    · exact ⟨sx.failure, by simp [ex, hx], id⟩
  have hback : ∀ (x : Nat) (sx : ScopeRec), S.scopes[x]? = some sx →
      ∃ s0 : ScopeRec, s.scopes[x]? = some s0 ∧ sx.owner = s0.owner ∧ sx.children = s0.children ∧
        (sx = s0 ∨ sid = x) := by
    intro x sx hx
    rw [hg] at hx
    by_cases ex : sid = x
    · subst ex; simp only [↓reduceIte, Option.some.injEq] at hx; subst hx
      exact ⟨sc, hsc, rfl, rfl, .inr rfl⟩
    · simp only [ex, ↓reduceIte] at hx; exact ⟨sx, hx, rfl, rfl, .inl rfl⟩
  have hcs : ContsSame s S := ⟨rfl, fun _ r h => ⟨r, h, contSame_refl r⟩, rfl⟩
  refine ⟨⟨hS.cur, hS.sims, hS.qsize, hS.nf.imp id fun h => ⟨h.1, sleepF_exp h.2 s.expired hA⟩, hS.sep,
    hS.templ.congr rfl rfl rfl rfl, own_eq hS.own rfl rfl rfl rfl (linsUp_of_eq rfl) hcs,
    hS.ksz, fun k hk => ?_, ⟨fun x hx => hS.q.ready x hx, hS.q.nodup, fun k t hk h => hS.q.cover k t hk h⟩,
    ⟨hS.tm.wake, hS.tm.cover, hS.tm.fresh⟩, fun x sx hx => ?_, hS.one⟩,
    ⟨fun i t x hi hb hx => ?_, hw.join, hw.childLt, fun x sx hx => ?_⟩, by rw [hg]; simp⟩
  · obtain ⟨t, ht, hok, hst⟩ := hS.task k hk
    refine ⟨t, ht, hok, ?_⟩
    rw [show TaskView S k = _ from taskView_exp s s.expired S.scopes k]
    exact taskSt_exp hst s.expired (fun x hx => by rw [tv_expired] at hx; exact hx)
      (by rw [tv_scopes]; exact hA)
  · obtain ⟨s0, h1, h2, h3, -⟩ := hback x sx hx
    exact ⟨fun _ => ha, by rw [h2, h3]; exact (hS.scopes x s0 h1).2⟩
  · obtain ⟨s0, h1, h2⟩ := hw.scope i t x hi hb hx
    obtain ⟨fl, h3, -⟩ := hA.2 x s0 h1
    exact ⟨{ s0 with failure := fl }, h3, h2⟩
  · obtain ⟨s0, h1, h2, h3, -⟩ := hback x sx hx
    rw [h2, h3]; exact hw.kids x s0 h1

/-- `childFailed` keeps the invariants of the scheduler (stage X4). -/
theorem childFailed_run {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} (hS : SchedN0 env tys B ann s)
    (hw : WaitPre s) (ha : AllAbort env tys B ∧ ¬ NoScopes env B ∧ ¬ NoSpawnE env) (sid c : Nat)
    (m : String) :
    ∃ s', StateT.run (ExceptT.run (childFailed sid c m)) s = (.ok (), s') ∧
      SchedN0 env tys B ann s' ∧ WaitPre s' ∧
      s' = { s with queues := s'.queues, sims := s'.sims, tasks := s'.tasks, scopes := s'.scopes } := by
  unfold childFailed
  cases hsc : s.scopes[sid]? with
  | none => exact ⟨s, by simp only [run_bind, run_get, hsc, run_pure], hS, hw, rfl⟩
  | some sc =>
    simp only [run_bind, run_get, hsc]
    split
    · obtain ⟨hS1, hw1, hsc1⟩ := sched0_fail hS hw ha hsc m
      obtain ⟨s2, h2, hS2, ks, hC⟩ := failTell_run hS1 ha.1 hw1.kids c hsc1 (by simp)
      have e := hC.rest
      refine ⟨s2, ?_, hS2, hw1.canc hC, by rw [e]⟩
      rw [run_bind, run_modify]
      exact h2
    · rename_i hf
      obtain ⟨s2, h2, hS2, ks, hC⟩ := failTell_run hS ha.1 hw.kids c hsc
        (fun e => hf (by rw [e]; rfl))
      have e := hC.rest
      refine ⟨s2, ?_, hS2, hw.canc hC, by rw [e]⟩
      exact h2

/-- The end of a child that failed (stage X4): the scope gets the failure, the siblings get a
cancel, and the owner gets a wake. No UB, and the scheduler invariant holds. -/
theorem fail_end {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} (h : RunInv env tys B ann s) {m : String}
    {pre : Bool} (hfr : s.frames = [.unwind [] [] (.finish (.failed m)) pre []])
    {t : Weft.Sem.Task} (ht : s.tasks[s.cur]? = some t) (hsc : t.scope ≠ none) :
    Safe (step env) s fun _ s' => SchedN env tys B ann s' ∧ s'.flow = .done := by
  obtain ⟨r, er, -, haa, hnf⟩ := unwEnd_facts h.stk hfr
  cases er
  obtain ⟨hown, hks⟩ := stackInv_own h.stk
  obtain ⟨sid, hsid⟩ := Option.ne_none_iff_exists'.mp hsc
  have hns : ¬ NoScopes env B ∧ ¬ NoSpawnE env := by
    obtain ⟨t0, ht0, hok, -⟩ := h.run
    rw [ht] at ht0; cases ht0
    exact hok.2.2.2.1.resolve_left hsc
  let D : State := doneState s (.failed m)
  have hTF : taskFrames D = taskFrames s :=
    (taskFrames_congr (s := { s with tasks := s.tasks.modify s.cur (doneTask (.failed m)) }) rfl rfl rfl).trans
      (taskFrames_modify_cur ..)
  have hts : ∀ k : Nat, (D.tasks[k]?).map (fun x : Weft.Sem.Task => x.scope) =
      (s.tasks[k]?).map (fun x : Weft.Sem.Task => x.scope) := by
    intro k
    show ((s.tasks.modify s.cur (doneTask (.failed m)))[k]?).map _ = _
    rw [Array.getElem?_modify]
    split
    · cases s.tasks[k]? <;> rfl
    · rfl
  have hcs : ContsSame s D := contsSame_of_eq rfl hTF
  have hD : SchedN0 env tys B ann D :=
    sched_done0 h rfl rfl (.failed m) rfl (othersKept_of_eq rfl rfl rfl)
      ⟨fun _ h => ⟨keeps_of_eq rfl, h⟩, Nat.le_refl _, Nat.le_refl _, fun _ _ h => h.keep hcs,
        ScopesKeep.of_eqT rfl rfl (.of_map hts), Nat.le_refl _, hcs.templEq⟩
      (own_subC hown rfl rfl rfl (fun _ ⟨w, hw, _⟩ => by cases hw) (linsUp_of_eq rfl) hcs) hks
      (hnf.keep hcs) (.inr (.inr ⟨.inl ⟨m, rfl⟩, haa, hns.1⟩))
  obtain ⟨s1, h1, hS1, hw1, -⟩ := childFailed_run hD (waitPre_done h.held rfl rfl) ⟨haa, hns⟩ sid s.cur m
  have e : StateT.run (ExceptT.run (step env)) s =
      StateT.run (ExceptT.run (wakeWaiters >>= fun _ =>
        modify fun s => { s with flow := .done })) s1 := by
    rw [run_step_pre env s _ _ _ pre _ hfr fun _ => noPend_nil s]
    unfold unwindStep finishTask
    have e1 : ∀ s0 : State, s0.tasks = s.tasks → s0.cur = s.cur →
        StateT.run (ExceptT.run (taskOf s.cur)) s0 = (.ok t, s0) := by
      intro s0 e0 ec
      unfold taskOf; simp only [run_bind, run_get, e0, ht, run_pure]
    have h1' := h1
    simp only [run_bind, run_get, Bool.not_true, Bool.false_eq_true, ↓reduceIte, run_modify, e1, setTask,
      beq_self_eq_true, hsid]
    erw [h1']
    rfl
  refine (safe_congr2 _ _ s s1 _ e).mpr ?_
  refine safe_bind _ _ s1 _ _ (wakeWaiters_safe s1 fun j x hx hb =>
    blocked_simLt (hS1.task j (lt_of_getElem? hx)) hx hb) ?_
  intro _ s2 hW
  have hS2 := sched_wakes hS1 hW hw1
  refine safe_modify _ _ _ ⟨?_, rfl⟩
  exact hS2.congr ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, rfl, .inl rfl, fun _ => rfl, rfl, rfl⟩
    rfl rfl ⟨hS2.tm.wake, hS2.tm.cover, hS2.tm.fresh⟩ rfl rfl rfl

/-- While a task runs, each task that waits waits for the timer of its `sleep`. -/
theorem RunInv.noBlocked {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} (h : RunInv env tys B ann s) :
    NoBlocked s := by
  intro i x hx hb
  obtain ⟨t, ht, -, -, -, hst⟩ := h.run
  by_cases ei : i = s.cur
  · subst ei; rw [ht] at hx; cases hx; rw [hst] at hb; cases hb
  · exact ⟨ei, blocked_simLt (h.task i (lt_of_getElem? hx) ei) hx hb⟩

/-- A `spawn` keeps `RunInv` (M10 part 3, step 3d.3): `P` is the state of the parent
after its step, `G` the first frame of the new task. The cells of `G` are new, and each
cell of `P` is an address below them. -/
theorem runInv_spawn {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {P : State} {G : Frame} {sid : Nat} {pt : Weft.Sem.Task}
    {so : Option Nat} {ds : List Nat} {sc : ScopeRec} {H : Nat} (hR : RunBase env tys B ann P)
    (hks : P.kept.size ≤ P.heap.size) (hfl : P.flow = .cont ∨ P.flow = .preempt)
    (h0 : StackInv0 env tys B ann (pushT P (vRec sid))) (hnf : NoFresh P) (hpm : PreMoveS env tys P)
    (hsc : P.scopes[sid]? = some sc) (how : sc.owner = P.cur)
    (h0n : StackInv0 env tys B ann (swState (spawnState P G sid pt so ds) P.tasks.size))
    (hpmn : PreMoveS env tys (swState (spawnState P G sid pt so ds) P.tasks.size))
    (hown : OwnInv (spawnState P G sid pt so ds))
    (hG : ∀ (l : LocalId) (a : Addr), G.cells[l]? = some (some a) → H ≤ a ∧ a < P.heap.size)
    (hlt : ∀ a, IsCell P a → a < H) (hna : ¬ NoScopes env B) (hpw : pt.simWorker = 0)
    (hso : SimTo P.sims.size so) (hns : ¬ NoSpawnE env) :
    RunInv env tys B ann (spawnState P G sid pt so ds) := by
  have hc : P.cur < P.tasks.size := hR.cur
  have hct : P.cur ≠ P.tasks.size := Nat.ne_of_lt hc
  obtain ⟨eh, ek, ecp, efr, ect, eli, eid, ecur, etm, esm, eex, efl, eqs, esc⟩ :=
    spawnState_eqs P G sid pt so ds
  have hsz := spawnState_size P G sid pt so ds
  have htS : ∀ j, j ≠ P.tasks.size → (spawnState P G sid pt so ds).tasks[j]? = P.tasks[j]? :=
    fun j hj => by rw [spawnState_tasks, ite_eq_right hj]
  have htt : (spawnState P G sid pt so ds).tasks[P.tasks.size]? = some (spawnRecW P G sid pt so) := by
    rw [spawnState_tasks]; simp
  have hstk := stackOf_spawn P G sid pt so ds hc
  have hq : (qAll (spawnState P G sid pt so ds)).Perm (qAll P ++ [P.tasks.size]) :=
    enqS_qAll (spawnPre P G sid pt so) P.tasks.size (spawnRec G sid pt so) hR.qsize
      (fun si e => by rw [spawn_key P G sid pt so hc] at e; exact hso si e) hR.sims
  have hsimsS : SimsOk (spawnState P G sid pt so ds).sims := enqS_simsOk _ _ _ hR.sims
  have hrd : (spawnRecW P G sid pt so).st = .ready := by simp [spawnRecW, spawnRec]
  have hok' : TaskOkN env tys B P.sims.size (spawnRecW P G sid pt so) :=
    ⟨by simp [spawnRecW, spawnRec], by simp [spawnRecW, spawnRec],
      ⟨fun si e => hso si (by simpa [spawnRecW, spawnRec] using e), enqRec_simWorker _ _ _ _ hpw hpw⟩,
      .inr ⟨hna, hns⟩, .inr (.inl (by simp [spawnRecW, spawnRec]))⟩
  have hwk' : (spawnRecW P G sid pt so).wake = none := by simp [spawnRecW, spawnRec]
  have hrS : RootOf (spawnState P G sid pt so ds) = RootOf P := by
    unfold RootOf; rw [ecur, htS P.cur hct]
  have hskv : ScopesKeep (pushT P (vRec sid)) (spawnState P G sid pt so ds) := by
    refine ⟨by rw [esc]; simp [pushT], ecur, fun x sc0 hx => ?_, fun j x hx => ?_⟩
    · by_cases e : sid = x
      · exact ⟨addChild P.tasks.size sc0, by rw [esc, Array.getElem?_modify]; simp [pushT] at hx; simp [e, hx], rfl, rfl⟩
      · exact ⟨sc0, by rw [esc, Array.getElem?_modify]; simp [pushT] at hx; simp [e, hx], rfl, rfl⟩
    · simp only [pushT, Array.getElem?_push] at hx
      split at hx
      · rename_i e
        cases hx
        exact ⟨spawnRecW P G sid pt so, by rw [e]; exact htt, by simp [spawnRecW, spawnRec, vRec]⟩
      · rename_i e
        exact ⟨x, by rw [htS j e]; exact hx, rfl⟩
  have hrv : RootOf (spawnState P G sid pt so ds) = RootOf (pushT P (vRec sid)) :=
    hrS.trans (rootOf_pushT _ hc).symm
  generalize spawnState P G sid pt so ds = S at *
  generalize hT : P.tasks.size = t at *
  have hne : ∀ j (x : Weft.Sem.Task), P.tasks[j]? = some x → j ≠ t :=
    fun j x hx => by rw [← hT]; exact Nat.ne_of_lt (lt_of_getElem? hx)
  -- A cell of a stack of `P` is a cell of `P`.
  have hcellP : ∀ k, ∀ w ∈ flatU (StackOf P k), ∀ (l : LocalId) (a : Addr), w.cellOf l = some a →
      a < H := by
    intro k w hw l a ha
    by_cases ek : k = P.cur
    · subst ek
      rw [stackOf_cur] at hw
      obtain ⟨w', hw', l', hl'⟩ := (stackInv0_flat (s := pushT P (vRec sid)) h0).cell hw ha
      exact hlt a (.inl ⟨w', hw', l', hl'⟩)
    · exact hlt a (.inr ⟨w, List.mem_append_right _ (mem_taskFrames_stackOf.mpr (.inl ⟨k, ek, hw⟩)), l, ha⟩)
  have hcellS : ∀ j, j ≠ t → ∀ w ∈ flatU (StackOf S j), ∀ (l : LocalId) (a : Addr), w.cellOf l = some a →
      a < H := fun j hj w hw l a ha => by
    rw [hstk, ite_eq_right hj] at hw; exact hcellP j w hw l a ha
  have hGc : ∀ w ∈ flatU (StackOf S t), ∀ (l : LocalId) (a : Addr), w.cellOf l = some a →
      H ≤ a ∧ a < P.heap.size := fun w hw l a ha => by
    rw [hstk, ite_eq_left rfl] at hw
    have hw' : w ∈ [SFrame.code G] := by simpa [flatU, flatW] using hw
    rw [List.mem_singleton.mp hw'] at ha
    exact hG l a ((cellOf_code G l a).mp ha)
  have hks' : S.kept.size ≤ S.heap.size := by rw [ek, eh]; exact hks
  have hcd : ∀ j h, ClauseDone P j h → ClauseDone S j h :=
    fun j _ hj => by unfold ClauseDone at hj ⊢; rw [ect]; exact hj
  have hsk : ScopesKeep P S :=
    ⟨by rw [esc]; simp, ecur, fun x sc0 hx => by
      by_cases e : sid = x
      · exact ⟨addChild t sc0, by rw [esc, Array.getElem?_modify, hx]; simp [e], rfl, rfl⟩
      · exact ⟨sc0, by rw [esc, Array.getElem?_modify, hx]; simp [e], rfl, rfl⟩,
      fun j x hx => ⟨x, by rw [htS j (hne j x hx)]; exact hx, rfl⟩⟩
  have hbg : BgKeep P S :=
    ⟨fun a hca => ⟨keeps_of_eq (by rw [eh]), by rw [ecp]; exact hca⟩,
      by rw [ect]; exact Nat.le_refl _, by rw [eid]; exact Nat.le_refl _, hcd, hsk,
      Nat.le_of_eq esm.symm, templEq_of_conts ect⟩
  have hS0 : StackInv0 env tys B ann S :=
    stackInv0_keep h0 hpm efr
      (fun _ _ _ _ _ => ⟨keeps_of_eq (by rw [eh]; rfl), by rw [ek]; rfl, linKeepAt_of_eq eli⟩)
      hbg.1 hown hks' hbg.2.1 hbg.2.2.1 hcd hskv (.inl hrv) hbg.2.2.2.2.2.1
  have hnfS : NoFresh S := fun k r hk => hnf k r (by rw [← ect]; exact hk)
  have hpmS : PreMoveS env tys S := fun f ws bd h hb => hpm f ws bd (efr ▸ h) hb
  have hcf : contFrames S = contFrames P := by unfold contFrames; rw [ect]
  obtain ⟨pr, hpr, hokr, hsusr, hwkr, hstr⟩ := hR.run
  have hcS : S.cur < S.tasks.size := by rw [ecur, hsz]; omega
  refine ⟨⟨hcS, hsimsS, eqs ▸ hR.qsize, ?_, ?_,
    hR.templ.keep hbg (fun _ _ _ _ _ _ =>
      ⟨keeps_of_eq (by rw [eh]), by rw [ek], linKeepAt_of_eq eli⟩),
    ?_, ?_, ?_, ?_, ?_, fun hn => absurd hn hns,
    pr, by rw [ecur, htS _ hct]; exact hpr, hokr.mono (by sims_le), hsusr, hwkr, hstr⟩,
    .inl ⟨hS0, hnfS⟩, ?_⟩
  · -- Sep
    refine ⟨fun j k hjk w hw w' hw' => ?_, fun j hj w hw l a ha => ?_,
      hR.sep.2.2.1.of_new hstk (fun x ⟨_, hx⟩ => by simp [flatU, flatW] at hx) eid hcf ecur,
      fun w hw => ?_⟩
    rotate_right
    · have hw' : w ∈ templFrames P := by rw [← templFrames_of_conts ect]; exact hw
      obtain ⟨h1, h2, h3⟩ := hR.sep.2.2.2 w hw'
      refine ⟨fun l a ha => by rw [eh]; exact h1 l a ha, fun j w' hw2 => ?_,
        fun w' hw2 => h3 w' (hcf ▸ hw2)⟩
      by_cases ej : j = t
      · rw [ej] at hw2
        intro l1 l2 a ha1 ha2
        exact absurd (hlt a (.inr ⟨w, List.mem_append_right _ (mem_taskFrames_stackOf.mpr (.inr hw')),
          l1, ha1⟩)) (Nat.not_lt.mpr (hGc w' hw2 l2 a ha2).1)
      · rw [hstk, ite_eq_right ej] at hw2; exact h2 j w' hw2
    · intro l1 l2 a h1 h2
      by_cases ej : j = t
      · rw [ej] at hw
        exact absurd (hcellS k (fun e => hjk (ej.trans e.symm)) w' hw' l2 a h2)
          (Nat.not_lt.mpr (hGc w hw l1 a h1).1)
      by_cases ek : k = t
      · rw [ek] at hw'
        exact absurd (hcellS j ej w hw l1 a h1) (Nat.not_lt.mpr (hGc w' hw' l2 a h2).1)
      rw [hstk, ite_eq_right ej] at hw; rw [hstk, ite_eq_right ek] at hw'
      exact hR.sep.1 j k hjk w hw w' hw' l1 l2 a h1 h2
    · rw [eh]
      by_cases ej : j = t
      · rw [ej] at hw; exact (hGc w hw l a ha).2
      · rw [hstk, ite_eq_right ej] at hw; exact hR.sep.2.1 j (by rw [← ecur]; exact hj) w hw l a ha
  · -- Others
    intro w hw l a ha
    rcases mem_taskFrames_stackOf.mp hw with ⟨j, hj, hwj⟩ | hwt
    rotate_left
    · rw [eh, efr, hcf]
      exact hR.oth w (mem_taskFrames_stackOf.mpr (.inr (by rw [← templFrames_of_conts ect]; exact hwt)))
        l a ha
    rw [eh, efr, hcf]
    by_cases ej : j = t
    · rw [ej] at hwj
      obtain ⟨h1, h2⟩ := hGc w hwj l a ha
      refine ⟨h2, fun w' hw' l' ha' => ?_⟩
      exact absurd (hlt a (by
        rcases List.mem_append.mp hw' with hw' | hw'
        · exact .inl ⟨w', hw', l', ha'⟩
        · exact .inr ⟨w', List.mem_append_left _ hw', l', ha'⟩)) (Nat.not_lt.mpr h1)
    · rw [hstk, ite_eq_right ej] at hwj
      exact hR.oth w (mem_taskFrames_stackOf.mpr (.inl ⟨j, by rw [← ecur]; exact hj, hwj⟩)) l a ha
  · -- TaskInv
    intro j hj hjc
    by_cases ej : j = t
    · rw [ej] at hjc ⊢
      have hv : TaskView S t = swState S t := by simp [TaskView, hjc]
      refine ⟨_, htt, hok'.mono (by sims_le), .inl ⟨hrd, hwk', by rw [hv]; exact h0n, by rw [hv]; exact hpmn,
        fun _ w hw => ?_⟩⟩
      have hw2 : w ∈ flatU (StackOf S t) := by
        rw [← taskView_frames]; exact mem_flatU_self hw
      rw [hstk, ite_eq_left rfl] at hw2
      have hw' : w ∈ [SFrame.code G] := by simpa [flatU, flatW] using hw2
      rw [List.mem_singleton.mp hw']; rfl
    · have hjP : j < P.tasks.size := by rw [hsz] at hj; rw [hT]; omega
      exact taskInv_step (hR.task j hjP (by rw [← ecur]; exact hjc)) (by rw [← ecur]; exact hjc) ecur
        hcS (.inl (htS j ej)) (othersKept_of_eq eh ek eli) hbg
        (markFrom_of (fun x th h => .inl (by rw [efr, hcf] at h; exact h)) (fun x hx => .inl (eex ▸ hx)))
        hR.sep.2.2.1 (OwnInvF.of_own' hown (stackInv0_flat hS0)) hks' (fun hn => absurd hn hns)
        fun x sc0 e ho => by
          rw [esc, Array.getElem?_modify]
          split
          · rename_i ex; subst ex; rw [hsc] at e; cases e; exact absurd how ho
          · exact e
  · -- QInv
    refine ⟨fun x hx => ?_, ?_, fun j r hj hr => ?_⟩
    · rcases List.mem_append.mp (hq.mem_iff.mp hx) with hx | hx
      · obtain ⟨r, hr, hrs⟩ := hR.q.ready x hx
        exact ⟨r, by rw [htS x (hne x r hr)]; exact hr, hrs⟩
      · rw [List.mem_singleton.mp hx]; exact ⟨_, htt, hrd⟩
    · refine hq.nodup_iff.mpr ((List.perm_append_singleton t (qAll P)).nodup_iff.mpr
        (List.nodup_cons.mpr ⟨fun hm => ?_, hR.q.nodup⟩))
      obtain ⟨r, hr, -⟩ := hR.q.ready t hm
      exact hne t r hr rfl
    · refine hq.mem_iff.mpr ?_
      by_cases ej : j = t
      · rw [ej]; exact List.mem_append_right _ (List.mem_singleton_self _)
      · exact List.mem_append_left _ (hR.q.cover j r (by rw [← htS j ej]; exact hj) hr)
  · -- TmInv
    refine ⟨fun e he => hR.tm.wake e (etm ▸ he), fun k r hk hb hsl => ?_,
      fun k0 j seq v hm => ?_⟩
    · by_cases ek : k = t
      · rw [ek, htt] at hk; cases hk; rw [hrd] at hb; cases hb
      · rw [etm]; exact hR.tm.cover k r (by rw [← htS k ek]; exact hk) hb hsl
    · obtain ⟨r, hr, h1, h2⟩ := hR.tm.fresh k0 j seq v (etm ▸ hm)
      exact ⟨r, by rw [htS j (hne j r hr)]; exact hr, h1, h2⟩
  · -- ScopesOk
    intro x sc' hx
    rw [esc, Array.getElem?_modify] at hx
    by_cases e : sid = x
    · subst e
      rw [hsc] at hx
      simp only [↓reduceIte, Option.map_some, Option.some.injEq] at hx
      subst hx
      obtain ⟨hf, hch⟩ := hR.scopes sid sc hsc
      refine ⟨hf, fun c hc' => ?_⟩
      rcases List.mem_append.mp hc' with hc' | hc'
      · exact hch c hc'
      · rw [List.mem_singleton.mp hc']; show sc.owner < t; rw [how]; exact hc
    · simp only [e, ↓reduceIte] at hx
      exact hR.scopes x sc' hx
  · -- WaitHeld
    refine ⟨fun i r sid' hi hb hw => ?_, fun i r j hi hb hw => ?_, fun i r ks hi hb hw => ?_,
      fun i r ks hi hb hw => ?_, fun x sc' hx => ⟨?_, fun c hc' => ?_⟩⟩
    rotate_right
    · by_cases ec : c = t
      · exact ⟨_, by rw [ec]; exact htt, by simp [spawnRecW, spawnRec]⟩
      rw [htS c ec]
      rw [esc, Array.getElem?_modify] at hx
      by_cases e : sid = x
      · subst e
        rw [hsc] at hx
        simp only [↓reduceIte, Option.map_some, Option.some.injEq] at hx
        subst hx
        rcases List.mem_append.mp hc' with hc' | hc'
        · exact (hR.held.kids sid sc hsc).2 c hc'
        · exact absurd (List.mem_singleton.mp hc') ec
      · simp only [e, ↓reduceIte] at hx
        exact (hR.held.kids x sc' hx).2 c hc'
    rotate_right
    · rw [esc, Array.getElem?_modify] at hx
      have hz : S.tasks.size = t + 1 := by rw [hsz]
      rw [hz]
      by_cases e : sid = x
      · subst e
        rw [hsc] at hx
        simp only [↓reduceIte, Option.map_some, Option.some.injEq] at hx
        subst hx
        exact Nat.lt_succ_of_lt (hT ▸ (hR.held.kids sid sc hsc).1)
      · simp only [e, ↓reduceIte] at hx
        exact Nat.lt_succ_of_lt (hT ▸ (hR.held.kids x sc' hx).1)
    rotate_left 2
    · have hit : i ≠ t := fun e => by rw [e, htt] at hi; cases hi; rw [hrd] at hb; cases hb
      rw [htS i hit] at hi
      obtain ⟨j, hj, hij, x, hx, hxd⟩ := hR.held.children i r ks hi hb hw
      exact ⟨j, hj, hij, x, by rw [htS j (hne j x hx)]; exact hx, hxd⟩
    · have hit : i ≠ t := fun e => by rw [e, htt] at hi; cases hi; rw [hrd] at hb; cases hb
      rw [htS i hit] at hi
      exact hR.held.childLt i r ks hi hb hw
    rotate_left
    · have hit : i ≠ t := fun e => by rw [e, htt] at hi; cases hi; rw [hrd] at hb; cases hb
      rw [htS i hit] at hi
      obtain ⟨hij, x, hx, hxd⟩ := hR.held.join i r j hi hb hw
      exact ⟨hij, x, by rw [htS j (hne j x hx)]; exact hx, hxd⟩
    have hit : i ≠ t := fun e => by rw [e, htt] at hi; cases hi; rw [hrd] at hb; cases hb
    rw [htS i hit] at hi
    obtain ⟨sc0, hsc0, how0, hnd⟩ := hR.held.scope i r sid' hi hb hw
    have hsd : sid ≠ sid' := fun e => by
      subst e
      rw [hsc] at hsc0; cases hsc0
      rw [how] at how0
      subst how0
      rw [hpr] at hi; cases hi
      rw [hstr] at hb; cases hb
    refine ⟨sc0, by rw [esc, Array.getElem?_modify]; simp [hsd, hsc0], how0, fun hcd' => hnd ?_⟩
    intro c hc' tc htc
    exact hcd' c hc' tc (by rw [htS c (hne c tc htc)]; exact htc)
  · -- The flow.
    rw [efl]
    rcases hfl with e | e
    · exact .inl e
    · exact .inr (.inl ⟨e, hS0, hnfS, hpmS⟩)

theorem WaitHeld.map {s s' : State} {g : Nat → Weft.Sem.Task → Weft.Sem.Task} (h : WaitHeld s)
    (hm : RecMap s s' g) (hsc : s'.scopes = s.scopes) (hK : KidsOk s → KidsOk s') : WaitHeld s' :=
  WaitHeld.mono h (fun _ sc e => ⟨sc, hsc ▸ e, rfl, rfl⟩)
    (fun i t' _ hi hb hw _ => by
      obtain ⟨u, hu, rfl⟩ := hm.back hi
      exact ⟨u, hu, (hm.st i u).symm.trans hb, (hm.wait i u).symm.trans hw⟩)
    (fun c u hu => ⟨g c u, by rw [hm.get, hu]; rfl, fun e => (hm.st c u).symm.trans e⟩) hK

/-- The record of a task after a `join` took its result. -/
def joinedRec (t k : Nat) (x : Weft.Sem.Task) : Weft.Sem.Task :=
  if t = k then { x with handle := .consumed, result := none } else x

theorem recMap_joinT (Q : State) (t : Nat) :
    RecMap Q { Q with tasks := joinT Q.tasks t } (joinedRec t) :=
  ⟨fun k => joinT_get Q.tasks t k, fun k u => by unfold joinedRec; split <;> rfl,
    fun k u => by unfold joinedRec; split <;> rfl, fun k u => by unfold joinedRec; split <;> rfl⟩

/-- A `join` of a child task `t` that is done keeps `RunInv` (M10 part 3, step 3f): the
record of `t` has a consumed handle and no result, and it stays done. -/
theorem runInv_join {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {Q : State} (hR : RunBase env tys B ann Q)
    (h0 : StackInv0 env tys B ann Q) (hnf : NoFresh Q) (hpm : PreMoveS env tys Q)
    (hfl : Q.flow = .cont ∨ Q.flow = .preempt) {t : Nat} {x : Weft.Sem.Task}
    (hx : Q.tasks[t]? = some x) (hxd : x.st = .done) (hxs : x.scope ≠ none) (htc : t ≠ Q.cur) :
    RunInv env tys B ann { Q with tasks := joinT Q.tasks t } := by
  let R : State := { Q with tasks := joinT Q.tasks t }
  have e : SchedEq Q R :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, joinT_size _ _,
      stackOf_tasks rfl rfl (joinT_frames _ _), rfl,
      .inl (rootOf_tasks rfl (joinT_frames _ _)), joinT_scope _ _, rfl,
      (by first | rfl | (simp [P]; done) | (simp; done))⟩
  have hm := recMap_joinT Q t
  obtain ⟨u, hu, hok, hsus, hwk, hst⟩ := hR.run
  have hu' : R.tasks[Q.cur]? = some u := by
    show (joinT Q.tasks t)[Q.cur]? = _
    rw [joinT_get, hu]; simp [htc]
  have hO : Others R := by
    have hO := hR.oth
    unfold Others at hO ⊢
    rw [e.taskFrames]; exact hO
  refine ⟨⟨e.cur ▸ e.size ▸ hR.cur, hR.sims, hR.qsize, e.sep hR.sep, hO, hR.templ.seq e,
    fun j hj hjc => ?_, hR.q.map hm rfl rfl, hR.tm.map hm rfl, hR.scopes, hR.held.map hm rfl (·.seq e),
    hR.one.seq e, u, hu', hok, hsus, hwk, hst⟩, .inl ⟨stackInv0_seq h0 e, noFresh_seq hnf e⟩, ?_⟩
  · by_cases ejt : j = t
    · subst ejt
      obtain ⟨x0, hx0, hok0, hst0⟩ := hR.task j (e.size ▸ hj) hjc
      rw [hx] at hx0; cases hx0
      refine ⟨{ x with handle := .consumed, result := none },
        by show (joinT Q.tasks j)[j]? = _; rw [joinT_get, hx]; simp,
        ⟨(fun e => by cases e), hok0.2.1, hok0.2.2.1, hok0.2.2.2.1, .inr (.inl rfl)⟩, ?_⟩
      rcases hst0 with ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨-, -, h3⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩
      rotate_right
      · rw [hxd] at h1; cases h1
      · rw [hxd] at h1; cases h1
      · rw [hxd] at h1; cases h1
      · rw [hxd] at h1; cases h1
      · exact .inr (.inr (.inr (.inl ⟨hxd, fun e => absurd e hxs,
          ((e.view hR.cur j).frames).trans h3⟩)))
      · rw [hxd] at h1; cases h1
      · rw [hxd] at h1; cases h1
    · refine taskInv_rec (hR.task j (e.size ▸ hj) hjc) (e.view hR.cur j) fun t1 ht1 =>
        ⟨t1, ?_, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
      show (joinT Q.tasks t)[j]? = _
      rw [joinT_get, ht1]; simp [Ne.symm ejt]
  · rcases hfl with e1 | e1
    · exact .inl e1
    · exact .inr (.inl ⟨e1, stackInv0_seq h0 e, noFresh_seq hnf e, hpm.frames e.frames⟩)

/-! ## The scopes of an unwinding (stage X)

An unwinding cancels the children of the scopes in its frames and waits for them
(`waitChildren`). When all children of a scope are done, the mark of the scope goes, and the
results of its children go with it. -/

theorem LentIn.tail : ∀ (P W : List SFrame), LentIn (P ++ W) → LentIn W
  | [], _, h => h
  | _ :: P, W, h => LentIn.tail P W h.2

/-- An unwinding that lost the frames `P` at its front, and values of its abort list,
keeps its invariant. -/
theorem unwInvR_tail {env : Env} {after af : After} {rest Y P fs' : List SFrame} {p p' : Bool}
    {s : State} {ab ab' : List Val} (h : UnwInvR env after rest s)
    (hfr : s.frames = .unwind (P ++ fs') ab af p [] :: Y)
    (hab : ∀ v ∈ ab', v ∈ ab) (hp : p' = true ∨ ab' = []) :
    UnwInvR env after rest { s with frames := .unwind fs' ab' af p' [] :: Y } := by
  obtain ⟨W, hA, hU⟩ := h
  rcases hA with ⟨fs, ab1, af1, pre, Y1, R, hf, hY, hA, -, rfl⟩ | ⟨g, fs, af1, Y1, R, hf, -⟩
  · rw [hfr] at hf
    simp only [List.cons.injEq, SFrame.unwind.injEq] at hf
    obtain ⟨⟨rfl, rfl, rfl, -, -⟩, rfl⟩ := hf
    rw [List.append_assoc] at hU
    refine ⟨fs' ++ R, .inl ⟨fs', ab', af, p', Y, R, rfl, hY, fun v hv => hA v (hab v hv), hp, rfl⟩, ?_⟩
    have hT : FramesU env s (fs' ++ R) :=
      ⟨own_subC hU.own rfl rfl rfl
          (fun _ ⟨w, hw, l, hl⟩ => .inl ⟨w, List.mem_append_right _ hw, l, hl⟩)
          (linsUp_of_eq rfl) (contsSame_of_eq rfl),
        (List.pairwise_append.mp hU.disj).2.1, fun w hw => hU.each w (List.mem_append_right _ hw),
        hU.nf, hU.ot.virt (fun w hw l a ha => ⟨w, List.mem_append_right _ hw, l, ha⟩) rfl rfl
          (Nat.le_refl _), LentIn.tail P _ hU.lentIn⟩
    exact framesU_keepC hT rfl rfl rfl rfl (contsSame_of_eq rfl) (.of_eq rfl rfl rfl rfl)
  · rw [hfr] at hf; cases hf

/-- The bodies of an unwinding with no fresh continuation can abort. -/
theorem UnwI.abort {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} (h : UnwI env tys B ann s) :
    AllAbort env tys B := by
  rcases h with ⟨-, h⟩ | ⟨_, _, _, _, _, _, _, _, -, -, -, -, -, -, -, -, -, -, h⟩ |
    ⟨_, _, _, -, -, h, -⟩ | ⟨_, _, _, _, -, -, -, -, -, h, -⟩
  · exact h
  · exact h
  · exact h.1
  · exact h.1

theorem UnwI.ksz {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} (h : UnwI env tys B ann s) :
    s.kept.size ≤ s.heap.size := (stackInv_own h.stk).2

/-- `unwInvR_tail` for each kind of unwinding. -/
theorem UnwI.tail {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} (h : UnwI env tys B ann s) {af : After}
    {Y P fs' : List SFrame} {p p' : Bool} {ab ab' : List Val}
    (hfr : s.frames = .unwind (P ++ fs') ab af p [] :: Y)
    (hab : ∀ v ∈ ab', v ∈ ab := by simp) (hp : p' = true ∨ ab' = [] := by simp) :
    UnwI env tys B ann { s with frames := .unwind fs' ab' af p' [] :: Y } := by
  have hks := h.ksz
  obtain ⟨_, _, hU0⟩ := h.unw
  have hown := unwInvR_ownF hU0
  have hnf := unwInvR_nf hU0
  have hO := unwInvR_othersF hU0
  have hT := fun (af' : After) (rest : List SFrame) (hU : UnwInvRS env af' rest s) =>
    unwInvR_tail (p' := p') (hU.toR hown hnf hO) hfr hab hp
  rcases h.toS with ⟨af', rest, hU, h2⟩ | ⟨g, fs, b, af', hU, h2⟩
  · have hU' := hT _ _ hU
    exact UnwS.toI (.inl ⟨af', rest, hU'.toS, h2⟩) (unwInvR_ownF hU') (unwInvR_nf hU')
      (unwInvR_othersF hU') hks
  · have hU' := hT _ _ hU
    exact UnwS.toI (.inr ⟨g, fs, b, af', hU'.toS, h2⟩) (unwInvR_ownF hU') (unwInvR_nf hU')
      (unwInvR_othersF hU') hks

/-- `RunBase` after a cancel of tasks that do not run. -/
theorem runBase_canc {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s s' : State} {ks : List Nat} (hR : RunBase env tys B ann s)
    (hQ : QCore env tys B ann s' (· ≠ s.cur)) (hC : Canc ks s s') (hk : s.cur ∉ ks) :
    RunBase env tys B ann s' := by
  have e := hC.seq
  obtain ⟨t, ht, hok, hr⟩ := hR.run
  have hO : Others s' := by
    have hO := hR.oth
    unfold Others at hO ⊢
    rw [e.taskFrames, e.heap, e.frames, show contFrames s' = contFrames s by unfold contFrames; rw [e.conts]]
    exact hO
  refine ⟨hQ.cur, hQ.sims, hQ.qsize, e.sep hR.sep, hO, hR.templ.congr e.heap e.kept e.conts e.nextId,
    fun j hj hjc => hQ.task j hj (e.cur ▸ hjc), hQ.q, hQ.tm,
    fun x sc hx => hR.scopes x sc (e.scopes ▸ hx), ?_, hR.one.seq e, t, ?_, hok.mono (Nat.le_of_eq e.simsz.symm), hr⟩
  · refine WaitHeld.mono hR.held (fun x sc hx => ⟨sc, e.scopes ▸ hx, rfl, rfl⟩) (fun i t' _ hi hb hw _ => ?_)
      (fun c tc htc => ?_) fun h => h.seq e
    · obtain ⟨t0, h0, c⟩ := hC.back hi
      obtain ⟨h1, h2⟩ := c.blk hb
      exact ⟨t0, h0, h1, h2 ▸ hw⟩
    · obtain ⟨t', h1, c⟩ := hC.rcd c tc htc
      exact ⟨t', h1, c.done.mp⟩
  · rw [e.cur, hC.out _ hk]; exact ht

/-- The running task cancels children of its scopes that are not done, and waits for them
(`waitChildren`). -/
theorem wait_children {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} (hR : RunBase env tys B ann s)
    (hU : UnwI env tys B ann s) (hT : TopU s.frames) (ks : List Nat) (hne : ks ≠ [])
    (hk : ∀ k ∈ ks, ScopeKid s k ∧ DoneB s k = false) :
    Safe (waitChildren ks) s fun _ s' => SchedN env tys B ann s' ∧ s'.flow = .block := by
  have hkid : ∀ k ∈ ks, s.cur < k ∧ ∃ t : Weft.Sem.Task, s.tasks[k]? = some t ∧ t.scope ≠ none ∧
      t.st ≠ .done := by
    intro k hkm
    obtain ⟨⟨sid, sc, hsc, how, hc⟩, hd⟩ := hk k hkm
    obtain ⟨t, ht, hts⟩ := (hR.held.kids sid sc hsc).2 k hc
    refine ⟨how ▸ (hR.scopes sid sc hsc).2 k hc, t, ht, hts, fun hdn => ?_⟩
    unfold DoneB at hd
    rw [ht] at hd
    simp only [Option.map_some, hdn, Option.getD_some] at hd
    cases hd
  have hQ : QCore env tys B ann s (· ≠ s.cur) := ⟨hR.cur, hR.sims, hR.qsize, hR.task, hR.q, hR.tm⟩
  obtain ⟨s1, h1, hQ1, hC⟩ := cancels_core hU.abort ks s hQ fun k hkm => by
    obtain ⟨hlt, t, ht, hts, -⟩ := hkid k hkm
    exact ⟨Nat.ne_of_gt hlt, t, ht, hts⟩
  have e := hC.seq
  have hR1 := runBase_canc hR hQ1 hC fun hm => Nat.lt_irrefl _ (hkid _ hm).1
  obtain ⟨_, _, hU0⟩ := hU.unw
  have hS := sched_blk hR1 (.children ks) (noFresh_seq (unwInvR_nf hU0) e) (e.ownF (unwInvR_ownF hU0))
    (by rw [e.kept, e.heap]; exact hU.ksz) (by intro h; cases h)
    (fun t hwk e2 => .inr (.inr (.inr (.inr (.inr (.inr ⟨rfl, ⟨ks, rfl⟩, rfl, hwk,
      unwS_seq hU.toS (e.trans e2), by rw [e2.frames, e.frames]; exact hT⟩))))))
    (fun _ h => by cases h) (fun _ h => by cases h) (fun ks' h => by
      cases h
      refine ⟨fun j hj => by rw [e.cur]; exact (hkid j hj).1, ?_⟩
      obtain ⟨j, hj⟩ := List.exists_mem_of_ne_nil ks hne
      obtain ⟨-, t, ht, -, hd⟩ := hkid j hj
      obtain ⟨t', ht', c⟩ := hC.rcd j t ht
      exact ⟨j, hj, t', ht', fun h => hd (c.done.mp h)⟩)
  unfold Safe waitChildren
  simp only [run_bind]
  rw [h1]
  exact hS

/-- The change of a state by `doneResults` when no result has a linear value: the results of
some tasks of `ts` go. -/
structure Clr (ts : List Nat) (s s' : State) : Prop where
  rest : s' = { s with tasks := s'.tasks }
  size : s'.tasks.size = s.tasks.size
  rcd : ∃ g, RecMap s s' g ∧ ∀ k u, g k u = u ∨ (k ∈ ts ∧ g k u = { u with result := none })

/-- `doneResults` of tasks whose results have no linear value finds nothing. -/
theorem run_doneResults (env : Env) (ts : List Nat) (s : State)
    (h : ∀ t ∈ ts, ∃ x : Weft.Sem.Task, s.tasks[t]? = some x ∧ ∀ v, x.result = some (.ok v) → NoLin v) :
    ∃ s', StateT.run (ExceptT.run (doneResults env ts)) s = (.ok [], s') ∧ Clr ts s s' := by
  have hid : ∀ s : State, RecMap s s fun _ u => u := fun s =>
    ⟨fun k => by cases s.tasks[k]? <;> rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  have H : ∀ F : Nat → List Val → M (ForInStep (List Val)),
      (∀ (t : Nat) (s : State) (x : Weft.Sem.Task), s.tasks[t]? = some x →
        (∀ v, x.result = some (.ok v) → NoLin v) →
        ∃ s1, StateT.run (ExceptT.run (F t [])) s = (.ok (.yield []), s1) ∧ Clr [t] s s1) →
      ∀ (ts : List Nat) (s : State), (∀ t ∈ ts, ∃ x : Weft.Sem.Task, s.tasks[t]? = some x ∧
        ∀ v, x.result = some (.ok v) → NoLin v) →
      ∃ s', StateT.run (ExceptT.run (forIn ts [] F >>= fun r => abortFound env r)) s = (.ok [], s') ∧
        Clr ts s s' := by
    intro F hF ts
    induction ts with
    | nil => intro s _; exact ⟨s, rfl, rfl, rfl, _, hid s, fun _ _ => .inl rfl⟩
    | cons t ts ih =>
      intro s h
      obtain ⟨x, hx, hv⟩ := h t (by simp)
      obtain ⟨s1, h1, hr1, hz1, g1, hm1, hg1⟩ := hF t s x hx hv
      obtain ⟨s2, h2, hr2, hz2, g2, hm2, hg2⟩ := ih s1 fun u hu => by
        obtain ⟨y, hy, hv⟩ := h u (by simp [hu])
        refine ⟨g1 u y, by rw [hm1.get, hy]; rfl, fun v e => ?_⟩
        rcases hg1 u y with e1 | ⟨-, e1⟩
        · exact hv v (by rw [← e1]; exact e)
        · rw [e1] at e; cases e
      refine ⟨s2, ?_, by rw [hr1] at hr2; exact hr2, hz2.trans hz1, fun k u => g2 k (g1 k u),
        ⟨fun k => ?_, fun k u => (hm2.st _ _).trans (hm1.st _ _), fun k u => (hm2.wait _ _).trans (hm1.wait _ _),
          fun k u => (hm2.waitSeq _ _).trans (hm1.waitSeq _ _)⟩, fun k u => ?_⟩
      · rw [List.forIn_cons]
        simp only [run_bind, h1] at h2 ⊢
        exact h2
      · rw [hm2.get, hm1.get]; cases s.tasks[k]? <;> rfl
      · rcases hg1 k u with e1 | ⟨m1, e1⟩ <;> rcases hg2 k (g1 k u) with e2 | ⟨m2, e2⟩
        · exact .inl (e2.trans e1)
        · exact .inr ⟨by simp [m2], (show g2 k (g1 k u) = _ by rw [e2, e1])⟩
        · exact .inr ⟨by simpa using .inl (List.mem_singleton.mp m1), (show g2 k (g1 k u) = _ by rw [e2, e1])⟩
        · exact .inr ⟨by simp [m2], (show g2 k (g1 k u) = _ by rw [e2, e1])⟩
  unfold doneResults
  refine H _ (fun t s x hx hv => ?_) ts s h
  unfold taskOf
  simp only [run_bind, run_get, hx, run_pure]
  split
  · rename_i v hr
    split
    · exact ⟨s, rfl, rfl, rfl, _, hid s, fun _ _ => .inl rfl⟩
    · have hn := hv v hr
      simp only [run_bind, setTask, run_modify, run_extractLinear_noLin' _ hn,
        run_dropVal_flat v _ (noLinD_data _ _ hn), run_pure]
      refine ⟨_, rfl, rfl, by simp, fun k u => if t = k then { u with result := none } else u,
        ⟨fun k => ?_, fun k u => ?_, fun k u => ?_, fun k u => ?_⟩, fun k u => ?_⟩
      · show (s.tasks.modify t _)[k]? = _
        rw [Array.getElem?_modify]; split
        · rfl
        · cases s.tasks[k]? <;> rfl
      · split <;> rfl
      · split <;> rfl
      · split <;> rfl
      · by_cases e : t = k
        · exact .inr ⟨by simp [e], by simp [e]⟩
        · exact .inl (by simp [e])
  · exact ⟨s, rfl, rfl, rfl, _, hid s, fun _ _ => .inl rfl⟩

/-- `RunInv` after the loss of the frames `P` at the front of the unwinding on top, and of
values of its abort list. -/
theorem runInv_tail {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} (hR : RunBase env tys B ann s)
    (hfl : s.flow = .cont) (hU : UnwI env tys B ann s) {af : After} {Y P fs' : List SFrame} {p p' : Bool}
    {ab ab' : List Val} (hfr : s.frames = .unwind (P ++ fs') ab af p [] :: Y)
    (hab : ∀ v ∈ ab', v ∈ ab := by simp) (hp : p' = true ∨ ab' = [] := by simp) :
    RunInv env tys B ann { s with frames := .unwind fs' ab' af p' [] :: Y } := by
  have hU' := hU.tail (p' := p') hfr hab hp
  obtain ⟨_, _, hUR⟩ := hU'.unw
  refine run_after_step hR hfl hU'.stk (Steady.mk' (sc := s.scopes) (ids := []) (xs := []) (by simp [tmDels, tmKeep_nil, filter_all_true, schedView]) (.refl _) (.inl rfl))
    (fun _ _ _ _ _ _ => ⟨keeps_of_eq rfl, rfl, linKeepAt_of_eq rfl⟩) (unwInvR_others hUR)
    ⟨fun _ h => ⟨keeps_of_eq rfl, h⟩, Nat.le_refl _, Nat.le_refl _, fun _ _ h => h, ScopesKeep.refl _,
      Nat.le_refl _, templEq_of_conts rfl⟩ (markFrom_flat (fun w hw => .inr ?_) fun x hx => .inl hx) (.inl rfl)
  rw [hfr]
  rcases mem_flatU.mp hw with h | ⟨fs, ds, a, p1, xs, hu, hm⟩
  · rcases List.mem_cons.mp h with rfl | h
    · exact .inl rfl
    · exact .inr (mem_flatU_self (List.mem_cons_of_mem _ h))
  · rcases List.mem_cons.mp hu with e | hu
    · cases e
      exact .inr (mem_flatU.mpr (.inr ⟨_, _, _, _, _, List.mem_cons_self .., List.mem_append_right _ hm⟩))
    · exact .inr (mem_flatU.mpr (.inr ⟨_, _, _, _, _, List.mem_cons_of_mem _ hu, hm⟩))

/-- The results of children that are done go (`Clr`): `RunInv` holds. -/
theorem runInv_clr {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {Q R : State} (hR : RunBase env tys B ann Q)
    (hfl : Q.flow = .cont) (hU : UnwI env tys B ann Q) {ts : List Nat} (hC : Clr ts Q R)
    (hts : ∀ t ∈ ts, t ≠ Q.cur ∧ ∃ x : Weft.Sem.Task, Q.tasks[t]? = some x ∧ x.scope ≠ none ∧ x.st = .done) :
    RunInv env tys B ann R := by
  obtain ⟨hrest, hsz, g, hm, hg⟩ := hC
  have hgf : ∀ k u, (g k u).frames = u.frames := fun k u => by
    rcases hg k u with e | ⟨-, e⟩ <;> rw [e]
  have hgs : ∀ k u, (g k u).scope = u.scope := fun k u => by
    rcases hg k u with e | ⟨-, e⟩ <;> rw [e]
  have htf : ∀ k : Nat, (R.tasks[k]?).map (fun x : Weft.Sem.Task => x.frames) =
      (Q.tasks[k]?).map (fun x : Weft.Sem.Task => x.frames) := fun k => by
    rw [hm.get]; cases Q.tasks[k]? with
    | none => rfl
    | some u => exact congrArg some (hgf k u)
  have hts' : ∀ k : Nat, (R.tasks[k]?).map (fun x : Weft.Sem.Task => x.scope) =
      (Q.tasks[k]?).map (fun x : Weft.Sem.Task => x.scope) := fun k => by
    rw [hm.get]; cases Q.tasks[k]? with
    | none => rfl
    | some u => exact congrArg some (hgs k u)
  have e : SchedEq Q R := by
    have hc : R.cur = Q.cur := by rw [hrest]
    have hf : R.frames = Q.frames := by rw [hrest]
    refine ⟨by rw [hrest], by rw [hrest], by rw [hrest], hf, by rw [hrest], by rw [hrest],
      by rw [hrest], hc, hsz, stackOf_tasks hc hf htf, by rw [hrest],
      .inl (rootOf_tasks hc htf), hts', by rw [hrest], by rw [hrest]⟩
  have hq : R.queues = Q.queues := by rw [hrest]
  have hsm : R.sims = Q.sims := by rw [hrest]
  have htm : R.timers = Q.timers := by rw [hrest]
  obtain ⟨u, hu, hok, hsus, hwk, hst⟩ := hR.run
  have hcn : Q.cur ∉ ts := fun h => (hts _ h).1 rfl
  have hu' : R.tasks[Q.cur]? = some u := by
    rw [hm.get, hu]
    rcases hg Q.cur u with e | ⟨h, -⟩
    · exact congrArg some e
    · exact absurd h hcn
  have hO : Others R := by
    have hO := hR.oth
    unfold Others at hO ⊢
    rw [e.taskFrames, e.heap, e.frames, show contFrames R = contFrames Q by unfold contFrames; rw [e.conts]]
    exact hO
  obtain ⟨_, _, hUR⟩ := hU.unw
  have hU' : UnwI env tys B ann R :=
    (unwS_seq hU.toS e).toI (e.ownF (unwInvR_ownF hUR)) (noFresh_seq (unwInvR_nf hUR) e)
      (by
        have h := unwInvR_othersF hUR
        unfold OthersF Others at h ⊢
        rw [show taskFrames { R with frames := flatU R.frames } = taskFrames R from rfl, e.taskFrames,
          show contFrames { R with frames := flatU R.frames } = contFrames Q by
            unfold contFrames; simp only [e.conts]]
        simp only [e.heap, e.frames]
        exact h)
      (by rw [e.kept, e.heap]; exact hU.ksz)
  refine ⟨⟨e.cur ▸ e.size ▸ hR.cur, hsm ▸ hR.sims, hq ▸ hR.qsize, e.sep hR.sep, hO,
    hR.templ.congr e.heap e.kept e.conts e.nextId, fun j hj hjc => ?_, hR.q.map hm hq hsm, hR.tm.map hm htm,
    fun x sc hx => hR.scopes x sc (e.scopes ▸ hx), hR.held.map hm e.scopes (·.seq e),
    hR.one.seq e, u, by rw [e.cur]; exact hu', hok.mono (Nat.le_of_eq e.simsz.symm), hsus, hwk, hst⟩, hU'.stk,
    .inl (by rw [hrest]; exact hfl)⟩
  obtain ⟨x, hx, hok0, hst0⟩ := hR.task j (e.size ▸ hj) (e.cur ▸ hjc)
  have hev := e.view hR.cur j
  rcases hg j x with e1 | ⟨hjt, e1⟩
  · refine taskInv_rec ⟨x, hx, hok0, hst0⟩ hev fun t1 ht1 => ⟨t1, ?_, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl⟩⟩
    rw [hx] at ht1; cases ht1
    rw [hm.get, hx]; exact congrArg some e1
  · obtain ⟨-, x0, hx0, hxs, hxd⟩ := hts j hjt
    rw [hx] at hx0; cases hx0
    refine ⟨{ x with result := none }, by rw [hm.get, hx]; exact congrArg some e1,
      ⟨hok0.1, hok0.2.1, ⟨hok0.2.2.1.1.mono (Nat.le_of_eq e.simsz.symm), hok0.2.2.1.2⟩, hok0.2.2.2.1,
        .inr (.inl rfl)⟩, .inr (.inr (.inr (.inl ⟨hxd, fun h => absurd h hxs, ?_⟩)))⟩
    rcases hst0 with ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨-, -, h3⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩
    rotate_left 3
    · exact hev.frames.trans h3
    all_goals (rw [hxd] at h1; cases h1)

/-- `RunInv` of an unwinding after the cancel of tasks that do not run (`Canc`). -/
theorem runInv_canc {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s s' : State} {ks : List Nat} (hR : RunBase env tys B ann s)
    (hfl : s.flow = .cont) (hU : UnwI env tys B ann s) (hQ : QCore env tys B ann s' (· ≠ s.cur))
    (hC : Canc ks s s') (hk : s.cur ∉ ks) : RunInv env tys B ann s' := by
  have e := hC.seq
  obtain ⟨_, _, hUR⟩ := hU.unw
  have hU' : UnwI env tys B ann s' :=
    (unwS_seq hU.toS e).toI (e.ownF (unwInvR_ownF hUR)) (noFresh_seq (unwInvR_nf hUR) e)
      (by
        have h := unwInvR_othersF hUR
        unfold OthersF Others at h ⊢
        rw [show taskFrames { s' with frames := flatU s'.frames } = taskFrames s' from rfl, e.taskFrames,
          show contFrames { s' with frames := flatU s'.frames } = contFrames s by
            unfold contFrames; simp only [e.conts]]
        simp only [e.heap, e.frames]
        exact h)
      (by rw [e.kept, e.heap]; exact hU.ksz)
  exact ⟨runBase_canc hR hQ hC hk, hU'.stk, .inl (by rw [hC.rest]; exact hfl)⟩

/-- The next value of the abort list of the unwinding on top is the handle of the child task
`k` (stage X3): the unwinder drops the result of the task if it is done, or else it cancels
the task. -/
theorem abort_task_step {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} (hR : RunBase env tys B ann s)
    (hfl : s.flow = .cont) (hU : UnwI env tys B ann s) {fs Y : List SFrame} {k : Nat}
    {more : List Val} {af : After} {p : Bool}
    (hfr : s.frames = .unwind fs (.task k :: more) af p [] :: Y) (hp : p = false → NoPend s fs)
    (hk : ResT s k) :
    Safe (step env) s fun _ s' => RunInv env tys B ann s' ∧ s'.cur = s.cur := by
  let s1 : State := { s with frames := .unwind fs more af true [] :: Y }
  have hR1 : RunInv env tys B ann s1 :=
    runInv_tail (P := []) (ab' := more) hR hfl hU hfr (fun _ h => List.mem_cons_of_mem _ h) (.inl rfl)
  have hU1 : UnwI env tys B ann s1 :=
    hU.tail (P := []) (ab' := more) hfr (fun _ h => List.mem_cons_of_mem _ h) (.inl rfl)
  obtain ⟨⟨hlt, x, hx, hxs⟩, -⟩ := hk
  have hcc : s1.cur ≠ k := Nat.ne_of_lt hlt
  have hx1 : s1.tasks[k]? = some x := hx
  have e : StateT.run (ExceptT.run (step env)) s =
      StateT.run (ExceptT.run (runOnAbort env (.task k))) s1 := by
    rw [run_step_pre env s _ _ _ p _ hfr hp]
    unfold unwindStep
    simp only [run_bind, run_get, Bool.not_true, Bool.false_eq_true, ↓reduceIte, run_modify]
    rfl
  refine (safe_congr2 _ _ s s1 _ e).mpr ?_
  have hd : StateT.run (ExceptT.run (isDone k)) s1 = (.ok (x.st == .done), s1) := by
    unfold isDone; simp only [run_bind, run_get, hx1, run_pure, Option.map_some, Option.getD_some]
  by_cases hdn : x.st = .done
  · -- The task is done: its result goes.
    obtain ⟨s2, h2, hC⟩ := run_doneResults env [k] s1 fun c hc => by
      cases List.mem_singleton.mp hc
      obtain ⟨x0, hx0, hok0, -⟩ := hR.task k (lt_of_getElem? hx) (Ne.symm hcc)
      rw [hx] at hx0; cases hx0
      refine ⟨x, hx, fun v e => ?_⟩
      rcases hok0.2.2.2.2 with h | h | h | ⟨⟨m, h⟩ | h, -⟩
      · exact absurd h hxs
      · rw [h] at e; cases e
      · exact h.2 v e
      · rw [h] at e; cases e
      · rw [h] at e; cases e
    have hR2 := runInv_clr hR1.toRunBase hfl hU1 hC fun c hc => by
      cases List.mem_singleton.mp hc
      exact ⟨Ne.symm hcc, x, hx, hxs, hdn⟩
    have hf2 : s2.frames = .unwind fs more af true [] :: Y := by rw [hC.rest]
    have e : StateT.run (ExceptT.run (runOnAbort env (.task k))) s1 = (.ok (), s2) := by
      unfold runOnAbort
      simp only [run_bind, hd, hdn, show (TState.done == TState.done) = true from rfl, ↓reduceIte, h2]
      unfold addToUnwind
      simp only [run_bind, run_get, hf2, run_modify, List.nil_append, List.append_nil]
      rw [← hf2]
    unfold Safe
    rw [e]
    exact ⟨hR2, by rw [hC.rest]⟩
  · -- The task is not done: a cancel.
    have hQ : QCore env tys B ann s1 (· ≠ s1.cur) :=
      ⟨hR1.cur, hR1.sims, hR1.qsize, hR1.task, hR1.q, hR1.tm⟩
    obtain ⟨s2, h2, hQ2, hC⟩ := cancel_core hQ k (Ne.symm hcc) x hx1 ⟨hU.abort, hxs⟩
    have hR2 := runInv_canc hR1.toRunBase hfl hU1 hQ2 hC (by simpa using hcc)
    have e : StateT.run (ExceptT.run (runOnAbort env (.task k))) s1 = (.ok (), s2) := by
      have hb : (x.st == TState.done) = false := by
        cases h : x.st <;> first | rfl | exact absurd h hdn
      unfold runOnAbort
      simp only [run_bind, hd, hb, Bool.false_eq_true, ↓reduceIte, h2]
    unfold Safe
    rw [e]
    exact ⟨hR2, by rw [hC.rest]⟩

/-- The unwinding on top has a child to wait for, or its next frame is the mark of a scope,
or the next value of its abort list is a task handle (`¬ NoWait`): the task waits, or the
mark goes with the results of the children, or the task of the handle gets a cancel. -/
theorem kids_step {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} (hR : RunBase env tys B ann s)
    (hfl : s.flow = .cont) (hU : UnwI env tys B ann s) (hnw : ¬ NoWait s) :
    Safe (step env) s fun _ s' => (RunInv env tys B ann s' ∧ s'.cur = s.cur) ∨
      (SchedN env tys B ann s' ∧ s'.flow = .block) := by
  obtain ⟨_, _, W, hA, hFU⟩ := hU.unw
  obtain ⟨fs, ab, af, p, Y, hfr, hn⟩ : ∃ fs ab af p Y, s.frames = .unwind fs ab af p [] :: Y ∧
      ¬ ((p = false → NoPend s fs) ∧ (ab = [] → ∀ sid more, fs ≠ .scope sid :: more) ∧
        ∀ k more, ab ≠ .task k :: more) := by
    refine Classical.byContradiction fun h => hnw fun fs ab af p Y hfr => ?_
    exact Classical.byContradiction fun h' => h ⟨fs, ab, af, p, Y, hfr, h'⟩
  have hW : (∀ w ∈ fs, w ∈ W) ∧ (p = true ∨ ab = []) ∧ AbVs env s ab := by
    rcases hA with ⟨fs1, ab1, af1, p1, Y1, R, hf, -, habv, hp, rfl⟩ | ⟨g, fs1, af1, Y1, R, hf, -⟩
    · rw [hfr] at hf
      simp only [List.cons.injEq, SFrame.unwind.injEq] at hf
      obtain ⟨⟨rfl, rfl, -, rfl, -⟩, -⟩ := hf
      exact ⟨fun w hw => List.mem_append_left _ hw, hp, habv⟩
    · rw [hfr] at hf; cases hf
  have hcode : ∀ w ∈ fs, CodeOrHandle s w := fun w hw =>
    (hFU.each w (hW.1 w hw)).imp (fun ⟨f, h, _⟩ => ⟨f, h⟩) id
  have hdn : ∀ (ts : List Nat) (s : State), ∀ k ∈ ts.filter (fun c => !DoneB s c), k ∈ ts ∧ DoneB s k = false :=
    fun ts s k hk => by simpa using List.mem_filter.mp hk
  by_cases hp : p = false → NoPend s fs
  rotate_left
  · -- The task waits for children.
    obtain ⟨rfl, hnp⟩ := Classical.not_imp.mp hp
    obtain ⟨out, h1, h2, -⟩ := run_childrenIn fs s hcode hFU.nf (hR.templ.toD hR.sep.templO)
    let ks := out.filter fun c => !DoneB s c
    have hne : ks ≠ [] := fun e => hnp ⟨out, h1, by rw [run_notDone]; exact congrArg (fun x => (Except.ok x, s)) e⟩
    have e : StateT.run (ExceptT.run (step env)) s = StateT.run (ExceptT.run (waitChildren ks)) s := by
      unfold step
      simp only [run_bind, run_get, hfr]
      unfold unwindStep
      simp only [run_bind, run_get, hfr, Bool.not_false, ↓reduceIte, h1, run_notDone]
      rw [show (!(out.filter fun c => !DoneB s c).isEmpty) = true by
        cases h : out.filter fun c => !DoneB s c with
        | nil => exact absurd h hne
        | cons _ _ => rfl]
      simp only [↓reduceIte, run_bind, run_pure]
      generalize StateT.run (ExceptT.run (waitChildren _)) s = r
      rcases r with ⟨_ | _, _⟩ <;> rfl
    refine (safe_congr _ _ s _ e).mpr ?_
    exact safe_mono _ s _ _ (wait_children hR hU ⟨_, _, _, _, _, _, hfr⟩ ks hne fun k hk =>
      ⟨h2 k (hdn _ _ k hk).1, (hdn _ _ k hk).2⟩) fun _ _ h => .inr h
  by_cases htk : ∃ k more, ab = .task k :: more
  · -- The next value of the abort list is a task handle.
    obtain ⟨k, more, rfl⟩ := htk
    rcases hW.2.2 _ (List.mem_cons_self ..) with ⟨_, _, _, _, h, -⟩ | ⟨k', h, hk⟩
    · cases h
    · cases h
      exact safe_mono _ s _ _ (abort_task_step hR hfl hU hfr hp hk) fun _ _ h => .inl h
  -- The next frame is the mark of a scope.
  obtain ⟨rfl, sid, more, rfl⟩ : ab = [] ∧ ∃ sid more, fs = .scope sid :: more := by
    refine Classical.byContradiction fun h => hn ⟨hp, fun hab sid more hfs => h ⟨hab, sid, more, hfs⟩,
      fun k more e => htk ⟨k, more, e⟩⟩
  obtain ⟨sc, hsc, how⟩ : ∃ sc, s.scopes[sid]? = some sc ∧ sc.owner = s.cur := by
    rcases hcode _ (List.mem_cons_self ..) with ⟨f, h⟩ | ⟨i, c, o, h⟩ | ⟨j, r', h, -⟩ | ⟨id, th, h⟩ |
      ⟨si, h, -⟩ | ⟨sid', sc, h, hsc, how⟩ <;> cases h
    exact ⟨sc, hsc, how⟩
  let s1 : State := { s with frames := .unwind more [] af true [] :: Y }
  have hR1 : RunInv env tys B ann s1 := runInv_tail (P := [.scope sid]) (ab' := []) hR hfl hU hfr
  have hU1 : UnwI env tys B ann s1 := hU.tail (P := [.scope sid]) (ab' := []) hfr
  refine (safe_congr2 _ _ s s1 _ (run_unwindStep_frame env s _ more af p Y hfr hp)).mpr ?_
  have hsc1 : s1.scopes[sid]? = some sc := hsc
  by_cases hne : (sc.children.filter fun c => !DoneB s1 c) = []
  rotate_left
  · -- A child is not done: the mark goes back, and the task waits.
    let s2 : State := { s with frames := .unwind (.scope sid :: more) [] af false [] :: Y }
    have hR2 : RunInv env tys B ann s2 := runInv_tail (P := []) (ab' := []) hR hfl hU hfr
    have hU2 : UnwI env tys B ann s2 := hU.tail (P := []) (ab' := []) hfr
    have hne' : (!(sc.children.filter fun c => !DoneB s1 c).isEmpty) = true := by
      cases h : sc.children.filter fun c => !DoneB s1 c with
      | nil => exact absurd h hne
      | cons _ _ => rfl
    have e : StateT.run (ExceptT.run (unwindFrame env (.scope sid))) s1 =
        StateT.run (ExceptT.run (waitChildren (sc.children.filter fun c => !DoneB s1 c))) s2 := by
      unfold unwindFrame
      simp only [run_bind, run_get, run_notDone, hsc1, Option.map_some, Option.getD_some, hne', ↓reduceIte]
      rfl
    refine (safe_congr2 _ _ s1 s2 _ e).mpr ?_
    exact safe_mono _ s2 _ _ (wait_children hR2.toRunBase hU2 ⟨_, _, _, _, _, _, rfl⟩ _ hne
      fun k hk => ⟨⟨sid, sc, hsc, how, (hdn _ _ k hk).1⟩, (hdn _ _ k hk).2⟩) fun _ _ h => .inr h
  · -- All children are done: their results go with the mark.
    have hall : ∀ c ∈ sc.children, c ≠ s1.cur ∧ ∃ x : Weft.Sem.Task, s1.tasks[c]? = some x ∧
        x.scope ≠ none ∧ x.st = .done := by
      intro c hc
      obtain ⟨x, hx, hxs⟩ := (hR.held.kids sid sc hsc).2 c hc
      have hd : DoneB s1 c = true := by
        have := List.filter_eq_nil_iff.mp hne c hc
        simpa using this
      refine ⟨Nat.ne_of_gt (how ▸ (hR.scopes sid sc hsc).2 c hc), x, hx, hxs, ?_⟩
      unfold DoneB at hd
      rw [show s1.tasks[c]? = some x from hx] at hd
      simp only [Option.map_some, Option.getD_some] at hd
      revert hd
      cases x.st <;> first | (intro; rfl) | (intro h; cases h)
    obtain ⟨s2, h2, hC⟩ := run_doneResults env sc.children s1 fun c hc => by
      obtain ⟨hcc, x, hx, hxs, hxd⟩ := hall c hc
      obtain ⟨x0, hx0, hok0, -⟩ := hR.task c (lt_of_getElem? hx) hcc
      rw [show s.tasks[c]? = some x from hx] at hx0; cases hx0
      refine ⟨x, hx, fun v e => ?_⟩
      rcases hok0.2.2.2.2 with h | h | h | ⟨⟨m, h⟩ | h, -⟩
      · exact absurd h hxs
      · rw [h] at e; cases e
      · exact h.2 v e
      · rw [h] at e; cases e
      · rw [h] at e; cases e
    have hR2 := runInv_clr hR1.toRunBase hfl hU1 hC hall
    have hf2 : s2.frames = .unwind more [] af true [] :: Y := by rw [hC.rest]
    have e : StateT.run (ExceptT.run (unwindFrame env (.scope sid))) s1 = (.ok (), s2) := by
      unfold unwindFrame
      simp only [run_bind, run_get, run_notDone, hsc1, Option.map_some, Option.getD_some, hne,
        List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte, h2]
      unfold addToUnwind
      simp only [run_bind, run_get, hf2, run_modify, List.nil_append]
      rw [← hf2]
    unfold Safe
    rw [e]
    exact .inl ⟨hR2, by rw [hC.rest]⟩

/-- A stack of the fragment has `NoWait`, or it is an unwinding with no fresh continuation:
an unwinding with a fresh continuation has no scope in its frames (`UnwTF`). -/
theorem noWait_or {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} (h : StackInv env tys B ann s)
    (hTd : TemplDrop env s) :
    NoWait s ∨ UnwI env tys B ann s := by
  rcases h with ⟨⟨f, ws, bd, hf, -⟩, -⟩ | hf | h | h | h | h | h | h
  · exact .inl fun _ _ _ _ _ e => by rw [hf] at e; cases e
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hf, -⟩ := hf
    exact .inl fun _ _ _ _ _ e => by rw [hf] at e; cases e
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr (.inl h)))
  · exact .inr (.inr (.inr (.inr h)))
  · obtain ⟨X, W1, rest, h, pre, k, r, hf, hk, -, hnk, hnw, hnc, hX, hv⟩ := h
    refine .inl fun fs ab af p Y e => ?_
    rw [hf] at e
    simp only [List.cons.injEq, SFrame.unwind.injEq] at e
    obtain ⟨⟨rfl, rfl, -, rfl, -⟩, -⟩ := e
    rcases hX with ⟨rfl, rfl⟩ | ⟨G, rfl, -⟩
    · exact ⟨(fun e => by cases e), (fun _ _ _ e => by cases e), (fun _ _ e => by cases e)⟩
    · exact ⟨fun _ => noPend_of_nil (childrenIn_fresh hk (vOf_framesU hv) hTd hnk hnw hnc),
        (fun _ _ _ e => by cases e), (fun _ _ e => by cases e)⟩
  · obtain ⟨_, _, _, _, _, _, hf, -⟩ := h
    exact .inl fun _ _ _ _ _ e => by rw [hf] at e; cases e

/-- The state in the loop of a quantum of task `c`: the task runs, or the quantum ended
with a `sleep` or with the end of the task. -/
def QState (env : Env) (tys : Tys) (B : BodyId → Prop) (ann : BodyId → CellAnn × CellAnn)
    (c : Nat) (s : State) : Prop :=
  (RunInv env tys B ann s ∧ s.cur = c) ∨
    (SchedN env tys B ann s ∧ (s.flow = .block ∨ s.flow = .done))

theorem quantumRoundN (env : Env) (tys : Tys) (B : BodyId → Prop)
    (ann : BodyId → CellAnn × CellAnn) (hP : ProgFrag env tys B ann) (fuel c : Nat) (s : State)
    (h : QState env tys B ann c s) :
    Safe (quantumRound env c fuel) s fun r s' =>
      (r = true → SchedN env tys B ann s') ∧ (r = false → QState env tys B ann c s') := by
  rcases h with ⟨hR, hc⟩ | ⟨hS, hfl | hfl⟩
  rotate_left
  · unfold quantumRound
    simp only [Safe, run_bind, run_get, hfl, run_pure]
    exact ⟨fun _ => hS, fun e => by cases e⟩
  · unfold quantumRound
    simp only [Safe, run_bind, run_get, hfl, run_pure]
    exact ⟨fun _ => hS, fun e => by cases e⟩
  subst hc
  obtain ⟨t, ht, hok, hsus, hwk, hst⟩ := hR.run
  have hS := hR.stk
  obtain hfl | hpre := hR.fl
  · -- A step.
    have e : StateT.run (ExceptT.run (quantumRound env s.cur fuel)) s =
        StateT.run (ExceptT.run (if s.steps ≥ fuel then (throw Stop.fuel : M Bool) else
          (modify (tick) >>= fun _ => step env >>= fun _ => (pure false : M Bool)))) s := by
      unfold quantumRound
      simp only [run_bind, run_get, hfl]
      split <;> rfl
    refine (safe_congr _ _ s _ e).mpr ?_
    split
    · exact trivial
    refine safe_bind _ _ s _ (fun _ s1 => s1 = tick s)
      (safe_modify tick s (fun _ s1 => s1 = tick s) rfl) ?_
    rintro _ s1 rfl
    have hR1 := hR.ticked
    by_cases hsp : (StackInv0 env tys B ann (tick s) ∧ NoFresh (tick s)) ∧ AtSpawn env (tick s)
    · -- A `spawn` (M10 part 3).
      refine safe_bind _ _ _ _ _ (spawn_step env tys B ann hP (tick s) hsp.1.1 hsp.1.2 hsp.2 t ht
        hok.2.2.1.1 hR1.oth) ?_
      rintro _ s' ⟨P, G, sid, pt, so, ds, rfl, hso, hpt, ⟨⟨h0P, hcm⟩, hOS⟩, hpmP, ⟨sc, hsc, how⟩, h0n, hpmn, hown,
        hG, hlt, hna⟩
      have hnfP := hsp.1.2.keep hcm.conts
      have hownv := stackInv_own (.inl ⟨h0P, hnfP⟩)
      have hOP := Others.step' hR1.oth hOS.1 hOS.2.1 hcm.conts.2.2
      have hnuP := stackInv0_flat h0P
      have hRP := runBase_after_step hR1.toRunBase hcm.steady hOS.1 hOP (hOP.toF' hnuP) hOS.2.2.1 hOS.2.2.2
        (OwnInvF.of_own' (own_eq hownv.1 rfl rfl rfl rfl (linsUp_of_eq rfl)
          (contsSame_of_eq rfl (taskFrames_pushT P _ rfl).symm)) hnuP) hownv.2
      have hv := hcm.steady.view
      have hscP : P.scopes = (tick s).scopes := by
        have e := hcm.1; simp only [schedView, Prod.mk.injEq] at e; exact e.2.2.2.2.2.1
      have hflP : P.flow = .cont ∨ P.flow = .preempt := by
        rcases hcm.2.1 with e | e
        · exact .inl (by rw [e]; rfl)
        · exact .inr e
      have hR' := runInv_spawn hRP hownv.2 hflP h0P hnfP hpmP (by rw [hscP]; exact hsc)
        (by rw [hv.2.1]; exact how) h0n hpmn hown hG hlt hna
        (by have e : (tick s).tasks[(tick s).cur]? = s.tasks[s.cur]? := rfl
            rw [e, ht] at hpt; cases hpt; exact hok.2.2.1.2) (hso.mono hcm.simsLe)
        hsp.2.not_noSpawn
      exact safe_pure _ _ _ ⟨(fun e => by cases e), fun _ => .inl ⟨hR', by
        rw [(spawnState_eqs P G sid pt so ds).2.2.2.2.2.2.2.1, hv.2.1]; rfl⟩⟩
    by_cases hjn : (StackInv0 env tys B ann (tick s) ∧ NoFresh (tick s)) ∧ AtJoin env (tick s)
    · -- A `join` (M10 part 3, step 3f).
      have hrf : ∀ (j : Nat) (x : Weft.Sem.Task), (tick s).cur < j → (tick s).tasks[j]? = some x →
          ResFits env tys B x := by
        intro j x hj hx
        obtain ⟨x0, hx0, hok0, -⟩ := hR1.task j (lt_of_getElem? hx) (Nat.ne_of_gt hj)
        rw [hx] at hx0; cases hx0; exact hok0.2.2.2.2
      refine safe_bind _ _ _ _ _ (join_step env tys B ann hP (tick s) hjn.1.1 hjn.1.2 hjn.2 t ht
        (fun h => (hok.2.1 h).1) hR1.scopes hR1.oth hrf) ?_
      rintro _ s' (⟨Q, tj, x, rfl, ⟨⟨h0Q, hcm⟩, hOS⟩, hpmQ, hx, hxd, hxs, hlt⟩ | hjw | hab | hab | hjf)
      rotate_right
      · -- The child failed or was cancelled (stage X4): `fail` ran.
        obtain ⟨tj, x, hx, hxd, hxs, hlt, hpm, ⟨hF, hsD⟩, hOS⟩ := hjf
        have hR2 := runInv_join hR1.toRunBase hjn.1.1 hjn.1.2 hpm (.inl rfl) hx hxd hxs
          (Nat.ne_of_gt hlt)
        have hsd := hsD.steady
        have hR' := run_after_step hR2.toRunBase rfl
          (hF.elim (fun h => .inr (.inl h)) (fun h => .inr (.inr (.inl h)))) hsd
          (others_ok hR2.oth hOS hsd).1 (others_ok hR2.oth hOS hsd).2.1
          (others_ok hR2.oth hOS hsd).2.2.1 (others_ok hR2.oth hOS hsd).2.2.2 (.inl hsD.flow)
        exact safe_pure _ _ _ ⟨(fun e => by cases e), fun _ => .inl ⟨hR', hsd.view.2.1⟩⟩
      rotate_right
      · -- An expired timeout fires (U5b).
        have hsd := hab.1.2.steady
        have hR' := run_after_step hR1.toRunBase rfl (.ofT hab.1.1) hsd
          (others_ok hR1.oth hab.2 hsd).1 (others_ok hR1.oth hab.2 hsd).2.1
          (others_ok hR1.oth hab.2 hsd).2.2.1 (others_ok hR1.oth hab.2 hsd).2.2.2 (.inl hab.1.2.flow)
        exact safe_pure _ _ _ ⟨(fun e => by cases e), fun _ => .inl ⟨hR', hsd.view.2.1⟩⟩
      rotate_right
      · -- A cancelled task aborts (U4a).
        have hsd := hab.1.2.steady
        have hR' := run_after_step hR1.toRunBase rfl (.inr (.inr (.inl hab.1.1))) hsd
          (others_ok hR1.oth hab.2 hsd).1 (others_ok hR1.oth hab.2 hsd).2.1
          (others_ok hR1.oth hab.2 hsd).2.2.1 (others_ok hR1.oth hab.2 hsd).2.2.2 (.inl hab.1.2.2)
        exact safe_pure _ _ _ ⟨(fun e => by cases e), fun _ => .inl ⟨hR', hsd.view.2.1⟩⟩
      · have hnfQ := hjn.1.2.keep hcm.conts
        have hownv := stackInv_own (.inl ⟨h0Q, hnfQ⟩)
        have hOQ := Others.step' hR1.oth hOS.1 hOS.2.1 hcm.conts.2.2
        have hnuQ := stackInv0_flat h0Q
        have hRQ := runBase_after_step hR1.toRunBase hcm.steady hOS.1 hOQ (hOQ.toF' hnuQ) hOS.2.2.1 hOS.2.2.2
          (OwnInvF.of_own' hownv.1 hnuQ) hownv.2
        have hv := hcm.steady.view
        have hflQ : Q.flow = .cont ∨ Q.flow = .preempt := by
          rcases hcm.2.1 with e | e
          · exact .inl (by rw [e]; rfl)
          · exact .inr e
        have hR' := runInv_join hRQ h0Q hnfQ hpmQ hflQ (x := x) (by
            have e := hcm.1
            simp only [schedView, Prod.mk.injEq] at e
            rw [e.1]; exact hx) hxd hxs
          (by rw [hv.2.1]; exact Nat.ne_of_gt hlt)
        exact safe_pure _ _ _ ⟨(fun e => by cases e), fun _ => .inl ⟨hR', by
          show Q.cur = s.cur; rw [hv.2.1]; rfl⟩⟩
      · obtain ⟨hS2, hfl2⟩ := sched_after_jwait hR1 hjw
        exact safe_pure _ _ _ ⟨(fun e => by cases e), fun _ => .inr ⟨hS2, .inl hfl2⟩⟩
    by_cases hkw : NoWait (tick s)
    rotate_left
    · -- An unwinding waits for the children of its scopes, or a scope goes (stage X).
      have hU := (noWait_or (s := tick s) (stackInv_congr hS rfl rfl rfl rfl)
        (hR1.templ.toD hR1.sep.templO)).resolve_left hkw
      refine safe_bind _ _ _ _ _ (kids_step hR1.toRunBase rfl hU hkw) ?_
      rintro _ s' (⟨hR', hcur⟩ | ⟨hS2, hfl2⟩)
      · exact safe_pure _ _ _ ⟨(fun e => by cases e), fun _ => .inl ⟨hR', hcur⟩⟩
      · exact safe_pure _ _ _ ⟨(fun e => by cases e), fun _ => .inr ⟨hS2, .inl hfl2⟩⟩
    by_cases hfe : ∃ m pre, (tick s).frames = [.unwind [] [] (.finish (.failed m)) pre []] ∧ t.scope ≠ none
    · -- A child of a scope failed (stage X4): this step changes other tasks.
      obtain ⟨m, pre, hfr, hsc⟩ := hfe
      refine safe_bind _ _ _ _ _ (fail_end hR1 hfr ht hsc) ?_
      rintro _ s' ⟨hS2, hfl2⟩
      exact safe_pure _ _ _ ⟨(fun e => by cases e), fun _ => .inr ⟨hS2, .inr hfl2⟩⟩
    refine safe_bind _ _ _ _ _ (task_step env tys B ann hP (tick s) (stackInv_congr hS rfl rfl rfl rfl) t ht
      hok.1 hok.2.2.1.2 hok.2.2.2.1 hok.2.1 hR1.scopes hkw
      hR1.noBlocked hR1.oth hR1.templ hR1.sep.templO
      (fun h => h.2.elim (fun a => hsp ⟨h.1, a⟩) (fun a => hjn ⟨h.1, a⟩))
      fun m pre hfr => Classical.byContradiction fun hsc => hfe ⟨m, pre, hfr, hsc⟩) ?_
    rintro _ s' (⟨⟨hS', hsd⟩, ⟨hOK, hO', hbg, hmf⟩, hpf⟩ | ⟨hE, hK⟩ | hsl)
    · have hR' := run_after_stepG hR1.toRunBase rfl hS' hsd hOK hO' hbg hbg.2.2.2.2.2.2.1 hbg.2.2.2.2.2.2.2.2 hmf
        (by
          rcases hpf with e | h | h | h
          · exact .inl e
          · exact .inr (.inl h)
          · exact .inr (.inr (.inl h.2))
          · exact .inr (.inr (.inr (.inr h))))
      have hcur : s'.cur = s.cur := by
        exact hsd.view.2.1
      exact safe_pure _ _ _ ⟨(fun e => by cases e), fun _ => .inl ⟨hR', hcur⟩⟩
    · obtain ⟨hS2, hfl2⟩ := sched_after_end hR1 hE hK
      exact safe_pure _ _ _ ⟨(fun e => by cases e), fun _ => .inr ⟨hS2, .inr hfl2⟩⟩
    · rcases hsl with hsl | hwd
      · obtain ⟨hS2, hfl2⟩ := sched_after_sleep hR1 hsl
        exact safe_pure _ _ _ ⟨(fun e => by cases e), fun _ => .inr ⟨hS2, .inl hfl2⟩⟩
      · rcases hwd with hwd | ⟨-, ⟨h0', hnf', hta⟩, hOS⟩ | ⟨-, ⟨h0', hnf', hsa⟩, hOS⟩
        · obtain ⟨hS2, hfl2⟩ := sched_after_wait hR1 hwd
          exact safe_pure _ _ _ ⟨(fun e => by cases e), fun _ => .inr ⟨hS2, .inl hfl2⟩⟩
        rotate_right
        · -- A call of `sim.run` adds a simulation (stage S).
          have hv := hsa.vstep
          have hO' := Others.step' hR1.oth hOS.1 hOS.2.1 (hv.tasks.taskFrames hv.cur hOS.2.2.1.templ)
          have hR' := run_after_vstep hR1.toRunBase rfl (.inl ⟨h0', hnf'⟩) hv hOS.1 hO' hOS.2.2.1
            (hR1.templ.keep hOS.2.2.1 hOS.1) (.of_eq hOS.2.2.1.templ) hOS.2.2.2 (.inl (hv.flow.resolve_right fun e => by
              obtain ⟨W, -, -, hW, -, -, -, -, hfl, -, -⟩ := hsa
              rw [hfl, hW.2.1] at e; cases e))
          exact safe_pure _ _ _ ⟨(fun e => by cases e), fun _ => .inl ⟨hR', hv.cur⟩⟩
        · -- A call of `with_timeout` adds a timer (U5d).
          have hv := hta.vstep
          have hO' := Others.step' hR1.oth hOS.1 hOS.2.1 (hv.tasks.taskFrames hv.cur hOS.2.2.1.templ)
          have hR' := run_after_vstep hR1.toRunBase rfl (.inl ⟨h0', hnf'⟩) hv hOS.1 hO' hOS.2.2.1
            (hR1.templ.keep hOS.2.2.1 hOS.1) (.of_eq hOS.2.2.1.templ) hOS.2.2.2 (.inl (hv.flow.resolve_right fun e => by
              obtain ⟨W, ms, hW, -, -, -, -, hfl, -, -⟩ := hta
              rw [hfl, hW.2.1] at e; cases e))
          exact safe_pure _ _ _ ⟨(fun e => by cases e), fun _ => .inl ⟨hR', hv.cur⟩⟩
  · -- A preempt: the task goes back to its run queue.
    have hfl : s.flow = .preempt := by
      rcases hpre with ⟨e, -⟩ | ⟨e, -⟩ <;> exact e
    let S1 : State := { s with tasks := s.tasks.modify s.cur readyTask, flow := .preempt }
    have hsim : ∀ si, simIn (StackOf S1 s.cur) = some si → si < s.sims.size := by
      rw [stackOf_cur]
      intro si hs
      rcases hpre with ⟨-, h0, hnf, -⟩ | ⟨-, hU⟩
      · exact simIn_lt (stack_flat (s := s) (.inl ⟨h0, hnf⟩)) (stackInv0_simB (s := s) h0) hs
      · obtain ⟨_, _, hU⟩ := hU.unw
        exact simIn_lt (unwInvR_simB (s := s) hU).1 (unwInvR_simB (s := s) hU).2 hs
    have ht1 : S1.tasks[s.cur]? = some (readyTask t) := by
      simp [S1, Array.getElem?_modify, ht]
    have hk1 : ∀ si, enqKey S1 s.cur (readyTask t) = some si → si < S1.sims.size := by
      intro si e
      unfold enqKey at e
      cases hc : simIn (StackOf S1 s.cur) with
      | some x => rw [hc] at e; cases e; exact hsim _ hc
      | none =>
        rw [hc] at e
        simp only [Option.orElse, readyTask] at e
        exact hok.2.2.1.1 si e
    have hb : (t.st == TState.running) = true := by rw [hst]; rfl
    have eq : S1 = { s with tasks := s.tasks.modify s.cur readyTask } := by
      simp only [S1, ← hfl]
    unfold quantumRound taskOf setTask
    simp only [Safe, run_bind, run_get, hfl, ht, run_pure, hb, ↓reduceIte, run_modify]
    have e := run_enqueueS S1 s.cur (readyTask t) ht1 hk1
    simp only [S1] at e
    unfold readyTask at e
    rw [e]
    refine ⟨fun _ => ?_, fun e => by cases e⟩
    have hk2 : ∀ si, enqKey { s with tasks := s.tasks.modify s.cur readyTask } s.cur (readyTask t) =
        some si → si < s.sims.size := fun si e => hk1 si (by simpa [enqKey, StackOf, S1] using e)
    have hsp := sched_preempt s hR t ht hok hwk hst (hpre.imp (fun h => h.2) fun h => h.2) hk2
    rw [← eq] at hsp
    exact hsp

/-! ## The start of a quantum and the rounds of the scheduler -/

theorem quantumLoopN (env : Env) (tys : Tys) (B : BodyId → Prop)
    (ann : BodyId → CellAnn × CellAnn) (hP : ProgFrag env tys B ann) (fuel c : Nat) (s : State)
    (h : QState env tys B ann c s) :
    Safe (quantumLoop env c fuel) s fun _ s' => SchedN env tys B ann s' := by
  unfold quantumLoop
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  refine safe_bind _ _ s _ _ (safe_forIn_loop _ _
    (fun b s => b.1 = none ∧ QState env tys B ann c s)
    (fun b s => b.1 = some () ∧ SchedN env tys B ann s) _ s ⟨rfl, h⟩ ?_) ?_
  · intro x _ b s hI
    refine safe_bind _ _ s _ _ (quantumRoundN env tys B ann hP fuel c s hI.2) ?_
    rintro r s1 ⟨h1, h2⟩
    cases r
    · exact safe_pure _ _ _ ⟨rfl, h2 rfl⟩
    · exact safe_pure _ _ _ ⟨rfl, h1 rfl⟩
  · rintro ⟨r, ⟨⟩⟩ s1 (⟨hr, -⟩ | ⟨hr, hq⟩)
    · simp only at hr; subst hr; exact trivial
    · simp only at hr; subst hr; exact safe_pure _ _ _ hq

section
variable (S : State) (j : Nat)
theorem tv_queues : (TaskView S j).queues = S.queues := by unfold TaskView; split <;> rfl
theorem tv_timers : (TaskView S j).timers = S.timers := by unfold TaskView; split <;> rfl
end

theorem tv_self {s : State} {j : Nat} (h : s.cur = j) : TaskView s j = s := by
  simp [TaskView, h]

/-- `switchTo j` gives the view of task `j`. -/
theorem run_switchTo_view (s : State) (j : Nat) :
    StateT.run (ExceptT.run (switchTo j)) s = (.ok (), TaskView s j) := by
  by_cases e : j = s.cur
  · unfold switchTo
    simp only [run_bind, run_get, e, beq_self_eq_true, ↓reduceIte, run_pure]
    simp [TaskView]
  · rw [run_switchTo s j e]; simp [TaskView, e]

/-- The state after the pick of task `c`: `c` left its run queue. -/
structure Popped (S P : State) (c : Nat) : Prop where
  seq : SchedEq S P
  tasks : P.tasks = S.tasks
  timers : P.timers = S.timers
  sims : SimsOk P.sims
  expired : P.expired = S.expired
  qsize : P.queues.size = S.queues.size
  perm : (qAll S).Perm (c :: qAll P)
  scopes : P.scopes = S.scopes

/-- A state with new task records of the same frames. -/
theorem seq_tasks (s : State) (a : Array Weft.Sem.Task)
    (hf : ∀ k : Nat, (a[k]?).map (fun x : Weft.Sem.Task => x.frames) =
      (s.tasks[k]?).map (fun x : Weft.Sem.Task => x.frames))
    (hsz : a.size = s.tasks.size) (q : Nat) (fl : Flow)
    (hs : ∀ k : Nat, (a[k]?).map (fun x : Weft.Sem.Task => x.scope) =
      (s.tasks[k]?).map (fun x : Weft.Sem.Task => x.scope)) :
    SchedEq s { s with quantumUsed := q, flow := fl, tasks := a } :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hsz, stackOf_tasks rfl rfl hf, rfl,
    .inl (rootOf_tasks rfl hf), hs, rfl,
      (by first | rfl | (simp [P]; done) | (simp; done))⟩

/-- The scheduler facts at the start of a quantum of task `c`. -/
theorem runBase_start {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {S P X : State} {c : Nat}
    (hS : SchedN env tys B ann S) (hp : Popped S P c) (e : SchedEq (TaskView P c) X)
    (hq : X.queues = P.queues) (htm : X.timers = P.timers) (hsm : X.sims = P.sims)
    (_hex : X.expired = P.expired) (hsc : X.scopes = P.scopes)
    (hoth : ∀ j, j ≠ c → X.tasks[j]? = (TaskView P c).tasks[j]?)
    (t : Weft.Sem.Task) (ht : X.tasks[c]? = some t) (hok : TaskOkN env tys B S.sims.size t)
    (hsus : t.suspended = false) (hwk : t.wake = none) (hst : t.st = .running)
    (hws : ∀ t0 : Weft.Sem.Task, S.tasks[c]? = some t0 → t.waitSeq = t0.waitSeq ∧ t0.st ≠ .blocked) :
    RunBase env tys B ann X ∧ (NoFresh X ∨ FreshSl env tys B ann X) := by
  have hcX : X.cur = c := e.cur.trans (tv_cur P c)
  have hsz : X.tasks.size = S.tasks.size := by rw [e.size, tv_size, hp.tasks]
  have hPc : P.cur < P.tasks.size := by rw [hp.tasks, hp.seq.cur]; exact hS.cur
  have hstk : ∀ k, StackOf X k = StackOf S k := fun k =>
    (e.stk k).trans ((stackOf_view hPc c k).trans (hp.seq.stk k))
  have hrec : ∀ j, j ≠ c → ∀ t0, S.tasks[j]? = some t0 →
      ∃ t', X.tasks[j]? = some t' ∧ RecEq t0 t' := by
    intro j hj t0 h0
    rw [hoth j hj]; exact tv_rec P c j t0 (by rw [hp.tasks]; exact h0)
  have hrec' : ∀ j, j ≠ c → ∀ t', X.tasks[j]? = some t' →
      ∃ t0, S.tasks[j]? = some t0 ∧ RecEq t0 t' := by
    intro j hj t' h'
    have hl : j < S.tasks.size := hsz ▸ lt_of_getElem? h'
    obtain ⟨t'', h'', hr⟩ := hrec j hj _ (Array.getElem?_eq_getElem hl)
    rw [h'] at h''; cases h''
    exact ⟨_, Array.getElem?_eq_getElem hl, hr⟩
  have hcl : X.cur < X.tasks.size := by rw [hcX]; exact lt_of_getElem? ht
  have hnX : S.nextId ≤ X.nextId := Nat.le_of_eq (by rw [e.nextId, tv_nextId, hp.seq.nextId])
  have hnfX : NoFresh X ∨ FreshSl env tys B ann X := by
    rcases hS.nf with hnf | hfs
    · exact .inl fun k r hk =>
        hnf k r (by rw [← hp.seq.conts, ← tv_conts P c, ← e.conts]; exact hk)
    · have hc0 : c = P.cur := by
        have h1 : c < 1 := by rw [← hfs.1, ← hsz]; exact lt_of_getElem? ht
        have h2 : P.cur < 1 := by rw [← hfs.1, ← hp.tasks]; exact hPc
        omega
      rw [tv_self hc0.symm] at e
      exact nf_seq (.inr hfs) (hp.seq.trans e)
  have hTX : TemplsOk env tys B ann X := by
    have ec : X.conts = S.conts := e.conts.trans ((tv_conts P c).trans hp.seq.conts)
    have eh : X.heap = S.heap := by rw [e.heap, tv_heap, hp.seq.heap]
    have ek : X.kept = S.kept := by rw [e.kept, tv_kept, hp.seq.kept]
    refine ⟨by rw [templRs_of_conts ec]; exact hS.templ.1.congr eh,
      by rw [templFrames_of_conts ec]; exact hS.templ.2.1,
      by rw [templFrames_of_conts ec]; exact hS.templ.2.2.1,
      hS.templ.2.2.2.keep (.of_conts ec) (fun _ _ _ _ a _ => ⟨keeps_of_eq (by rw [eh]), by rw [ek]⟩)
        hnX⟩
  have htmX : templFrames X = templFrames S :=
    templFrames_of_conts (e.conts.trans ((tv_conts P c).trans hp.seq.conts))
  have hsep : Sep X ∧ Others X := by
    rcases hnfX with hnf | hfs
    · have h := sep_of hS.sep (SchedN.lt hS) hstk (by rw [e.heap, tv_heap, hp.seq.heap]) hnX
        hnf.frames htmX
      exact ⟨h, h.others hnf.frames⟩
    · have hc0 : X.cur = 0 := by
        have h1 : X.cur < 1 := by rw [← hfs.1]; exact hcl
        omega
      have hsX : Sep X := ⟨fun j k hjk w hw w' hw' => hS.sep.1 j k hjk w (hstk j ▸ hw) w' (hstk k ▸ hw'),
        fun j hj w hw l a ha => ?_, hS.sep.2.2.1.of_same hstk hnX ?_ ?_,
        hS.sep.2.2.2.of_same hstk htmX (by unfold contFrames; rw [e.conts, tv_conts, hp.seq.conts])
          (by rw [e.heap, tv_heap, hp.seq.heap])⟩
      · exact ⟨hsX, hsX.others_one (taskFrames_size_one hfs.1 hc0)⟩
      · have hj1 : X.tasks[j]? = none := Array.getElem?_eq_none (by rw [hfs.1]; omega)
        have : StackOf X j = [] := by simp [StackOf, hj, hj1]
        rw [this] at hw; cases hw
      · unfold contFrames; rw [e.conts, tv_conts, hp.seq.conts]
      · have h1 : S.cur < 1 := by rw [← hfs.1, hsz]; exact hS.cur
        omega
  have hqa : qAll X = qAll P := qAll_congr hq (by rw [hsm])
  have hnd := List.nodup_cons.mp (hp.perm.nodup_iff.mp hS.q.nodup)
  have hcrun : ∀ t', X.tasks[c]? = some t' → t'.st = .running := by
    intro t' h'; rw [ht] at h'; cases h'; exact hst
  refine ⟨⟨hcl, hsm ▸ hp.sims,
    by rw [hq, hp.qsize]; exact hS.qsize, hsep.1, hsep.2, hTX,
    fun j hj hjc => ?_, ⟨fun x hx => ?_, hqa ▸ hnd.2, fun j t' hj hr => ?_⟩,
    ?_, fun x sc e => hS.scopes x sc (hp.scopes ▸ hsc ▸ e), ?_,
    fun hn => hsz.trans (hS.one hn), t, by rw [hcX]; exact ht,
    hok.mono (by rw [hsm]; exact Nat.le_of_eq hp.seq.simsz.symm), hsus,
    hwk, hst⟩, hnfX⟩
  rotate_left 3
  · refine TmInv.mono hS.tm (htm.trans hp.timers) (fun k t' hk => ?_) fun k t0 hk => ?_
    · by_cases hkc : k = c
      · subst hkc; rw [ht] at hk; cases hk
        obtain ⟨t0, h0⟩ : ∃ t0, S.tasks[k]? = some t0 :=
          ⟨_, Array.getElem?_eq_getElem (by have := hcl; rw [hcX] at this; rw [← hsz]; exact this)⟩
        obtain ⟨e1, e2⟩ := hws t0 h0
        exact ⟨t0, h0, .inr (.inl ⟨e1, e2, fun e => by rw [hst] at e; cases e⟩)⟩
      · obtain ⟨t0, h0, hre⟩ := hrec' k hkc t' hk
        exact ⟨t0, h0, .inl ⟨hre.waitSeq, hre.st, hre.wait⟩⟩
    · by_cases hkc : k = c
      · subst hkc; exact ⟨t, ht⟩
      · obtain ⟨t', h', -⟩ := hrec k hkc t0 hk
        exact ⟨t', h'⟩
  · refine WaitHeld.mono hS.held (fun x sc e => ⟨sc, by rw [hsc, hp.scopes]; exact e, rfl, rfl⟩)
      (fun i t' _ hi hb hwt hw5 => ?_) (fun j t0 hj => ?_)
      fun h => (h.seq hp.seq).keep (.inl hsc) fun k => (e.tsc k).trans (tv_scope P c k)
    · by_cases hic : i = c
      · subst hic; rw [hcrun t' hi] at hb; cases hb
      · obtain ⟨t0, h0, hre⟩ := hrec' i hic t' hi
        exact ⟨t0, h0, hre.st.symm.trans hb, hre.wait.symm.trans hwt⟩
    · by_cases hjc : j = c
      · subst hjc; exact ⟨t, ht, fun e => by rw [hst] at e; cases e⟩
      · obtain ⟨t', h', hre⟩ := hrec j hjc t0 hj
        exact ⟨t', h', fun e => hre.st.symm.trans e⟩
  · have hjc' : j ≠ c := hcX ▸ hjc
    exact taskInv_rec (hS.task j (hsz ▸ hj))
      (viewEq (by rw [e.heap, tv_heap, hp.seq.heap]) (by rw [e.kept, tv_kept, hp.seq.kept])
        (by rw [e.capture, tv_capture, hp.seq.capture]) (by rw [e.lins, tv_lins, hp.seq.lins])
        (by rw [e.conts, tv_conts, hp.seq.conts]) (by rw [e.nextId, tv_nextId, hp.seq.nextId])
        hsz hS.cur hcl hstk (by rw [hsc, hp.scopes])
        (fun k => by rw [e.tsc, tv_scope, hp.seq.tsc]) (by rw [e.expired, tv_expired, hp.expired])
        (by rw [e.simsz, tv_sims, hp.seq.simsz]) j
        (fun e => absurd e hjc))
      (hrec j hjc')
  · have hx' : x ∈ qAll P := hqa ▸ hx
    have hxc : x ≠ c := fun h => hnd.1 (h ▸ hx')
    obtain ⟨t0, h0, hr0⟩ := hS.q.ready x (hp.perm.mem_iff.mpr (List.mem_cons_of_mem _ hx'))
    obtain ⟨t', h', hr⟩ := hrec x hxc t0 h0
    exact ⟨t', h', hr.st.trans hr0⟩
  · by_cases hjc : j = c
    · subst hjc; rw [hcrun t' hj] at hr; cases hr
    · obtain ⟨t0, h0, hre⟩ := hrec' j hjc t' hj
      have hm := hp.perm.mem_iff.mp (hS.q.cover j t0 h0 (hre.st.symm.trans hr))
      rw [hqa]
      rcases List.mem_cons.mp hm with h | h
      · exact absurd h hjc
      · exact h


/-- The state at the start of a quantum of task `c`, with new fields of its record. -/
def startSt (V : State) (c : Nat) (g : Weft.Sem.Task → Weft.Sem.Task) : State :=
  { V with quantumUsed := 0, flow := .cont, tasks := V.tasks.modify c g }

theorem seq_startSt (V : State) (c : Nat) (g : Weft.Sem.Task → Weft.Sem.Task)
    (hg : ∀ x, (g x).frames = x.frames) (hs : ∀ x, (g x).scope = x.scope := by intro; rfl) :
    SchedEq V (startSt V c g) :=
  seq_tasks V _ (tf_modify _ _ _ hg) (by simp) 0 .cont (ts_modify _ _ _ hs)

/-- `OwnInvF` of the view of a task. -/
theorem ownF_view {S : State} (h : OwnInvF S) (hc : S.cur < S.tasks.size) (j : Nat) :
    OwnInvF (TaskView S j) := by
  by_cases e : j = S.cur
  · have hv : TaskView S j = S := by simp [TaskView, e]
    rw [hv]; exact h
  · have hv : TaskView S j = swState S j := by simp [TaskView, e]
    rw [hv]; exact own_sw e hc h

/-- The start of a quantum of task `c`, which is not suspended: the state `X` of the
task that runs. -/
theorem start_run {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {S P : State} {c : Nat} {tc : Weft.Sem.Task}
    (hS : SchedN env tys B ann S) (hp : Popped S P c) (hc : S.tasks[c]? = some tc)
    (hrd : tc.st = .ready) (hok : TaskOkN env tys B S.sims.size tc) (hs : tc.suspended = false)
    (hw : tc.wake = none) :
    ∃ X, RunBase env tys B ann X ∧ (NoFresh X ∨ FreshSl env tys B ann X) ∧
      SchedEq (TaskView S c) X ∧ X.cur = c ∧
      X.flow = .cont ∧ ∀ Q : Unit → State → Prop, Q () X → Safe (startQuantum env c) P Q := by
  obtain ⟨tv, htv, hre⟩ := tv_rec P c c tc (by rw [hp.tasks]; exact hc)
  have eSV : SchedEq (TaskView S c) (TaskView P c) := hp.seq.view hS.cur c
  have hok' : TaskOkN env tys B S.sims.size tv := hok.rec_eq hre
  have hw' : tv.wake = none := hre.wake.trans hw
  have hs' : tv.suspended = false := hre.suspended.trans hs
  let V := TaskView P c
  let X2 : State := startSt V c fun x => { x with st := .running }
  have e : SchedEq V X2 := seq_startSt V c _ fun _ => rfl
  have hXc : X2.tasks[c]? = some { tv with st := .running } := by
    simp [X2, V, startSt, Array.getElem?_modify, htv]
  obtain ⟨hB, hnf⟩ := runBase_start hS hp e (tv_queues P c) (tv_timers P c) (tv_sims P c)
    (tv_expired P c) (tv_scopes P c)
    (fun j hj => by simp [X2, V, startSt, Array.getElem?_modify, Ne.symm hj]) _ hXc hok' hs'
    hw' rfl (fun t0 h0 => by rw [hc] at h0; cases h0; exact ⟨hre.waitSeq, fun e => by rw [hrd] at e; cases e⟩)
  refine ⟨X2, hB, hnf, eSV.trans e, tv_cur P c, rfl, fun Q hQ => ?_⟩
  unfold startQuantum taskOf setTask
  simp only [Safe, run_bind, run_switchTo_view, run_modify, run_get, Array.getElem?_modify,
    htv, ↓reduceIte, run_pure, Option.map_some, hs', Bool.false_eq_true]
  exact hQ

/-- The start of a quantum of task `c`, which is suspended: in the state `X` the machine
looks for an interrupt, and then gives the wake value to the stack. -/
theorem start_sus {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {S P : State} {c : Nat} {tc : Weft.Sem.Task}
    (hS : SchedN env tys B ann S) (hp : Popped S P c) (hc : S.tasks[c]? = some tc)
    (hrd : tc.st = .ready) (hok : TaskOkN env tys B S.sims.size tc) (hs : tc.suspended = true) :
    ∃ X tx, RunBase env tys B ann X ∧ (NoFresh X ∨ FreshSl env tys B ann X) ∧
      SchedEq (TaskView S c) X ∧ X.cur = c ∧
      X.flow = .cont ∧ X.tasks[X.cur]? = some tx ∧ tx.cancel = tc.cancel ∧
      ∀ Q : Unit → State → Prop,
        Safe (checkInterrupt >>= fun b => if (!b) = true then
          (match tc.wake with
            | some v => deliver env v
            | none => pure ()) else pure ()) X Q → Safe (startQuantum env c) P Q := by
  obtain ⟨tv, htv, hre⟩ := tv_rec P c c tc (by rw [hp.tasks]; exact hc)
  have eSV : SchedEq (TaskView S c) (TaskView P c) := hp.seq.view hS.cur c
  have hok' : TaskOkN env tys B S.sims.size tv := hok.rec_eq hre
  have hs' : tv.suspended = true := hre.suspended.trans hs
  let V := TaskView P c
  let X2 : State := startSt V c fun x => { x with st := .running }
  let X3 : State := { X2 with tasks := X2.tasks.modify c fun x =>
    { x with suspended := false, wake := none } }
  have e3 : SchedEq V X3 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    by simp [X3, X2, startSt], stackOf_tasks rfl rfl (fun k => by
      simp only [X3, X2, startSt]
      simp [tf_modify]), rfl, .inl (rootOf_tasks rfl fun k => by
      simp only [X3, X2, startSt]
      simp [tf_modify]), fun k => by
      simp only [X3, X2, startSt]
      simp [ts_modify], rfl,
    (by first | rfl | (simp [P]; done) | (simp; done))⟩
  have hXc : X3.tasks[c]? = some { tv with st := .running, suspended := false, wake := none } := by
    simp [X3, X2, V, startSt, htv, Array.getElem?_modify]
  obtain ⟨hB, hnf⟩ := runBase_start hS hp e3 (tv_queues P c) (tv_timers P c) (tv_sims P c)
    (tv_expired P c) (tv_scopes P c)
    (fun j hj => by simp [X3, X2, V, startSt, Array.getElem?_modify, Ne.symm hj]) _ hXc hok'
    rfl rfl rfl (fun t0 h0 => by rw [hc] at h0; cases h0; exact ⟨hre.waitSeq, fun e => by rw [hrd] at e; cases e⟩)
  have hcur : X3.cur = c := tv_cur P c
  refine ⟨X3, { tv with st := .running, suspended := false, wake := none }, hB, hnf, eSV.trans e3, hcur, rfl, by rw [hcur]; exact hXc, hre.cancel,
    fun Q hQ => ?_⟩
  unfold startQuantum taskOf setTask
  unfold Safe at hQ ⊢
  simp only [run_bind, run_switchTo_view, run_modify, run_get, Array.getElem?_modify,
    htv, ↓reduceIte, run_pure, Option.map_some, hs', hre.wake] at hQ ⊢
  rcases hq : StateT.run (ExceptT.run checkInterrupt) X3 with ⟨r, X5⟩
  rw [hq] at hQ
  erw [hq]
  rcases r with a | b
  · exact hQ
  · cases b <;> cases hwv : tc.wake <;> simp only [hwv] at hQ ⊢ <;> exact hQ

theorem takeWhile_live : ∀ {fs : List SFrame}, (∀ w ∈ fs, isUnwind w = false) →
    fs.takeWhile (fun w => !isUnwind w) = fs
  | [], _ => rfl
  | x :: xs, h => by
    rw [List.takeWhile_cons]
    simp only [h x (List.mem_cons_self ..), Bool.not_false, ↓reduceIte]
    rw [takeWhile_live fun w hw => h w (List.mem_cons_of_mem _ hw)]

/-- `checkInterrupt` at the start of a quantum: no interrupt, a timeout that expired, or
the abort of a cancelled task (stage X). -/
theorem safe_checkInterruptN (s : State) (t : Weft.Sem.Task) (ht : s.tasks[s.cur]? = some t)
    (hc : AllCode (s.frames.takeWhile (fun w => !isUnwind w))) :
    Safe checkInterrupt s fun r s' =>
      (r = false ∧ s' = s ∧ (NoLate s ∧ ¬ LiveFail s) ∧ (t.cancel = true → ∃ w ∈ s.frames, isUnwind w = true)) ∨
      (r = true ∧ IntFire s s') ∨
      (r = true ∧ t.cancel = true ∧ (∀ w ∈ s.frames, isUnwind w = false) ∧
        s' = abortedState s .cancelled) := by
  by_cases h : t.cancel = true → s.frames.any isUnwind = true
  · refine safe_mono _ _ _ _ (safe_checkInterruptL s t ht h hc) ?_
    rintro r s' (⟨h1, h2, h3⟩ | h1)
    · exact .inl ⟨h1, h2, h3, fun e => List.any_eq_true.mp (h e)⟩
    · exact .inr (.inl h1)
  · obtain ⟨hcn, hnu⟩ := Classical.not_imp.mp h
    have hnu' : ∀ w ∈ s.frames, isUnwind w = false := fun w hw => by
      cases e : isUnwind w
      · rfl
      · exact absurd (List.any_eq_true.mpr ⟨w, hw, e⟩) hnu
    have htw : s.frames.takeWhile (fun w => !isUnwind w) = s.frames :=
      takeWhile_live hnu'
    rw [htw] at hc
    unfold Safe
    rw [run_checkInterrupt_cancel s t ht hcn hc]
    exact .inr (.inr ⟨rfl, hcn, hnu', rfl⟩)

theorem startQuantumN (env : Env) (tys : Tys) (B : BodyId → Prop)
    (ann : BodyId → CellAnn × CellAnn) (hP : ProgFrag env tys B ann) (S P : State) (c : Nat)
    (hS : SchedN env tys B ann S) (hp : Popped S P c) :
    Safe (startQuantum env c) P fun _ s' => QState env tys B ann c s' := by
  obtain ⟨tc, hc, hrd⟩ := hS.q.ready c (hp.perm.mem_iff.mpr (List.mem_cons_self ..))
  obtain ⟨t1, ht1, hok, hst⟩ := hS.task c (lt_of_getElem? hc)
  rw [hc] at ht1; cases ht1
  -- The start of an unwinding at the start of the quantum.
  have hunw : ∀ {X X5 : State}, RunBase env tys B ann X → X.flow = .cont → X.cur = c →
      ((StackInv env tys B ann X5 ∧ StillD X X5) ∧ OthersStep X X5) → QState env tys B ann c X5 := by
    intro X X5 hB hfl hcur hab
    have hsd := hab.1.2.steady
    have hR' := run_after_step hB hfl hab.1.1 hsd
      (others_ok hB.oth hab.2 hsd).1 (others_ok hB.oth hab.2 hsd).2.1
      (others_ok hB.oth hab.2 hsd).2.2.1 (others_ok hB.oth hab.2 hsd).2.2.2 (.inl hab.1.2.flow)
    exact .inl ⟨hR', hsd.view.2.1.trans hcur⟩
  rcases hst with ⟨-, h3, h4, -⟩ | ⟨-, h2, h3, h4⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨-, h2, h3, h4⟩ |
    ⟨h1, -⟩
  rotate_left 2
  · rw [hrd] at h1; cases h1
  · rw [hrd] at h1; cases h1
  · rw [hrd] at h1; cases h1
  · -- A ready task in an unwinding: a preempt stopped it, or the tasks that the unwinding
    -- waits for are done.
    have hI : ∀ {X : State}, RunBase env tys B ann X → (NoFresh X ∨ FreshSl env tys B ann X) → SchedEq (TaskView S c) X →
        X.cur = c → X.flow = .cont → QState env tys B ann c X := by
      intro X hB hnf0 eT hcur hfl
      have hnf : NoFresh X := hnf0.resolve_right fun h => not_unwS_sleepF (unwS_seq h3 eT) h.2
      have hown : OwnInvF X := eT.ownF (ownF_view hS.own hS.cur c)
      have hks : X.kept.size ≤ X.heap.size := by
        rw [eT.kept, eT.heap, tv_kept, tv_heap]; exact hS.ksz
      exact .inl ⟨⟨hB, ((unwS_seq h3 eT).toI hown hnf (hB.sep.othersF hnf.frames) hks).stk,
        .inl hfl⟩, hcur⟩
    cases hs' : tc.suspended
    · obtain ⟨X, hB, hnf, eT, hcur, hfl, hsafe⟩ := start_run hS hp hc hrd hok hs' h2
      exact hsafe _ (hI hB hnf eT hcur hfl)
    · obtain ⟨X, tx, hB, hnf, eT, hcur, hfl, htx, -, hsafe⟩ := start_sus hS hp hc hrd hok hs'
      obtain ⟨W, ab, af, p, k, r, hfr⟩ := h4 hs'
      refine hsafe _ (safe_bind _ _ _ _ _ (safe_checkInterrupt_unw X tx htx W ab af p k r
        (eT.frames.trans hfr)) ?_)
      rintro b _ rfl
      rw [h2]
      cases b <;> exact hI hB hnf eT hcur hfl
  · rw [hrd] at h1; cases h1
  · -- A ready task.
    cases hs' : tc.suspended
    · obtain ⟨X, hB, hnf0, eT, hcur, hfl, hsafe⟩ := start_run hS hp hc hrd hok hs' h3
      have h0 := stackInv0_seq h4 eT
      have hnf : NoFresh X := hnf0.resolve_right fun h => not_stackInv0_sleepF h0 h.2
      exact hsafe _ (.inl ⟨⟨hB, .inl ⟨h0, hnf⟩, .inl hfl⟩, hcur⟩)
    · -- A new task, or a task that waited: it is suspended, and no value waits.
      obtain ⟨X, tx, hB, hnf0, eT, hcur, hfl, htx, htc, hsafe⟩ := start_sus hS hp hc hrd hok hs'
      have h0 := stackInv0_seq h4 eT
      have hnf : NoFresh X := hnf0.resolve_right fun h => not_stackInv0_sleepF h0 h.2
      refine hsafe _ (safe_bind _ _ _ _ _ (safe_checkInterruptN X tx htx
        (live_shape (stack_code (.inl ⟨h0, hnf⟩)))) ?_)
      rintro b X5 (⟨rfl, rfl, -⟩ | ⟨rfl, hL⟩ | ⟨rfl, hcn, hnu, rfl⟩)
      · simp only [Bool.not_false, ↓reduceIte, h3]
        exact .inl ⟨⟨hB, .inl ⟨h0, hnf⟩, .inl hfl⟩, hcur⟩
      · -- An expired timeout fires at the start of the quantum (U5b.2c).
        have hab := late_inv0 hP h0 hnf hB.oth hB.scopes hL
        exact hunw hB hfl hcur ⟨⟨.ofT hab.1.1, hab.1.2⟩, hab.2⟩
      · -- The task is cancelled (stage X).
        have hab := abort_inv0 hP (hok.2.1 (htc ▸ hcn)).1 h0 hnf hB.oth .cancelled hnu
        exact hunw hB hfl hcur ⟨⟨.inr (.inr (.inl hab.1.1)), hab.1.2.d⟩, hab.2⟩
  · -- A task that its timer woke.
    obtain ⟨X, tx, hB, hnf0, eT, hcur, hfl, htx, htc, hsafe⟩ := start_sus hS hp hc hrd hok h2
    have hSA : SleepAny0 env tys B ann X := h4.seq eT
    -- The sleeper has a fresh continuation (U5g.7 part 2), or none.
    have hcase : (SleepInv0 env tys B ann X ∧ NoFresh X) ∨ SleepF env tys B ann X := by
      rcases hnf0 with hn | hfs
      · exact .inl ⟨hSA.resolve_right fun h => h.not_noFresh hn, hn⟩
      · exact .inr hfs.2
    refine hsafe _ (safe_bind _ _ _ _ _ (safe_checkInterruptN X tx htx
      (live_shape hSA.code)) ?_)
    rintro b X5 (⟨rfl, rfl, hnl, hcu⟩ | ⟨rfl, hL⟩ | ⟨rfl, hcn, hnu, rfl⟩) <;>
      rcases hcase with ⟨hS3, hnf⟩ | hS3
    rotate_left
    · -- No interrupt: the clause frame goes on.
      rcases h3 with (hw' | ⟨-, x, hx, hm⟩) | ⟨-, hcn, hnu⟩ | ⟨-, hlf⟩
      rotate_right
      · exact (hnl.2 (hlf.keep eT.frames eT.cur fun x sc e _ => eT.scopes ▸ e)).elim
      rotate_left
      · exact (noLate_live hnl.1 (by rw [eT.expired]; exact hx) (by rw [eT.frames]; exact hm)).elim
      · obtain ⟨w, hw, hu⟩ := hcu (htc.trans hcn)
        rw [eT.frames] at hw
        rw [hnu w hw] at hu; cases hu
      simp only [Bool.not_false, ↓reduceIte, hw']
      refine safe_mono _ _ _ _ (sleep_wakeF env tys B ann hP X5 hS3 hB.oth) ?_
      rintro _ s' ⟨⟨⟨hF, hc⟩, hOS⟩, -, hfl'⟩
      have hR := run_after_step hB hfl (.inr (.inl hF)) hc.steady hOS.1
        (others_ok hB.oth hOS hc.steady).2.1 hOS.2.2.1 hOS.2.2.2 (.inl hfl')
      exact .inl ⟨hR, hc.steady.view.2.1.trans hcur⟩
    · -- An expired timeout fires at the start of the quantum (U5b.2c): the wake value
      -- does not go to the stack.
      have hab := late_sleep hP hS3 hnf hB.oth hB.scopes hL
      exact hunw hB hfl hcur ⟨⟨.ofT hab.1.1, hab.1.2⟩, hab.2⟩
    · -- The timeout fires in a clause whose continuation is fresh: the clause frame unwinds.
      have hab := late_sleepF hP hS3 hB.oth (hL.late_noSpawn hB.scopes hS3.noSpawn)
      exact hunw hB hfl hcur ⟨⟨.inr (.inr (.inr (.inr (.inr (.inr hab.1.1))))), hab.1.2⟩, hab.2⟩
    · -- The task is cancelled (stage X).
      have hab := abort_sleep hP (hok.2.1 (htc ▸ hcn)).1 hS3 hnf hB.oth .cancelled hnu
      exact hunw hB hfl hcur ⟨⟨.inr (.inr (.inl hab.1.1)), hab.1.2.d⟩, hab.2⟩
    · -- A program with no `spawn` has no child, so no task has a cancel.
      exact ((hok.2.1 (htc ▸ hcn)).2 (hok.scope_none hS3.noSpawn)).elim
    rcases h3 with (hw' | ⟨-, x, hx, hm⟩) | ⟨-, hcn, hnu⟩ | ⟨-, hlf⟩
    rotate_right
    · -- The failure of a child woke the task: the unwinding up to the scope starts.
      exact (hnl.2 (hlf.keep eT.frames eT.cur fun x sc e _ => eT.scopes ▸ e)).elim
    rotate_left
    · -- A timeout woke the task: a mark of its stack has an expired id, so it fires.
      exact (noLate_live hnl.1 (by rw [eT.expired]; exact hx) (by rw [eT.frames]; exact hm)).elim
    · -- A cancel woke the task: the cancel aborts it.
      obtain ⟨w, hw, hu⟩ := hcu (htc.trans hcn)
      rw [eT.frames] at hw
      rw [hnu w hw] at hu; cases hu
    simp only [Bool.not_false, ↓reduceIte, hw']
    refine safe_mono _ _ _ _ (sleep_wake env tys B ann hP X5 ⟨hS3, hnf⟩ hB.oth) ?_
    rintro _ s' ⟨⟨⟨⟨h0, hnf'⟩, hc⟩, hOS⟩, hpm⟩
    have hR := run_after_step hB hfl (.inl ⟨h0, hnf'⟩) hc.steady hOS.1
      (others_ok hB.oth hOS hc.steady).2.1 hOS.2.2.1 hOS.2.2.2 (.inr (.inl ⟨h0, hnf', hpm⟩))
    exact .inl ⟨hR, hc.steady.view.2.1.trans hcur⟩

theorem runQuantumN (env : Env) (tys : Tys) (B : BodyId → Prop)
    (ann : BodyId → CellAnn × CellAnn) (hP : ProgFrag env tys B ann) (fuel : Nat) (S P : State)
    (c : Nat) (hS : SchedN env tys B ann S) (hp : Popped S P c) :
    Safe (runQuantum env c fuel) P fun _ s' => SchedN env tys B ann s' := by
  unfold runQuantum
  exact safe_bind _ _ P _ _ (startQuantumN env tys B ann hP S P c hS hp)
    fun _ s1 h1 => quantumLoopN env tys B ann hP fuel c s1 h1

/-- No deadlock between two rounds: while task 0 is not done, a run queue has a task or
a timer can wake a task. -/
theorem SchedN.live {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} (hS : SchedN env tys B ann s)
    (t : Weft.Sem.Task) (ht : s.tasks[0]? = some t) (hd : t.st ≠ .done)
    (hc : candidates s.queues = [])
    (hcs : ∀ (si : Nat) (sm : SimSt), s.sims[si]? = some sm → candidates sm.queues = [])
    (htm : s.timers = []) : False := by
  have hq : ∀ x ∈ qAll s, False := fun x hx => by
    rcases mem_qAll.mp hx with ⟨w, q, hq, hx⟩ | ⟨si, sm, w, q, hsm, hq, hx⟩
    · exact candidates_ne s.queues w q hq x hx hc
    · exact candidates_ne sm.queues w q hq x hx (hcs si sm hsm)
  -- The task of the largest number that is not done: it does not wait for a scope, since
  -- the children of a scope have larger numbers than its owner.
  have key : ∀ (n j : Nat) (t : Weft.Sem.Task), s.tasks.size - j ≤ n → s.tasks[j]? = some t →
      t.st ≠ .done → False := by
    intro n
    induction n with
    | zero =>
      intro j t hn ht _
      have := lt_of_getElem? ht; omega
    | succ n ih =>
      intro j t hn ht hd
      obtain ⟨t1, ht1, -, hst⟩ := hS.task j (lt_of_getElem? ht)
      rw [ht] at ht1; cases ht1
      rcases hst with ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, h2, -⟩ | ⟨h1, -⟩ | ⟨h1, ⟨sid, h2⟩ | ⟨jn, h2⟩, -⟩ | ⟨h1, -⟩ |
        ⟨h1, ⟨ks, h2⟩, -⟩
      rotate_right
      · -- An unwinding waits for a task with a larger number.
        obtain ⟨jn, -, hlt, tj, htj, hnd⟩ := hS.held.children j t ks ht h1 h2
        have hcs : jn < s.tasks.size := lt_of_getElem? htj
        exact ih jn tj (by omega) htj hnd
      · exact hq j (hS.q.cover j t ht h1)
      · exact hq j (hS.q.cover j t ht h1)
      · obtain ⟨k, hk⟩ := hS.tm.cover j t ht h1 h2
        rw [htm] at hk; cases hk
      · exact hd h1
      · obtain ⟨sc, hsc, how, hnd⟩ := hS.held.scope j t sid ht h1 h2
        obtain ⟨c, hcm, tc, htc, hcd⟩ : ∃ c ∈ sc.children, ∃ tc : Weft.Sem.Task,
            s.tasks[c]? = some tc ∧ tc.st ≠ .done :=
          Classical.byContradiction fun hne => hnd fun c hcm tc htc =>
            Classical.byContradiction fun hst => hne ⟨c, hcm, tc, htc, hst⟩
        have hlt : sc.owner < c := (hS.scopes sid sc hsc).2 c hcm
        have hcs : c < s.tasks.size := lt_of_getElem? htc
        exact ih c tc (by omega) htc hcd
      · -- A task that waits for a `join` waits for a task with a larger number.
        obtain ⟨hlt, tj, htj, hnd⟩ := hS.held.join j t jn ht h1 h2
        have hcs : jn < s.tasks.size := lt_of_getElem? htj
        exact ih jn tj (by omega) htj hnd
      · exact hq j (hS.q.cover j t ht h1)
  exact key s.tasks.size 0 t (by omega) ht hd

theorem schedRoundN (env : Env) (tys : Tys) (B : BodyId → Prop)
    (ann : BodyId → CellAnn × CellAnn) (hP : ProgFrag env tys B ann) (fuel : Nat) (S : State)
    (hS : SchedN env tys B ann S) :
    Safe (schedRound env fuel) S fun _ s' => SchedN env tys B ann s' := by
  have h0 : 0 < S.tasks.size := Nat.lt_of_le_of_lt (Nat.zero_le _) hS.cur
  obtain ⟨t0, ht0⟩ : ∃ t0, S.tasks[0]? = some t0 := ⟨_, Array.getElem?_eq_getElem h0⟩
  unfold schedRound
  refine safe_bind _ _ S _ (fun b s => s = S ∧ (b = false → t0.st ≠ .done)) ?_ ?_
  · unfold isDone
    simp only [Safe, run_bind, run_get, run_pure, ht0, Option.map_some, Option.getD_some]
    exact ⟨trivial, fun h e => by rw [e] at h; cases h⟩
  rintro b s1 ⟨hs1, hb⟩
  rw [hs1]
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    refine safe_bind _ _ S _ _ (pick_safe S) ?_
    rintro r s2 (⟨hr0, hc, hcs, hs2⟩ | ⟨w, t, q, hr0, hq, r1, hs2⟩ |
      ⟨si, sm, w, t, q, hr0, hsm, hq, r1, r2, hs2⟩) <;> subst hr0 <;> rw [hs2]
    · have hsr : SusRd S := fun k t hk hr => by
        rcases mem_qAll.mp (hS.q.cover k t hk hr) with ⟨w, q, hq, hx⟩ | ⟨si, sm, w, q, hsm, hq, hx⟩
        · exact (candidates_ne S.queues w q hq k hx hc).elim
        · exact (candidates_ne sm.queues w q hq k hx (hcs si sm hsm)).elim
      refine safe_bind _ _ S _ _ (sched_advance S hS hsr) ?_
      rintro r s3 ⟨h3, hr⟩
      cases r
      · exact (hS.live t0 ht0 (hb rfl) hc hcs (hr rfl)).elim
      · exact safe_pure _ _ _ h3
    · dsimp only
      let P : State := { S with sched := r1, queues := S.queues.modify w List.tail }
      refine safe_bind _ _ _ _ (fun _ s => s = P) (safe_modify _ _ _ rfl) ?_
      rintro _ s3 hs3
      rw [hs3]
      refine safe_bind _ _ _ _ _ (runQuantumN env tys B ann hP fuel S P t hS ?_)
        fun _ s4 h4 => safe_pure _ _ _ h4
      refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, rfl, .inl rfl, fun _ => rfl, rfl,
      (by first | rfl | (simp [P]; done) | (simp; done))⟩, rfl, rfl, hS.sims, rfl,
        by simp [P], ?_, rfl⟩
      unfold qAll
      simp only [P, Array.toList_modify]
      exact (perm_modify_tail t q S.queues.toList w (by rw [Array.getElem?_toList]; exact hq)).append_right _
    · dsimp only
      let P : State := { S with sched := r1, sims := ((S.sims.set! si { sm with sched := r2 }).modify si
        (fun sm => { sm with queues := sm.queues.modify w List.tail })) }
      refine safe_bind _ _ _ _ (fun _ s => s = P) (safe_modify _ _ _ rfl) ?_
      rintro _ s3 hs3
      rw [hs3]
      refine safe_bind _ _ _ _ _ (runQuantumN env tys B ann hP fuel S P t hS ?_)
        fun _ s4 h4 => safe_pure _ _ _ h4
      have hpos : 0 < sm.queues.size := hS.sims sm (Array.mem_of_getElem? hsm)
      refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, rfl, .inl rfl, fun _ => rfl, rfl,
      (by first | rfl | (simp [P]; done) | (simp; done))⟩, rfl, rfl,
        by simp only [P]; rw [pick_sims_eq]; exact simsOk_set hS.sims si _ (by simpa using hpos), rfl,
        rfl, ?_, rfl⟩
      unfold qAll
      exact (List.Perm.append_left _ (simQ_pick S.sims si sm w t q r2 hsm hq)).trans List.perm_middle
  · exact safe_pure _ _ _ hS

/-- The run of the scheduler keeps `SchedN`. -/
theorem runAllN (env : Env) (tys : Tys) (B : BodyId → Prop)
    (ann : BodyId → CellAnn × CellAnn) (hP : ProgFrag env tys B ann) (fuel : Nat) (s : State)
    (h : SchedN env tys B ann s) :
    Safe (runAll env fuel) s fun _ s' => SchedN env tys B ann s' := by
  unfold runAll
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  refine safe_bind _ _ s _ _ (safe_forIn_loop _ _
    (fun b s => b.1 = none ∧ SchedN env tys B ann s)
    (fun b s => b.1 = some () ∧ SchedN env tys B ann s) _ s ⟨rfl, h⟩ ?_) ?_
  · intro x _ b s hI
    refine safe_bind _ _ s _ _ (schedRoundN env tys B ann hP fuel s hI.2) ?_
    rintro r s1 h1
    cases r
    · exact safe_pure _ _ _ ⟨rfl, h1⟩
    · exact safe_pure _ _ _ ⟨rfl, h1⟩
  · rintro ⟨r, ⟨⟩⟩ s1 (⟨hr, -⟩ | ⟨hr, hq⟩)
    · simp only at hr; subst hr; exact trivial
    · simp only at hr; subst hr; exact safe_pure _ _ _ hq

/-- `enqueue 0` of the root task, the only task, gives `SchedN`. -/
theorem sched_start (env : Env) (tys : Tys) (B : BodyId → Prop)
    (ann : BodyId → CellAnn × CellAnn) (S : State) (t : Weft.Sem.Task)
    (ht : S.tasks = #[t]) (hok : TaskOk t) (hst : t.st = .ready) (hc : S.cur = 0) (hsims : S.sims = #[]) (hQ : QEmpty S)
    (hqs : 0 < S.queues.size) (htm : S.timers = []) (hsco : ScopesOk env tys B S)
    (htm0 : ∀ x, ¬ TmIn x S.frames) (h0 : StackInv0 env tys B ann S) (hnf : NoFresh S) (hpm : PreMoveS env tys S)
    (hnu : ∀ w ∈ S.frames, isUnwind w = false) (hte : templFrames S = [])
    (hnsc : ∀ (x : Nat) (sc : Weft.Sem.ScopeRec), S.scopes[x]? ≠ some sc) :
    Safe (enqueue 0) S fun _ s' => SchedN env tys B ann s' := by
  have ht0 : S.tasks[0]? = some t := by simp [ht]
  have hsim : simIn (StackOf S 0) = none := by
    rw [← hc, stackOf_cur]
    exact simIn_shape (stack_code (.inl ⟨h0, hnf⟩)) (stackInv0_noSim (by rw [hsims]; rfl) h0)
  unfold Safe
  rw [run_enqueue S 0 t ht0 hok.2.2.2.1.1 hsim]
  show SchedN env tys B ann (enqG S 0 t)
  have e := enqState_seq S 0 t
  have hown := stackInv_own (.inl ⟨h0, hnf⟩ : StackInv env tys B ann S)
  have hemp : ∀ j, j ≠ 0 → StackOf S j = [] := by
    intro j hj
    rw [stackOf_ne (hc ▸ hj), ht]
    rcases j with _ | j
    · exact absurd rfl hj
    · simp
  have hsep : Sep S := by
    refine ⟨fun j k hjk w hw w' hw' => ?_, fun j hj w hw => ?_, ?_, .of_nil hte⟩
    · by_cases hj : j = 0
      · rw [hemp k (hj ▸ Ne.symm hjk)] at hw'; cases hw'
      · rw [hemp j hj] at hw; cases hw
    · rw [hemp j (hc ▸ hj)] at hw; cases hw
    · refine markSep_none (fun j x ⟨_, hx⟩ => ?_) hnf.frames
      by_cases hj : j = 0
      · rw [hj, ← hc, stackOf_cur] at hx; exact htm0 x ⟨_, hx⟩
      · rw [hemp j hj] at hx; cases hx
  have hqa0 : qAll S = [] := List.eq_nil_iff_forall_not_mem.mpr fun x hx => by
    rcases mem_qAll.mp hx with ⟨w, q, hq, hx⟩ | ⟨si, sm, w, q, hsm, -, -⟩
    · rw [hQ w q hq] at hx; cases hx
    · rw [hsims] at hsm; simp at hsm
  have hP := qAll_enq S 0 t hqs
  rw [hqa0, List.nil_append] at hP
  let t' : Weft.Sem.Task := { t with worker := t.worker % max S.queues.size 1 }
  have hT : ∀ k, (enqG S 0 t).tasks[k]? = if k = 0 then some t' else none := by
    intro k
    rw [enqState_task, ht]
    rcases k with _ | k
    · simp [t']
    · simp
  have hsz : (enqG S 0 t).tasks.size = 1 := by rw [e.size, ht]; rfl
  have hv : TaskView (enqG S 0 t) 0 = enqG S 0 t := tv_self (e.cur.trans hc)
  have hnb : ∀ (i : Nat) (t1 : Weft.Sem.Task), (enqG S 0 t).tasks[i]? = some t1 →
      t1.st = .blocked → False := by
    intro i t1 hi hb
    rw [hT] at hi; split at hi
    · cases hi
      have e2 : TState.ready = TState.blocked := hst.symm.trans hb
      cases e2
    · cases hi
  refine ⟨by rw [hsz, e.cur, hc]; exact Nat.one_pos, by rw [show (enqG S 0 t).sims = S.sims from rfl, hsims]; exact simsOk_nil,
    by simpa [enqG] using hqs, .inl (noFresh_seq hnf e), e.sep hsep,
    TemplsOk.seq (env := env) (tys := tys) (B := B) (ann := ann) (.of_nil hte) e,
    e.ownF (stackInv_ownF (.inl ⟨h0, hnf⟩)),
    by rw [e.kept, e.heap]; exact hown.2, fun j hj => ?_,
    ⟨fun x hx => ?_, hP.nodup_iff.mpr (List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩), fun j t1 hj _ => ?_⟩,
    ⟨fun x hx => ?_, fun j t1 hj hb _ => ?_, fun k0 j seq v hm => ?_⟩, fun x sc e => hsco x sc e,
    ⟨fun i t1 _ hi hb _ => (hnb i t1 hi hb).elim, fun i t1 _ hi hb _ => (hnb i t1 hi hb).elim,
      fun i t1 _ hi hb _ => (hnb i t1 hi hb).elim, fun i t1 _ hi hb _ => (hnb i t1 hi hb).elim,
      fun x sc hx => absurd hx (hnsc x sc)⟩, fun _ => hsz⟩
  rotate_right
  · have : (enqG S 0 t).timers = [] := htm
    rw [this] at hm; cases hm
  · have hj0 : j = 0 := by rw [hsz] at hj; omega
    subst hj0
    obtain ⟨o1, o2, o3, o4, o5⟩ := hok
    refine ⟨t', by rw [hT]; rfl, ⟨(fun e => by rw [show t'.handle = t.handle from rfl, o1] at e; cases e),
      (fun e => by rw [show t'.cancel = t.cancel from rfl, o2] at e; cases e), ⟨fun si e => (by rw [show t'.sim = t.sim from rfl, o4.1] at e; cases e), o4.2⟩, .inl o5,
      .inl o5⟩, .inl ⟨hst, o3, ?_, ?_, fun _ => ?_⟩⟩
    · rw [hv]; exact stackInv0_seq h0 e
    · rw [hv]; exact hpm.frames e.frames
    · rw [hv, e.frames]; exact hnu
  · have hx0 : x = 0 := List.mem_singleton.mp (hP.mem_iff.mp hx)
    subst hx0
    exact ⟨t', by rw [hT]; rfl, hst⟩
  · have hj0 : j = 0 := by
      rw [hT] at hj; split at hj
      · assumption
      · cases hj
    subst hj0
    exact hP.mem_iff.mpr (List.mem_singleton_self 0)
  · have : (enqG S 0 t).timers = [] := htm
    rw [this] at hx; cases hx
  · rw [hT] at hj; split at hj
    · cases hj
      have e2 : TState.ready = TState.blocked := hst.symm.trans hb
      cases e2
    · cases hj

/-! ## The main theorem -/

/-- The program of a run whose `main` is a body of the fragment with no parameters has
no UB. -/
theorem mainProg_safe (env : Env) (tys : Tys) (B : BodyId → Prop)
    (ann : BodyId → CellAnn × CellAnn) (hP : ProgFrag env tys B ann) (fuel : Nat)
    (d : FnDecl) (b : BodyId) (cb : Body)
    (hmain : env.prog.fns.toList.find? (fun d => d.name == "main" && d.body.isSome) = some d)
    (hdb : d.body = some b) (hpar : d.params = #[]) (hB : B b) (he : EntryOk env b cb)
    (hlen : (parsOf cb).length = 0) (htys : env.tys = tys) (hmz : envSizeB tys cb = 0) :
    Safe (mainProg env fuel) (startState env) fun _ _ => True := by
  have hlen' : (parsOf cb).length = ([] : List Val).length := hlen
  unfold mainProg
  simp only [hmain, hdb, hpar, Array.toList_empty, pure_bind]
  refine safe_bind _ _ _ _ (fun f s1 => f = entryFrame b cb [] (argCells cb [] (startState env)) ∧
    s1 = allocState (argCells cb [] (startState env)).2 .moved) ?_ ?_
  · unfold Safe; rw [run_mkFrame' env b cb [] [] #[] _ he hlen']; exact ⟨rfl, rfl⟩
  rintro f s1 ⟨rfl, rfl⟩
  refine safe_bind _ _ _ _ (fun _ s2 => s2 = mainState b cb [] (startState env)) ?_ ?_
  · unfold Safe pushCode push enterBlock enterAt
    simp only [run_bind, run_modify]
    rw [run_top _ (entryFrame b cb [] _) ⟨_, rfl⟩]
    dsimp only
    rw [find_region_none env (entryFrame b cb [] _) _ he.reg]
    simp only [run_pure]
    rw [run_setTop _ (entryFrame b cb [] _) _ ⟨_, rfl⟩]
    rfl
  rintro _ s2 rfl
  -- The state after the push of the frame of `main`.
  let S := mainState b cb [] (startState env)
  have hv : schedView (argCells cb [] (startState env)).2 = schedView (startState env) :=
    (calm_argCells cb [] (startState env)).1
  simp only [schedView, Prod.mk.injEq] at hv
  obtain ⟨hvt, hvc, hvq, hvs, hvtm, hvsc, -, -, -⟩ := hv
  have hfr0 : (argCells cb [] (startState env)).2.frames = [] := frames_argCells _ _ _
  have hSf : S.frames = [.code (entryFrame b cb [] (argCells cb [] (startState env)))] := by
    show _ :: (argCells cb [] (startState env)).2.frames = _
    rw [hfr0]
  have hks : (startState env).kept.size ≤ (startState env).heap.size := Nat.le_refl _
  have hinv := start_inv env tys b cb [] (startState env) he hks hlen
    (own_sub (s := { startState env with frames := [] }) ⟨fun a ha => by simp [IsCell, parkFrames, contFrames, taskFrames, otherTaskFrames, templFrames, startState] at ha,
      fun a ha => by simp [IsCell, parkFrames, contFrames, taskFrames, otherTaskFrames, templFrames, startState] at ha, fun a _ ha => by simp [IsCell, parkFrames, contFrames, taskFrames, otherTaskFrames, templFrames, startState] at ha,
      fun a _ ha => by simp [IsCell, parkFrames, contFrames, taskFrames, otherTaskFrames, templFrames, startState] at ha, fun a ha => by simp [IsCell, parkFrames, contFrames, taskFrames, otherTaskFrames, templFrames, startState] at ha,
      fun a _ ha => by simp [IsCell, parkFrames, contFrames, taskFrames, otherTaskFrames, templFrames, startState] at ha, rfl, fun a _ ha => by simp [IsCell, parkFrames, contFrames, taskFrames, otherTaskFrames, templFrames, startState] at ha,
      fun a _ ha => by simp [IsCell, parkFrames, contFrames, taskFrames, otherTaskFrames, templFrames, startState] at ha,
      fun a _ _ ha => by simp [IsCell, parkFrames, contFrames, taskFrames, otherTaskFrames, templFrames, startState] at ha,
      fun a _ ha => by simp [IsCell, parkFrames, contFrames, taskFrames, otherTaskFrames, templFrames, startState] at ha,
      fun a _ ha => by simp [IsCell, parkFrames, contFrames, taskFrames, otherTaskFrames, templFrames, startState] at ha⟩ rfl rfl rfl fun a ha => by simp [startState] at ha)
  have hfrag := (frag_unique hP b cb hB he.body).1
  have hSI : StackInv0 env tys B ann S ∧ NoFresh S := by
    refine ⟨⟨_, [], cb, hSf, hB, he.body, ?_, rfl,
      ⟨(fun x hx => by
        simp only [RootOf, S, mainState, allocState] at hx; rw [hvt, hvc] at hx
        simp [startState, lastBody] at hx),
        .inl (by simp only [S, mainState, allocState]; rw [hvt, hvc]; simp [startState])⟩, ?_,
      views_entry (by simp [hmz])
      (fun j hj => absurd hj (by simp)) (fun a ha => by simp at ha)
      (fun j hj => absurd hj (by simp)), (.inr fun l c hl j hj e he => by
        have := envViews_caps _ _ _ _ hl
        subst this
        exact absurd hj (by simp)), fun p hp => by simp [entryFrame] at hp, rfl,
          topKont_of_ne (fun _ _ h => by simp at h) fun bd' hb' => by
            have e : env.prog.bodies[b]? = some cb := he.body
            change env.prog.bodies[b]? = _ at hb'
            rw [e] at hb'; cases hb'; exact he.kont⟩, ?_⟩
    rotate_right
    · exact NoFresh.keep (fun k r h => by simp [startState] at h)
        ((calm_argCells cb [] (startState env)).conts.eq_right (s' := S) rfl)
    · exact at_entry env tys cb _ _ S _ he.body he.reg htys hfrag rfl rfl he.entry
        (fun t ht => hP.envFree b cb hB he.body _ t (.inl ht))
        (fun t ht => hP.envFree b cb hB he.body _ t (.inr ht)) he.noUp hinv
    · rw [hSf]; exact List.pairwise_singleton _ _
  have hpm : PreMoveS env tys S := preMoveS_top hSf he.body
    (.inr fun j e h => by have := envFieldB_lt h; omega)
  refine safe_bind _ _ _ _ (fun _ s3 => SchedN env tys B ann s3) (sched_start env tys B ann S
    { frames := [] } hvt ⟨rfl, rfl, rfl, ⟨rfl, rfl⟩, rfl⟩ rfl hvc hvs ?_ ?_ (hvtm.trans rfl)
    (fun x sc e => by
      have e' : (startState env).scopes[x]? = some sc := by rw [← hvsc]; exact e
      simp [startState] at e')
    (fun x ⟨_, hx⟩ => by rw [hSf] at hx; simp [flatU, flatW] at hx) hSI.1 hSI.2 hpm
    (by rw [hSf]; intro w hw; rw [List.mem_singleton.mp hw]; rfl)
    (by
      have hcz : S.conts.size = 0 := by
        rw [show S.conts = (argCells cb [] (startState env)).2.conts from rfl,
          (calm_argCells cb [] (startState env)).conts.size]; rfl
      unfold templFrames; rw [Array.eq_empty_of_size_eq_zero hcz]; rfl)
    (fun x sc e => by
      have e' : (startState env).scopes[x]? = some sc := by rw [← hvsc]; exact e
      simp [startState] at e')) ?_
  · intro w q hq
    have : S.queues = Array.replicate (max env.workers 1) [] := hvq
    rw [this] at hq
    simp only [Array.getElem?_replicate] at hq
    split at hq
    · simp only [Option.some.injEq] at hq; exact hq.symm
    · cases hq
  · show 0 < (argCells cb [] (startState env)).2.queues.size
    rw [hvq]; simp only [startState, Array.size_replicate]; omega
  rintro _ s3 hq3
  refine safe_bind _ _ _ _ (fun _ s4 => SchedN env tys B ann s4)
    (runAllN env tys B ann hP fuel s3 hq3) ?_
  rintro _ s4 h4
  obtain ⟨t, ht⟩ : ∃ t, s4.tasks[0]? = some t :=
    ⟨_, Array.getElem?_eq_getElem (Nat.lt_of_le_of_lt (Nat.zero_le _) h4.cur)⟩
  unfold Safe taskOf
  simp only [run_bind, run_get, ht, run_pure]
  rcases t.result with _ | (_ | _ | _) <;> trivial

/-- The main theorem of stage M5. A run of a program whose `main` is a body of the
fragment with no parameters does not stop with UB, for each seed, number of workers and
amount of fuel. -/
theorem runMain_safe (env : Env) (tys : Tys) (B : BodyId → Prop)
    (ann : BodyId → CellAnn × CellAnn) (hP : ProgFrag env tys B ann) (fuel : Nat)
    (d : FnDecl) (b : BodyId) (cb : Body)
    (hmain : env.prog.fns.toList.find? (fun d => d.name == "main" && d.body.isSome) = some d)
    (hdb : d.body = some b) (hpar : d.params = #[]) (hB : B b) (he : EntryOk env b cb)
    (hlen : (parsOf cb).length = 0) (htys : env.tys = tys) (hmz : envSizeB tys cb = 0)
    (msg : String) :
    (runMain env fuel).stop ≠ some (.ub msg) := by
  have hs := mainProg_safe env tys B ann hP fuel d b cb hmain hdb hpar hB he hlen htys hmz
  unfold Safe at hs
  unfold runMain
  revert hs
  generalize StateT.run (ExceptT.run (mainProg env fuel)) (startState env) = r
  rcases r with ⟨e | ⟨⟩, s'⟩
  · intro hs h
    simp only [Option.some.injEq] at h
    subst h
    exact hs
  · intro _ h; cases h

end Weft.Safety
