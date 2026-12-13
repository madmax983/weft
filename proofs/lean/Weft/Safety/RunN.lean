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

theorem SchedEq.refl (s : State) : SchedEq s s :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩

theorem SchedEq.trans {s1 s2 s3 : State} (h1 : SchedEq s1 s2) (h2 : SchedEq s2 s3) :
    SchedEq s1 s3 :=
  ⟨h2.heap.trans h1.heap, h2.kept.trans h1.kept, h2.capture.trans h1.capture,
    h2.frames.trans h1.frames, h2.lins.trans h1.lins, h2.conts.trans h1.conts,
    h2.nextId.trans h1.nextId, h2.cur.trans h1.cur, h2.size.trans h1.size,
    fun j => (h2.stk j).trans (h1.stk j)⟩

theorem SchedEq.taskFrames {s s' : State} (h : SchedEq s s') : taskFrames s' = taskFrames s := by
  unfold Weft.Safety.taskFrames
  rw [h.size, h.cur]
  congr 1
  funext i
  split
  · rfl
  · rename_i hi
    have e := h.stk i
    rw [stackOf_ne (h.cur ▸ hi), stackOf_ne hi] at e
    exact e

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
theorem tv_cur : (TaskView S j).cur = j := by
  unfold TaskView; split
  · rename_i e; exact e.symm
  · rfl
theorem tv_size : (TaskView S j).tasks.size = S.tasks.size := by
  unfold TaskView; split
  · rfl
  · simp [swState, swTasks_size]
end

/-- The views of task `j` in two states with the same stacks and the same heap. -/
theorem viewEq {S S' : State} (hh : S'.heap = S.heap) (hk : S'.kept = S.kept)
    (hcp : S'.capture = S.capture) (hli : S'.lins = S.lins) (hct : S'.conts = S.conts)
    (hn : S'.nextId = S.nextId) (hsz : S'.tasks.size = S.tasks.size)
    (hc : S.cur < S.tasks.size) (hc' : S'.cur < S'.tasks.size)
    (hstk : ∀ k, StackOf S' k = StackOf S k) (j : Nat) :
    SchedEq (TaskView S j) (TaskView S' j) :=
  ⟨by rw [tv_heap, tv_heap, hh], by rw [tv_kept, tv_kept, hk], by rw [tv_capture, tv_capture, hcp],
    by rw [taskView_frames, taskView_frames, hstk], by rw [tv_lins, tv_lins, hli],
    by rw [tv_conts, tv_conts, hct], by rw [tv_nextId, tv_nextId, hn], by rw [tv_cur, tv_cur],
    by rw [tv_size, tv_size, hsz], fun k => by rw [stackOf_view hc', stackOf_view hc, hstk]⟩

theorem SchedEq.view {s s' : State} (h : SchedEq s s') (hc : s.cur < s.tasks.size) (j : Nat) :
    SchedEq (TaskView s j) (TaskView s' j) :=
  viewEq h.heap h.kept h.capture h.lins h.conts h.nextId h.size hc (by rw [h.cur, h.size]; exact hc)
    h.stk j

theorem SchedEq.own {s s' : State} (h : SchedEq s s') (ho : OwnInv s) : OwnInv s' :=
  own_eq ho h.heap h.kept h.capture h.frames (Nat.le_of_eq (by rw [h.lins])) h.contsSame

theorem SchedEq.sep {s s' : State} (h : SchedEq s s') (hs : Sep s) : Sep s' :=
  ⟨fun j k hjk w hw w' hw' => hs.1 j k hjk w (h.stackOf j ▸ hw) w' (h.stackOf k ▸ hw'),
    fun j hj w hw l a ha => by
      rw [h.heap]; exact hs.2 j (h.cur ▸ hj) w (h.stackOf j ▸ hw) l a ha⟩

theorem stackInv0_seq {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {S S' : State} (h : StackInv0 env tys B ann S)
    (e : SchedEq S S') : StackInv0 env tys B ann S' :=
  stackInv0_congr h e.heap e.kept e.capture e.frames e.lins e.contsSame (Nat.le_of_eq e.nextId.symm)

theorem sleepInv0_seq {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {S S' : State} (h : SleepInv0 env tys B ann S)
    (e : SchedEq S S') : SleepInv0 env tys B ann S' := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hinv, -⟩ := id h
  exact sleepInv0_keep h e.frames
    (fun _ _ _ _ _ => ⟨keeps_of_eq (by rw [e.heap]), by rw [e.kept], linKeepAt_of_eq e.lins⟩)
    (fun _ hc => ⟨keeps_of_eq (by rw [e.heap]), by rw [e.capture]; exact hc⟩)
    (e.own hinv.own) (by rw [e.kept, e.heap]; exact hinv.ksz) (Nat.le_of_eq (by rw [e.conts]))
    (Nat.le_of_eq e.nextId.symm) (fun _ hc => hc.keep e.contsSame)

theorem noFresh_seq {S S' : State} (h : NoFresh S) (e : SchedEq S S') : NoFresh S' :=
  h.keep e.contsSame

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

/-- The entries of all run queues. -/
def qAll (s : State) : List Nat := s.queues.toList.flatten

theorem mem_qAll {s : State} {x : Nat} :
    x ∈ qAll s ↔ ∃ (w : Nat) (q : List Nat), s.queues[w]? = some q ∧ x ∈ q := by
  unfold qAll
  simp only [List.mem_flatten, Array.mem_toList_iff]
  constructor
  · rintro ⟨q, hq, hx⟩
    obtain ⟨w, hw, e⟩ := Array.getElem_of_mem hq
    exact ⟨w, q, by rw [Array.getElem?_eq_getElem hw, e], hx⟩
  · rintro ⟨w, q, hq, hx⟩
    exact ⟨q, Array.mem_of_getElem? hq, hx⟩

/-- The run queues: each entry is a ready task, no task is in them twice, and each ready
task is in them. -/
structure QInv (s : State) : Prop where
  ready : ∀ x ∈ qAll s, ∃ t : Weft.Sem.Task, s.tasks[x]? = some t ∧ t.st = .ready
  nodup : (qAll s).Nodup
  cover : ∀ (j : Nat) (t : Weft.Sem.Task), s.tasks[j]? = some t → t.st = .ready → j ∈ qAll s

/-- The timers: each timer wakes a task with `()`, and each task that sleeps has a
timer with its wait number. -/
structure TmInv (s : State) : Prop where
  wake : ∀ e ∈ s.timers, ∃ j seq, e.2 = .wake j seq .unit
  cover : ∀ (j : Nat) (t : Weft.Sem.Task), s.tasks[j]? = some t → t.st = .blocked →
    ∃ k, (k, Timer.wake j t.waitSeq .unit) ∈ s.timers

/-- The state of the scheduler between two rounds (M10 part 2): no task runs, and each
task has the invariant of its state. -/
structure SchedN (env : Env) (tys : Tys) (B : BodyId → Prop) (ann : BodyId → CellAnn × CellAnn)
    (s : State) : Prop where
  cur : s.cur < s.tasks.size
  sims : s.sims = #[]
  expired : s.expired = []
  qsize : 0 < s.queues.size
  nf : NoFresh s
  sep : Sep s
  own : OwnInv s
  ksz : s.kept.size ≤ s.heap.size
  task : ∀ j, j < s.tasks.size → TaskInv env tys B ann s j
  q : QInv s
  tm : TmInv s

/-! ## The machine functions of the scheduler -/

def enqState (s : State) (j : Nat) (t : Weft.Sem.Task) : State :=
  { s with queues := s.queues.set! (t.worker % max s.queues.size 1)
             (s.queues.getD (t.worker % max s.queues.size 1) [] ++ [j]),
           tasks := s.tasks.modify j fun x => { x with worker := t.worker % max s.queues.size 1 } }

theorem run_framesOf (s : State) (j : Nat) :
    StateT.run (ExceptT.run (framesOf j)) s = (.ok (StackOf s j), s) := by
  unfold framesOf StackOf
  by_cases e : j = s.cur
  · simp [run_bind, run_get, e]; rfl
  · simp [run_bind, run_get, e]; rfl

theorem run_enqueue (s : State) (j : Nat) (t : Weft.Sem.Task) (ht : s.tasks[j]? = some t)
    (hsim : t.sim = none) (hc : simIn (StackOf s j) = none) :
    StateT.run (ExceptT.run (enqueue j)) s = (.ok (), enqState s j t) := by
  unfold enqueue taskOf simOf setTask
  simp only [run_bind, run_get, ht, run_pure, run_framesOf, hc, Option.bind_some, hsim, run_modify]
  rfl

/-- The record of a task that a timer wakes with the value `v`. -/
def wokeTask (v : Val) (x : Weft.Sem.Task) : Weft.Sem.Task :=
  { x with st := .ready, wait := none, waitSeq := x.waitSeq + 1, wake := some v }

theorem stackOf_modify (s : State) (j k : Nat) (g : Weft.Sem.Task → Weft.Sem.Task)
    (hg : ∀ x, (g x).frames = x.frames) :
    StackOf { s with tasks := s.tasks.modify j g } k = StackOf s k := by
  unfold StackOf
  simp only
  split
  · rfl
  · rw [Array.getElem?_modify]
    split
    · cases s.tasks[k]? <;> simp [hg]
    · rfl

theorem run_wake (s : State) (j : Nat) (t : Weft.Sem.Task) (v : Val) (ht : s.tasks[j]? = some t)
    (hst : t.st = .blocked) (hsim : t.sim = none) (hc : simIn (StackOf s j) = none) :
    StateT.run (ExceptT.run (wake j (some v))) s =
      (.ok (), enqState { s with tasks := s.tasks.modify j (wokeTask v) } j (wokeTask v t)) := by
  have hb : (t.st != TState.blocked) = false := by rw [hst]; rfl
  unfold wake taskOf setTask
  simp only [run_bind, run_get, ht, run_pure, hb, Bool.false_eq_true, ↓reduceIte, run_modify]
  rw [run_enqueue _ j (wokeTask v t) (by simp [Array.getElem?_modify, ht]; rfl) hsim
    (by rw [stackOf_modify]; exact hc; intro; rfl)]
  rfl

/-- `fireTimers` keeps an invariant `I` that each fired `sleep` timer keeps. -/
theorem fireTimers_safe (I : State → Prop) (s : State) (h : I s)
    (hw : ∀ s, I s → ∀ e ∈ s.timers, ∃ j seq, e.2 = .wake j seq .unit)
    (hstep : ∀ s, I s → ∀ at_ sq j seq rest, s.timers = ((at_, sq), .wake j seq .unit) :: rest →
      at_ ≤ s.now →
      (((({ s with timers := rest } : State).tasks[j]?).any fun x =>
          x.st == .blocked && x.waitSeq == seq) = true →
        Safe (wake j (some .unit)) { s with timers := rest } fun _ s' => I s') ∧
      (((({ s with timers := rest } : State).tasks[j]?).any fun x =>
          x.st == .blocked && x.waitSeq == seq) = false → I { s with timers := rest })) :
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
      obtain ⟨j, seq, htm⟩ := hw s2 hI _ (by rw [hts]; exact List.mem_cons_self ..)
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
    (hw : ∀ s, I s → ∀ e ∈ s.timers, ∃ j seq, e.2 = .wake j seq .unit)
    (hstep : ∀ s, I s → ∀ at_ sq j seq rest, s.timers = ((at_, sq), .wake j seq .unit) :: rest →
      at_ ≤ s.now →
      (((({ s with timers := rest } : State).tasks[j]?).any fun x =>
          x.st == .blocked && x.waitSeq == seq) = true →
        Safe (wake j (some .unit)) { s with timers := rest } fun _ s' => I s') ∧
      (((({ s with timers := rest } : State).tasks[j]?).any fun x =>
          x.st == .blocked && x.waitSeq == seq) = false → I { s with timers := rest })) :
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
      safe_bind _ _ s0 _ _ (fireTimers_safe I s0 h0 hw hstep) fun _ s' hs' =>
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

theorem taskInv_rec {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s s' : State} {k : Nat}
    (h : TaskInv env tys B ann s k) (e : SchedEq s s') (hc : s.cur < s.tasks.size)
    (ht : ∀ t, s.tasks[k]? = some t → ∃ t', s'.tasks[k]? = some t' ∧ RecEq t t') :
    TaskInv env tys B ann s' k := by
  obtain ⟨t, ht0, ⟨o1, o2, o3, o4⟩, hst⟩ := h
  obtain ⟨t', ht', hr⟩ := ht t ht0
  have ev := e.view hc k
  refine ⟨t', ht', ⟨hr.handle ▸ o1, hr.cancel ▸ o2, hr.sim ▸ o3, hr.scope ▸ o4⟩, ?_⟩
  rcases hst with ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3⟩
  · exact .inl ⟨hr.st.trans h1, hr.suspended.trans h2, hr.wake.trans h3, stackInv0_seq h4 ev,
      h5.frames ev.frames⟩
  · exact .inr (.inl ⟨hr.st.trans h1, hr.suspended.trans h2, hr.wake.trans h3, sleepInv0_seq h4 ev⟩)
  · exact .inr (.inr (.inl ⟨hr.st.trans h1, hr.wait.trans h2, hr.suspended.trans h3,
      hr.wake.trans h4, sleepInv0_seq h5 ev⟩))
  · exact .inr (.inr (.inr ⟨hr.st.trans h1, hr.result ▸ h2, ev.frames.trans h3⟩))

theorem tf_modify (a : Array Weft.Sem.Task) (j : Nat) (g : Weft.Sem.Task → Weft.Sem.Task)
    (hg : ∀ x, (g x).frames = x.frames) (k : Nat) :
    ((a.modify j g)[k]?).map (fun x : Weft.Sem.Task => x.frames) =
      (a[k]?).map (fun x : Weft.Sem.Task => x.frames) := by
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

theorem enqState_seq (s : State) (j : Nat) (t : Weft.Sem.Task) : SchedEq s (enqState s j t) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp [enqState],
    stackOf_tasks rfl rfl (tf_modify _ _ _ fun _ => rfl)⟩

theorem enqState_task (s : State) (j : Nat) (t : Weft.Sem.Task) (k : Nat) :
    (enqState s j t).tasks[k]? =
      (s.tasks[k]?).map fun x => if j = k then { x with worker := t.worker % max s.queues.size 1 } else x := by
  simp only [enqState, Array.getElem?_modify]
  split
  · rfl
  · cases s.tasks[k]? <;> simp_all

theorem qAll_enq (s : State) (j : Nat) (t : Weft.Sem.Task) (hq : 0 < s.queues.size) :
    (qAll (enqState s j t)).Perm (qAll s ++ [j]) := by
  have hw : t.worker % max s.queues.size 1 < s.queues.toList.length := by
    simp only [Array.length_toList]
    exact Nat.lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (by omega)
  unfold qAll enqState
  simp only [Array.set!_eq_setIfInBounds, Array.toList_setIfInBounds, Array.getD_eq_getD_getElem?]
  have e : (s.queues[t.worker % max s.queues.size 1]?).getD [] =
      s.queues.toList[t.worker % max s.queues.size 1] := by
    rw [Array.getElem?_eq_getElem (by simpa using hw)]; simp
  rw [e]
  exact perm_set_append j _ _ hw

/-- The frames of a stack that waits for the result of `sleep` are code frames. -/
theorem sleep_code0 {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} (h : SleepInv0 env tys B ann s) :
    AllCode s.frames := by
  obtain ⟨f, ws, _, _, _, _, _, _, _, _, _, _, _, hfr, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hch, _⟩ := h
  rw [hfr]
  intro w hw
  rcases List.mem_cons.mp hw with rfl | hw
  · exact .inl ⟨f, rfl⟩
  · exact chain_code ws f.body f.henv hch w hw

/-- The state of task `j` after its timer woke it. -/
abbrev wokeState' (s : State) (rest : List ((Nat × Nat) × Timer)) (j : Nat) (t : Weft.Sem.Task) :
    State :=
  enqState { s with timers := rest, tasks := s.tasks.modify j (wokeTask .unit) } j (wokeTask .unit t)

theorem wokeState'_task (s : State) (rest : List ((Nat × Nat) × Timer)) (j : Nat)
    (t : Weft.Sem.Task) (ht : s.tasks[j]? = some t) (k : Nat) :
    (wokeState' s rest j t).tasks[k]? = if j = k then
      some { wokeTask .unit t with worker := (wokeTask .unit t).worker % max s.queues.size 1 }
      else s.tasks[k]? := by
  rw [enqState_task]
  simp only [Array.getElem?_modify]
  split
  · rename_i e; subst e; simp [ht]
  · rename_i e; simp

/-- A timer wakes task `j`, which sleeps: the scheduler invariant holds after the
wake. -/
theorem sched_wake {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} (hS : SchedN env tys B ann s) (j : Nat)
    (t : Weft.Sem.Task) (ht : s.tasks[j]? = some t) (hst : t.st = .blocked)
    (rest : List ((Nat × Nat) × Timer))
    (hw : ∀ e ∈ rest, ∃ j seq, e.2 = .wake j seq .unit)
    (htm : ∀ (k : Nat) (t' : Weft.Sem.Task), s.tasks[k]? = some t' → t'.st = .blocked → k ≠ j →
      ∃ key, (key, Timer.wake k t'.waitSeq .unit) ∈ rest) :
    Safe (wake j (some .unit)) { s with timers := rest } fun _ s' => SchedN env tys B ann s' := by
  obtain ⟨t0, ht0, hok, hst0⟩ := hS.task j (lt_of_getElem? ht)
  rw [ht] at ht0; cases ht0
  have hasl : t.suspended = true ∧ SleepInv0 env tys B ann (TaskView s j) := by
    rcases hst0 with ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨-, -, h3, -, h5⟩ | ⟨h1, -⟩ <;>
      first | (rw [hst] at h1; cases h1) | exact ⟨h3, h5⟩
  have hsim : simIn (StackOf { s with timers := rest } j) = none := by
    have hc := sleep_code0 hasl.2
    rw [taskView_frames] at hc
    exact simIn_code deepFuel _ hc
  unfold Safe
  rw [run_wake { s with timers := rest } j t .unit ht hst hok.2.2.1 hsim]
  have e : SchedEq s (wokeState' s rest j t) :=
    SchedEq.trans (s2 := { s with timers := rest, tasks := s.tasks.modify j (wokeTask .unit) })
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp, stackOf_tasks rfl rfl (tf_modify _ _ _ fun _ => rfl)⟩
      (enqState_seq _ _ _)
  have hT := wokeState'_task s rest j t ht
  have hjq : j ∉ qAll s := fun hm => by
    obtain ⟨t1, ht1, hr⟩ := hS.q.ready j hm
    rw [ht] at ht1; cases ht1; rw [hst] at hr; cases hr
  have hP := qAll_enq { s with timers := rest, tasks := s.tasks.modify j (wokeTask .unit) } j
    (wokeTask .unit t) hS.qsize
  have hq1 : qAll { s with timers := rest, tasks := s.tasks.modify j (wokeTask .unit) } = qAll s := rfl
  rw [hq1] at hP
  refine ⟨e.cur ▸ e.size ▸ hS.cur, hS.sims, hS.expired, by simpa [enqState] using hS.qsize,
    noFresh_seq hS.nf e, e.sep hS.sep, e.own hS.own, by rw [e.kept, e.heap]; exact hS.ksz,
    fun k hk => ?_, ⟨fun x hx => ?_, ?_, fun k t' hk ht' => ?_⟩, ⟨hw, fun k t' hk ht' => ?_⟩⟩
  · by_cases ejk : j = k
    · subst ejk
      refine ⟨{ wokeTask .unit t with worker := (wokeTask .unit t).worker % max s.queues.size 1 },
        by rw [hT]; simp, hok, .inr (.inl ⟨rfl, hasl.1, rfl, sleepInv0_seq hasl.2 (e.view hS.cur j)⟩)⟩
    · refine taskInv_rec (hS.task k (e.size ▸ hk)) e hS.cur fun t1 ht1 => ⟨t1, ?_, ⟨rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl⟩⟩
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
      exact htm k t' hk ht' (Ne.symm ejk)

/-- The scheduler invariant does not read the clock, the seed or the other parts that do
not hold tasks, queues or timers. -/
theorem SchedN.congr {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s s' : State} (hS : SchedN env tys B ann s)
    (e : SchedEq s s') (ht : s'.tasks = s.tasks) (hq : s'.queues = s.queues)
    (htm : TmInv s') (hsm : s'.sims = s.sims) (hx : s'.expired = s.expired) :
    SchedN env tys B ann s' := by
  have hqa : qAll s' = qAll s := by unfold qAll; rw [hq]
  refine ⟨e.cur ▸ e.size ▸ hS.cur, hsm.trans hS.sims, hx.trans hS.expired, hq ▸ hS.qsize,
    noFresh_seq hS.nf e, e.sep hS.sep, e.own hS.own, by rw [e.kept, e.heap]; exact hS.ksz,
    fun k hk => taskInv_rec (hS.task k (e.size ▸ hk)) e hS.cur fun t1 h1 =>
      ⟨t1, by rw [ht]; exact h1, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩,
    ⟨fun x hx => by rw [ht]; exact hS.q.ready x (hqa ▸ hx), hqa ▸ hS.q.nodup,
      fun k t hk h => hqa ▸ hS.q.cover k t (ht ▸ hk) h⟩, htm⟩

/-- A fired timer keeps the scheduler invariant: it wakes its task, or the task does not
wait for it. -/
theorem sched_timer {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} (s : State) (hS : SchedN env tys B ann s)
    (at_ sq j seq : Nat) (rest : List ((Nat × Nat) × Timer))
    (hts : s.timers = ((at_, sq), .wake j seq .unit) :: rest) :
    (((({ s with timers := rest } : State).tasks[j]?).any fun x =>
        x.st == .blocked && x.waitSeq == seq) = true →
      Safe (wake j (some .unit)) { s with timers := rest } fun _ s' => SchedN env tys B ann s') ∧
    (((({ s with timers := rest } : State).tasks[j]?).any fun x =>
        x.st == .blocked && x.waitSeq == seq) = false → SchedN env tys B ann { s with timers := rest }) := by
  have hw : ∀ e ∈ rest, ∃ j seq, e.2 = .wake j seq .unit := fun e he =>
    hS.tm.wake e (by rw [hts]; exact List.mem_cons_of_mem _ he)
  have hcov : ∀ (k : Nat) (t' : Weft.Sem.Task), s.tasks[k]? = some t' → t'.st = .blocked →
      (k = j ∧ t'.waitSeq = seq) ∨ ∃ key, (key, Timer.wake k t'.waitSeq .unit) ∈ rest := by
    intro k t' hk hb
    obtain ⟨key, hm⟩ := hS.tm.cover k t' hk hb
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
      refine sched_wake hS j t hj ?_ rest hw fun k t' hk hb hkj => ?_
      · cases e : t.st <;> rw [e] at hok <;> first | rfl | exact absurd hok.1 (by decide)
      · rcases hcov k t' hk hb with ⟨e, -⟩ | h
        · exact absurd e hkj
        · exact h
  · refine hS.congr ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩ rfl rfl
      ⟨hw, fun k t' hk hb => ?_⟩ rfl rfl
    rcases hcov k t' hk hb with ⟨rfl, rfl⟩ | h
    · have hb' : (t'.st == TState.blocked) = true := by rw [hb]; rfl
      simp [hk, hb'] at hok
    · exact h

end Weft.Safety
