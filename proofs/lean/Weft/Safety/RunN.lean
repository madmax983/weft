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
task records other than their frames. -/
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
  tf : ∀ j : Nat, (s'.tasks[j]?).map (fun x : Weft.Sem.Task => x.frames) =
    (s.tasks[j]?).map (fun x : Weft.Sem.Task => x.frames)

theorem SchedEq.refl (s : State) : SchedEq s s :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩

theorem SchedEq.trans {s1 s2 s3 : State} (h1 : SchedEq s1 s2) (h2 : SchedEq s2 s3) :
    SchedEq s1 s3 :=
  ⟨h2.heap.trans h1.heap, h2.kept.trans h1.kept, h2.capture.trans h1.capture,
    h2.frames.trans h1.frames, h2.lins.trans h1.lins, h2.conts.trans h1.conts,
    h2.nextId.trans h1.nextId, h2.cur.trans h1.cur, h2.size.trans h1.size,
    fun j => (h2.tf j).trans (h1.tf j)⟩

theorem SchedEq.taskFrames {s s' : State} (h : SchedEq s s') : taskFrames s' = taskFrames s := by
  unfold Weft.Safety.taskFrames
  rw [h.size, h.cur]
  congr 1
  funext i
  split
  · rfl
  · rw [h.tf i]

theorem SchedEq.contsSame {s s' : State} (h : SchedEq s s') : ContsSame s s' :=
  ⟨by rw [h.conts], fun k r hk => ⟨r, by rw [h.conts]; exact hk, contSame_refl r⟩, h.taskFrames⟩

theorem SchedEq.stackOf {s s' : State} (h : SchedEq s s') (j : Nat) :
    StackOf s' j = StackOf s j := by
  unfold StackOf
  rw [h.cur, h.frames, h.tf j]

theorem SchedEq.swTasks {s s' : State} (h : SchedEq s s') (k : Nat) :
    ((swTasks s')[k]?).map (·.frames) = ((swTasks s)[k]?).map (·.frames) := by
  rw [swTasks_get, swTasks_get, h.cur, h.frames]
  have e := h.tf k
  split
  · cases h1 : s'.tasks[k]? <;> cases h2 : s.tasks[k]? <;> rw [h1, h2] at e <;> simp_all
  · exact e

theorem SchedEq.sw {s s' : State} (h : SchedEq s s') (j : Nat) :
    SchedEq (swState s j) (swState s' j) :=
  ⟨h.heap, h.kept, h.capture, by
    show (((Weft.Safety.swTasks s')[j]?).map (·.frames)).getD [] =
      (((Weft.Safety.swTasks s)[j]?).map (·.frames)).getD []
    rw [h.swTasks j], h.lins, h.conts, h.nextId, rfl,
    by simp only [swState, swTasks_size]; exact h.size, h.swTasks⟩

theorem SchedEq.view {s s' : State} (h : SchedEq s s') (j : Nat) :
    SchedEq (TaskView s j) (TaskView s' j) := by
  unfold TaskView
  rw [h.cur]
  split
  · exact h
  · exact h.sw j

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

end Weft.Safety
