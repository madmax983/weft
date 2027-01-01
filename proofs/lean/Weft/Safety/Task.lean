/-
The end of a task (Track M, stage M5).

At the `Return` of the last frame, the machine gives the result to no frame, so the
task ends (`endTask`, `finishTask`). `stack_last`: this step has no UB, leaves no
frame and stops the task with its result.
-/
import Weft.Safety.Sched
import Weft.Safety.Wait
import Weft.Safety.Sim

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

/-! ## The wake of the tasks that wait (`wakeWaiters`) -/

/-- The simulation of task `j` with record `t` (`sim_of`): the nearest `sim` frame of
its stack, else the simulation of its spawn site (stage S). -/
def enqKey (s : State) (j : Nat) (t : Weft.Sem.Task) : Option Nat :=
  (simIn (StackOf s j)).orElse fun _ => t.sim

/-- The worker of the queue that `enqueue` takes (stage S). -/
def enqW (s : State) (j : Nat) (t : Weft.Sem.Task) : Nat :=
  match enqKey s j t with
  | some si => t.simWorker % max ((s.sims[si]?.map (·.queues.size)).getD 0) 1
  | none => t.worker % max s.queues.size 1

/-- The record of the task after `enqueue`: it keeps its worker. -/
def enqRec (s : State) (j : Nat) (t : Weft.Sem.Task) (x : Weft.Sem.Task) : Weft.Sem.Task :=
  match enqKey s j t with
  | some _ => { x with simWorker := enqW s j t }
  | none => { x with worker := enqW s j t }

/-- The global queues after `enqueue`. -/
def enqQs (s : State) (j : Nat) (t : Weft.Sem.Task) : Array (List Nat) :=
  match enqKey s j t with
  | some _ => s.queues
  | none => s.queues.set! (enqW s j t) (s.queues.getD (enqW s j t) [] ++ [j])

/-- The simulations after `enqueue`. -/
def enqSims (s : State) (j : Nat) (t : Weft.Sem.Task) : Array SimSt :=
  match enqKey s j t with
  | some si => match s.sims[si]? with
    | some sm => s.sims.set! si
        { sm with queues := sm.queues.set! (enqW s j t) (sm.queues.getD (enqW s j t) [] ++ [j]) }
    | none => s.sims
  | none => s.sims

/-- The state after `enqueue j` of the task with record `t`. -/
def enqState (s : State) (j : Nat) (t : Weft.Sem.Task) : State :=
  { s with queues := enqQs s j t, sims := enqSims s j t, tasks := s.tasks.modify j (enqRec s j t) }

theorem enqKey_none {s : State} {j : Nat} {t : Weft.Sem.Task} (hc : simIn (StackOf s j) = none)
    (hsim : t.sim = none) : enqKey s j t = none := by
  simp [enqKey, hc, hsim]

section
variable (s : State) (j : Nat) (t x : Weft.Sem.Task)
@[simp] theorem enqRec_frames : (enqRec s j t x).frames = x.frames := by unfold enqRec; split <;> rfl
@[simp] theorem enqRec_st : (enqRec s j t x).st = x.st := by unfold enqRec; split <;> rfl
@[simp] theorem enqRec_scope : (enqRec s j t x).scope = x.scope := by unfold enqRec; split <;> rfl
@[simp] theorem enqRec_shape : (enqRec s j t x).shape = x.shape := by unfold enqRec; split <;> rfl
@[simp] theorem enqRec_result : (enqRec s j t x).result = x.result := by unfold enqRec; split <;> rfl
@[simp] theorem enqRec_handle : (enqRec s j t x).handle = x.handle := by unfold enqRec; split <;> rfl
@[simp] theorem enqRec_cancel : (enqRec s j t x).cancel = x.cancel := by unfold enqRec; split <;> rfl
@[simp] theorem enqRec_wake : (enqRec s j t x).wake = x.wake := by unfold enqRec; split <;> rfl
@[simp] theorem enqRec_wait : (enqRec s j t x).wait = x.wait := by unfold enqRec; split <;> rfl
@[simp] theorem enqRec_waitSeq : (enqRec s j t x).waitSeq = x.waitSeq := by unfold enqRec; split <;> rfl
@[simp] theorem enqRec_suspended : (enqRec s j t x).suspended = x.suspended := by
  unfold enqRec; split <;> rfl
@[simp] theorem enqRec_sim : (enqRec s j t x).sim = x.sim := by unfold enqRec; split <;> rfl
end

theorem run_framesOf (s : State) (j : Nat) :
    StateT.run (ExceptT.run (framesOf j)) s = (.ok (StackOf s j), s) := by
  unfold framesOf StackOf
  by_cases e : j = s.cur
  · simp [run_bind, run_get, e]; rfl
  · simp [run_bind, run_get, e]; rfl

/-- `enqueue` (stage S): the task goes into a queue of its simulation, or into a global
queue. A simulation that a task names exists. -/
theorem run_enqueueS (s : State) (j : Nat) (t : Weft.Sem.Task) (ht : s.tasks[j]? = some t)
    (hk : ∀ si, enqKey s j t = some si → si < s.sims.size) :
    StateT.run (ExceptT.run (enqueue j)) s = (.ok (), enqState s j t) := by
  unfold enqueue taskOf simOf setTask
  simp only [run_bind, run_get, ht, run_pure, run_framesOf]
  cases hc : simIn (StackOf s j) with
  | some si =>
    have e : enqKey s j t = some si := by simp [enqKey, hc]
    obtain ⟨sm, hsm⟩ : ∃ sm, s.sims[si]? = some sm :=
      ⟨_, Array.getElem?_eq_getElem (hk si e)⟩
    simp only [run_bind, run_get, run_pure, hsm, run_modify]
    simp only [enqState, enqQs, enqSims, enqW, e, hsm, Option.map_some, Option.getD_some]
    congr 3; funext x; simp only [enqRec, enqW, e, hsm, Option.map_some, Option.getD_some]
  | none =>
    simp only [run_bind, run_get, run_pure, ht, Option.bind_some]
    cases hsim : t.sim with
    | none =>
      have e : enqKey s j t = none := enqKey_none hc hsim
      simp only [run_bind, run_get, run_modify]
      simp only [enqState, enqQs, enqSims, enqW, e]
      congr 3; funext x; simp only [enqRec, enqW, e]
    | some si =>
      have e : enqKey s j t = some si := by simp [enqKey, hc, hsim]
      obtain ⟨sm, hsm⟩ : ∃ sm, s.sims[si]? = some sm :=
        ⟨_, Array.getElem?_eq_getElem (hk si e)⟩
      simp only [run_bind, run_get, hsm, run_modify]
      simp only [enqState, enqQs, enqSims, enqW, e, hsm, Option.map_some, Option.getD_some]
      congr 3; funext x; simp only [enqRec, enqW, e, hsm, Option.map_some, Option.getD_some]

/-- The state after `enqueue j` of a task with no simulation: an entry in a global queue. -/
def enqG (s : State) (j : Nat) (t : Weft.Sem.Task) : State :=
  { s with queues := s.queues.set! (t.worker % max s.queues.size 1)
             (s.queues.getD (t.worker % max s.queues.size 1) [] ++ [j]),
           tasks := s.tasks.modify j fun x => { x with worker := t.worker % max s.queues.size 1 } }

theorem enqState_none {s : State} {j : Nat} {t : Weft.Sem.Task} (e : enqKey s j t = none) :
    enqState s j t = enqG s j t := by
  simp only [enqState, enqG, enqQs, enqSims, enqW, e]
  congr 2; funext x; simp only [enqRec, enqW, e]

/-- `enqueue` of a task with no simulation. -/
theorem run_enqueue (s : State) (j : Nat) (t : Weft.Sem.Task) (ht : s.tasks[j]? = some t)
    (hsim : t.sim = none) (hc : simIn (StackOf s j) = none) :
    StateT.run (ExceptT.run (enqueue j)) s = (.ok (), enqG s j t) := by
  have e := enqKey_none hc hsim
  rw [run_enqueueS s j t ht (fun si h => by rw [e] at h; cases h), enqState_none e]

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

theorem stackOf_enq (s : State) (j : Nat) (t : Weft.Sem.Task) (k : Nat) :
    StackOf (enqG s j t) k = StackOf s k :=
  stackOf_modify { s with queues := _ } j k _ fun _ => rfl

theorem stackOf_enqS (s : State) (j : Nat) (t : Weft.Sem.Task) (k : Nat) :
    StackOf (enqState s j t) k = StackOf s k :=
  stackOf_modify { s with queues := _, sims := _ } j k _ fun x => enqRec_frames s j t x

/-- Each `sim` mark that `simIn` finds on the stack of task `j` names a simulation
(stage S). -/
def SimLt (s : State) (j : Nat) : Prop :=
  ∀ si, simIn (StackOf s j) = some si → si < s.sims.size

theorem run_ite_yield (X : Bool) (A B : List Nat) (s : State) :
    StateT.run (ExceptT.run ((if X = true then pure (ForInStep.yield A) else pure (ForInStep.yield B)) :
      M (ForInStep (List Nat)))) s = (.ok (.yield (if X = true then A else B)), s) := by
  cases X <;> rfl

/-- The test of `wakeWaiters`: the wait of task record `t` is over. -/
def waitDone (s : State) (t : Weft.Sem.Task) : Bool :=
  match t.wait with
  | some (.join j) => ((s.tasks[j]?).map (·.st == .done)).getD true
  | some (.scope sid) =>
    match s.scopes[sid]? with
    | some sc => sc.children.all fun c => ((s.tasks[c]?).map (·.st == .done)).getD true
    | none => true
  | some (.children cs) => cs.all fun c => ((s.tasks[c]?).map (·.st == .done)).getD true
  | _ => false

/-- Task `i` is blocked and its wait is over. -/
def readyB (s : State) (i : Nat) : Bool :=
  match s.tasks[i]? with
  | some t => t.st == .blocked && waitDone s t
  | none => false

/-- The tasks that `wakeWaiters` wakes, in the order of their numbers. -/
def readyList (s : State) : List Nat := (List.range s.tasks.size).filter (readyB s)

theorem foldl_filter_append (p : Nat → Bool) : ∀ (xs acc : List Nat),
    xs.foldl (fun b i => if p i then b ++ [i] else b) acc = acc ++ xs.filter p
  | [], acc => by simp
  | x :: xs, acc => by
    simp only [List.foldl_cons, List.filter_cons]
    rw [foldl_filter_append p xs]
    cases p x <;> simp

/-- The record of a task that `wakeWaiters` wakes (no value waits). -/
def wokeTaskN (x : Weft.Sem.Task) : Weft.Sem.Task :=
  { x with st := .ready, wait := none, waitSeq := x.waitSeq + 1 }

/-- The wakes of the loop of `wakeWaiters` over the list `L`: a task that is not blocked
stays as it is; a blocked task is ready and in a run queue. -/
inductive WakeRun : State → List Nat → State → Prop where
  | nil (s : State) : WakeRun s [] s
  | skip {s s' : State} {j : Nat} {L : List Nat} (t : Weft.Sem.Task) :
      s.tasks[j]? = some t → t.st ≠ .blocked → WakeRun s L s' → WakeRun s (j :: L) s'
  | wake {s s' : State} {j : Nat} {L : List Nat} (t : Weft.Sem.Task) :
      s.tasks[j]? = some t → t.st = .blocked →
      WakeRun (enqState { s with tasks := s.tasks.modify j wokeTaskN } j (wokeTaskN t)) L s' →
      WakeRun s (j :: L) s'

/-- The blocked tasks name no simulation in their records, and the `sim` marks of their
stacks name simulations: `enqueue` puts them in a run queue (stage S). -/
def WakeOk (s : State) : Prop :=
  ∀ (j : Nat) (t : Weft.Sem.Task), s.tasks[j]? = some t → t.st = .blocked →
    SimTo s.sims.size t.sim ∧ SimLt s j

theorem enqState_tasks (s : State) (j : Nat) (t : Weft.Sem.Task) (k : Nat) :
    (enqG s j t).tasks[k]? =
      (s.tasks[k]?).map fun x => if j = k then { x with worker := t.worker % max s.queues.size 1 } else x := by
  simp only [enqG, Array.getElem?_modify]
  split
  · rfl
  · cases s.tasks[k]? <;> simp_all

/-- The record of task `k` after the wake of task `j`. -/
theorem wake_tasks (s : State) (j : Nat) (t : Weft.Sem.Task) (k : Nat) :
    (enqState { s with tasks := s.tasks.modify j wokeTaskN } j (wokeTaskN t)).tasks[k]? =
      (s.tasks[k]?).map fun x => if j = k then
        enqRec { s with tasks := s.tasks.modify j wokeTaskN } j (wokeTaskN t) (wokeTaskN x) else x := by
  simp only [enqState, Array.getElem?_modify]
  split
  · rename_i e; subst e; cases s.tasks[j]? <;> simp
  · cases s.tasks[k]? <;> simp

theorem enqS_qsize0 (s : State) (j : Nat) (t : Weft.Sem.Task) :
    (enqState s j t).queues.size = s.queues.size := by
  show (enqQs s j t).size = _
  unfold enqQs
  split
  · rfl
  · simp

theorem enqSims_size (s : State) (j : Nat) (t : Weft.Sem.Task) :
    (enqState s j t).sims.size = s.sims.size := by
  show (enqSims s j t).size = _
  unfold enqSims
  split
  · split <;> simp
  · rfl

/-- `enqueue j` reads the stack of task `j`, the run queues and the simulations. -/
theorem enq_congrS {s s' : State} {j : Nat} (t : Weft.Sem.Task) (hstk : StackOf s' j = StackOf s j)
    (hq : s'.queues = s.queues) (hsm : s'.sims = s.sims) :
    enqRec s' j t = enqRec s j t ∧ enqQs s' j t = enqQs s j t ∧ enqSims s' j t = enqSims s j t := by
  have hk : enqKey s' j t = enqKey s j t := by unfold enqKey; rw [hstk]
  have hw : enqW s' j t = enqW s j t := by unfold enqW; rw [hk, hq, hsm]
  exact ⟨funext fun x => by unfold enqRec; rw [hk, hw], by unfold enqQs; rw [hk, hw, hq],
    by unfold enqSims; rw [hk, hw, hsm]⟩

macro_rules
  | `(tactic| sims_le) => `(tactic| (apply Nat.le_of_eq; simp only [enqSims_size]; done))

theorem wakeOk_wake {s : State} (h : WakeOk s) (j : Nat) (t : Weft.Sem.Task) :
    WakeOk (enqState { s with tasks := s.tasks.modify j wokeTaskN } j (wokeTaskN t)) := by
  intro k x hk hb
  rw [wake_tasks] at hk
  have hS : StackOf (enqState { s with tasks := s.tasks.modify j wokeTaskN } j (wokeTaskN t)) k =
      StackOf s k := by
    rw [stackOf_enqS]; exact stackOf_modify _ _ _ _ fun _ => rfl
  unfold SimLt
  rw [hS, enqSims_size]
  cases hk' : s.tasks[k]? with
  | none => rw [hk'] at hk; cases hk
  | some y =>
    rw [hk'] at hk
    by_cases e : j = k
    · subst e; simp only [Option.map_some, ↓reduceIte, Option.some.injEq] at hk
      subst hk; simp [wokeTaskN] at hb
    · simp only [Option.map_some, e, ↓reduceIte, Option.some.injEq] at hk
      subst hk; exact h k _ hk' hb

/-- The loop of the wakes of `wakeWaiters`: no UB, and the wakes of `WakeRun`. -/
theorem wakeLoop_safe : ∀ (L : List Nat) (s : State), WakeOk s →
    (∀ j ∈ L, j < s.tasks.size) →
    Safe (forIn L PUnit.unit fun (t : Nat) (_ : PUnit) => do
      wake t none
      pure (ForInStep.yield PUnit.unit)) s fun _ s' => WakeRun s L s'
  | [], s, _, _ => safe_pure _ _ _ (.nil s)
  | j :: L, s, hok, hL => by
    rw [List.forIn_cons]
    obtain ⟨t, ht⟩ : ∃ t, s.tasks[j]? = some t :=
      ⟨_, Array.getElem?_eq_getElem (hL j (List.mem_cons_self ..))⟩
    by_cases hb : t.st = .blocked
    · have hb' : (t.st != TState.blocked) = false := by rw [hb]; rfl
      have e : StateT.run (ExceptT.run (wake j none)) s =
          (.ok (), enqState { s with tasks := s.tasks.modify j wokeTaskN } j (wokeTaskN t)) := by
        unfold wake taskOf setTask
        simp only [run_bind, run_get, ht, run_pure, hb', Bool.false_eq_true, ↓reduceIte,
          run_modify]
        obtain ⟨hsim, hc⟩ := hok j t ht hb
        refine run_enqueueS { s with tasks := s.tasks.modify j wokeTaskN } j (wokeTaskN t)
          (by simp [Array.getElem?_modify, ht]) fun si e => ?_
        unfold enqKey at e
        have e1 : StackOf { s with tasks := s.tasks.modify j wokeTaskN } j = StackOf s j :=
          stackOf_modify s j j _ (fun _ => rfl)
        rw [e1] at e
        cases hs : simIn (StackOf s j) with
        | some x => rw [hs] at e; cases e; exact hc _ hs
        | none => rw [hs] at e; simp only [Option.orElse, wokeTaskN] at e; exact hsim si e
      unfold Safe
      simp only [run_bind, e, run_pure]
      exact safe_mono _ _ _ _ (wakeLoop_safe L _ (wakeOk_wake hok j t) fun k hk => by
          simp [enqState, hL k (List.mem_cons_of_mem _ hk)])
        fun _ _ h => .wake t ht hb h
    · have hb' : (t.st != TState.blocked) = true := by
        revert hb; cases t.st <;> intro hb <;> first | rfl | exact absurd rfl hb
      have e : StateT.run (ExceptT.run (wake j none)) s = (.ok (), s) := by
        unfold wake taskOf
        simp only [run_bind, run_get, ht, run_pure, hb', ↓reduceIte]
      unfold Safe
      simp only [run_bind, e, run_pure]
      exact safe_mono _ _ _ _ (wakeLoop_safe L s hok fun k hk => hL k (List.mem_cons_of_mem _ hk))
        fun _ _ h => .skip t ht hb h

/-- The first loop of `wakeWaiters` gives `readyList`. -/
theorem run_readyLoop (s : State) :
    StateT.run (ExceptT.run (wakeWaiters)) s =
      StateT.run (ExceptT.run ((forIn (readyList s) PUnit.unit fun (t : Nat) (_ : PUnit) => do
        wake t none
        pure (ForInStep.yield PUnit.unit)) >>= fun _ => (pure () : M Unit))) s := by
  unfold wakeWaiters
  simp only [run_bind, run_get]
  rw [run_forIn_yield s _ _ _ (fun i b => if readyB s i = true then b ++ [i] else b)]
  · rw [foldl_filter_append, List.nil_append]
    rfl
  · intro i b
    unfold readyB
    cases hi : s.tasks[i]? with
    | none => rfl
    | some t =>
      by_cases hb : t.st = .blocked
      · have hb' : (t.st != TState.blocked) = false := by rw [hb]; rfl
        have hb2 : (t.st == TState.blocked) = true := by rw [hb]; rfl
        simp only [hb', hb2, Bool.false_eq_true, ↓reduceIte, Bool.true_and]
        unfold waitDone
        rcases t with ⟨fr, st, w, sw, sc, res, hd, cn, wk, wt, ws, sus, sm⟩
        rcases wt with _ | (_ | j | sid | cs)
        · rfl
        · rfl
        · simp only [run_bind, show StateT.run (ExceptT.run (isDone j)) s =
            (.ok (((s.tasks[j]?).map (·.st == .done)).getD true), s) from rfl, run_ite_yield]
        · simp only [run_bind, run_get]
          split
          · rename_i sc hsc
            simp only [hsc, run_bind, run_allM_isDone, run_ite_yield]
          · rename_i hsc
            simp only [hsc]
            rfl
        · simp only [run_bind, run_allM_isDone, run_ite_yield]
      · have hne : (t.st != TState.blocked) = true := by
          revert hb; cases t.st <;> intro hb <;> first | rfl | exact absurd rfl hb
        have hb2 : (t.st == TState.blocked) = false := by
          revert hb; cases t.st <;> intro hb <;> first | rfl | exact absurd rfl hb
        simp only [hne, hb2, ↓reduceIte, run_pure, Bool.false_and, Bool.false_eq_true]

/-- `wakeWaiters`: no UB, and the wakes of `WakeRun` over `readyList`. -/
theorem wakeWaiters_safe (s : State) (h : WakeOk s) :
    Safe wakeWaiters s fun _ s' => WakeRun s (readyList s) s' := by
  refine (safe_congr _ _ s _ (run_readyLoop s)).mpr ?_
  refine safe_bind _ _ s _ _ (wakeLoop_safe _ s h fun j hj => ?_) fun _ s' h => safe_pure _ _ _ h
  unfold readyList at hj; simpa using (List.mem_filter.mp hj).1

/-- What the wakes keep: all but the task records and the run queues, and the frames of
the task records. -/
structure WakeEq (s s' : State) : Prop where
  heap : s'.heap = s.heap
  kept : s'.kept = s.kept
  capture : s'.capture = s.capture
  lins : s'.lins = s.lins
  conts : s'.conts = s.conts
  nextId : s'.nextId = s.nextId
  frames : s'.frames = s.frames
  cur : s'.cur = s.cur
  simsz : s'.sims.size = s.sims.size
  timers : s'.timers = s.timers
  scopes : s'.scopes = s.scopes
  steps : s'.steps = s.steps
  sched : s'.sched = s.sched
  expired : s'.expired = s.expired
  flow : s'.flow = s.flow
  size : s'.tasks.size = s.tasks.size
  qsize : s'.queues.size = s.queues.size
  tf : ∀ k : Nat, (s'.tasks[k]?).map (fun x : Weft.Sem.Task => x.frames) =
    (s.tasks[k]?).map (fun x : Weft.Sem.Task => x.frames)
  sc : ∀ k : Nat, (s'.tasks[k]?).map (fun x : Weft.Sem.Task => (x.scope, x.shape)) =
    (s.tasks[k]?).map (fun x : Weft.Sem.Task => (x.scope, x.shape))

theorem WakeRun.eq {s s' : State} {L : List Nat} (h : WakeRun s L s') : WakeEq s s' := by
  induction h with
  | nil s => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, fun _ => rfl, fun _ => rfl⟩
  | skip _ _ _ _ ih => exact ih
  | @wake s0 _ j _ t _ _ _ ih =>
    refine ⟨ih.heap, ih.kept, ih.capture, ih.lins, ih.conts, ih.nextId, ih.frames, ih.cur,
      by rw [ih.simsz, enqSims_size],
      ih.timers, ih.scopes, ih.steps, ih.sched, ih.expired, ih.flow, ?_, ?_, fun k => ?_,
      fun k => ?_⟩
    · rw [ih.size]; simp [enqState]
    · rw [ih.qsize, enqS_qsize0]
    · rw [ih.tf k, wake_tasks]
      cases s0.tasks[k]? with
      | none => rfl
      | some x => by_cases e : j = k <;> simp [e, wokeTaskN]
    · rw [ih.sc k, wake_tasks]
      cases s0.tasks[k]? with
      | none => rfl
      | some x => by_cases e : j = k <;> simp [e, wokeTaskN]

/-- The tasks that wait while a task runs: no task is blocked and running, and each
blocked task has no simulation (M10 part 3: `wakeWaiters` at the end of a task puts it
in a run queue). -/
def NoBlocked (s : State) : Prop :=
  ∀ (i : Nat) (t : Weft.Sem.Task), s.tasks[i]? = some t → t.st = .blocked →
    i ≠ s.cur ∧ SimTo s.sims.size t.sim ∧ SimLt s i

theorem NoBlocked.congr {s s' : State} (h : NoBlocked s) (ht : s'.tasks = s.tasks)
    (hc : s'.cur = s.cur) (hsz : s.sims.size ≤ s'.sims.size := by sims_le) : NoBlocked s' := by
  intro i t hi hb
  obtain ⟨h1, h2, h3⟩ := h i t (ht ▸ hi) hb
  refine ⟨hc ▸ h1, h2.mono hsz, fun si hs => Nat.lt_of_lt_of_le (h3 si ?_) hsz⟩
  rw [stackOf_ne (hc ▸ h1), ht, ← stackOf_ne h1] at hs; exact hs

/-- The running task after its end with result `r`. -/
def doneTask (r : TaskRes) (x : Weft.Sem.Task) : Weft.Sem.Task :=
  { x with frames := [], st := .done, result := some r }

/-- The state after the running task is done with result `r` (`finishTask`), before the
wakes. -/
def doneState (s : State) (r : TaskRes) : State :=
  { s with tasks := s.tasks.modify s.cur (doneTask r), frames := [] }

theorem wakeOk_done {s : State} (h : NoBlocked s) (r : TaskRes) : WakeOk (doneState s r) := by
  intro j t hj hb
  simp only [doneState, Array.getElem?_modify] at hj
  by_cases e : s.cur = j
  · subst e; simp only [↓reduceIte, Option.map_eq_some_iff] at hj
    obtain ⟨a, -, rfl⟩ := hj; cases hb
  · simp only [e, ↓reduceIte] at hj
    obtain ⟨h1, h2, h3⟩ := h j t hj hb
    refine ⟨h2, ?_⟩
    unfold SimLt
    rw [show StackOf (doneState s r) j = StackOf s j from by
      unfold StackOf doneState; simp only [Ne.symm e, e, ↓reduceIte, Array.getElem?_modify]]
    exact h3

/-- The parts of the scheduler state that the end of a task keeps. -/
def endView (s : State) :=
  (s.cur, s.queues, s.sims, s.timers, s.scopes, s.steps, s.sched, s.expired, s.conts)

/-- The task ended (M10 part 3): the running task is done with result `r` and has no
frame (the state `D`), then `wakeWaiters` woke the tasks of `readyList D`, and the flow is
`done`. -/
def Ended (Q : TaskRes → Prop) (s s' : State) : Prop :=
  ∃ r D s3, Q r ∧ D.frames = [] ∧ endView D = endView s ∧ D.tasks = s.tasks.modify s.cur (doneTask r) ∧
    WakeRun D (readyList D) s3 ∧ s' = { s3 with flow := .done }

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
theorem taskFrames_congr {s s' : State} (ht : s'.tasks = s.tasks) (hc : s'.cur = s.cur)
    (hm : templFrames s' = templFrames s) (hh : heldFrames s' = heldFrames s) :
    taskFrames s' = taskFrames s := by
  unfold taskFrames otherTaskFrames stackFrames; rw [ht, hc, hm, hh]

/-- The facts of a task end that the stack proof reads. -/
theorem Ended.facts {Q : TaskRes → Prop} {s s' : State} (h : Ended Q s s') :
    s'.frames = [] ∧ s'.flow = .done ∧ s'.cur = s.cur ∧ s'.scopes = s.scopes ∧
      taskFrames s' = taskFrames s ∧ TasksKeep s s' := by
  obtain ⟨r, D, s3, -, hDf, hDv, hDt, hW, rfl⟩ := h
  have e := hW.eq
  simp only [endView, Prod.mk.injEq] at hDv
  refine ⟨e.frames.trans hDf, rfl, e.cur.trans hDv.1, e.scopes.trans hDv.2.2.2.2.1, ?_,
    TasksKeep.of_map fun k => ?_⟩
  rotate_left
  · show (s3.tasks[k]?).map _ = _
    rw [e.sc k, hDt, Array.getElem?_modify]
    split
    · cases s.tasks[k]? <;> rfl
    · rfl
  have h1 : taskFrames { s3 with flow := .done } = taskFrames D := by
    show taskFrames s3 = _
    unfold taskFrames otherTaskFrames
    rw [templFrames_of_conts e.conts, heldFrames_of e.conts e.cur]
    unfold stackFrames
    rw [e.size, e.cur]
    congr 3
    funext i
    split
    · rfl
    · rw [e.tf i]
  rw [h1, taskFrames_congr (s := { s with tasks := s.tasks.modify s.cur (doneTask r) }) hDt hDv.1
    (templFrames_of_conts hDv.2.2.2.2.2.2.2.2) (heldFrames_of hDv.2.2.2.2.2.2.2.2 hDv.1),
    taskFrames_modify_cur]

/-- The end of the task does not change the number of simulations (stage S). -/
theorem Ended.simsz {Q : TaskRes → Prop} {s s' : State} (h : Ended Q s s') :
    s'.sims.size = s.sims.size := by
  obtain ⟨r, D, s3, -, -, hDv, -, hW, rfl⟩ := h
  simp only [endView, Prod.mk.injEq] at hDv
  exact hW.eq.simsz.trans (by rw [hDv.2.2.1])

/-- With one task, the end of the task wakes no task. -/
theorem Ended.solo {Q : TaskRes → Prop} {s s' : State} (h : Ended Q s s') (hs : s.tasks.size = 1)
    (hc : s.cur = 0) :
    s'.frames = [] ∧ s'.flow = .done ∧ endView s' = endView s ∧
      ∃ r, s'.tasks = s.tasks.modify s.cur (doneTask r) := by
  obtain ⟨r, D, s3, -, hDf, hDv, hDt, hW, rfl⟩ := h
  have hR : readyList D = [] := by
    have hsz : D.tasks.size = 1 := by rw [hDt]; simp [hs]
    obtain ⟨t, ht⟩ : ∃ t, s.tasks[0]? = some t := ⟨_, Array.getElem?_eq_getElem (by omega)⟩
    have hb : readyB D 0 = false := by
      unfold readyB
      rw [hDt, hc, Array.getElem?_modify]
      simp only [↓reduceIte, ht, Option.map_some, doneTask]
      rfl
    unfold readyList
    rw [hsz]
    simp [hb]
  rw [hR] at hW
  cases hW
  exact ⟨hDf, rfl, hDv, r, hDt⟩

/-- The end of the task after a pop to no frame: the facts of `EndKeep` from the state
`s2` after the pop. -/
theorem endKeep_of_eq {Q : TaskRes → Prop} {s s2 s' : State} (hE : Ended Q s2 s' ∧ EndEq s2 s')
    (hOK : OthersKept s s2) (hbg : BgKeep s s2) (hown : OwnInv s2)
    (hks : s2.kept.size ≤ s2.heap.size) (hnf : NoFresh s2)
    (htf : ∀ w ∈ taskFrames s, w ∈ taskFrames s2) :
    EndKeep s s' := by
  obtain ⟨hE, hh, hk, hcp, hli, hct, hn⟩ := hE
  obtain ⟨hfr, -, hcur, hsco, hT, hTK⟩ := hE.facts
  refine ⟨fun w hw _ l a ha => ?_, ⟨fun a ha => ?_, ?_, ?_, fun j _ hj => ?_, ?_⟩, ?_, ?_,
    fun k r h ho => hnf k r (by rw [← hct]; exact h) (by rw [hcur] at ho; exact ho)⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hOK w hw (htf w hw) l a ha
    refine ⟨?_, by rw [hk]; exact h2, fun v hv n oa hn e => by rw [hli]; exact h3 v hv n oa hn e,
      fun b hb => by have k := h4 b hb; unfold Keeps at k ⊢; rw [hh]; exact k⟩
    unfold Keeps at h1 ⊢; rw [hh]; exact h1
  · obtain ⟨h1, h2⟩ := hbg.1 a ha
    refine ⟨?_, by rw [hcp]; exact h2⟩
    unfold Keeps at h1 ⊢; rw [hh]; exact h1
  · rw [hct]; exact hbg.2.1
  · rw [hn]; exact hbg.2.2.1
  · obtain ⟨r0, hr0, h1, h2⟩ := hbg.2.2.2.1 j _ hj
    exact ⟨r0, by rw [hct]; exact hr0, h1, h2⟩
  · exact ⟨hbg.2.2.2.2.1.trans (ScopesKeep.of_eqT hsco hcur hTK),
      by rw [hE.simsz]; exact hbg.2.2.2.2.2.1,
      hbg.2.2.2.2.2.2.1.trans (templEq_of_conts hct), hbg.kmA.trans (KMineAll.of_eq hct) hbg.2.1 hbg.2.2.2.2.1.2.1⟩
  · refine own_cells hown hh hk hcp (fun a ha => .inl ?_) (by first | (apply linsUp_of_eq; rw [hli]; done) | (apply linsUp_of_eq; rw [hli]; rfl) | (rw [hli]; exact Nat.le_refl _))
    rcases ha with ⟨w, hw, l, hl⟩ | ⟨w, hw, l, hl⟩
    · rw [hfr] at hw; cases hw
    · refine .inr ⟨w, ?_, l, hl⟩
      have hw' : w ∈ contFrames s' ++ taskFrames s' := hw
      rw [hT, contFrames_of_conts hct hcur] at hw'
      exact hw'
  · rw [hk, hh]; exact hks

/-- `finishTask` of the running task: no UB, and the wakes of `wakeWaiters` after the
task is done. A child of a scope does not fail here (no `childFailed`). -/
theorem finishTask_safe (s : State) (t : Weft.Sem.Task) (ht : s.tasks[s.cur]? = some t)
    (r : TaskRes) (hr : t.scope = none ∨ ∀ m, r ≠ .failed m) (hnb : NoBlocked s) :
    Safe (finishTask s.cur r) s fun _ s' =>
      WakeRun (doneState s r) (readyList (doneState s r)) s' := by
  have e : StateT.run (ExceptT.run (finishTask s.cur r)) s =
      StateT.run (ExceptT.run wakeWaiters) (doneState s r) := by
    rcases t with ⟨fr, st, w, sw, sc, res, hd, cn, wk, wt, ws, sus, sm⟩
    unfold finishTask taskOf setTask
    simp only [run_bind, run_get, ht, run_pure, run_modify, beq_self_eq_true, ↓reduceIte]
    rcases hr with h | h
    · simp only at h; subst h; rfl
    · cases r with
      | ok v => cases sc <;> rfl
      | failed m => exact absurd rfl (h m)
      | cancelled => cases sc <;> rfl
  exact (safe_congr2 _ _ s _ _ e).mpr (wakeWaiters_safe _ (wakeOk_done hnb r))

/-- The end of the running task with a value: no UB, and the task ended. -/
theorem endTask_safe (env : Env) (v : Val) (s : State) (t : Weft.Sem.Task)
    (ht : s.tasks[s.cur]? = some t) (hh : t.handle ≠ .aborted ∨ NoLin v) (hnb : NoBlocked s) :
    Safe (endTask env v) s fun _ s' => Ended (· = .ok v) s s' ∧ EndEq s s' := by
  have e : StateT.run (ExceptT.run (endTask env v)) s =
      StateT.run (ExceptT.run (finishTask s.cur (.ok v) >>= fun _ =>
        modify fun s => { s with flow := .done })) s := by
    unfold endTask taskOf
    simp only [run_bind, run_get, ht, run_pure]
    by_cases ha : t.handle = .aborted
    · -- The unwinder ended the handle (stage X3): the result has no linear value.
      have hb : (t.handle != .aborted) = false := by rw [ha]; rfl
      have hn : StateT.run (ExceptT.run (abortFound env [])) s = (.ok [], s) := rfl
      simp only [hb, Bool.false_eq_true, ↓reduceIte, run_bind,
        run_extractLinear_noLin' s (hh.resolve_left fun h => h ha), hn, List.isEmpty_nil]
    · have hb : (t.handle != .aborted) = true := by
        cases h : t.handle <;> first | rfl | exact absurd h ha
      simp only [hb, ↓reduceIte, run_bind]
      rfl
  refine (safe_congr _ _ s _ e).mpr ?_
  refine safe_bind _ _ s _ _ (finishTask_safe s t ht (.ok v) (.inr fun _ h => by cases h) hnb) ?_
  intro _ s3 hW
  refine safe_modify _ _ _ ⟨⟨.ok v, doneState s (.ok v), s3, rfl, rfl, rfl, rfl, hW, rfl⟩, ?_⟩
  have e := hW.eq
  exact ⟨e.heap, e.kept, e.capture, e.lins, e.conts, e.nextId⟩

/-- The result `r` of the running task of `s` fits the shape of its record (M10 part 3, step
3f), or the task is in no scope (so no task handle names it), or the task failed or was
cancelled in a program whose bodies can abort (stage X4). -/
def ResFitsR (env : Env) (tys : Tys) (B : BodyId → Prop) (s : State) (r : TaskRes) : Prop :=
  (∃ x : Weft.Sem.Task, s.tasks[s.cur]? = some x ∧ x.scope = none) ∨
    ((∀ k, ShapeT s s.cur (some k) → ∃ v, r = .ok v ∧ ValOk k v) ∧ ∀ v, r = .ok v → NoLin v) ∨
    (((∃ m, r = .failed m) ∨ r = .cancelled) ∧ AllAbort env tys B ∧ ¬ NoScopes env B)

/-- The end of the task (the end of stage M5): at the `Return` of the last frame, a
step of a stack of the fragment has no UB. The task ends: no frame is left and the
flow of the task is `done`. -/
theorem stack_last (env : Env) (tys : Tys) (B : BodyId → Prop)
    (ann : BodyId → CellAnn × CellAnn) (hP : ProgFrag env tys B ann) (s : State)
    (hs : StackInv env tys B ann s) (hl : LastReturn env s) (t : Weft.Sem.Task)
    (ht : s.tasks[s.cur]? = some t) (hh : t.handle = .aborted → t.scope ≠ none)
    (hnb : NoBlocked s) (hO : Others s) :
    Safe (step env) s fun _ s' => Ended (ResFitsR env tys B s) s s' ∧ EndKeep s s' := by
  rcases hs with ⟨⟨f, ws, bd, hfr, hB, hb, hat, -, hch, -⟩, hnf⟩ | hf | ⟨⟨r, ⟨fs, hu⟩, -⟩, -⟩ | hD |
    ⟨_, _, _, ⟨_, hT⟩, -⟩ | ⟨_, _, _, _, ⟨_, hTH⟩, -⟩ | hTF | ⟨hFK, -⟩ | hFC
  rotate_right
  · exfalso
    obtain ⟨_, _, _, hfr', -⟩ := hl
    obtain ⟨_, _, _, _, _, hfr⟩ := freshCall_frames hFC
    rw [hfr] at hfr'; simp at hfr'
  rotate_right
  · exfalso
    obtain ⟨_, _, _, hfr', -⟩ := hl
    obtain ⟨_, _, _, _, hfr, -⟩ := hFK
    rw [hfr] at hfr'; simp at hfr'
  rotate_right
  · exact absurd hl (unwTF_not_end hTF).2
  rotate_right
  · -- An unwinding after a timeout is not a code frame alone (U5e).
    exfalso
    obtain ⟨_, _, _, hfr', -⟩ := hl
    rcases hTH with ⟨⟨_, _, _, _, _, _, hfr, -⟩ | ⟨_, _, _, _, _, hfr, -⟩, -⟩ <;> rw [hfr] at hfr' <;> simp at hfr'
  rotate_right
  · -- An unwinding after a timeout is not a code frame alone.
    exfalso
    obtain ⟨_, _, _, hfr', -⟩ := hl
    rcases hT with ⟨⟨_, _, _, _, _, _, hfr, -⟩ | ⟨_, _, _, _, _, hfr, -⟩, -⟩ <;> rw [hfr] at hfr' <;> simp at hfr'
  rotate_left; rotate_left; rotate_left
  · -- An unwinding on a frame is not a code frame alone.
    exfalso
    obtain ⟨_, _, _, hfr', -⟩ := hl
    obtain ⟨_, _, _, _, _, _, _, _, hU, -⟩ := hD
    rcases hU with ⟨_, ⟨_, _, _, _, _, _, hfr, -⟩ | ⟨_, _, _, _, _, hfr, -⟩, -⟩ <;> rw [hfr] at hfr' <;> simp at hfr'
  rotate_left; rotate_left
  · -- An unwinding is not a code frame alone.
    exfalso
    obtain ⟨_, _, _, hfr', -⟩ := hl
    rcases hu with ⟨⟨_, _, _, _, _, _, hfr, -⟩ | ⟨_, _, _, _, _, hfr, -⟩, -⟩ <;> rw [hfr] at hfr' <;> simp at hfr'
  rotate_left
  · -- A clause with a fresh continuation has frames below it.
    exfalso
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hfr, hws, -⟩ := hf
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
  -- The result has the shape of the record (step 3f, stage SR): the bottom body has
  -- `RetAll`, and `ChildRet` gives the shape of the record.
  have hfits : ResFitsR env tys B s (.ok v) := by
    rcases hch.2 with h | ⟨cb, hcb, hra, -, hsh⟩
    · exact .inl h
    · rw [hb] at hcb; cases hcb
      have hv0 : ∀ k, kindOf tys bd bd.ret = some k → ValOk k v := by
        intro k hkd
        obtain ⟨a', v', k', ha', hv', hk', hvk⟩ := hinv.init bd.ret hret (refKindOf_of_kind hkd)
          (vecOf_of_kind hkd) (vrefOf_of_kind hkd) (ownOf_of_kind hkd) (fnOf_of_kind hkd)
          (kontOf_of_kind hkd) (scpOf_of_kind hkd) (tskOf_of_kind hkd) (itrOf_of_kind hkd) (srefOf_of_kind hkd)
        rw [ha] at ha'; cases ha'
        rw [hv] at hv'; cases hv'
        rw [hkd] at hk'; cases hk'
        exact hvk
      obtain ⟨k0, hk0⟩ := hra
      exact .inr (.inl ⟨fun k hk => ⟨v, rfl, hv0 k (hk.uniq hsh).symm⟩, fun w e => by
        cases e
        exact noLin_of_valOk' (hv0 k0 hk0) (kindOf_depth hk0)⟩)
  have hhv : t.handle ≠ .aborted ∨ NoLin v := by
    by_cases ha : t.handle = .aborted
    · refine .inr ?_
      rcases hfits with ⟨x, hx, hxs⟩ | h | ⟨⟨m, h⟩ | h, -⟩
      · rw [ht] at hx; cases hx; exact absurd hxs (hh ha)
      · exact h.2 v rfl
      · cases h
      · cases h
    · exact .inl ha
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
      run_endFrame env _ f bd hb hown1 hcl1 hnd1 (ownList_noTask hinv a hax ha (hfrag.noTskAtRet hblk hc0 hk))]
    rw [run_pop _ (.code f) [] (by rw [frames_endState]; exact hfr)]
    rfl
  unfold Safe; rw [e]
  have hv2 : schedView s2 = schedView s :=
    (calm_endState (storeCell s a .moved) (ownList (storeCell s a .moved) bd f)).1
  have ht2 : s2.tasks = s.tasks := congrArg (·.1) hv2
  have hc2 : s2.cur = s.cur := congrArg (·.2.1) hv2
  have hPct : s2.conts = s.conts := by
    show (endState (storeCell s a .moved) (ownList (storeCell s a .moved) bd f)).conts = _
    rw [endState_eq]; rfl
  have he2 : endView s2 = endView s := by
    simp only [schedView, Prod.mk.injEq] at hv2
    simp only [endView, hv2, hPct]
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
  have hPn : s2.nextId = s.nextId := by
    show (endState (storeCell s a .moved) (ownList (storeCell s a .moved) bd f)).nextId = _
    rw [endState_eq]; rfl
  have hPsc : s2.scopes = s.scopes := by
    show (endState (storeCell s a .moved) (ownList (storeCell s a .moved) bd f)).scopes = _
    rw [endState_eq]; rfl
  have hPcur : s2.cur = s.cur := by
    show (endState (storeCell s a .moved) (ownList (storeCell s a .moved) bd f)).cur = _
    rw [endState_eq]; rfl
  have hPsm : s2.sims = s.sims := by
    show (endState (storeCell s a .moved) (ownList (storeCell s a .moved) bd f)).sims = _
    rw [endState_eq]; rfl
  have hncP : contFrames s2 = [] := by
    rw [contFrames_of_conts hPct hPcur]; exact hnc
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
      (by rw [hPs, storeCell_size]) (fun x hx => ?_) (by first | (apply linsUp_of_eq; rw [hPl]; done) | (apply linsUp_of_eq; rw [hPl]; rfl) | (rw [hPl]; exact Nat.le_refl _))
      (Nat.le_of_eq (by rw [hPct]; rfl))
    rcases heap_endState_ch _ _ x hx with h | ⟨y, hy, hm⟩
    · refine ⟨fun hx' => ?_, Or.inl (hcl1 x h)⟩
      obtain ⟨w, hw, l', hl'⟩ := frR _ hx'
      exact (hnfR w hw l' x hl').1 h
    · refine ⟨fun hx' => ?_, Or.inr ⟨y, hcl1 y hy, fun hy' => ?_, hm⟩⟩
      · obtain ⟨w, hw, l', hl'⟩ := frR _ hx'
        exact hcb x (hcsR w hw l' x hl') y hy hm
      · obtain ⟨w, hw, l', hl'⟩ := frR _ hy'
        exact (hnfR w hw l' y hl').1 hy
  have hOK : OthersKept s s2 := fun w hw _ l' x hx => by
    obtain ⟨h1, h2⟩ := hnfR w hw l' x hx
    refine ⟨keeps_of_eq (hPh x h1 h2 (hcb x (hcsR w hw l' x hx))), by rw [hPk],
      linKeepAt_of_eq hPl, fun y hy => keeps_of_eq ?_⟩
    -- A buffer of a cell of another task keeps its value.
    have hxc1 := hcsR w hw l' x hx
    have hy1 : y ∈ bufsAt (storeCell s a .moved).heap x := by
      rw [bufsAt_store_other hinv.own hxc1 (isCell_top hinv.top ha) h2]; exact hy
    have hyc := (hown1.out x y hxc1 hy1).1
    exact hPh y (fun hm => hyc (hcl1 y hm)) (fun e => hyc (by rw [e]; exact isCell_top ht1 ha))
      fun z hz hm => hown1.disj x z hxc1 (hcl1 z hz) (fun e => h1 (e ▸ hz)) y hy1 hm
  have hbg : BgKeep s s2 := by
    refine ⟨fun c hc => ⟨keeps_of_eq (hPh c (fun hm => ?_) (fun e => ?_) fun y hy hm => ?_),
      by rw [hPc]; exact hc⟩, by rw [hPct]; exact Nat.le_refl _, by rw [hPn]; exact Nat.le_refl _,
      fun j _ hj => ?_, ScopesKeep.of_eq hPsc hPcur, Nat.le_of_eq (by rw [hPsm]),
      templEq_of_conts hPct, KMineAll.of_eq hPct⟩
    · obtain ⟨j, hj⟩ := mem_ownList hm
      have hc' := hinv.own.capC c (isCell_top ⟨_, hfr⟩ hj)
      rw [hc'] at hc; cases hc
    · subst e; rw [hinv.own.capC c (isCell_top hinv.top ha)] at hc; cases hc
    · have hc' := hown1.capB y c (hcl1 y hy) hm
      have hcs : (storeCell s a .moved).capture = s.capture := rfl
      rw [hcs, hc] at hc'; cases hc'
    · obtain ⟨r0, hr0, h1, h2⟩ := hj
      exact ⟨r0, by rw [hPct]; exact hr0, h1, h2⟩
  refine safe_mono _ _ _ _ (endTask_safe env v s2 t (by rw [ht2, hc2]; exact ht) hhv
    (hnb.congr ht2 hc2)) ?_
  rintro _ s' ⟨⟨w, D, s3, hw, h1, h3, h4, h5, h6⟩, hE⟩
  have hw' : w = .ok v := hw
  exact ⟨⟨w, D, s3, by rw [hw']; exact hfits, h1, h3.trans he2, by rw [h4, ht2, hc2], h5, h6⟩,
    endKeep_of_eq (Q := (· = TaskRes.ok v)) ⟨⟨w, D, s3, hw, h1, h3, h4, h5, h6⟩, hE⟩ hOK hbg hownP (by rw [hPk, hPs]; exact hinv.ksz)
      (htf := fun _ h => htP ▸ h)
      fun k r h ho => hnf k r (by rw [← hPct]; exact h) (by rw [hPcur] at ho; exact ho)⟩

/-- The end of an unwinding of the task (M9 step D part 3): no UB, and the task ends
with the result of the unwinding. A child of a scope ends here only with a cancel: the end
of a child that failed changes other tasks (`fail_end`). -/
theorem unwEnd_safe (env : Env) {tys : Tys} {B : BodyId → Prop} (s : State) (r : TaskRes) (pre : Bool)
    (hfr : s.frames = [.unwind [] [] (.finish r) pre []]) (t : Weft.Sem.Task)
    (ht : s.tasks[s.cur]? = some t)
    (hsc : t.scope = none ∨ (r = .cancelled ∧ AllAbort env tys B ∧ ¬ NoScopes env B)) (hnb : NoBlocked s)
    (hown : OwnInv s) (hks : s.kept.size ≤ s.heap.size) (hnf : NoFresh s) :
    Safe (step env) s fun _ s' => Ended (ResFitsR env tys B s) s s' ∧ EndKeep s s' := by
  have hOK : OthersKept s s := fun _ _ _ _ _ _ => ⟨keeps_of_eq rfl, rfl, linKeepAt_of_eq rfl, fun _ _ => keeps_of_eq rfl⟩
  have hbg : BgKeep s s :=
    ⟨fun _ h => ⟨keeps_of_eq rfl, h⟩, Nat.le_refl _, Nat.le_refl _, fun _ _ h => h, ScopesKeep.refl _,
      Nat.le_refl _, .refl _, KMineAll.of_eq rfl⟩
  let s0 : State := { s with frames := [] }
  have e : StateT.run (ExceptT.run (step env)) s =
      StateT.run (ExceptT.run (finishTask s0.cur r >>= fun _ =>
        modify fun s => { s with flow := .done })) s0 := by
    rw [run_step_pre env s _ _ _ pre _ hfr fun _ => noPend_nil s]
    unfold unwindStep
    simp only [run_bind, run_get, Bool.not_true, Bool.false_eq_true, ↓reduceIte, run_modify]
    rfl
  refine (safe_congr2 _ _ s _ _ e).mpr ?_
  have ht0 : s0.tasks[s0.cur]? = some t := ht
  refine safe_bind _ _ s0 _ _ (finishTask_safe s0 t ht0 r
    (hsc.imp id fun h m e => by rw [h.1] at e; cases e) (hnb.congr rfl rfl)) ?_
  intro _ s3 hW
  have hE' : Ended (ResFitsR env tys B s) s { s3 with flow := .done } :=
    ⟨r, doneState s0 r, s3,
      hsc.elim (fun h => .inl ⟨t, ht, h⟩) (fun h => .inr (.inr ⟨.inr h.1, h.2⟩)), rfl, rfl, rfl, hW, rfl⟩
  have e2 := hW.eq
  refine safe_modify _ _ _ ⟨hE', endKeep_of_eq (s2 := s) ⟨hE', e2.heap, e2.kept, e2.capture,
    e2.lins, e2.conts, e2.nextId⟩ hOK hbg hown hks hnf (fun _ h => h)⟩

/-- At the end of an unwinding (`UnwEnd`), the task ends with a result that is not a value,
and the program can abort. -/
theorem unwEnd_facts {env : Env} {tys : Tys} {B : BodyId → Prop} {ann : BodyId → CellAnn × CellAnn}
    {s : State} (hs : StackInv env tys B ann s) {after : After} {pre : Bool}
    (hfr : s.frames = [.unwind [] [] after pre []]) :
    ∃ r, after = .finish r ∧ EndR r ∧ AllAbort env tys B ∧ NoFresh s := by
  have he : UnwEnd s := ⟨after, pre, hfr⟩
  rcases hs with ⟨⟨f, ws, _, hfr', -⟩, -⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hfr', -⟩ |
    ⟨⟨r, ⟨_, hA, hU⟩, -, her⟩, haa⟩ | ⟨_, _, _, _, _, _, _, _, ⟨_, hA, -⟩, -⟩ | h | h | h | ⟨hF, -⟩ |
    hFC
  rotate_right
  · obtain ⟨_, _, _, _, _, hfr2⟩ := freshCall_frames hFC
    rw [hfr] at hfr2; cases hfr2
  rotate_right
  · obtain ⟨_, _, _, _, hfr2, -⟩ := hF
    rw [hfr] at hfr2; cases hfr2
  · rw [hfr] at hfr'; simp at hfr'
  · rw [hfr] at hfr'; simp at hfr'
  · exact ⟨r, (unwAt_end hA hfr (.inr fun g ys e => by cases e)).2.2.1, her, haa, hU.nf⟩
  · cases (unwAt_end hA hfr (.inr fun g ys e => by cases e)).2.1
  · exact absurd he (unwT_not_end h)
  · exact absurd he (unwTH_not_end h)
  · exact absurd he (unwTF_not_end h).1

/-- The step from `s` to `s'` blocked the task at a call of `sleep` (M10 part 1): the
state `W` before the block has the stack `SleepInv`, or `SleepF` in a clause whose
continuation is fresh (U5g.7 part 2), and the view of the scheduler of `s`. -/
def Slept (env : Env) (tys : Tys) (B : BodyId → Prop) (ann : BodyId → CellAnn × CellAnn)
    (s s' : State) : Prop :=
  ∃ W ms t, SleepAny env tys B ann W ∧ s.tasks[s.cur]? = some t ∧
    s' = sleptState W t.waitSeq ms ∧ schedView W = schedView s ∧ OthersStep s W

/-- A step at a call of `with_timeout` (U5d): the stack after it is of the fragment, and
the step adds a timeout timer (`TimerAdd`). -/
def Timed (env : Env) (tys : Tys) (B : BodyId → Prop) (ann : BodyId → CellAnn × CellAnn)
    (s s' : State) : Prop :=
  (StackInv0 env tys B ann s ∧ AtTimeoutC env tys B ann s) ∧
    (StackInv0 env tys B ann s' ∧ NoFresh s' ∧ TimerAdd s s') ∧ OthersStep s s'

/-- A step at a call of `sim.run` (stage S): the stack after it is of the fragment, and
the step adds a simulation (`SimAdd`). -/
def Simmed (env : Env) (tys : Tys) (B : BodyId → Prop) (ann : BodyId → CellAnn × CellAnn)
    (s s' : State) : Prop :=
  (StackInv0 env tys B ann s ∧ AtSimC env tys B ann s) ∧
    (StackInv0 env tys B ann s' ∧ NoFresh s' ∧ SimAdd s s') ∧ OthersStep s s'

/-- A step at a call of `sleep` in a clause with a fresh continuation after which a mark
fires or a cancel aborts the task (U5g.3, P6): the state is the start of the unwinding of
`FreshW`, whose first step can wait for children. -/
def FreshSt (env : Env) (tys : Tys) (B : BodyId → Prop) (ann : BodyId → CellAnn × CellAnn)
    (s s' : State) : Prop :=
  (FreshW env tys B ann s' ∧ Steady s s') ∧
    (OthersKept s s' ∧ Others s' ∧ BgKeepG (TemplOut env tys B ann) s s' ∧ MarkFrom s s') ∧
    s'.flow = s.flow

/-- A step of a task whose stack is of the fragment has no UB. After it, the stack is
of the fragment again, the task has ended with no frame, or the task sleeps, or the task
starts an unwinding of `FreshW`. -/
theorem task_step (env : Env) (tys : Tys) (B : BodyId → Prop)
    (ann : BodyId → CellAnn × CellAnn) (hP : ProgFrag env tys B ann) (s : State)
    (hs : StackInv env tys B ann s) (t : Weft.Sem.Task)
    (ht : s.tasks[s.cur]? = some t) (hh : t.handle = .aborted → t.scope ≠ none)
    (hsw : t.simWorker = 0)
    (hsc : t.scope = none ∨ (¬ NoScopes env B ∧ ¬ NoSpawnE env))
    (hcs : t.cancel = true → AllAbort env tys B ∧ t.scope ≠ none)
    (hso : ScopesOk env tys B s) (hkw : NoWait s)
    (hnb : NoBlocked s) (hO : Others s) (hT : TemplsOk env tys B ann s) (hTS : TemplSepO s)
    (hnsp : ¬ ((StackInv0 env tys B ann s ∧ NoFresh s) ∧ AtTask env s))
    (hfe : ∀ m pre, s.frames = [.unwind [] [] (.finish (.failed m)) pre []] → t.scope = none)
    (hnfk : ¬ (ForkTop env tys B ann s ∧ NoFresh s)) :
    Safe (step env) s fun _ s' =>
      ((StackInv env tys B ann s' ∧ Steady s s') ∧
        (OthersKept s s' ∧ Others s' ∧ BgKeepG (TemplOut env tys B ann) s s' ∧ MarkFrom s s') ∧
        (s'.flow = s.flow ∨ (StackInv0 env tys B ann s' ∧ NoFresh s' ∧ PreMoveS env tys s') ∨
          (t.cancel = true ∧ UnwF env s' ∧ AllAbort env tys B) ∨ UnwT env tys B s' ∨
            UnwTH env tys B ann s')) ∨
        (Ended (ResFitsR env tys B s) s s' ∧ EndKeep s s') ∨
        Slept env tys B ann s s' ∨ Waited env tys B ann s s' ∨ Timed env tys B ann s s' ∨
          Simmed env tys B ann s s' ∨ FreshSt env tys B ann s s' := by
  have hca : t.cancel = true → AllAbort env tys B := fun h => (hcs h).1
  by_cases hsm : (StackInv0 env tys B ann s ∧ NoFresh s) ∧ AtSimC env tys B ann s
  · obtain ⟨⟨h0, hnf⟩, hat⟩ := hsm
    exact safe_mono _ s _ _ (sim_step env tys B ann hP s h0 hnf hat t ht hsw hO) fun _ _ h =>
      .inr (.inr (.inr (.inr (.inr (.inl ⟨⟨h0, hat⟩, h⟩)))))
  by_cases htc : (StackInv0 env tys B ann s ∧ NoFresh s) ∧ AtTimeoutC env tys B ann s
  · obtain ⟨⟨h0, hnf⟩, hat⟩ := htc
    exact safe_mono _ s _ _ (timeout_step env tys B ann hP s h0 hnf hat hO) fun _ _ h =>
      .inr (.inr (.inr (.inr (.inl ⟨⟨h0, hat⟩, h⟩))))
  by_cases hsl : (StackInv0 env tys B ann s ∧ NoFresh s) ∧ AtSleep env tys ann s
  · obtain ⟨⟨h0, hnf⟩, hat⟩ := hsl
    refine safe_mono _ s _ _ (sleep_step env tys B ann hP s h0 hnf hat t ht hca hso hO) ?_
    rintro _ s' (⟨W, ms, hW, rfl, hv⟩ | h | h)
    · exact .inr (.inr (.inl ⟨W, ms, t, .inl hW, ht, rfl, hv⟩))
    · exact .inl ⟨⟨.inr (.inr (.inl h.1.1)), h.1.2.steady⟩, others_okT hO hT h.2 h.1.2.steady,
        .inl h.1.2.2⟩
    · exact .inl ⟨⟨.ofT h.1.1, h.1.2.steady⟩, others_okT hO hT h.2 h.1.2.steady, .inl h.1.2.flow⟩
  -- A `sleep` in a clause whose continuation is fresh (U5g.7 part 2).
  by_cases hfz : FreshInv env tys B ann s ∧ AtSleepT env s ∧
      ¬ ∀ f ws, s.frames = .code f :: ws → ∀ bd blk, env.prog.bodies[f.body]? = some bd →
        bd.blocks[f.block]? = some blk → f.stmt < blk.stmts.size
  · obtain ⟨hf, hat, hk0⟩ := hfz
    refine safe_mono _ s _ _ (sleep_fresh_step env tys B ann hP s hf hat hk0 t ht hca hso hO) ?_
    rintro _ s' (⟨W, ms, hW, rfl, hv⟩ | h)
    · exact .inr (.inr (.inl ⟨W, ms, t, .inr hW, ht, rfl, hv⟩))
    · exact .inr (.inr (.inr (.inr (.inr (.inr ⟨⟨h.1.1, h.1.2.steady⟩,
        others_okT hO hT h.2 h.1.2.steady, h.1.2.flow⟩)))))
  by_cases hwt : (StackInv0 env tys B ann s ∧ NoFresh s) ∧ AtWaitB env s
  · obtain ⟨⟨h0, hnf⟩, hw⟩ := hwt
    refine safe_mono _ s _ _ (wait_step env tys B ann hP s h0 hnf hw t ht hca hso hO) ?_
    rintro _ s' (h | h | h | h)
    rotate_right
    · -- The owner saw the failure of a child (stage X4).
      exact .inl ⟨⟨h.1.1.elim (fun h => .inr (.inl h)) fun h => .inr (.inr (.inl h)),
        h.1.2.steady⟩, others_okT hO hT h.2 h.1.2.steady, .inl h.1.2.flow⟩
    · exact .inr (.inr (.inr (.inl h)))
    · exact .inl ⟨⟨.inr (.inr (.inl h.1.1)), h.1.2.steady⟩, others_okT hO hT h.2 h.1.2.steady,
        .inl h.1.2.2⟩
    · exact .inl ⟨⟨.ofT h.1.1, h.1.2.steady⟩, others_okT hO hT h.2 h.1.2.steady, .inl h.1.2.flow⟩
  by_cases hl : LastReturn env s
  · exact safe_mono _ s _ _ (stack_last env tys B ann hP s hs hl t ht hh hnb hO)
      fun _ _ h => Or.inr (.inl h)
  by_cases he : UnwEnd s
  · -- An unwinding to the end of the task. A child of a scope that failed is not here (`hfe`).
    obtain ⟨after, pre, hfr⟩ := he
    obtain ⟨r, rfl, her, haa, hnf⟩ := unwEnd_facts hs hfr
    have hsr : t.scope = none ∨ (r = .cancelled ∧ AllAbort env tys B ∧ ¬ NoScopes env B) := by
      rcases hsc with h | h
      · exact .inl h
      cases r with
      | ok v => exact absurd rfl (her v)
      | failed m => exact .inl (hfe m pre hfr)
      | cancelled => exact .inr ⟨rfl, haa, h.1⟩
    exact safe_mono _ s _ _ (unwEnd_safe env s r pre hfr t ht hsr hnb (stackInv_own hs).1
      (stackInv_own hs).2 hnf) fun _ _ h => Or.inr (.inl h)
  exact safe_mono _ s _ _ (stack_step env tys B ann hP s hs hl he t ht hsw hca hso
    (fun h0 hnf ha => hsl ⟨⟨h0, hnf⟩, ha⟩) hO hT hTS (fun h0 hnf hw => hwt ⟨⟨h0, hnf⟩, hw⟩)
    (fun h0 hnf ha => hnsp ⟨⟨h0, hnf⟩, ha⟩) (fun h0 hnf ha => htc ⟨⟨h0, hnf⟩, ha⟩)
    (fun h0 hnf ha => hsm ⟨⟨h0, hnf⟩, ha⟩)
    (fun hf ha => Classical.byContradiction fun hn => hfz ⟨hf, ha, hn⟩) hcs
    (hsc.imp id And.left) hkw hnfk)
    fun _ _ h => Or.inl h

end Weft.Safety
