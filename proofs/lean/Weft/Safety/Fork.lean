/-
Track M, stage FK: the `Fork` terminator with no fan (a plain `fork`).

The run of a `Fork` terminator reads the branch operands, makes a scope (`newScope`), starts
a task for each branch closure in the scope (`spawnTask`) and sets its handle to
`consumed`, then the frame waits for the result and the `fork` mark goes on top of the
stack. A task starts with `spawnState` (`Spawn.lean`); `forkSpawns` gives the state after
the starts of all the branches (`run_forkLoop`).
-/
import Weft.Safety.Spawn

namespace Weft.Safety

open Weft.Sem Weft.IR

/-- The record of task `t` with its handle `consumed` (a branch of a `fork` has no handle
local). -/
def consumeT (X : State) (t : Nat) : State :=
  { X with tasks := X.tasks.modify t fun x => { x with handle := .consumed } }

/-- The state after the start of the task of one branch closure `v` in scope `sid` with
the parent record `pt` and the simulation `so` (stage FK). A value that is not a closure
with a known body keeps the state (the run then does not reach this case:
`run_forkLoop` asks for a good closure). -/
def forkOne (env : Env) (sid : Nat) (pt : Weft.Sem.Task) (so : Option Nat) (Q : State) :
    Val → State
  | .closure c cs _ h =>
    match env.prog.closures[c]? with
    | some d => match env.prog.bodies[d.body]? with
      | some cb => consumeT (spawnState env (allocState Q .moved)
          (spawnFrame d.body cb h Q cs.toArray) sid pt so []) Q.tasks.size
      | none => Q
    | none => Q
  | _ => Q

/-- The state after the starts of the tasks of the branch closures `vs` (stage FK). -/
def forkSpawns (env : Env) (sid : Nat) (pt : Weft.Sem.Task) (so : Option Nat) :
    State → List Val → State
  | Q, [] => Q
  | Q, v :: vs => forkSpawns env sid pt so (forkOne env sid pt so Q v) vs

/-- The task numbers of the branches: one more for each closure, from `n`. -/
def forkIds (n : Nat) (k : Nat) : List Nat := (List.range k).map (n + ·)

/-- A branch closure of a `fork` of the fragment: a closure that owns no cell, of a
closure declaration whose body is an entry body with no parameter (stage FK). -/
def ForkClo (env : Env) (v : Val) : Prop :=
  ∃ (c : ClosureId) (cs : List Addr) (h : HEnv) (d : ClosureDecl) (cb : Body),
    v = .closure c cs [] h ∧ env.prog.closures[c]? = some d ∧
    env.prog.bodies[d.body]? = some cb ∧ EntryOk env d.body cb ∧ (parsOf cb).length = 0

theorem forkOne_frames {env : Env} {sid : Nat} {pt : Weft.Sem.Task} {so : Option Nat}
    (Q : State) (v : Val) : (forkOne env sid pt so Q v).frames = Q.frames := by
  unfold forkOne
  split
  · split
    · split
      · rfl
      · rfl
    · rfl
  · rfl

theorem forkOne_cur {env : Env} {sid : Nat} {pt : Weft.Sem.Task} {so : Option Nat}
    (Q : State) (v : Val) : (forkOne env sid pt so Q v).cur = Q.cur := by
  unfold forkOne
  split
  · split
    · split
      · rfl
      · rfl
    · rfl
  · rfl

theorem forkOne_sims {env : Env} {sid : Nat} {pt : Weft.Sem.Task} {so : Option Nat}
    (Q : State) (v : Val) : (forkOne env sid pt so Q v).sims.size = Q.sims.size := by
  unfold forkOne
  split
  · split
    · split
      · rename_i c cs o h d hd cb hcb
        exact (spawnState_eqs (env := env) (allocState Q .moved) _ sid pt so []).2.2.2.2.2.2.2.2.2.1
      · rfl
    · rfl
  · rfl

/-- The start of a task keeps the record of each old task but the new one. -/
theorem forkOne_old {env : Env} {sid : Nat} {pt : Weft.Sem.Task} {so : Option Nat}
    (Q : State) (v : Val) (hv : ForkClo env v) (j : Nat) (hj : j < Q.tasks.size) :
    (forkOne env sid pt so Q v).tasks[j]? = Q.tasks[j]? := by
  obtain ⟨c, cs, h, d, cb, rfl, hd, hcb, -, -⟩ := hv
  simp only [forkOne, hd, hcb, consumeT]
  rw [Array.getElem?_modify]
  have hne : ¬ (Q.tasks.size = j) := Nat.ne_of_gt hj
  rw [ite_eq_right_iff.mpr (fun e => absurd e hne), spawnState_tasks]
  have hne' : j ≠ (allocState Q .moved).tasks.size := Nat.ne_of_lt hj
  rw [ite_eq_right_iff.mpr (fun e => absurd e hne')]
  rfl

/-- The start of a good branch closure: the run of `spawnTask` and of the change of its
handle gives `forkOne`. -/
theorem run_forkOne (env : Env) (sid : Nat) (pt : Weft.Sem.Task) (Q : State) (v : Val)
    (hv : ForkClo env v) (hpt : Q.tasks[Q.cur]? = some pt)
    (hk : SimTo Q.sims.size (pSim Q.frames pt)) :
    StateT.run (ExceptT.run (do
      let t ← spawnTask env sid v
      setTask t fun x => { x with handle := .consumed }
      pure t : M Nat)) Q = (.ok Q.tasks.size, forkOne env sid pt (pSim Q.frames pt) Q v) := by
  obtain ⟨c, cs, h, d, cb, rfl, hd, hcb, he, hlen⟩ := hv
  have he' : EntryOk env d.body cb := he
  simp only [run_bind, run_spawnTask env Q sid c cs h d cb pt hd he' hlen hpt hk]
  simp only [setTask, run_modify, run_pure, forkOne, hd, hcb, consumeT]

/-- The loop of a `fork` over its branch closures `vs` (stage FK): the tasks get the
numbers from `Q.tasks.size` on, and the state is `forkSpawns`. -/
theorem run_forkLoop (env : Env) (sid : Nat) (pt : Weft.Sem.Task) :
    ∀ (vs : List Val) (ts : List Nat) (Q : State), (∀ v ∈ vs, ForkClo env v) →
      Q.tasks[Q.cur]? = some pt → SimTo Q.sims.size (pSim Q.frames pt) →
      StateT.run (ExceptT.run (forIn vs ts fun fv (r : List Nat) => do
        let t ← spawnTask env sid fv
        setTask t fun x => { x with handle := .consumed }
        pure (ForInStep.yield (r ++ [t])) : M (List Nat))) Q =
        (.ok (ts ++ forkIds Q.tasks.size vs.length),
          forkSpawns env sid pt (pSim Q.frames pt) Q vs)
  | [], ts, Q, _, _, _ => by simp [forkIds, forkSpawns]; rfl
  | v :: vs, ts, Q, hvs, hpt, hk => by
    have hv := hvs v (List.mem_cons_self ..)
    have hcq : Q.cur < Q.tasks.size := lt_of_getElem? hpt
    obtain ⟨c, cs, h, d, cb, rfl, hd, hcb, he, hlen⟩ := hv
    have e1 : StateT.run (ExceptT.run (do
        let t ← spawnTask env sid (.closure c cs [] h)
        setTask t fun x => { x with handle := .consumed }
        pure t : M Nat)) Q =
        (.ok Q.tasks.size, forkOne env sid pt (pSim Q.frames pt) Q (.closure c cs [] h)) :=
      run_forkOne env sid pt Q _ ⟨c, cs, h, d, cb, rfl, hd, hcb, he, hlen⟩ hpt hk
    generalize hQ' : forkOne env sid pt (pSim Q.frames pt) Q (.closure c cs [] h) = Q' at e1
    have hfr : Q'.frames = Q.frames := hQ' ▸ forkOne_frames Q _
    have hcur : Q'.cur = Q.cur := hQ' ▸ forkOne_cur Q _
    have hsm : Q'.sims.size = Q.sims.size := hQ' ▸ forkOne_sims Q _
    have hpt' : Q'.tasks[Q'.cur]? = some pt := by
      rw [hcur, ← hQ', forkOne_old Q _ ⟨c, cs, h, d, cb, rfl, hd, hcb, he, hlen⟩ _ hcq]; exact hpt
    have hsz : Q'.tasks.size = Q.tasks.size + 1 := by
      rw [← hQ']; simp only [forkOne, hd, hcb, consumeT, Array.size_modify]
      exact spawnState_size (env := env) (allocState Q .moved) _ sid pt _ []
    have hk' : SimTo Q'.sims.size (pSim Q'.frames pt) := by rw [hsm, hfr]; exact hk
    have e2 : StateT.run (ExceptT.run ((do
        let t ← spawnTask env sid (.closure c cs [] h)
        setTask t fun x => { x with handle := .consumed }
        pure (ForInStep.yield (ts ++ [t])) : M (ForInStep (List Nat))))) Q =
        (.ok (.yield (ts ++ [Q.tasks.size])), Q') := by
      have e3 : (do
          let t ← spawnTask env sid (.closure c cs [] h)
          setTask t fun x => { x with handle := .consumed }
          pure (ForInStep.yield (ts ++ [t])) : M (ForInStep (List Nat))) =
          ((do
            let t ← spawnTask env sid (.closure c cs [] h)
            setTask t fun x => { x with handle := .consumed }
            pure t : M Nat) >>= fun t => pure (ForInStep.yield (ts ++ [t]))) := by
        simp only [bind_assoc, pure_bind]
      rw [e3, run_bind, e1]; rfl
    rw [List.forIn_cons, run_bind, e2]
    show StateT.run (ExceptT.run (forIn vs (ts ++ [Q.tasks.size]) _)) Q' = _
    rw [run_forkLoop env sid pt vs (ts ++ [Q.tasks.size]) Q'
      (fun w hw => hvs w (List.mem_cons_of_mem _ hw)) hpt' hk', hsz, hfr]
    have hids : [Q.tasks.size] ++ forkIds (Q.tasks.size + 1) vs.length =
        forkIds Q.tasks.size (vs.length + 1) := by
      simp only [forkIds, List.range_succ_eq_map, List.map_cons, List.map_map, Nat.add_zero,
        List.singleton_append]
      congr 1
      apply List.map_congr_left
      intro x _
      simp only [Function.comp]; omega
    rw [List.append_assoc, hids, ← hQ']
    rfl

end Weft.Safety
