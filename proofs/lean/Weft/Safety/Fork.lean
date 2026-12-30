/-
Track M, stage FK: the `Fork` terminator with no fan (a plain `fork`).

The run of a `Fork` terminator reads the branch operands, makes a scope (`newScope`), starts
a task for each branch closure in the scope (`spawnTask`) and sets its handle to
`consumed`, then the frame waits for the result and the `fork` mark goes on top of the
stack. A task starts with `spawnState` (`Spawn.lean`); `forkSpawns` gives the state after
the starts of all the branches (`run_forkLoop`).
-/
import Weft.Safety.Spawn
import Weft.Safety.ForkInv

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

/-- The state `S1` with the new scope of a `fork` from the frame `f`. -/
def forkScoped (S1 : State) (f : Frame) : State :=
  { S1 with scopes := S1.scopes.push { owner := S1.cur, henv := f.henv } }

/-- The state after a `Fork` terminator with no fan (stage FK): `S1` is the state after the
reads of the branch closures `vs`; the scope of the fork is the new scope `S1.scopes.size`;
the tasks of the branches start (`forkSpawns`); the frame `f` waits for the value of
`dest` and goes on at `next`; the `fork` mark goes on top. -/
def forkState (env : Env) (S1 : State) (f : Frame) (ws : List SFrame) (pt : Weft.Sem.Task)
    (vs : List Val) (dest : Place) (next : BlockId) : State :=
  let F := forkSpawns env S1.scopes.size pt (pSim S1.frames pt) (forkScoped S1 f) vs
  { F with frames := .fork S1.scopes.size (forkIds S1.tasks.size vs.length) f.henv ::
      .code { f with pending := some ⟨dest, some next⟩ } :: ws }

theorem forkSpawns_frames {env : Env} {sid : Nat} {pt : Weft.Sem.Task} {so : Option Nat} :
    ∀ (Q : State) (vs : List Val), (forkSpawns env sid pt so Q vs).frames = Q.frames
  | _, [] => rfl
  | Q, v :: vs => (forkSpawns_frames _ vs).trans (forkOne_frames Q v)

/-- The run of a `Fork` terminator with no fan, after the reads of its branch closures
(stage FK). -/
theorem run_fork (env : Env) (bd : Body) (sites : Array SpawnId) (branches : Array Operand)
    (dest : Place) (next : BlockId) (u : Option BlockId) (s S1 : State) (f : Frame)
    (ws : List SFrame) (vs : List Val) (pt : Weft.Sem.Task)
    (hread : StateT.run (ExceptT.run (branches.toList.mapM readOperand)) s = (.ok vs, S1))
    (hfr : S1.frames = .code f :: ws)
    (hnf : (sites.back?.bind fun i => env.prog.spawns[i]?).bind (·.fan) = none)
    (hvs : ∀ v ∈ vs, ForkClo env v) (hpt : S1.tasks[S1.cur]? = some pt)
    (hk : SimTo S1.sims.size (pSim S1.frames pt)) :
    StateT.run (ExceptT.run (execTerm env bd (.Fork sites branches dest next u))) s =
      (.ok (), forkState env S1 f ws pt vs dest next) := by
  unfold execTerm
  simp only [run_bind, hread, hnf]
  have ht : TopIs S1 f := ⟨ws, hfr⟩
  simp only [run_top S1 f ht]
  unfold newScope
  simp only [run_bind, run_get, run_set, run_pure]
  have hpt1 : (forkScoped S1 f).tasks[(forkScoped S1 f).cur]? = some pt := hpt
  have hk1 : SimTo (forkScoped S1 f).sims.size (pSim (forkScoped S1 f).frames pt) := hk
  have e := run_forkLoop env S1.scopes.size pt vs [] (forkScoped S1 f) hvs hpt1 hk1
  simp only [forkScoped] at e
  rw [e]
  dsimp only
  have ht2 : TopIs (forkSpawns env S1.scopes.size pt (pSim S1.frames pt) (forkScoped S1 f) vs) f :=
    ⟨ws, by rw [forkSpawns_frames]; exact hfr⟩
  unfold await
  simp only [forkScoped] at ht2
  simp only [run_bind, run_top _ f ht2, run_setTop _ f _ ht2, push, run_modify]
  simp only [List.nil_append, forkState, forkScoped, withTop]
  rw [forkSpawns_frames, hfr]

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
      s'.scopes[x]? = some sc) :
    ForkTop env tys B ann (swState s' i) := by
  have hfr : (swState s' i).frames = (swState s i).frames := by
    rw [swState_frames _ hi', swState_frames _ hi, htk]
  refine forkTop_keep h hfr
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
      simpa [swState] using hoth x sc hx' ho', rfl, rfl, rfl, rfl⟩)

/-- The stores of `.moved` to the cells `as`, in order (the moves of the branch locals of a
`Fork`, stage FK). -/
def storeMoved (s : State) : List Addr → State
  | [] => s
  | a :: as => storeMoved (storeCell s a .moved) as

theorem storeMoved_frames (s : State) : ∀ as : List Addr, (storeMoved s as).frames = s.frames
  | [] => rfl
  | a :: as => (storeMoved_frames (storeCell s a .moved) as).trans rfl

/-- The reads of the branch operands of a `Fork`, each a move of a plain local of the top
frame, at distinct cells (stage FK): the values of the cells, and each cell has `.moved`. -/
theorem run_readMoves (f : Frame) :
    ∀ (xs : List (LocalId × Addr × Val)) (s : State), TopIs s f →
      (∀ e ∈ xs, PlainLocal f e.1 e.2.1) → (∀ e ∈ xs, s.heap[e.2.1]? = some (some e.2.2)) →
      (xs.map (·.2.1)).Nodup →
      StateT.run (ExceptT.run ((xs.map fun e => Operand.Move ⟨e.1, #[]⟩).mapM readOperand)) s =
        (.ok (xs.map (·.2.2)), storeMoved s (xs.map (·.2.1)))
  | [], s, _, _, _, _ => by simp [storeMoved]; rfl
  | e :: xs, s, ht, hp, hv, hnd => by
    rw [List.map_cons, List.mapM_cons]
    simp only [run_bind, run_readOperand_move s f e.1 e.2.1 e.2.2 ht (hp e (List.mem_cons_self ..))
      (hv e (List.mem_cons_self ..))]
    have hnd' := List.nodup_cons.mp hnd
    have ht' : TopIs (storeCell s e.2.1 .moved) f := by
      obtain ⟨fs, hfs⟩ := ht; exact ⟨fs, hfs⟩
    rw [run_readMoves f xs (storeCell s e.2.1 .moved) ht'
      (fun e' he' => hp e' (List.mem_cons_of_mem _ he')) (fun e' he' => ?_) hnd'.2]
    · simp [storeMoved]; rfl
    · rw [storeCell_heap, if_neg (fun (h : e.2.1 = e'.2.1 ∧ _) => hnd'.1 (by show e.2.1 ∈ _; rw [show e.2.1 = e'.2.1 from h.1]; exact List.mem_map_of_mem (f := fun x => x.2.1) he'))]
      exact hv e' (List.mem_cons_of_mem _ he')

end Weft.Safety
