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

/-- The tasks `ts` of a `fork` of scope `sid`: task number `k` has the scope `sid` and the
result shape `ks[k]` (stage FK). -/
def ForkTasks (s : State) (sid : Nat) (ts : List Nat) (ks : List VTy) : Prop :=
  ts.length = ks.length ∧ ∀ (k t : Nat), ts[k]? = some t →
    ∃ x : Weft.Sem.Task, s.tasks[t]? = some x ∧ x.scope = some sid ∧ x.shape = ks[k]?

theorem ForkTasks.keep {s s' : State} {sid : Nat} {ts : List Nat} {ks : List VTy}
    (h : ForkTasks s sid ts ks) (ht : TasksOld s s') : ForkTasks s' sid ts ks := by
  refine ⟨h.1, fun k t hk => ?_⟩
  obtain ⟨x, hx, hs, hsh⟩ := h.2 k t hk
  obtain ⟨x', hx', hs', hsh'⟩ := ht t x hx
  exact ⟨x', hx', hs'.trans hs, hsh'.trans hsh⟩

/-- Frame `g` (with the frames `fs` below it) waits at a `Fork` of the fragment for the
results of the tasks `ts` of scope `sid` (stage FK): as `Waits`, with the `Fork` terminator
in place of a call, and a destination local of a tuple shape `ks` with the result shapes of
the tasks. -/
structure ForkWaits (env : Env) (tys : Tys) (B : BodyId → Prop) (ann : BodyId → CellAnn × CellAnn)
    (s : State) (g : Frame) (fs : List SFrame) (sid : Nat) (ts : List Nat) : Prop where
  views : ∀ bd, env.prog.bodies[g.body]? = some bd → ViewsOk tys bd s g fs
  inB : B g.body
  owned : g.owned = []
  kont : TopKont env s (waitTop g) fs
  pos : ∃ (bd : Body) (blk : Block) (c0 i0 : Cells) (sites : Array SpawnId)
      (branches : Array Operand) (l : LocalId) (n : BlockId) (u : Option BlockId) (ks : List VTy),
    env.prog.bodies[g.body]? = some bd ∧ bd.blocks[g.block]? = some blk ∧
    (ann g.body).1[g.block]? = some (some c0) ∧ (ann g.body).2[g.block]? = some (some i0) ∧
    blk.cleanup = false ∧ g.stmt = blk.stmts.size ∧
    blk.term.kind = .Fork sites branches ⟨l, #[]⟩ n u ∧
    g.pending = some ⟨⟨l, #[]⟩, some n⟩ ∧ g.chain = false ∧
    kindOf tys bd l = some (.tuple ks) ∧ ForkTasks s sid ts ks ∧
    FrameInv tys bd { s with frames := .code g :: fs } g
      (c0.run (stmtsOps bd blk blk.stmts.size))
      ((i0.run (stmtsInit blk blk.stmts.size)).run (branches.toList.flatMap Operand.initOps))

/-- A frame that waits at a `Fork` keeps its invariant in a new state where its cells and
the cells of the frames below it have the same contents (as `waits_keepP`). -/
theorem forkWaits_keepP {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s s' : State} (g : Frame) (ws : List SFrame)
    (sid : Nat) (ts : List Nat) (h : ForkWaits env tys B ann s g ws sid ts)
    (hh : ∀ w ∈ (SFrame.code g :: ws), ∀ (l : LocalId) (a : Addr), w.cellOf l = some a →
      Keeps s s' a ∧ s'.kept.getD a false = s.kept.getD a false)
    (hkc : ∀ a : Addr, s.capture.getD a false = true →
      Keeps s s' a ∧ s'.capture.getD a false = true)
    (hks : s'.kept.size ≤ s'.heap.size) (hown : OwnInv s')
    (hsub : ∀ w ∈ (SFrame.code g :: ws), w ∈ s'.frames ∨ w ∈ parkFrames s')
    (hlk : ∀ w ∈ (SFrame.code g :: ws), ∀ (l : LocalId) (a : Addr), w.cellOf l = some a →
      LinKeepAt s s' a)
    (hto : TasksOld s s')
    (hct : s.conts.size ≤ s'.conts.size := by conts_le)
    (hsc : ScopesKeep s s' := by scopes_le) :
    ForkWaits env tys B ann s' g ws sid ts := by
  obtain ⟨hvw, hB, hwo, htk, bd, blk, c0, i0, sites, branches, l, n, u, ks, h1, h2, h3, h4, h0,
    h5, h6, h7, h8, h9, hft, hinv⟩ := h
  refine ⟨fun bd' hb' => views_keep (hvw bd' hb') rfl (fun l a h => .inl ⟨l, h⟩)
      (fun w hw y a hy => (hh w (List.mem_cons_of_mem _ hw) y a hy).1) hkc,
    hB, hwo, topKont_keep htk fun l' a ha =>
      (hh (.code g) (List.mem_cons_self ..) l' a ((cellOf_code g l' a).mpr ha)).1,
    bd, blk, c0, i0, sites, branches, l, n, u, ks, h1, h2, h3, h4, h0, h5, h6, h7, h8, h9,
    hft.keep hto, ?_⟩
  refine inv_keep (s' := { s' with frames := .code g :: ws }) hinv ⟨ws, rfl⟩ ?_ hks rfl ?_
    (own_subC hown rfl rfl rfl fun a ⟨w, hw, l, hl⟩ =>
      (hsub w hw).elim (fun h => .inl ⟨w, h, l, hl⟩) (fun h => .inr ⟨w, h, l, hl⟩))
    (fun a hc => hkc a hc)
    (fun l' a ha => hlk (.code g) (List.mem_cons_self ..) l' a ((cellOf_code g l' a).mpr ha)) hct hsc
  · intro l' a ha
    exact hh (.code g) (List.mem_cons_self ..) l' a ((cellOf_code g l' a).mpr ha)
  · intro w hw l' b hb
    exact (hh w (List.mem_cons_of_mem _ hw) l' b hb).1

/-- The stack invariant of a task whose top frame is the `fork` mark of scope `sid` with the
tasks `ts` (stage FK): the frame `g` below the mark waits at the `Fork` (`ForkWaits`), the
scope is a scope of the task with the handlers of `g`, the frames below `g` wait
(`Chain`), and no two frames have a cell in common. -/
def ForkTop (env : Env) (tys : Tys) (B : BodyId → Prop) (ann : BodyId → CellAnn × CellAnn)
    (s : State) : Prop :=
  ∃ (sid : Nat) (ts : List Nat) (g : Frame) (fs : List SFrame),
    s.frames = .fork sid ts g.henv :: .code g :: fs ∧ ForkWaits env tys B ann s g fs sid ts ∧
    ScopeCur s sid g.henv ∧ Chain env tys B ann s g.body g.henv fs ∧
    List.Pairwise Disj s.frames ∧ (∀ p ∈ g.henv, p.2 < s.nextId)

/-- `ForkTop` holds in a new state with the same frames, where the cells of the frames
keep their values (as `stackInv0_keep`). -/
theorem forkTop_keep {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {S S' : State}
    (h : ForkTop env tys B ann S) (hfr' : S'.frames = S.frames)
    (hK : ∀ w ∈ S.frames, ∀ (l : LocalId) (a : Addr), w.cellOf l = some a →
      Keeps S S' a ∧ S'.kept.getD a false = S.kept.getD a false ∧ LinKeepAt S S' a)
    (hkc : ∀ a : Addr, S.capture.getD a false = true →
      Keeps S S' a ∧ S'.capture.getD a false = true)
    (hown' : OwnInv S') (hks' : S'.kept.size ≤ S'.heap.size)
    (hct : S.conts.size ≤ S'.conts.size) (hnid : S.nextId ≤ S'.nextId)
    (hcd : ∀ j h, ClauseDone S j h → ClauseDone S' j h) (hsco : ScopesKeep S S')
    (hro : RootOf S' = RootOf S ∨ RootOf S' = lastBody S.frames)
    (hsz : S.sims.size ≤ S'.sims.size) (hto : TasksOld S S') :
    ForkTop env tys B ann S' := by
  obtain ⟨sid, ts, g, ws, hfr, hW, hsc, hC, hd, hid⟩ := h
  have hgs : ∀ w ∈ (SFrame.code g :: ws), w ∈ S.frames := fun w hw => by
    rw [hfr]; exact List.mem_cons_of_mem _ hw
  have hws : ∀ w ∈ ws, w ∈ S.frames := fun w hw => hgs w (List.mem_cons_of_mem _ hw)
  have hro' : RootOf S' = RootOf S ∨ RootOf S' = lastBody (.code g :: ws) := by
    rcases hro with e | e
    · exact .inl e
    · refine .inr ?_
      rw [e, hfr]
      exact lastBody_suffix [.fork sid ts g.henv] g ws
  refine ⟨sid, ts, g, ws, hfr'.trans hfr,
    forkWaits_keepP g ws sid ts hW (fun w hw l a ha => ⟨(hK w (hgs w hw) l a ha).1,
      (hK w (hgs w hw) l a ha).2.1⟩) hkc hks' hown'
      (fun w hw => .inl (by rw [hfr']; exact hgs w hw))
      (fun w hw l a ha => (hK w (hgs w hw) l a ha).2.2) hto hct hsco,
    hsc.keep hsco,
    chain_keep ws g.body g.henv hC (fun w hw l a ha => ⟨(hK w (hws w hw) l a ha).1,
      (hK w (hws w hw) l a ha).2.1⟩) hkc hks' hown'
      (fun w hw => .inl (by rw [hfr']; exact hws w hw))
      (fun w hw l a ha => (hK w (hws w hw) l a ha).2.2) hct hnid hcd hsco
      (rootFits_re hC hro') hsz,
    by rw [hfr']; exact hd, fun p hp => Nat.lt_of_lt_of_le (hid p hp) hnid⟩

end Weft.Safety
