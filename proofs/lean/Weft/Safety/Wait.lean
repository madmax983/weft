/-
Track M, stage M10 part 3 (step 3d.2): a `ScopeWait` whose scope has a child task that
is not done. The task blocks at the terminator (`waitedState`); the terminator runs
again when the task wakes. `wait_step`: no UB, and the facts of the block (`Waited`).
-/
import Weft.Safety.Sleep
import Weft.Safety.ScopeFail

namespace Weft.Safety

open Weft.Sem Weft.IR

/-- The record of the running task after it blocks at a `ScopeWait` on scope `sid`. -/
def waitedTask (sid : Nat) (x : Weft.Sem.Task) : Weft.Sem.Task :=
  { x with st := .blocked, wait := some (.scope sid), suspended := true }

/-- The state after the running task blocks at a `ScopeWait` on scope `sid`. -/
def waitedState (s : State) (sid : Nat) : State :=
  { s with tasks := s.tasks.modify s.cur (waitedTask sid), flow := .block }

/-- With a child that is not done, `allM isDone` over the children gives `false`. -/
theorem all_isDone_false {s : State} {sc : ScopeRec} (h : ¬ ChildrenDone s sc) :
    (sc.children.all fun c => ((s.tasks[c]?).map (·.st == .done)).getD true) = false := by
  cases e : sc.children.all fun c => ((s.tasks[c]?).map (·.st == .done)).getD true
  · rfl
  · refine absurd (fun c hc tc htc => ?_) h
    have hx := List.all_eq_true.mp e c hc
    rw [htc] at hx
    simp only [Option.map_some, Option.getD_some] at hx
    cases hst : tc.st <;> rw [hst] at hx <;> first | rfl | cases hx

/-- A `ScopeWait` on a scope with a child that is not done, in a cancelled task, aborts
the task (U4a). -/
theorem run_scopeWait_cancel (env : Env) (bd : Body) (s : State) (f : Frame) (x : LocalId)
    (orphans : Array LocalId) (n : BlockId) (u : Option BlockId) (a : Addr) (sid : Nat)
    (sc : ScopeRec) (ht : TopIs s f) (hpl : PlainLocal f x a)
    (hv : s.heap[a]? = some (some (.scope sid))) (hsc : s.scopes[sid]? = some sc)
    (hnd : ¬ ChildrenDone s sc) (t : Weft.Sem.Task) (htk : s.tasks[s.cur]? = some t)
    (hcn : t.cancel = true) (hc : AllCode s.frames) :
    StateT.run (ExceptT.run (execTerm env bd (.ScopeWait ⟨x, #[]⟩ orphans n u))) s =
      (.ok (), abortedState s .cancelled) := by
  unfold execTerm
  simp only [run_bind, evalPlace, deepFuel_succ, run_evalPlace_local s f x a 99999 ht hpl,
    run_load s a _ hv, run_derefVal_scope, run_get, hsc, Option.map_some, Option.getD_some,
    run_allM_isDone, all_isDone_false hnd]
  simp only [Bool.false_eq_true, ↓reduceIte, run_bind, run_checkInterrupt_cancel s t htk hcn hc,
    run_pure]

/-- The facts of a block at a `ScopeWait` (M10 part 3): the stack before the block, the
scope of the wait (its owner is the task, and a child is not done), and the state after
the block. -/
def Waited (env : Env) (tys : Tys) (B : BodyId → Prop) (ann : BodyId → CellAnn × CellAnn)
    (s s' : State) : Prop :=
  ∃ (sid : Nat) (sc : ScopeRec), StackInv0 env tys B ann s ∧ NoFresh s ∧ PreMoveS env tys s ∧
    s' = waitedState s sid ∧ s.scopes[sid]? = some sc ∧ sc.owner = s.cur ∧ ¬ ChildrenDone s sc ∧
    ∀ w ∈ s.frames, isUnwind w = false

/-- A step at a `ScopeWait` that blocks: no UB, and the facts of `Waited`. -/
theorem wait_step (env : Env) (tys : Tys) (B : BodyId → Prop)
    (ann : BodyId → CellAnn × CellAnn) (hP : ProgFrag env tys B ann) (s : State)
    (h0 : StackInv0 env tys B ann s) (hnf : NoFresh s) (hw : AtWaitB env s)
    (t : Weft.Sem.Task) (ht : s.tasks[s.cur]? = some t) (hca : t.cancel = true → AllAbort env tys B)
    (hso : ScopesOk env tys B s) (hO : Others s) :
    Safe (step env) s fun _ s' => Waited env tys B ann s s' ∨
      (((UnwF env s' ∧ AllAbort env tys B) ∧ Still s s') ∧ OthersStep s s') ∨
      (((UnwT env tys B s' ∨ UnwTH env tys B ann s') ∧ StillD s s') ∧ OthersStep s s') ∨
      (((FreshInv env tys B ann s' ∨ (UnwF env s' ∧ AllAbort env tys B)) ∧ StillD s s') ∧
        OthersStep s s') := by
  have h0' := h0
  obtain ⟨f, ws, bd, hfr, hB, hb, hat, hch, hc, hd, hvw, hpm, hid, hfo, -⟩ := h0
  obtain ⟨f', ws', bd', blk, x, o, n, u, a, sid, sc, hfr', hb', hblk, hst, hkd, ha, hv, hsc,
    hnd⟩ := hw
  rw [hfr] at hfr'
  have e1 := List.cons.inj hfr'
  injection e1.1 with e3
  subst e3; have e2 := e1.2; subst e2
  rw [hb] at hb'; cases hb'
  obtain ⟨-, -, ⟨blk', c0, i0, hblk', hc0, hi0, hcl, hle, hinv⟩, -⟩ := id hat
  rw [hblk] at hblk'; cases hblk'
  rw [hst] at hinv
  have hbf := (frag_unique hP f.body bd hB hb).1.blocks f.block blk c0 i0 hblk hc0 hi0 hcl
  have htf : termFrag tys bd (i0.run (stmtsInit blk blk.stmts.size)) blk.term.kind = true := by
    rcases hbf.2.1 with h | h | h
    · rw [hkd] at h; cases h
    · rw [hkd] at h; simp [callFrag] at h
    · exact h
  rw [hkd] at htf
  simp only [termFrag, Bool.and_eq_true] at htf
  obtain ⟨⟨-, hhas⟩, hsp⟩ := htf
  obtain ⟨a', sid', ha', hv', sc', hsc', how⟩ := hinv.scps x hhas hsp
  rw [ha] at ha'; cases ha'
  rw [hv] at hv'; cases hv'
  rw [hsc] at hsc'; cases hsc'
  have hpm' : f.block ≠ bd.entry ∨ ∀ (j : Nat) (e : VTy), envFieldB tys bd j ≠ some (.vec e) :=
    entry_lite hP hB hb hblk hle fun _ _ _ _ _ _ _ _ _ _ hk' => by rw [hkd] at hk'; cases hk'
  have hac : AllCode s.frames := by
    rw [hfr]
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact .inl ⟨f, rfl⟩
    · exact chain_code_nl hc (not_leaf_of_term hb hblk (by rw [hkd]; simp [OnAbT, LeafT, RootT, SleepT])) w hw
  refine (safe_congr _ _ s _ (run_step_code env s f ws bd blk hfr hb hblk)).mpr ?_
  simp only [show ¬ f.stmt < blk.stmts.size by omega, ↓reduceDIte, hkd]
  by_cases hnd' : ChildrenDone s sc
  · -- The children are done, and the owner did not see the failure (stage X4): `fail` with
    -- the handlers of the scope, which are the handlers of the frame.
    obtain ⟨hf, hp⟩ := hnd.resolve_left fun h => h hnd'
    obtain ⟨m, hm⟩ := Option.ne_none_iff_exists'.mp hf
    obtain ⟨haa, hns, -⟩ := (hso sid sc hsc).1 hf
    unfold execTerm
    simp only [Safe, run_bind, evalPlace, deepFuel_succ,
      run_evalPlace_local s f x a 99999 ⟨ws, hfr⟩ (plain_of_inv hinv ha),
      run_load s a _ hv, run_derefVal_scope, run_get, hsc, Option.map_some, Option.getD_some,
      run_allM_isDone, all_isDone hnd', ↓reduceIte, hm, hp, Bool.not_false, run_modify, how.2]
    have h := fail_live_sc hP (haa.tmOk hns) hfr hB hb hat.noRegion hfo hc hd hnf hO hinv
      (hP.erefAt hB hb hblk hc0 hi0 hcl (by rw [hkd]; rfl) (by rw [hkd]; rfl) (by rw [hkd]; rfl)) hat.tyEq
      (fun w hw => hac.noU w (by rw [hfr]; exact List.mem_cons_of_mem _ hw)) t ht m _
      (ScopesUp.prop s.scopes sid sc hsc how.1)
    have esc : ({ sc with propagated := true } : ScopeRec) =
        { owner := sc.owner, children := sc.children, failure := some m, propagated := true,
          henv := f.henv, fan := sc.fan } := by rw [← hm, ← how.2]
    rw [esc] at h
    unfold Safe at h
    revert h
    generalize StateT.run (ExceptT.run (failWith env m f.henv)) _ = r
    rcases r with ⟨e | ⟨⟩, s1⟩
    · cases e <;> simp
    · simp only [run_pure]; exact fun h => .inr (.inr (.inr h))
  clear hnd
  have hnd := hnd'
  unfold Safe
  cases hcn : t.cancel
  · unfold execTerm
    simp only [run_bind, evalPlace, deepFuel_succ,
      run_evalPlace_local s f x a 99999 ⟨ws, hfr⟩ (plain_of_inv hinv ha),
      run_load s a _ hv, run_derefVal_scope, run_get, hsc, Option.map_some, Option.getD_some,
      run_allM_isDone, all_isDone_false hnd]
    simp only [Bool.false_eq_true, ↓reduceIte, run_bind]
    have hci := safe_checkInterruptF s t ht hcn hac
    unfold Safe at hci
    revert hci
    generalize StateT.run (ExceptT.run checkInterrupt) s = r
    rcases r with ⟨e | b, s1⟩
    · cases e <;> simp
    rintro (⟨rfl, rfl, -⟩ | ⟨rfl, hL⟩)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      unfold block setTask
      simp only [run_bind, run_get, run_modify, run_pure]
      exact .inl ⟨sid, sc, h0', hnf, preMoveS_top hfr hb hpm' (noGuard_term hblk hst), rfl, hsc, how.1, hnd, hac.noU⟩
    · simp only [↓reduceIte, run_pure]
      exact .inr (.inr (.inl (late_here hP hfr hB hb hat.noRegion hfo hc hd hnf hO hinv hat.tyEq hso hL)))
  · rw [run_scopeWait_cancel env bd s f x o n u a sid sc ⟨ws, hfr⟩ (plain_of_inv hinv ha) hv hsc hnd
      t ht hcn hac]
    exact .inr (.inl (abort_here hP (hca hcn) hfr hB hb hat.noRegion hfo hc hd hnf hO hinv .cancelled
      (chain_noU_of_term hc hb hblk (by rw [hkd]; simp [OnAbT, LeafT, RootT, SleepT]))))

end Weft.Safety
