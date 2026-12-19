/-
A call of `with_timeout` (Track M, stage M10, U5).

`with_timeout(d) { body }` gets a new id, adds a timeout timer, waits for its
destination, pushes a timeout mark, and runs the closure of the body above the mark
(`timeoutState`).
-/
import Weft.Safety.Sleep

namespace Weft.Safety

open Weft.IR Weft.Sem

/-- The state after the timer of a `with_timeout` call of `ms` milliseconds is added: the
new id is the old `nextId` (U5a). -/
def tmAdd (s : State) (ms : Nat) : State :=
  { s with nextId := s.nextId + 1, timerSeq := s.timerSeq + 1,
           timers := insTimer s.timers (s.now + ms, s.timerSeq + 1) (.timeout s.cur s.nextId) }

/-- The frames of the state `W` with the waiting frame `g` and a timeout mark `id` on it. -/
def markedState (W : State) (g : Frame) (fs : List SFrame) (id : Nat) : State :=
  { W with frames := .timeout id g.henv :: .code g :: fs }

/-- The state after a call of `with_timeout` (U5a): the timer, the waiting frame `f` with
its destination, the mark, and the entry frame of the closure body `cb` (no arguments)
with the capture cells `caps`. -/
def timeoutState (b : BodyId) (cb : Body) (h : HEnv) (f : Frame) (fs : List SFrame)
    (dest : Place) (next : Option BlockId) (s : State) (caps : Array Addr) (ms : Nat) : State :=
  let W := markedState (tmAdd s ms) { f with pending := some ⟨dest, next⟩ } fs s.nextId
  let P := argCells cb [] W
  let s2 := allocState P.2 .moved
  { s2 with frames := .code (entryFrame b cb h P caps) :: s2.frames }

theorem run_addTimer (at_ : Nat) (tm : Timer) (s : State) :
    StateT.run (ExceptT.run (addTimer at_ tm)) s =
      (.ok (), { s with timerSeq := s.timerSeq + 1, timers := insTimer s.timers (at_, s.timerSeq + 1) tm }) :=
  rfl

theorem run_await (dest : Place) (next : Option BlockId) (s : State) (f : Frame)
    (ht : TopIs s f) :
    StateT.run (ExceptT.run (await dest next)) s =
      (.ok (), withTop s { f with pending := some ⟨dest, next⟩ }) := by
  unfold await
  simp only [run_bind, run_top s f ht]
  rw [run_setTop s f _ ht]

/-- The run of a call of `with_timeout` with a closure that owns no cell (U5a). -/
theorem run_callFn_timeout (env : Env) (fn : FnId) (d : FnDecl) (dv : Val) (ms : Nat)
    (c : ClosureId) (cs : List Addr) (h : HEnv) (cd : ClosureDecl) (b : BodyId) (cb : Body)
    (dest : Place) (next : Option BlockId) (s : State) (f : Frame) (fs : List SFrame)
    (hfr : s.frames = .code f :: fs)
    (hd : env.prog.fns[fn]? = some d) (hdb : d.body = none)
    (hi : d.intrinsic = some .WithTimeout)
    (hms : ∀ s' : State, StateT.run (ExceptT.run (durArg dv)) s' = (.ok ms, s'))
    (hcd : env.prog.closures[c]? = some cd) (hcb : cd.body = b) (he : EntryOk env b cb)
    (hpar : parsOf cb = []) :
    StateT.run (ExceptT.run (callFn env fn [dv, .closure c cs [] h] dest next)) s =
      (.ok (), timeoutState b cb h f fs dest next s cs.toArray ms) := by
  subst hcb
  have ht : TopIs s f := ⟨fs, hfr⟩
  unfold callFn
  simp only [run_bind, hd, hdb, run_top s f ht, hi]
  simp only [hms, run_get, run_modify]
  rw [run_addTimer]
  dsimp only
  rw [run_await dest next _ f (by exact ⟨fs, hfr⟩)]
  dsimp only
  simp only [push, run_modify]
  unfold valueFrame enterAt
  have hdv : ∀ s' : State, StateT.run (ExceptT.run (derefVal (.closure c cs [] h))) s' =
      (.ok (.closure c cs [] h), s') := fun _ => rfl
  simp only [run_bind, hdv, hcd]
  rw [run_forIn_caps cs #[] [] _ (fun a _ acc s' => by simp; rfl) _]
  dsimp only
  have e1 : (#[] : Array Addr) ++ cs.toArray = cs.toArray := by simp
  rw [e1, run_mkFrame' env cd.body cb [] h _ _ he (by simp [hpar])]
  dsimp only
  rw [find_region_none env (entryFrame cd.body cb h _ _) _ he.reg]
  simp only [run_pure]
  simp only [timeoutState, markedState, tmAdd, argCells, hpar, List.zip_nil_left, List.foldl_nil,
    withTop, hfr, allocState, entryFrame]

/-- A `Duration` or an integer gives its milliseconds with no state change. -/
theorem durArg_pure {v : Val} (hv : DurV v) :
    ∃ ms, ∀ s : State, StateT.run (ExceptT.run (durArg v)) s = (.ok ms, s) := by
  rcases hv with ⟨x, rfl⟩ | ⟨x, rfl⟩
  · refine ⟨x, fun s => ?_⟩
    unfold durArg derefVal
    rw [deepFuel_succ]
    unfold derefVal.go
    simp only [run_bind, run_pure]
  · refine ⟨x.toNat, fun s => ?_⟩
    unfold durArg derefVal
    rw [deepFuel_succ]
    unfold derefVal.go
    simp only [run_bind, run_pure]

/-- A step at a call of `with_timeout` (U5a): it reads the duration and moves the closure
out of local `x` (state `s1`), then makes the timer, the mark and the frame of the closure
body (`timeoutState`). -/
theorem call_step_timeout {O : Addr → Prop} (env : Env) (tys : Tys) (bd : Body) (ca ia : CellAnn)
    (s : State) (f : Frame) (hat : At env tys bd ca ia s f) (blk : Block) (c0 i0 : Cells)
    (hblk : bd.blocks[f.block]? = some blk) (hc0 : ca[f.block]? = some (some c0))
    (hi0 : ia[f.block]? = some (some i0)) (hend : f.stmt = blk.stmts.size)
    (fn : FnId) (ty : Array TyId) (dv : Operand) (x : LocalId) (dest : Place) (caps : CapArgs)
    (n : BlockId) (u : Option BlockId)
    (hk : blk.term.kind = .Call (.Fn fn ty) #[dv, .Move ⟨x, #[]⟩] dest caps (some n) u)
    (d : FnDecl) (hd : env.prog.fns[fn]? = some d) (hdb : d.body = none)
    (hi : d.intrinsic = some .WithTimeout)
    (k : VTy) (hkd : opKindM tys bd (i0.run (stmtsInit blk blk.stmts.size)) dv = some k)
    (hkk : k = .dur ∨ k = .int)
    (hx : ((i0.run (stmtsInit blk blk.stmts.size)).run dv.initOps).has x = true)
    (hxp : x ∉ fnProt tys bd ((i0.run (stmtsInit blk blk.stmts.size)).run dv.initOps) x)
    (hfx : fnOf tys bd x = true)
    (hfree : freeOf (targets tys bd) ((i0.run (stmtsInit blk blk.stmts.size)).run dv.initOps) x = true)
    (hux : upvarL bd x = false)
    (htx : ∀ z ∈ (targets tys bd).getD x [],
      ((i0.run (stmtsInit blk blk.stmts.size)).run dv.initOps).has z = true)
    (hkv : ∀ y : LocalId, keptL bd y = true → (vrefOf tys bd y).isSome = true →
      y < ((i0.run (stmtsInit blk blk.stmts.size)).run dv.initOps).size →
      ∀ z ∈ (targets tys bd).getD y [], ((i0.run (stmtsInit blk blk.stmts.size)).run dv.initOps).has z = true)
    (hnv : noVecSrcs tys ((fnSrcs tys bd).getD x []) = true)
    (hsrc : ∀ src ∈ (fnSrcs tys bd).getD x [], ∃ c cd cb, src = .clo c ∧
      env.prog.closures[c]? = some cd ∧ EntryOk env cd.body cb ∧ parsOf cb = []) :
    Safe (step env) s fun _ s' => ∃ (s1 : State) (fs : List SFrame) (c : ClosureId) (cs : List Addr) (cd : ClosureDecl)
      (cb : Body) (ms : Nat), s.frames = .code f :: fs ∧
      s1.frames = .code f :: fs ∧
      FrameInv tys bd s1 f (c0.run (stmtsOps bd blk blk.stmts.size))
        (((i0.run (stmtsInit blk blk.stmts.size)).run dv.initOps).run (Operand.initOps (.Move ⟨x, #[]⟩))) ∧
      Foot f O s s1 ∧ s1.lins = s.lins ∧ s1.capture = s.capture ∧
      env.prog.closures[c]? = some cd ∧ EntryOk env cd.body cb ∧ parsOf cb = [] ∧
      FnSrc.clo c ∈ (fnSrcs tys bd).getD x [] ∧ cs.length = envSize tys c ∧
      (∀ (j : Nat) (hj : j < cs.length),
        ArgCapH tys f ([] ++ fnProt tys bd ((i0.run (stmtsInit blk blk.stmts.size)).run dv.initOps) x)
          s1 c j cs[j]) ∧
      s' = timeoutState cd.body cb f.henv f fs dest (some n) s1 cs.toArray ms := by
  obtain ⟨hb, hr, ⟨blk', c0', i0', hblk', hc0', hi0', -, hle, hinv⟩, -⟩ := hat
  rw [hblk] at hblk'; cases hblk'
  rw [hc0] at hc0'; cases hc0'
  rw [hi0] at hi0'; cases hi0'
  rw [hend] at hinv
  obtain ⟨fs, hfr⟩ := hinv.top
  refine (safe_congr _ _ s _ (run_step_code env s f fs bd blk hfr hb hblk)).mpr ?_
  simp only [show ¬ f.stmt < blk.stmts.size by omega, ↓reduceDIte, hk]
  show Safe ([dv, Operand.Move ⟨x, #[]⟩].mapM readOperand >>= fun vs =>
    callFn env fn vs dest (some n)) s _
  simp only [List.mapM_cons, List.mapM_nil, bind_assoc, pure_bind]
  have hkf : k.flat := by rcases hkk with rfl | rfl <;> exact ⟨by simp [VTy.depth, flatDepth], rfl⟩
  refine safe_bind _ _ s _ _ (valArg_safe (O := O) hinv [] dv k hkd (fun _ _ h => by simp at h) hkf) ?_
  rintro w s0 ⟨⟨hw, hinv0, hft0⟩, -, hmo0⟩
  refine safe_bind _ _ s0 _ _ (fnArg_safe (O := O) hinv0 [] _ x
    (.inr ⟨rfl, hfree, hux⟩) hx (by simpa using hxp) hfx _ (fun _ h => h) htx hkv hnv) ?_
  rintro v s1 ⟨⟨hinv1, hft1, -, hmo1⟩, hfv, hcs⟩
  have hdw : DurV w := by
    rcases hkk with rfl | rfl
    · cases w <;> simp [ValOk] at hw; exact .inl ⟨_, rfl⟩
    · cases w <;> simp [ValOk] at hw; exact .inr ⟨_, rfl⟩
  obtain ⟨ms, hms⟩ := durArg_pure hdw
  have hft := foot_trans hft0 hft1
  have hfr1 : s1.frames = .code f :: fs := by rw [frames_of_foot hinv hinv1 hft, hfr]
  rcases hfv with ⟨fi, rfl, hm⟩ | ⟨c, cs, os, e, rfl, hm⟩
  · obtain ⟨c, -, -, he, -⟩ := hsrc _ hm
    cases he
  obtain ⟨c', cd, cb, he, hcd, hen, hpar⟩ := hsrc _ hm
  cases he
  obtain ⟨rfl, hl, hj, rfl⟩ := hcs c cs os e rfl
  unfold Safe
  rw [run_callFn_timeout env fn d w ms c cs f.henv cd cd.body cb dest (some n) s1 f fs hfr1 hd hdb hi
    hms hcd rfl hen hpar]
  exact ⟨s1, fs, c, cs, cd, cb, ms, hfr, hfr1, hinv1, hft,
    (lins_moveOut hmo1).trans (lins_moveOut hmo0), (capture_moveOut hmo1).trans (capture_moveOut hmo0),
    hcd, hen, hpar, hm, hl, hj, rfl⟩

end Weft.Safety
