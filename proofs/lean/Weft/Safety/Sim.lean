/-
A call of `sim.run` (Track M, stage S).

`sim.run(seed, workers, body)` reads two integers, adds a simulation with empty run queues,
waits for its destination, pushes a `sim` mark, and runs the closure of the body above the
mark (`simState`). The task keeps its simulated worker 0 (`simWorker`), so the writes of
`simWorker` do not change the task record.
-/
import Weft.Safety.Timeout

namespace Weft.Safety

open Weft.IR Weft.Sem

/-- The simulation that `sim.run` adds at time `now` (stage S). -/
def simNew (now : Nat) (seed w : Int) : SimSt :=
  { start := now,
    sched := (if seed < 0 then 0 else seed.toNat.toUInt64),
    rand := (if seed < 0 then 0 else seed.toNat.toUInt64) ^^^ 0x5EED_F00D_7A4D_C0DE,
    queues := Array.replicate (if w < 1 then 1 else if w > 1024 then 1024 else w.toNat) [] }

/-- The new simulation has at least one run queue, and each of its run queues is empty. -/
theorem simNew_ok (now : Nat) (seed w : Int) :
    0 < (simNew now seed w).queues.size ∧ ∀ q ∈ (simNew now seed w).queues.toList, q = [] := by
  refine ⟨?_, fun q hq => ?_⟩
  · simp only [simNew, Array.size_replicate]
    split
    · omega
    · split <;> omega
  · simp only [simNew, Array.toList_replicate, List.mem_replicate] at hq
    exact hq.2

/-- The state with the new simulation and the frames of the waiting frame `g` with a `sim`
mark on it. -/
def simMarked (s : State) (g : Frame) (fs : List SFrame) (seed w : Int) : State :=
  { s with sims := s.sims.push (simNew s.now seed w), frames := .sim s.sims.size 0 :: .code g :: fs }

/-- The state after a call of `sim.run` (stage S): the simulation, the waiting frame `f`
with its destination, the mark, and the entry frame of the closure body `cb` (no
arguments) with the capture cells `caps`. -/
def simState (b : BodyId) (cb : Body) (h : HEnv) (f : Frame) (fs : List SFrame)
    (dest : Place) (next : Option BlockId) (s : State) (caps : Array Addr) (seed w : Int) :
    State :=
  let W := simMarked s { f with pending := some ⟨dest, next⟩ } fs seed w
  let P := argCells cb [] W
  let s2 := allocState P.2 .moved
  { s2 with frames := .code (entryFrame b cb h P caps) :: s2.frames }

/-- An integer gives its value with no state change. -/
theorem intOf_pure {x : Int} (s : State) :
    StateT.run (ExceptT.run (intOf (.int x))) s = (.ok x, s) := by
  unfold intOf derefVal
  rw [deepFuel_succ]
  unfold derefVal.go
  simp only [run_bind, run_pure]

/-- The write of `simWorker := 0` does not change a task record whose `simWorker` is 0. -/
theorem modify_simWorker (ts : Array Weft.Sem.Task) (c : Nat) (t : Weft.Sem.Task)
    (ht : ts[c]? = some t) (hsw : t.simWorker = 0) :
    ts.modify c (fun x => { x with simWorker := 0 }) = ts := by
  apply Array.ext_getElem?
  intro k
  rw [Array.getElem?_modify]
  by_cases e : c = k
  · subst e
    rw [ht]
    simp only [↓reduceIte, Option.map_some]
    congr 1
    cases t
    simp_all
  · simp [e]

/-- The run of a call of `sim.run` with a closure that owns no cell (stage S). -/
theorem run_callFn_sim (env : Env) (fn : FnId) (d : FnDecl) (seed w : Int)
    (c : ClosureId) (cs : List Addr) (h : HEnv) (cd : ClosureDecl) (b : BodyId) (cb : Body)
    (dest : Place) (next : Option BlockId) (s : State) (f : Frame) (fs : List SFrame)
    (hfr : s.frames = .code f :: fs) (t : Weft.Sem.Task) (ht : s.tasks[s.cur]? = some t)
    (hsw : t.simWorker = 0)
    (hd : env.prog.fns[fn]? = some d) (hdb : d.body = none)
    (hi : d.intrinsic = some .SimRun)
    (hcd : env.prog.closures[c]? = some cd) (hcb : cd.body = b) (he : EntryOk env b cb)
    (hpar : parsOf cb = []) :
    StateT.run (ExceptT.run (callFn env fn [.int seed, .int w, .closure c cs [] h] dest next)) s =
      (.ok (), simState b cb h f fs dest next s cs.toArray seed w) := by
  subst hcb
  have ht' : TopIs s f := ⟨fs, hfr⟩
  unfold callFn
  simp only [run_bind, hd, hdb, run_top s f ht', hi]
  simp only [intOf_pure, run_get, run_modify]
  unfold taskOf setTask
  simp only [run_bind, run_get, ht, run_pure, run_modify]
  rw [modify_simWorker s.tasks s.cur t ht hsw]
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
  simp only [simState, simMarked, simNew, argCells, hpar, List.zip_nil_left, List.foldl_nil,
    withTop, hfr, allocState, entryFrame, hsw]

/-- A step at a call of `sim.run` (stage S): it reads the seed and the number of workers
and moves the closure out of local `x` (state `s1`), then adds the simulation, the mark and
the frame of the closure body (`simState`). -/
theorem call_step_sim {O : Addr → Prop} (env : Env) (tys : Tys) (bd : Body) (ca ia : CellAnn)
    (s : State) (f : Frame) (hat : At env tys bd ca ia s f) (blk : Block) (c0 i0 : Cells)
    (hblk : bd.blocks[f.block]? = some blk) (hc0 : ca[f.block]? = some (some c0))
    (hi0 : ia[f.block]? = some (some i0)) (hend : f.stmt = blk.stmts.size)
    (fn : FnId) (ty : Array TyId) (sv wv : Operand) (x : LocalId) (dest : Place) (caps : CapArgs)
    (n : BlockId) (u : Option BlockId)
    (hk : blk.term.kind = .Call (.Fn fn ty) #[sv, wv, .Move ⟨x, #[]⟩] dest caps (some n) u)
    (d : FnDecl) (hd : env.prog.fns[fn]? = some d) (hdb : d.body = none)
    (hi : d.intrinsic = some .SimRun)
    (hks : opKindM tys bd (i0.run (stmtsInit blk blk.stmts.size)) sv = some .int)
    (hkw : opKindM tys bd ((i0.run (stmtsInit blk blk.stmts.size)).run sv.initOps) wv = some .int)
    (t : Weft.Sem.Task) (ht : s.tasks[s.cur]? = some t) (hsw : t.simWorker = 0)
    (hx : (((i0.run (stmtsInit blk blk.stmts.size)).run sv.initOps).run wv.initOps).has x = true)
    (hxp : x ∉ fnProt tys bd (((i0.run (stmtsInit blk blk.stmts.size)).run sv.initOps).run wv.initOps) x)
    (hfx : fnOf tys bd x = true)
    (hfree : freeOf (targets tys bd) (((i0.run (stmtsInit blk blk.stmts.size)).run sv.initOps).run wv.initOps) x = true)
    (hux : upvarL bd x = false)
    (htx : ∀ z ∈ (targets tys bd).getD x [],
      (((i0.run (stmtsInit blk blk.stmts.size)).run sv.initOps).run wv.initOps).has z = true)
    (hkv : ∀ y : LocalId, keptL bd y = true → (vrefOf tys bd y).isSome = true →
      y < (((i0.run (stmtsInit blk blk.stmts.size)).run sv.initOps).run wv.initOps).size →
      ∀ z ∈ (targets tys bd).getD y [], (((i0.run (stmtsInit blk blk.stmts.size)).run sv.initOps).run wv.initOps).has z = true)
    (hnv : noVecSrcs tys ((fnSrcs tys bd).getD x []) = true)
    (hsrc : ∀ src ∈ (fnSrcs tys bd).getD x [], ∃ c cd cb, src = .clo c ∧
      env.prog.closures[c]? = some cd ∧ EntryOk env cd.body cb ∧ parsOf cb = []) :
    Safe (step env) s fun _ s' => ∃ (s1 : State) (fs : List SFrame) (c : ClosureId) (cs : List Addr) (cd : ClosureDecl)
      (cb : Body) (seed w : Int), s.frames = .code f :: fs ∧
      s1.frames = .code f :: fs ∧
      FrameInv tys bd s1 f (c0.run (stmtsOps bd blk blk.stmts.size))
        ((((i0.run (stmtsInit blk blk.stmts.size)).run sv.initOps).run wv.initOps).run (Operand.initOps (.Move ⟨x, #[]⟩))) ∧
      Foot f O s s1 ∧ s1.lins = s.lins ∧ s1.capture = s.capture ∧
      env.prog.closures[c]? = some cd ∧ EntryOk env cd.body cb ∧ parsOf cb = [] ∧
      FnSrc.clo c ∈ (fnSrcs tys bd).getD x [] ∧ cs.length = envSize tys c ∧
      (∀ (j : Nat) (hj : j < cs.length),
        ArgCapH tys f ([] ++ fnProt tys bd (((i0.run (stmtsInit blk blk.stmts.size)).run sv.initOps).run wv.initOps) x)
          s1 c j cs[j]) ∧
      s' = simState cd.body cb f.henv f fs dest (some n) s1 cs.toArray seed w := by
  obtain ⟨hb, hr, ⟨blk', c0', i0', hblk', hc0', hi0', -, hle, hinv⟩, -⟩ := hat
  rw [hblk] at hblk'; cases hblk'
  rw [hc0] at hc0'; cases hc0'
  rw [hi0] at hi0'; cases hi0'
  rw [hend] at hinv
  obtain ⟨fs, hfr⟩ := hinv.top
  refine (safe_congr _ _ s _ (run_step_code env s f fs bd blk hfr hb hblk)).mpr ?_
  simp only [show ¬ f.stmt < blk.stmts.size by omega, ↓reduceDIte, hk]
  show Safe ([sv, wv, Operand.Move ⟨x, #[]⟩].mapM readOperand >>= fun vs =>
    callFn env fn vs dest (some n)) s _
  simp only [List.mapM_cons, List.mapM_nil, bind_assoc, pure_bind]
  have hkf : VTy.int.flat := ⟨by simp [VTy.depth, flatDepth], rfl⟩
  refine safe_bind _ _ s _ _ (valArg_safe (O := O) hinv [] sv .int hks (fun _ _ h => by simp at h) hkf) ?_
  rintro w0 s0 ⟨⟨hw0, hinv0, hft0⟩, -, hmo0⟩
  refine safe_bind _ _ s0 _ _ (valArg_safe (O := O) hinv0 [] wv .int hkw (fun _ _ h => by simp at h) hkf) ?_
  rintro w1 s0' ⟨⟨hw1, hinv0', hft0'⟩, -, hmo0'⟩
  refine safe_bind _ _ s0' _ _ (fnArg_safe (O := O) hinv0' [] _ x
    (.inr ⟨rfl, hfree, hux⟩) hx (by simpa using hxp) hfx _ (fun _ h => h) htx hkv hnv) ?_
  rintro v s1 ⟨⟨hinv1, hft1, -, hmo1⟩, hfv, hcs⟩
  obtain ⟨seed, rfl⟩ : ∃ z, w0 = .int z := by cases w0 <;> simp [ValOk] at hw0; exact ⟨_, rfl⟩
  obtain ⟨wk, rfl⟩ : ∃ z, w1 = .int z := by cases w1 <;> simp [ValOk] at hw1; exact ⟨_, rfl⟩
  have hft := foot_trans (foot_trans hft0 hft0') hft1
  have hfr1 : s1.frames = .code f :: fs := by rw [frames_of_foot hinv hinv1 hft, hfr]
  have hts : s1.tasks = s.tasks ∧ s1.cur = s.cur := by
    have hv := hft.2.2.2.1.1
    simp only [schedView, Prod.mk.injEq] at hv
    exact ⟨hv.1, hv.2.1⟩
  have ht1 : s1.tasks[s1.cur]? = some t := by rw [hts.1, hts.2]; exact ht
  rcases hfv with ⟨fi, rfl, hm⟩ | ⟨c, cs, os, e, rfl, hm⟩
  · obtain ⟨c, -, -, he, -⟩ := hsrc _ hm
    cases he
  obtain ⟨c', cd, cb, he, hcd, hen, hpar⟩ := hsrc _ hm
  cases he
  obtain ⟨rfl, hl, hj, rfl⟩ := hcs c cs os e rfl
  unfold Safe
  rw [run_callFn_sim env fn d seed wk c cs f.henv cd cd.body cb dest (some n) s1 f fs hfr1 t ht1 hsw
    hd hdb hi hcd rfl hen hpar]
  exact ⟨s1, fs, c, cs, cd, cb, seed, wk, hfr, hfr1, hinv1, hft,
    ((lins_moveOut hmo1).trans (lins_moveOut hmo0')).trans (lins_moveOut hmo0),
    ((capture_moveOut hmo1).trans (capture_moveOut hmo0')).trans (capture_moveOut hmo0),
    hcd, hen, hpar, hm, hl, hj, rfl⟩

/-- The state `S` of a call of the closure with frame `G` on top of the waiting frame `g`,
with a `sim` mark between them and the new simulation (stage S). -/
def simCall (S : State) (G g : Frame) (fs : List SFrame) (W : State) (seed w : Int) : State :=
  { S with frames := .code G :: .sim W.sims.size 0 :: .code g :: fs,
           sims := W.sims.push (simNew W.now seed w) }

/-- The state after a call of `sim.run` is the state after a call of the closure
(`callState`, no arguments) with the mark under the callee frame and the new simulation. -/
theorem simState_eq (b : BodyId) (cb : Body) (h : HEnv) (f : Frame) (fs : List SFrame)
    (dest : Place) (next : Option BlockId) (s : State) (caps : Array Addr) (seed w : Int)
    (hfr : s.frames = .code f :: fs) (hpar : parsOf cb = []) :
    simState b cb h f fs dest next s caps seed w =
      simCall (callState b cb h f dest next [] s caps)
        (entryFrame b cb h (argCells cb [] (withTop s { f with pending := some ⟨dest, next⟩ })) caps)
        { f with pending := some ⟨dest, next⟩ } fs s seed w := by
  simp only [simState, simMarked, simCall, callState, argCells, hpar, List.zip_nil_left,
    List.foldl_nil, withTop, hfr, allocState, entryFrame]

/-- The step of a `sim.run` call changes the scheduler view only by the new simulation
(stage S): the step reads the operands (state `W`, `Calm`), then adds the simulation. -/
def SimAdd (s s' : State) : Prop :=
  ∃ (W : State) (seed w : Int), Calm s W ∧ s'.sims = W.sims.push (simNew W.now seed w) ∧
    schedView s' = schedView { W with sims := s'.sims } ∧ s'.timerSeq = W.timerSeq ∧
    s'.now = W.now ∧ s'.flow = W.flow ∧ ContsSame W s' ∧ W.nextId ≤ s'.nextId

/-- A step at a call of `sim.run` (stage S): the stack after it is a stack of the
fragment (`StackInv0`) with the closure frame on top of the `sim` mark. -/
theorem stack_sim_call (env : Env) (tys : Tys) (B : BodyId → Prop)
    (ann : BodyId → CellAnn × CellAnn) (hP : ProgFrag env tys B ann) (s : State) (f : Frame)
    (ws : List SFrame) (bd : Body) (hfr : s.frames = .code f :: ws) (hB : B f.body)
    (hb : env.prog.bodies[f.body]? = some bd) (hat : At env tys bd (ann f.body).1 (ann f.body).2 s f)
    (hch : f.chain = false) (hc : Chain env tys B ann s f.body f.henv ws)
    (hd : List.Pairwise Disj s.frames) (hvw : ViewsOk tys bd s f ws)
    (hid : ∀ p ∈ f.henv, p.2 < s.nextId) (hfo : f.owned = []) (htk : TopKont env s f ws) (blk : Block)
    (hblk : bd.blocks[f.block]? = some blk) (hend : f.stmt = blk.stmts.size)
    (c0 i0 : Cells) (hc0 : (ann f.body).1[f.block]? = some (some c0))
    (hi0 : (ann f.body).2[f.block]? = some (some i0))
    (fn : FnId) (ty : Array TyId) (sv wv : Operand) (x l : LocalId) (caps : CapArgs)
    (nn : BlockId) (u : Option BlockId)
    (hk : blk.term.kind = .Call (.Fn fn ty) #[sv, wv, .Move ⟨x, #[]⟩] ⟨l, #[]⟩ caps (some nn) u)
    (d : FnDecl) (hd' : env.prog.fns[fn]? = some d) (hdb : d.body = none)
    (hi : d.intrinsic = some .SimRun)
    (hks : opKindM tys bd (i0.run (stmtsInit blk blk.stmts.size)) sv = some .int)
    (hkw : opKindM tys bd ((i0.run (stmtsInit blk blk.stmts.size)).run sv.initOps) wv = some .int)
    (hx : (((i0.run (stmtsInit blk blk.stmts.size)).run sv.initOps).run wv.initOps).has x = true)
    (hxp : x ∉ fnProt tys bd (((i0.run (stmtsInit blk blk.stmts.size)).run sv.initOps).run wv.initOps) x)
    (hfx : fnOf tys bd x = true)
    (hfree : freeOf (targets tys bd) (((i0.run (stmtsInit blk blk.stmts.size)).run sv.initOps).run wv.initOps) x = true)
    (hux : upvarL bd x = false)
    (htx : ∀ z ∈ (targets tys bd).getD x [],
      (((i0.run (stmtsInit blk blk.stmts.size)).run sv.initOps).run wv.initOps).has z = true)
    (hkv : ∀ y : LocalId, keptL bd y = true → (vrefOf tys bd y).isSome = true →
      y < (((i0.run (stmtsInit blk blk.stmts.size)).run sv.initOps).run wv.initOps).size →
      ∀ z ∈ (targets tys bd).getD y [], (((i0.run (stmtsInit blk blk.stmts.size)).run sv.initOps).run wv.initOps).has z = true)
    (hnv : noVecSrcs tys ((fnSrcs tys bd).getD x []) = true)
    (hsrc : ∀ src ∈ (fnSrcs tys bd).getD x [], ∃ c cd cb, src = .clo c ∧
      env.prog.closures[c]? = some cd ∧ B cd.body ∧ EntryOk env cd.body cb ∧ parsOf cb = [] ∧
      RetOk tys cb bd l ∧ cb.kind = .Closure c)
    (t : Weft.Sem.Task) (ht : s.tasks[s.cur]? = some t) (hsw : t.simWorker = 0) (hnc : contFrames s = []) (hO : Others s) :
    Safe (step env) s fun _ s' =>
      (StackInv0 env tys B ann s' ∧ SimAdd s s') ∧ OthersStep s s' := by
  have htys := hat.tyEq
  have hat0 := hat
  obtain ⟨-, -, ⟨blk', c0', i0', hblk', hc0', hi0', hcl, -, hinv⟩, -⟩ := hat
  rw [hblk] at hblk'; cases hblk'
  rw [hc0] at hc0'; cases hc0'
  rw [hi0] at hi0'; cases hi0'
  have hlt0 : ∀ a, IsCell s a → a < s.heap.size := by
    rintro a (⟨w, hw, x, hx⟩ | ⟨w, hw, x, hx⟩)
    · rw [hfr] at hw
      rcases List.mem_cons.mp hw with rfl | hw'
      · exact addr_lt hinv ((cellOf_code f x a).mp hx)
      · exact chain_lt _ f.body hc w hw' x a hx
    · exact lt_park hnc hO hw hx
  refine safe_mono _ s _ _ (call_step_sim (O := fun _ => False) env tys bd _ _ s f hat0 blk c0 i0
    hblk hc0 hi0 hend fn ty sv wv x ⟨l, #[]⟩ caps nn u hk d hd' hdb hi hks hkw t ht hsw hx hxp hfx hfree hux
    htx hkv hnv (fun src hs => by
      obtain ⟨c, cd, cb, e, h1, -, h2, h3, -⟩ := hsrc src hs
      exact ⟨c, cd, cb, e, h1, h2, h3⟩)) ?_
  rintro _ s' ⟨s1, fs, c, cs, cd, cb, seed, w, hfs, hfr1, hinv1, hft, hl1, hcp1, hcd, hen, hpar, hm,
    hlen, hj, rfl⟩
  rw [hfr] at hfs; cases hfs
  obtain ⟨c', cd', cb', he', hcd', hBc, hen', -, hro, hkind⟩ := hsrc _ hm
  cases he'
  rw [hcd] at hcd'; cases hcd'
  have e := hen.body
  rw [hen'.body] at e; cases e
  rw [simState_eq _ _ _ _ _ _ _ _ _ _ _ hfr1 hpar]
  have hlt1 : ∀ a, IsCell s1 a → a < s1.heap.size := fun a ha =>
    Nat.lt_of_lt_of_le (hlt0 a (isCell_frames (by rw [hfr1, hfr]) hft.2.2.2.1.conts ha)) hft.1
  obtain ⟨hG, hSfr, hs1, hold, hnew⟩ := entry_inv env tys cd.body cb f.henv f ⟨l, #[]⟩ (some nn) [] s1
    ws hfr1 hen.base hinv1.ksz (by simp [hpar]) (by simp) hinv1.own (loose_nil s1) hlt1 cs.toArray
  have hcS : Calm s1 (callState cd.body cb f.henv f ⟨l, #[]⟩ (some nn) [] s1 cs.toArray) :=
    calm_callState _ _ _ _ _ _ _ _ _
  have hlS : (callState cd.body cb f.henv f ⟨l, #[]⟩ (some nn) [] s1 cs.toArray).lins = s1.lins :=
    lins_callState _ _ _ _ _ _ _ _ _
  generalize hGdef : entryFrame cd.body cb f.henv
    (argCells cb [] (withTop s1 { f with pending := some ⟨⟨l, #[]⟩, some nn⟩ })) cs.toArray = G
    at hG hSfr hnew ⊢
  generalize hSdef : callState cd.body cb f.henv f ⟨l, #[]⟩ (some nn) [] s1 cs.toArray = S
    at hG hSfr hs1 hold hcS hlS ⊢
  have hGb : G.body = cd.body := by rw [← hGdef]; rfl
  have hGh : G.henv = f.henv := by rw [← hGdef]; rfl
  have hSnow : S.now = s1.now := by
    rw [← hSdef]; simp [callState, argCells, hpar, allocState, withTop, hfr1]
  have hTeq : ContsSame S (simCall S G { f with pending := some ⟨⟨l, #[]⟩, some nn⟩ } ws s1 seed w) :=
    contsSame_of_eq rfl rfl
  generalize hf1 : ({ f with pending := some ⟨⟨l, #[]⟩, some nn⟩ } : Frame) = f1 at hSfr hTeq ⊢
  have hf1c : f1.cells = f.cells := by rw [← hf1]
  have hf1h : f1.henv = f.henv := by rw [← hf1]
  generalize hT : simCall S G f1 ws s1 seed w = T at hTeq ⊢
  have hTfr : T.frames = .code G :: .sim s1.sims.size 0 :: .code f1 :: ws := by rw [← hT]; rfl
  have hTh : T.heap = S.heap := by rw [← hT]; rfl
  have hTk : T.kept = S.kept := by rw [← hT]; rfl
  have hTc : T.capture = S.capture := by rw [← hT]; rfl
  have hTl : T.lins = S.lins := by rw [← hT]; rfl
  have hTn : T.nextId = S.nextId := by rw [← hT]; rfl
  have hTsc : ScopesKeep S T := by rw [← hT]; exact ScopesKeep.refl S
  have hSsm : S.sims = s1.sims := by
    have hv := hcS.1
    simp only [schedView, Prod.mk.injEq] at hv
    exact hv.2.2.2.1
  have hTsm : T.sims = s1.sims.push (simNew s1.now seed w) := by rw [← hT]; rfl
  have hTz : S.sims.size ≤ T.sims.size := by rw [hTsm, hSsm, Array.size_push]; exact Nat.le_succ _
  have hcm1 : Calm s s1 := hft.2.2.2.1
  have hcs : Calm s S := hcS.trans hcm1
  have hcT : ContsSame s T := hcs.conts.trans hTeq
  have hlt := chain_lt _ f.body hc
  have hks : T.kept.size ≤ T.heap.size := by rw [hTk, hTh]; exact hG.ksz
  have hfl : ∀ (l' : LocalId) (a : Addr), f.cells[l']? = some (some a) → a < s1.heap.size :=
    fun l' a ha => addr_lt hinv1 ha
  have hd0 := hfr ▸ hd
  have hdf : ∀ w ∈ ws, Disj (.code f) w := (List.pairwise_cons.mp hd0).1
  -- A cell of a frame below keeps its value or its shape from `s` to `T`.
  have hbelow : ∀ w ∈ ws, ∀ (l' : LocalId) (a : Addr), w.cellOf l' = some a →
      Keeps s T a ∧ T.kept.getD a false = s.kept.getD a false := by
    intro w hw l' a ha
    have hal := hlt w hw l' a ha
    have hnf : ∀ j : LocalId, j ∉ f.lent → f.cells[j]? ≠ some (some a) :=
      fun j hnj hj => hdf w hw j l' a (ownCell_code hnj hj) ha
    obtain ⟨hk1, hk2, -⟩ := hft.2.1 a hal hnf id
    obtain ⟨hk3, hk4, -⟩ := hold a (Nat.lt_of_lt_of_le hal hft.1)
    exact ⟨keeps_trans hk1 (keeps_of_eq (by rw [hTh]; exact hk3)), by rw [hTk]; exact hk4.trans hk2⟩
  -- A capture cell keeps its value and its flag.
  have hcapk : ∀ a : Addr, s.capture.getD a false = true →
      Keeps s T a ∧ T.capture.getD a false = true := by
    intro a hca
    obtain ⟨hk1, hc1⟩ := foot_capture hinv.own hfr (fun _ h => h.elim) hft a hca
    obtain ⟨hk3, -, hk5⟩ := hold a (Nat.lt_of_lt_of_le (lt_of_capture hinv.own hca) hft.1)
    exact ⟨keeps_trans hk1 (keeps_of_eq (by rw [hTh]; exact hk3)), by rw [hTc]; exact hk5.trans hc1⟩
  have hownT : OwnInv T := own_sub hG.own hTh hTk hTc (fun a ⟨w, hw, l', hl⟩ => by
      rw [hTfr] at hw
      rcases List.mem_cons.mp hw with rfl | hw
      · exact ⟨_, by rw [hSfr]; exact List.mem_cons_self .., l', hl⟩
      rcases List.mem_cons.mp hw with rfl | hw
      · simp [SFrame.cellOf] at hl
      · exact ⟨w, by rw [hSfr]; exact List.mem_cons_of_mem _ hw, l', hl⟩)
    (linsUp_of_eq hTl) hTeq
  have hOS : OthersStep s T := by
    refine ⟨othersKept_of_foot hfr hO (fun _ _ h => h) hft
      (fun a h _ => ⟨by rw [hTh]; exact (hold a h).1, by rw [hTk]; exact (hold a h).2.1⟩)
      (by rw [hTl, hlS]) hinv.own (fun _ _ h => h) (fun b h _ => by rw [hTh]; exact (hold b h).1),
      ?_, ⟨hcapk, Nat.le_of_eq hcT.1.symm,
        Nat.le_trans hcm1.nextId (by rw [hTn]; exact hcS.2.2.2), fun _ _ h => h.keep hcT,
        hcs.scopesLe.trans hTsc, Nat.le_trans hcs.simsLe hTz, hcT.templEq, hcT.kmineA⟩,
      markFrom_push3 hfr hTfr (by simp [noTm]) (hcT.frames) (by rw [← hT]; exact hcs.expired)⟩
    intro w hw l' a ha
    rw [hTfr, hcT.frames] at hw
    rcases List.mem_append.mp hw with hw | hw
    · rcases List.mem_cons.mp hw with rfl | hw
      · exact .inr (Nat.le_trans hft.1 (hnew l' a ((cellOf_code G l' a).mp ha)))
      rcases List.mem_cons.mp hw with rfl | hw
      · simp [SFrame.cellOf] at ha
      rcases List.mem_cons.mp hw with rfl | hw
      · refine .inl ⟨.code f, by rw [hfr]; exact List.mem_append_left _ (List.mem_cons_self ..), l', ?_⟩
        rw [cellOf_code] at ha ⊢; rw [← hf1c]; exact ha
      · exact .inl ⟨w, by rw [hfr]; exact List.mem_append_left _ (List.mem_cons_of_mem _ hw), l', ha⟩
    · exact .inl ⟨w, List.mem_append_right _ hw, l', ha⟩
  have hotT : otherTaskFrames T = otherTaskFrames s := by
    rw [← otherTF_of_view hcs.1, ← hT]; rfl
  have hobT : OthersHoldB s T := othersHoldB_of_kept hinv.own hOS.1
    (fun w hw => List.mem_append_left _ (by rw [hotT]; exact hw))
    (fun b hb => (hcs.forkHeld b hb).congr (by rw [← hT]; rfl) (by rw [← hT]; rfl)
      (.of_eq (by rw [← hT]; rfl)))
  have hTA : SimAdd s T := by
    refine ⟨s1, seed, w, hcm1, hTsm, ?_, ?_, by rw [← hT]; exact hSnow,
      by rw [← hT]; exact hcS.2.1, hcS.conts.trans hTeq, by rw [hTn]; exact hcS.2.2.2⟩
    · have hv := hcS.1
      rw [← hT]
      simp only [schedView, simCall, Prod.mk.injEq] at hv ⊢
      simp [hv]
    · rw [← hT]; show S.timerSeq = s1.timerSeq
      rw [← hSdef]; simp [callState, argCells, hpar, allocState, withTop, hfr1]
  refine ⟨⟨?_, hTA⟩, hOS⟩
  subst hf1
  have hlt1' : ∀ (w : SFrame), w ∈ s1.frames → ∀ (y : LocalId) (b : Addr), w.cellOf y = some b →
      b < s1.heap.size := fun w hw y b hy => hlt1 b (.inl ⟨w, hw, y, hy⟩)
  -- The waiting frame keeps its invariant.
  have hinvW : FrameInv tys bd { T with frames := .code { f with pending := some ⟨⟨l, #[]⟩, some nn⟩ } :: ws }
      { f with pending := some ⟨⟨l, #[]⟩, some nn⟩ } (c0.run (stmtsOps bd blk blk.stmts.size))
      ((i0.run (stmtsInit blk blk.stmts.size)).run
        (#[sv, wv, Operand.Move ⟨x, #[]⟩].toList.flatMap Operand.initOps)) := by
    have h1 := inv_keep (s' := { T with frames := .code f :: ws })
      (hkm := (hcS.conts.trans hTeq).kmine)
      (hsc := hcS.scopesLe.trans hTsc)
      (hbs := fun _ a y ha hy => by
        show T.heap[y]? = _; rw [hTh]; exact (hold y (hinv1.own.out a y ha hy).2.1).1) hinv1 ⟨ws, rfl⟩
      (fun l' a ha => ⟨keeps_of_eq (by show T.heap[a]? = _; rw [hTh]; exact (hold a (hfl l' a ha)).1),
        by show T.kept.getD a false = _; rw [hTk]; exact (hold a (hfl l' a ha)).2.1⟩) hks
      (by rw [hfr1])
      (fun w hw l' b hb => keeps_of_eq (by
        show T.heap[b]? = _; rw [hTh]
        exact (hold b (hlt1' w (by rw [hfr1]; exact List.mem_cons_of_mem _ (by rw [hfr1] at hw; exact hw)) l' b hb)).1))
      (own_sub hownT rfl rfl rfl (fun a ⟨w, hw, l', hl⟩ => by
        rcases List.mem_cons.mp hw with rfl | hw
        · exact ⟨.code { f with pending := some ⟨⟨l, #[]⟩, some nn⟩ },
            by rw [hTfr]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)), l', hl⟩
        · exact ⟨w, by rw [hTfr]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ hw)), l', hl⟩) (linsUp_of_eq rfl) (contsSame_of_eq rfl rfl))
      (fun a hc => ⟨keeps_of_eq (by
          show T.heap[a]? = _; rw [hTh]; exact (hold a (lt_of_capture hinv1.own hc)).1), by
          show T.capture.getD a false = true
          rw [hTc, (hold a (lt_of_capture hinv1.own hc)).2.2]; exact hc⟩)
      (fun _ _ _ => linKeepAt_of_eq (by show T.lins = s1.lins; rw [hTl, hlS]))
      (Nat.le_of_eq (hcS.conts.trans hTeq).1.symm)
      (hot := fun _ => othersHold_of_heap (fun b hb => by rw [← hT]; exact hcS.forkHeld b hb)
        (fun y hy => by show T.heap[y]? = _; rw [hTh]; exact (hold y hy).1))
    have h2 := inv_move h1 (g := { f with pending := some ⟨⟨l, #[]⟩, some nn⟩ })
      (s' := { T with frames := .code { f with pending := some ⟨⟨l, #[]⟩, some nn⟩ } :: ws })
      ⟨ws, rfl⟩ rfl rfl rfl rfl rfl rfl rfl
    simpa [Cells.run, List.foldl_append] using h2
  -- The callee frame keeps its invariant over the mark.
  have hGT : FrameInv tys cb T G (entryC cb) (entryI cb) := by
    refine inv_keepT (hbs := fun _ _ _ _ _ => by rw [hTh]) hG ⟨_, hTfr⟩
      (fun _ a _ => ⟨keeps_of_eq (by rw [hTh]), by rw [hTk]⟩) hks
      (fun b ⟨w, hw, y, hy⟩ => ⟨w, ?_, y, hy⟩) (fun _ _ _ _ _ => keeps_of_eq (by rw [hTh])) hownT
      (fun a h => ⟨keeps_of_eq (by rw [hTh]), by rw [hTc]; exact h⟩)
      (fun _ _ _ => linKeepAt_of_eq hTl) (Nat.le_of_eq hTeq.1.symm) hTsc
      (hot := fun _ => othersHold_of_heap (fun b hb => by rw [← hT]; exact hb) (fun _ _ => by rw [hTh]))
    rw [hSfr] at hw
    rw [hTfr]
    exact List.mem_cons_of_mem _ hw
  have hfc := (frag_unique hP cd.body cb hBc hen.body).1
  have hAt : At env tys cb (ann G.body).1 (ann G.body).2 T G :=
    at_entry env tys cb _ _ T G (hGb ▸ hen.body) (hGb ▸ hen.reg) htys (hGb ▸ hfc)
      (by rw [← hGdef]; rfl) (by rw [← hGdef]; rfl) hen.entry
      (hGb ▸ fun t ht => hP.envFree cd.body cb hBc hen.body _ t (.inl ht))
      (hGb ▸ fun t ht => hP.envFree cd.body cb hBc hen.body _ t (.inr ht)) hen.noUp hGT
  have hnid : s.nextId ≤ T.nextId := Nat.le_trans hcm1.nextId (by rw [hTn]; exact hcS.2.2.2)
  have hsz : s.sims.size ≤ T.sims.size := Nat.le_trans hcs.simsLe hTz
  have hChain : Chain env tys B ann T G.body G.henv
      (.sim s1.sims.size 0 :: .code { f with pending := some ⟨⟨l, #[]⟩, some nn⟩ } :: ws) := by
    refine ⟨⟨fun bd' hb' => ?_, hB, hfo, topKont_term (n := nn) htk hb hblk (by rw [hk]; simp [RegionTerm])
      (by rw [hk]; simp [TermKind.succs, TermKind.normalSuccs]) rfl rfl,
      edge_of hb hblk (hk ▸ .inl ⟨_, _, _, _, _, _, _, _, rfl, hd',
        .inr ⟨hdb, x, _, by simp, hm, _, hcd, hGb.symm⟩⟩),
      hP.erefWL hB hb hblk hc0 hi0 hcl (by rw [hk]; rfl) (by
        rw [hk]; exact itemTerm_fn fun t px hargs => by simp at hargs),
      bd, blk, c0, i0, #[sv, wv, .Move ⟨x, #[]⟩], l, nn, cb, hb, hblk,
      hc0, hi0, hcl, hend, .inl ⟨.Fn fn ty, caps, u, hk, .inl ⟨fn, ty, rfl,
        fun d' hd'' _ => by rw [hd'] at hd''; cases hd''; rw [hi]; exact Option.some_ne_none _⟩,
        fun fn' ty' d' bb e hd'' hbb => by
          cases e; rw [hd'] at hd''; cases hd''; rw [hdb] at hbb; cases hbb⟩, rfl, hch,
      hGb ▸ hen.body, hro, hinvW⟩,
      ⟨bd, blk, fn, ty, d, #[sv, wv, .Move ⟨x, #[]⟩], ⟨l, #[]⟩, caps, some nn, u, hb, hblk, hk, hd', hdb, hi⟩,
        hGh, rfl, by rw [hTsm, Array.size_push]; exact Nat.lt_succ_self _, ?_⟩
    · rw [hb] at hb'; cases hb'
      exact views_keep (hot := fun _ => hobT) hvw rfl (fun l' a h => .inl ⟨l', h⟩) (fun w hw y a hy => (hbelow w hw y a hy).1)
        hcapk
    · exact chain_keep (hob := hobT) _ f.body f.henv hc hbelow hcapk hks hownT
        (fun w hw => .inl (by rw [hTfr]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ hw))))
        (fun w hw l' a ha => linKeep_below hfr hft.2.2.2.2 (by rw [hTl, hlS])
          (List.mem_append_left _ hw) ha (hlt w hw l' a ha)
          (fun j hnj hj => hdf w hw j l' a (ownCell_code hnj hj) ha) (fun h => h))
        (Nat.le_of_eq hcT.1.symm) hnid (fun _ _ h => h.keep hcT) (hcs.scopesLe.trans hTsc)
        (fun h => RootFits.of_eq h (by rw [← hT]; exact hcs.rootOf))
  -- No two frames have a cell in common.
  have hDisj : List.Pairwise Disj T.frames := by
    rw [hTfr]
    refine List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨?_,
      List.pairwise_cons.mpr ⟨hdf, (List.pairwise_cons.mp hd0).2⟩⟩⟩
    · intro w hw l₁ l₂ a h₁ h₂
      have hge := hnew l₁ a ((cellOf_code G l₁ a).mp (ownCell_cellOf h₁))
      rcases List.mem_cons.mp hw with rfl | hw
      · simp [SFrame.cellOf] at h₂
      rcases List.mem_cons.mp hw with rfl | hw
      · exact absurd (hfl l₂ a ((cellOf_code _ l₂ a).mp h₂)) (Nat.not_lt.mpr hge)
      · exact absurd (Nat.lt_of_lt_of_le (hlt w hw l₂ a h₂) hft.1) (Nat.not_lt.mpr hge)
    · intro w _ l₁ l₂ a h₁ _
      simp [SFrame.ownCell] at h₁
  -- The capture cells of the closure: cells of the frames below with values of the field
  -- kinds.
  have hcsz : cs.toArray.size = envSizeB tys cb := by simp [envSizeB, hkind, hlen]
  have hcap : ∀ (j : Nat) (hj : j < cs.length), cs[j] < s1.heap.size ∧
      ∃ e : EnvF, envFieldB tys cb j = some e ∧ e.isVec = false ∧ e.isSref = false ∧ FieldVal T cs[j] e ∧
        ((∃ w ∈ SFrame.code { f with pending := some ⟨⟨l, #[]⟩, some nn⟩ } :: ws, ∃ y : LocalId,
          w.cellOf y = some cs[j]) ∨ T.capture.getD cs[j] false = true) ∧
        ∀ (b : Addr) (ps : List Nat), e.isRef = true →
          T.heap[cs[j]]? = some (some (.ref ⟨b, ps⟩)) → b < s1.heap.size ∧
          ∃ w ∈ SFrame.code { f with pending := some ⟨⟨l, #[]⟩, some nn⟩ } :: ws,
            ∃ y : LocalId, w.cellOf y = some b := by
    intro j hjl
    obtain ⟨h1, -, e, he, hnv', hns, hfv, hr⟩ := hj j hjl
    have hmap : ∀ b, (∃ g ∈ s1.frames, ∃ y : LocalId, g.cellOf y = some b) →
        b < s1.heap.size ∧ ∃ w ∈ SFrame.code { f with pending := some ⟨⟨l, #[]⟩, some nn⟩ } :: ws,
          ∃ y : LocalId, w.cellOf y = some b := by
      rintro b ⟨g, hg, y, hy⟩
      refine ⟨hlt1' g hg y b hy, ?_⟩
      rw [hfr1] at hg
      rcases List.mem_cons.mp hg with rfl | hg
      · exact ⟨_, List.mem_cons_self .., y, by rw [cellOf_code] at hy ⊢; exact hy⟩
      · exact ⟨g, List.mem_cons_of_mem _ hg, y, hy⟩
    have hal : cs[j] < s1.heap.size := by
      rcases h1 with ⟨h1, -⟩ | h1
      · exact (hmap _ h1).1
      · exact lt_of_capture hinv1.own h1
    have hTj : ∀ b, b < s1.heap.size → T.heap[b]? = s1.heap[b]? := fun b hb => by
      rw [hTh]; exact (hold b hb).1
    refine ⟨hal, e, by simp [envFieldB, hkind, he], hnv', hns,
      hfv.keepBy hns (keeps_of_eq (hTj _ hal)) (fun b ps hi hb => keeps_of_eq (hTj _ (hmap b (hr b ps hi hb).1).1)),
      ?_, fun b ps hi hb => ?_⟩
    · rcases h1 with ⟨h1, -⟩ | h1
      · exact .inl (hmap _ h1).2
      · refine .inr ?_
        rw [hTc, (hold _ hal).2.2]; exact h1
    · rw [hTj _ hal] at hb
      exact hmap b (hr b ps hi hb).1
  have hnG : ∀ (j : Nat) (hj : j < cs.length) (y : LocalId), G.cells[y]? ≠ some (some cs[j]) :=
    fun j hj y hy => absurd (hcap j hj).1 (Nat.not_lt.mpr (hnew y _ hy))
  have hViews : ViewsOk tys cb T G
      (.sim s1.sims.size 0 :: .code { f with pending := some ⟨⟨l, #[]⟩, some nn⟩ } :: ws) := by
    rw [← hGdef]
    refine views_entry hcsz (fun j hj => ?_) (fun a' ha' => ?_) (fun j hj k b ps hek hrf hb => ?_)
    · have hj' : j < cs.length := by simpa using hj
      obtain ⟨-, e, he, -, -, hfv, -⟩ := hcap j hj'
      exact ⟨e, he, by simpa using hfv⟩
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (by simpa using ha')
      obtain ⟨-, e, -, -, -, -, hw, -⟩ := hcap j hj
      refine ⟨by rw [hGdef]; exact hnG j hj, ?_⟩
      rcases hw with ⟨w, hw, y, hy⟩ | hc
      · exact .inl ⟨w, List.mem_cons_of_mem _ hw, y, hy⟩
      · exact .inr hc
    · have hj' : j < cs.length := by simpa using hj
      obtain ⟨-, e, he, -, -, -, -, hr⟩ := hcap j hj'
      rw [hek] at he; cases he
      obtain ⟨hbl, w, hw, y, hy⟩ := hr b ps hrf (by simpa using hb)
      refine ⟨fun y' hy' => ?_, w, List.mem_cons_of_mem _ hw, y, hy⟩
      rw [hGdef] at hy'
      exact absurd hbl (Nat.not_lt.mpr (hnew y' _ hy'))
  have hPre : PreMove tys cb T G := by
    refine .inr fun l' c' hl j hj e he' => ?_
    rw [← hGdef] at hl
    have hc := envViews_caps _ _ _ _ hl
    subst hc
    have hj' : j < cs.length := by simpa using hj
    obtain ⟨-, e', he, hnv', -⟩ := hcap j hj'
    rw [he'] at he; cases he; cases hnv'
  refine ⟨G, .sim s1.sims.size 0 :: .code { f with pending := some ⟨⟨l, #[]⟩, some nn⟩ } :: ws,
    cb, hTfr, hGb ▸ hBc, hGb ▸ hen.body, hAt, by rw [← hGdef]; rfl, hChain, hDisj, hViews, hPre,
    fun p hp => ?_, by rw [← hGdef]; rfl, topKont_of_ne (fun _ _ h => by simp at h)
      fun bd' hb' => by rw [hGb, hen.body] at hb'; cases hb'; exact hen.kont⟩
  rw [hGh] at hp
  exact Nat.lt_of_lt_of_le (hid p hp) hnid



theorem SimAdd.conts {s s' : State} (h : SimAdd s s') : ContsSame s s' := by
  obtain ⟨W, -, -, hW, -, -, -, -, -, hc, -⟩ := h
  exact hW.conts.trans hc

/-- A step at a call of `sim.run` of the fragment (stage S): `stack_sim_call` with the
facts of `SimCall`. -/
theorem sim_step (env : Env) (tys : Tys) (B : BodyId → Prop)
    (ann : BodyId → CellAnn × CellAnn) (hP : ProgFrag env tys B ann) (s : State)
    (h0 : StackInv0 env tys B ann s) (hnf : NoFresh s) (hat : AtSimC env tys B ann s)
    (t : Weft.Sem.Task) (ht : s.tasks[s.cur]? = some t) (hsw : t.simWorker = 0)
    (hO : Others s) :
    Safe (step env) s fun _ s' =>
      (StackInv0 env tys B ann s' ∧ NoFresh s' ∧ SimAdd s s') ∧ OthersStep s s' := by
  obtain ⟨f, ws, bd, blk, fn, ty, args, dest, caps, n, u, i0, hfr, hb, hblk, hst, hk, hi0, htc⟩ := hat
  obtain ⟨f', ws', bd', hfr', hB, hb', hat, hch, hc, hd, hvw, -, hid, hfo, htk⟩ := h0
  rw [hfr] at hfr'; cases hfr'
  rw [hb] at hb'; cases hb'
  obtain ⟨blk', c0, i0', hblk', hc0, hi0', -⟩ := hat.pos
  rw [hblk] at hblk'; cases hblk'
  rw [hi0] at hi0'; cases hi0'
  obtain ⟨d, sv, wv, x, l, nn, rfl, rfl, rfl, hd', hdb, hi, hks, hkw, hx, hxp, hfx, hfree, hux, htx,
    hkv, hnv, hsrc⟩ := htc
  refine safe_mono _ s _ _ (stack_sim_call env tys B ann hP s f ws bd hfr hB hb hat hch hc hd hvw
    hid hfo htk blk hblk hst c0 i0 hc0 hi0 fn ty sv wv x l caps nn u hk d hd' hdb hi hks hkw hx hxp hfx
    hfree hux htx hkv hnv hsrc t ht hsw hnf.frames hO) ?_
  rintro _ s' ⟨⟨h1, h2⟩, h3⟩
  exact ⟨⟨h1, hnf.keep h2.conts, h2⟩, h3⟩

end Weft.Safety
