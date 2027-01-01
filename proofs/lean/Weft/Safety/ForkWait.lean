/-
Track M, stage FK: the wait of a task at its `fork` mark.

`forkStep` with a branch task that is not done: an interrupt (a cancel, a late timeout, a
scope failure) or a block on the scope. Each interrupt needs `AllAbort`; then the frames of
the task are frames of an unwinding (`fork_framesU`).
-/
import Weft.Safety.ForkStep
import Weft.Safety.Wait

namespace Weft.Safety

open Weft.Sem Weft.IR

/-- With `AllAbort`, the frames of a task that waits at its `fork` mark are frames of an
unwinding (stage FK). -/
theorem fork_framesU {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} (hP : ProgFrag env tys B ann) (hab : AllAbort env tys B)
    {s : State} (h : ForkTop env tys B ann s) (hnf : NoFresh s) (hO : Others s) :
    FramesU env s s.frames := by
  obtain ⟨sid, ts, g, fs, hfr, hW, hsc, hC, hd, -⟩ := h
  obtain ⟨-, hB, hwo, -, -, bd, blk, c0, i0, sites, branches, l, n, u, ks, hb, hblk, -, -, -, -, hkd,
    -, -, -, -, hinv⟩ := hW
  have hac : ∀ w ∈ fs, isUnwind w = false :=
    (chain_code_nl hC (not_leaf_of_term hb hblk (by rw [hkd]; simp [OnAbT, LeafT, RootT, SleepT]))).noU
  have hr : NoRegion env g.body := (frag_unique hP g.body bd hB hb).2
  have hgU : FrameU env s g := by
    have h1 := frameInv_U hinv hb (hab.1 _ _ hB hb) hr hwo
    exact ⟨h1.body, h1.noRegion, h1.owned, h1.cells, h1.distinct, h1.lent, h1.kmine⟩
  refine ⟨own_sub hinv.own rfl rfl rfl (fun a ⟨w, hw, y, hy⟩ => ?_) (linsUp_of_eq rfl)
      (contsSame_of_eq rfl rfl), hd, fun w hw => ?_, hnf, hO, ?_⟩
  · rw [hfr] at hw
    rcases List.mem_cons.mp hw with rfl | hw
    · simp [SFrame.cellOf] at hy
    · exact ⟨w, hw, y, hy⟩
  · rw [hfr] at hw
    rcases List.mem_cons.mp hw with rfl | hw
    · obtain ⟨sc, h1, h2, -⟩ := hsc
      exact .inr (.inr (.inr (.inr (.inr (.inr ⟨sid, ts, g.henv, sc, rfl, h1, h2⟩)))))
    rcases List.mem_cons.mp hw with rfl | hw
    · exact .inl ⟨g, rfl, hgU⟩
    · exact chain_U hP hab fs g.body g.henv hC hac w hw
  · rw [hfr]
    exact lentIn_mark (fun _ e => by cases e) (fun _ _ _ _ _ e => by cases e)
      (lentIn_code (lentIn_head hinv rfl) (chain_lentIn _ fs _ _ (Nat.le_refl _) hC))

/-- The abort of a task that waits at its `fork` mark (a cancel, stage FK): with `AllAbort`,
the frames are an unwinding to the end of the task (`UnwF`), and the step keeps the view of
the scheduler and the cells of the other tasks. -/
theorem fork_abort {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} (hP : ProgFrag env tys B ann) (hab : AllAbort env tys B)
    {s : State} (h : ForkTop env tys B ann s) (hnf : NoFresh s) (hO : Others s)
    (hks : s.kept.size ≤ s.heap.size) (r : TaskRes) (her : EndR r := by end_r) :
    ((UnwF env (abortedState s r) ∧ AllAbort env tys B) ∧ Still s (abortedState s r)) ∧
      OthersStep s (abortedState s r) := by
  have hnc := hnf.frames
  have hFU := fork_framesU hP hab h hnf hO
  have hmf : MarkFrom s (abortedState s r) := by
    refine markFrom_flat (fun w hw => ?_) (fun x hx => .inl hx)
    have e : contFrames (abortedState s r) = [] := hnc
    change w ∈ flatU ([SFrame.unwind s.frames [] (.finish r) false []] ++
      contFrames (abortedState s r)) at hw
    rw [e, List.append_nil] at hw
    rcases mem_flatU.mp hw with hw | ⟨fs, ds, a, p', xs, hu, hm⟩
    · rw [List.mem_singleton.mp hw]; exact .inr (.inl rfl)
    · simp only [List.mem_singleton, SFrame.unwind.injEq] at hu
      rw [hu.1] at hm
      exact .inr (.inr (mem_flatU.mpr (.inl (List.mem_append_left _ hm))))
  refine ⟨⟨⟨⟨r, ⟨_, .inl ⟨_, [], _, false, _, _, rfl, .base, abVs_nil, .inr rfl, rfl⟩, ?_⟩, hks, her⟩,
    hab⟩, ⟨rfl, rfl⟩⟩, fun w _ _ l a _ => ⟨keeps_of_eq rfl, rfl, linKeepAt_of_eq rfl,
      fun _ _ => keeps_of_eq rfl⟩, fun w hw y a hy => ?_,
    ⟨fun a h => ⟨keeps_of_eq rfl, h⟩, Nat.le_refl _, Nat.le_refl _, fun _ _ h => h,
      ScopesKeep.of_eq rfl rfl, Nat.le_refl _, TemplEq.refl _, KMineAll.of_eq rfl⟩, hmf⟩
  · rw [List.append_nil]
    unfold abortedState
    exact framesU_congr hFU rfl rfl rfl rfl rfl
  · rcases List.mem_append.mp hw with hw | hw
    · simp only [abortedState, List.mem_singleton] at hw; subst hw
      obtain ⟨w', hw', l', hl'⟩ := cellOf_unwind_mem hy
      exact .inl ⟨w', List.mem_append_left _ hw', l', hl'⟩
    · have hw' : w ∈ contFrames s := hw
      rw [hnc] at hw'; cases hw'

/-- An interrupt that fires on the stack of a task that waits at its `fork` mark (a late
timeout or a scope failure, stage FK): the unwinding after it (`UnwT`), or, when a handler
takes the `fail`, the unwinding on the frame that waits below the mark (`UnwTH`). For a
failure of the scope of the `fork`, that frame waits at the `Fork` (`WaitsK`). -/
theorem fork_late {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} (hP : ProgFrag env tys B ann)
    {s : State} (hT : ForkTop env tys B ann s) (hnf : NoFresh s) (hO : Others s)
    (hks : s.kept.size ≤ s.heap.size) (hty : env.tys = tys) (hso : ScopesOk env tys B s)
    {S' : State} (hL : IntFire s S') :
    ((UnwT env tys B S' ∨ UnwTH env tys B ann S') ∧ StillD s S') ∧ OthersStep s S' := by
  have hmL := markFrom_int hL
  obtain ⟨sid, ts, g, fs, hfr, hW, hsc, hC, hd, hid, -⟩ := id hT
  obtain ⟨mk, m, h, xs, sc', pre, rest, hSf, hpre, hi, rfl⟩ := hL
  -- The frame below the mark, the handlers of the mark and the facts at the end.
  obtain ⟨g0, fs0, b0, hrest, hC0, hW0, hhg, htm, hat⟩ : ∃ g0 fs0 b0, rest = .code g0 :: fs0 ∧
      Chain env tys B ann s g0.body g0.henv fs0 ∧ WaitsK env tys B ann s g0 fs0 b0 ∧
      h = g0.henv ∧ TmOk env tys B ∧ AtMark env g0 := by
    rcases pre with _ | ⟨x, pre⟩
    · simp only [List.nil_append, hfr, List.cons.injEq] at hSf
      obtain ⟨rfl, rfl⟩ := hSf
      rcases hi with ⟨_, e, -⟩ | ⟨sid', sc, e | ⟨ts', h', e⟩, h4, h5, -, -, h8, -⟩
      · cases e
      · cases e
      · cases e
        obtain ⟨sc0, e0, -, h0, -, -⟩ := hsc
        rw [h4] at e0; cases e0
        obtain ⟨h7, h9, -⟩ := (hso sid _ h4).1 (by rw [h5]; simp)
        exact ⟨g, fs, g.body, rfl, hC, .inr ⟨sid, ts, hW⟩, h8.symm.trans h0, h7.tmOk h9,
          .inr (.inr hW.atFork)⟩
    rw [hfr] at hSf
    simp only [List.cons_append, List.cons.injEq] at hSf
    obtain ⟨-, hws⟩ := hSf
    rcases pre with _ | ⟨y, pre⟩
    · simp only [List.nil_append, List.cons.injEq] at hws
      rw [← hws.1] at hi
      rcases hi with ⟨_, e, -⟩ | ⟨_, _, e | ⟨_, _, e⟩, -⟩ <;> cases e
    simp only [List.cons_append, List.cons.injEq] at hws
    obtain ⟨rfl, hws⟩ := hws
    have hpre' : ∀ z ∈ pre, isUnwind z = false := fun z hz =>
      hpre z (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz))
    have hac : ∀ w ∈ fs, isUnwind w = false := by
      rcases chain_code fs g.body g.henv hC with h0 | ⟨W, ab, af, p', k, rest', rfl, -⟩
      · exact h0.noU
      · exfalso
        rcases pre with _ | ⟨z, pre⟩
        · simp only [List.nil_append, List.cons.injEq] at hws
          have := hi.noU
          rw [← hws.1] at this; cases this
        · simp only [List.cons_append, List.cons.injEq] at hws
          obtain ⟨rfl, -⟩ := hws
          exact absurd (hpre' _ (List.mem_cons_self ..)) (by simp [isUnwind])
    obtain ⟨g', fs', hr', hcf, ⟨b', hwg⟩, hmk⟩ :=
      chain_mark fs.length fs g.body g.henv (Nat.le_refl _) hC pre mk rest
        (hi.mark fun sid ts h' e => chain_noFork fs g.body g.henv hC hac mk
          (by rw [hws]; exact List.mem_append_right _ (List.mem_cons_self ..)) sid ts h' e) hws hpre'
    subst hr'
    rcases hmk with ⟨id, rfl, h1, h2⟩ | ⟨sid', rfl, h1, sc0, h2, -, h3⟩
    · rcases hi with ⟨_, e, -⟩ | ⟨_, _, e | ⟨_, _, e⟩, -⟩
      · cases e
        exact ⟨g', fs', b', rfl, hcf, .inl hwg, rfl, h2, .inl h1⟩
      · cases e
      · cases e
    · rcases hi with ⟨_, e, -⟩ | ⟨_, sc, e | ⟨_, _, e⟩, h4, h5, -, -, h6, -⟩
      · cases e
      · cases e
        rw [h2] at h4; cases h4
        obtain ⟨h7, h8, -⟩ := (hso sid' _ h2).1 (by rw [h5]; simp)
        exact ⟨g', fs', b', rfl, hcf, .inl hwg, h6.symm.trans h3, h7.tmOk h8,
          .inr (.inl h1)⟩
      · cases e
  subst hhg hrest
  have hFU := fork_framesU hP htm.1 hT hnf hO
  generalize hS' : ({ s with
    expired := s.expired.filter (fun x => !xs.contains x), scopes := sc',
    frames := .unwind (pre ++ [mk]) [] (.fail m g0.henv) false [] :: SFrame.code g0 :: fs0 } :
      State) = S'
  have hU : UnwInvR env (.fail m g0.henv) (.code g0 :: fs0) S' := by
    refine unwInvR_one (fs := pre ++ [mk]) (ab := []) (pre := false)
      (by rw [← hS']) abVs_nil (.inr rfl) ?_
    rw [List.append_assoc, List.singleton_append, ← hSf, ← hS']
    exact framesU_congr hFU rfl rfl rfl rfl rfl rfl
      (.of (ScopesUp.keep hi.up rfl (.of_eq rfl)) (Nat.le_refl _))
  have hks' : S'.kept.size ≤ S'.heap.size := by rw [← hS']; exact hks
  have hSt : StillD s S' := by
    refine ⟨[], xs, ⟨?_, by rw [← hS']; rfl⟩, .of_eq (by rw [← hS']), by rw [← hS']; exact hi.up⟩
    rw [← hS']
    simp only [schedView, tmDels, tmKeep_nil, filter_all_true]
  have hOS : OthersStep s S' := by
    subst hS'
    refine ⟨fun w _ _ l a _ => ⟨keeps_of_eq rfl, rfl, linKeepAt_of_eq rfl,
      fun _ _ => keeps_of_eq rfl⟩, ?_, ⟨fun a h => ⟨keeps_of_eq rfl, h⟩, Nat.le_refl _,
      Nat.le_refl _, fun _ _ h => h, hSt.scopesLe, Nat.le_refl _, TemplEq.refl _, KMineAll.of_eq rfl⟩, hmL⟩
    intro w hw l a ha
    rcases List.mem_append.mp hw with hw | hw
    · rcases List.mem_cons.mp hw with rfl | hw
      · obtain ⟨w', hw', l', hl'⟩ := cellOf_unwind_mem ha
        refine .inl ⟨w', List.mem_append_left _ ?_, l', hl'⟩
        rw [hSf]
        simp only [List.mem_append, List.mem_cons] at hw' ⊢
        rcases hw' with h | h | h
        · exact .inl h
        · exact .inr (.inl h)
        · simp at h
      · exact .inl ⟨w, List.mem_append_left _ (by
          rw [hSf]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hw)), l, ha⟩
    · have hw' : w ∈ contFrames s := hw
      rw [hnf.frames] at hw'
      cases hw'
  refine ⟨⟨?_, hSt⟩, hOS⟩
  by_cases hno : ∀ e, failEff env = some e → findH (.code g0 :: fs0) e (failOp env e) g0.henv = none
  · exact .inl ⟨_, _, _, hU, hks', htm, hno, by simp, botFits_code hC0⟩
  have hown' := unwInvR_own hU
  have hsub : ∀ w ∈ (SFrame.code g0 :: fs0), w ∈ S'.frames ∨ w ∈ contFrames S' :=
    fun w hw => .inl (unwInvR_rest hU w hw)
  have hScS := hSt.scopesLe
  obtain ⟨hW', hC'⟩ := wcK_move (S' := S') hW0 hC0 (by subst hS'; rfl) (by subst hS'; rfl)
    (by subst hS'; rfl) (by subst hS'; rfl) (contsSame_of_eq (by subst hS'; rfl) (by subst hS'; rfl) (by subst hS'; rfl))
    (by subst hS'; exact Nat.le_refl _) hScS (.inl (by subst hS'; rfl)) hown' hsub
    (by subst hS'; exact Nat.le_refl _) hSt.forkHeld
  exact .inr ⟨_, g0, fs0, b0, hU, hW', hat, hC', hks', htm, hty⟩

/-- The state after the `fork` mark goes when the scope of the fork has a failure that the
task did not see: the failure is seen, and the unwinding of `fail` starts (stage FK). -/
def forkFailState (s : State) (sid : Nat) (sc : ScopeRec) (m : String) (g : Frame)
    (fs : List SFrame) : State :=
  { s with
    scopes := s.scopes.set! sid { sc with propagated := true }
    frames := SFrame.unwind [] [] (.fail m g.henv) true [] :: SFrame.code g :: fs }

/-- The `fork` mark goes, the scope of the fork has a failure that the task did not see:
the task marks the failure as seen and starts the unwinding of `fail` on the frame that
waits below the mark (stage FK). The state is the state before the results of the tasks
go (`failAfterResults`). -/
theorem fork_fail_mid {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} (hP : ProgFrag env tys B ann)
    {s : State} (hT : ForkTop env tys B ann s) (hnf : NoFresh s) (hO : Others s)
    (hks : s.kept.size ≤ s.heap.size) (hty : env.tys = tys) (hso : ScopesOk env tys B s)
    {sid : Nat} {ts : List Nat} {g : Frame} {fs : List SFrame}
    (hfr : s.frames = .fork sid ts g.henv :: .code g :: fs) {sc : ScopeRec}
    (hsc : s.scopes[sid]? = some sc) {m : String} (hfl : sc.failure = some m) :
    ((UnwT env tys B (forkFailState s sid sc m g fs) ∨
      UnwTH env tys B ann (forkFailState s sid sc m g fs)) ∧
      StillD s (forkFailState s sid sc m g fs)) ∧ OthersStep s (forkFailState s sid sc m g fs) := by
  obtain ⟨sid', ts', g', fs', hfr', hW, hcur, hC, hd, hid, -⟩ := id hT
  rw [hfr] at hfr'
  simp only [List.cons.injEq, SFrame.fork.injEq, SFrame.code.injEq] at hfr'
  obtain ⟨⟨rfl, rfl, -⟩, rfl, rfl⟩ := hfr'
  obtain ⟨sc0, e0, how, -, -, -⟩ := hcur
  rw [hsc] at e0; cases e0
  obtain ⟨h7, h9, -⟩ := (hso sid _ hsc).1 (by rw [hfl]; simp)
  have htm : TmOk env tys B := h7.tmOk h9
  have hup : ScopesUp s.cur s.scopes (s.scopes.set! sid { sc with propagated := true }) :=
    ScopesUp.prop s.scopes sid sc hsc how
  have hFU := fork_framesU hP htm.1 hT hnf hO
  rw [hfr] at hFU
  generalize hS' : forkFailState s sid sc m g fs = S'
  have hU : UnwInvR env (.fail m g.henv) (.code g :: fs) S' := by
    refine unwInvR_one (fs := []) (ab := []) (pre := true) (by rw [← hS']; rfl) abVs_nil (.inl rfl) ?_
    rw [List.nil_append, ← hS']
    exact framesU_congr (framesU_tail hFU) rfl rfl rfl rfl rfl rfl
      (.of (ScopesUp.keep hup rfl (.of_eq rfl)) (Nat.le_refl _))
  have hks' : S'.kept.size ≤ S'.heap.size := by rw [← hS']; exact hks
  have hSt : StillD s S' := by
    refine ⟨[], [], ⟨?_, by rw [← hS']; rfl⟩, .of_eq (by rw [← hS']; rfl), by rw [← hS']; exact hup⟩
    rw [← hS']
    simp [forkFailState, schedView, tmDels, tmKeep_nil, filter_all_true]
  have hmL : MarkFrom s S' := by
    subst hS'
    refine markFrom_flat (fun w hw => ?_) (fun x hx => .inl hx)
    change w ∈ flatU ((SFrame.unwind [] [] (.fail m g.henv) true [] :: .code g :: fs) ++
      contFrames s) at hw
    rw [hnf.frames, List.append_nil] at hw
    have hin : ∀ y ∈ (SFrame.code g :: fs), y ∈ s.frames ++ contFrames s := fun y hy =>
      List.mem_append_left _ (by rw [hfr]; exact List.mem_cons_of_mem _ hy)
    rcases mem_flatU.mp hw with hw | ⟨fs1, ds, a, p', xs, hu, hm⟩
    · rcases List.mem_cons.mp hw with rfl | hw
      · exact .inr (.inl rfl)
      · exact .inr (.inr (mem_flatU.mpr (.inl (hin w hw))))
    · rcases List.mem_cons.mp hu with hu | hu
      · simp only [SFrame.unwind.injEq] at hu; rw [hu.1] at hm; cases hm
      · exact .inr (.inr (mem_flatU.mpr (.inr ⟨fs1, ds, a, p', xs, hin _ hu, hm⟩)))
  have hOS : OthersStep s S' := by
    subst hS'
    refine ⟨fun w _ _ l a _ => ⟨keeps_of_eq rfl, rfl, linKeepAt_of_eq rfl,
      fun _ _ => keeps_of_eq rfl⟩, ?_, ⟨fun a h => ⟨keeps_of_eq rfl, h⟩, Nat.le_refl _,
      Nat.le_refl _, fun _ _ h => h, hSt.scopesLe, Nat.le_refl _, TemplEq.refl _, KMineAll.of_eq rfl⟩, hmL⟩
    intro w hw l a ha
    rcases List.mem_append.mp hw with hw | hw
    · rcases List.mem_cons.mp hw with rfl | hw
      · simp [SFrame.cellOf] at ha
      · exact .inl ⟨w, List.mem_append_left _ (by
          rw [hfr]; exact List.mem_cons_of_mem _ hw), l, ha⟩
    · have hw' : w ∈ contFrames s := hw
      rw [hnf.frames] at hw'
      cases hw'
  refine ⟨⟨?_, hSt⟩, hOS⟩
  by_cases hno : ∀ e, failEff env = some e → findH (.code g :: fs) e (failOp env e) g.henv = none
  · exact .inl ⟨_, _, _, hU, hks', htm, hno, by simp, botFits_code hC⟩
  have hown' := unwInvR_own hU
  have hsub : ∀ w ∈ (SFrame.code g :: fs), w ∈ S'.frames ∨ w ∈ contFrames S' :=
    fun w hw => .inl (unwInvR_rest hU w hw)
  have hScS := hSt.scopesLe
  obtain ⟨hW', hC'⟩ := wcK_move (S' := S') (.inr ⟨sid, ts, hW⟩) hC (by subst hS'; rfl)
    (by subst hS'; rfl) (by subst hS'; rfl) (by subst hS'; rfl)
    (contsSame_of_eq (by subst hS'; rfl) (by subst hS'; rfl) (by subst hS'; rfl))
    (by subst hS'; exact Nat.le_refl _) hScS (.inl (by subst hS'; rfl)) hown' hsub
    (by subst hS'; exact Nat.le_refl _) hSt.forkHeld
  exact .inr ⟨_, g, fs, g.body, hU, hW', .inr (.inr hW.atFork), hC', hks', htm, hty⟩

/-- Each task of `ts` is done (or is no task): the `fork` mark can go (stage FK). -/
def TsDone (s : State) (ts : List Nat) : Prop :=
  ∀ c ∈ ts, ∀ tc : Weft.Sem.Task, s.tasks[c]? = some tc → tc.st = .done

theorem ts_isDone_false {s : State} {ts : List Nat} (h : ¬ TsDone s ts) :
    (ts.all fun c => ((s.tasks[c]?).map (·.st == .done)).getD true) = false := by
  cases e : ts.all fun c => ((s.tasks[c]?).map (·.st == .done)).getD true
  · rfl
  · refine absurd (fun c hc tc htc => ?_) h
    have hx := List.all_eq_true.mp e c hc
    rw [htc] at hx
    simp only [Option.map_some, Option.getD_some] at hx
    cases hst : tc.st <;> rw [hst] at hx <;> first | rfl | cases hx

theorem ts_isDone {s : State} {ts : List Nat} (h : TsDone s ts) :
    (ts.all fun c => ((s.tasks[c]?).map (·.st == .done)).getD true) = true := by
  rw [List.all_eq_true]
  intro c hc
  cases e : s.tasks[c]? with
  | none => rfl
  | some tc => simp only [h c hc tc e, Option.map_some, Option.getD_some]; rfl

/-- A step with a `fork` mark on top runs `forkStep`. -/
theorem run_step_fork (env : Env) (s : State) (sid : Nat) (ts : List Nat) (h : HEnv)
    (fs : List SFrame) (hfr : s.frames = .fork sid ts h :: fs) :
    StateT.run (ExceptT.run (step env)) s = StateT.run (ExceptT.run (forkStep env)) s := by
  conv => lhs; unfold step
  simp only [run_bind, run_get, hfr]

/-- A step of a task that waits at its `fork` mark, with a branch task that is not done
(stage FK): no UB. The task blocks on the scope of the `fork` (`waitedState`), or it aborts
(a cancel), or an interrupt fires (a late timeout or a scope failure). -/
theorem fork_wait_step (env : Env) (tys : Tys) (B : BodyId → Prop)
    (ann : BodyId → CellAnn × CellAnn) (hP : ProgFrag env tys B ann) (s : State)
    (hT : ForkTop env tys B ann s) (hnf : NoFresh s) (hks : s.kept.size ≤ s.heap.size)
    (sid : Nat) (ts : List Nat) (h : HEnv) (fs : List SFrame)
    (hfr : s.frames = .fork sid ts h :: fs) (hnd : ¬ TsDone s ts)
    (t : Weft.Sem.Task) (ht : s.tasks[s.cur]? = some t) (hca : t.cancel = true → AllAbort env tys B)
    (hso : ScopesOk env tys B s) (hO : Others s) (hty : env.tys = tys) :
    Safe (step env) s fun _ s' => s' = waitedState s sid ∨
      ((((UnwF env s' ∧ AllAbort env tys B) ∧ Still s s') ∧ OthersStep s s') ∧ ParKeepAll s s') ∨
      ((((UnwT env tys B s' ∨ UnwTH env tys B ann s') ∧ StillD s s') ∧ OthersStep s s') ∧
        ParKeepAll s s') := by
  have hac := forkTop_allCode hT
  unfold Safe
  rw [run_step_fork env s sid ts h fs hfr]
  unfold forkStep
  simp only [run_bind, run_get, hfr, List.head?_cons, run_allM_isDone, ts_isDone_false hnd,
    Bool.false_eq_true, ↓reduceIte]
  cases hcn : t.cancel
  · have hci := safe_checkInterruptF s t ht hcn hac
    unfold Safe at hci
    revert hci
    generalize StateT.run (ExceptT.run checkInterrupt) s = r
    rcases r with ⟨e | b, s1⟩
    · cases e <;> simp
    rintro (⟨rfl, rfl, -⟩ | ⟨rfl, hL⟩)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      unfold block setTask
      simp only [run_bind, run_get, run_modify, run_pure]
      exact .inl rfl
    · simp only [↓reduceIte, run_pure]
      exact .inr (.inr ⟨fork_late hP hT hnf hO hks hty hso hL, parKeepAll_intFire hL⟩)
  · simp only [run_checkInterrupt_cancel s t ht hcn hac, ↓reduceIte, run_pure]
    exact .inr (.inl ⟨fork_abort hP (hca hcn) hT hnf hO hks .cancelled,
      parKeepAll_aborted hac.noU .cancelled⟩)

/-- The run of the `fork` mark when each task is done and the scope has a failure that the
task did not see (stage FK): the results of the tasks go in the state `forkFailState`. -/
theorem run_forkStep_fail (env : Env) (s : State) (sid : Nat) (ts : List Nat) (g : Frame)
    (fs : List SFrame) (hfr : s.frames = .fork sid ts g.henv :: .code g :: fs) (hd : TsDone s ts)
    (sc : ScopeRec) (hsc : s.scopes[sid]? = some sc) (m : String) (hfm : sc.failure = some m)
    (hpr : sc.propagated = false) :
    StateT.run (ExceptT.run (forkStep env)) s =
      StateT.run (ExceptT.run ((doneResults env ts >>= addToUnwind []) >>= fun _ => pure ()))
        (forkFailState s sid sc m g fs) := by
  unfold forkStep
  simp only [run_bind, run_get, hfr, List.head?_cons, run_allM_isDone, ts_isDone hd, ↓reduceIte,
    run_pop s _ _ hfr]
  simp only [hsc, hpr, hfm, Bool.not_false, ↓reduceIte, run_modify, run_bind]
  unfold failAfterResults push
  simp only [run_bind, run_modify, run_pure, forkFailState, hfm]

end Weft.Safety
