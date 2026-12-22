/-
The return of an `on abort` function (Track M, M10 stage U5f.3).

The unwinder runs the `on abort` function of a value as a code frame on top of the
unwinding (`Chain` case `.unwind`, `OnAbBase`). Its body is a leaf (`LeafB`): the frame
comes to its `Return` with no other frame above the unwinding. The `Return` drops the
own cells of the frame, and the unwinding drops the result, which has a flat shape (no
change of state). Then the unwinding goes on: its invariant (`UnwF`, `UnwT`, `UnwD` or
`UnwTH`, by the kind of the unwinding) holds (`stack_onab_ret`).
-/
import Weft.Safety.Root

namespace Weft.Safety

open Weft.Sem Weft.IR

/-- The `Return` of a code frame on an unwinding: the result goes to the unwinding,
which drops it. A flat result drops with no change of state. -/
theorem run_onab_return (env : Env) (cb : Body) (s : State) (f : Frame) (W : List SFrame)
    (ab : List Val) (af : After) (p : Bool) (k : List Nat) (rest : List SFrame) (a : Addr)
    (v : Val) (hfr : s.frames = .code f :: .unwind W ab af p k :: rest)
    (hb : env.prog.bodies[f.body]? = some cb)
    (hret : f.cells[cb.ret]? = some (some a)) (hv : s.heap[a]? = some (some v))
    (hown : OwnInv (storeCell s a .moved))
    (hcl : ∀ x ∈ ownList (storeCell s a .moved) cb f, IsCell (storeCell s a .moved) x)
    (hnd : (ownList (storeCell s a .moved) cb f).Nodup)
    (hnt : NoTaskIn (storeCell s a .moved) (ownList (storeCell s a .moved) cb f))
    (hfl : Flat v) :
    StateT.run (ExceptT.run (execTerm env cb .Return)) s =
      (.ok (), popState (storeCell s a .moved) cb f (.unwind W ab af p k :: rest)) := by
  let s1 := storeCell s a .moved
  have e0 : StateT.run (ExceptT.run (execTerm env cb .Return)) s =
      StateT.run (ExceptT.run (deliver env v))
        (popState s1 cb f (.unwind W ab af p k :: rest)) := by
    show StateT.run (ExceptT.run (top >>= fun f => match f.cells[cb.ret]? with
      | some (some a) => load ⟨a, []⟩ >>= fun v => store ⟨a, []⟩ .moved >>= fun _ =>
          endFrame env f >>= fun _ => pop >>= fun _ => deliver env v
      | _ => ub "the result has no cell")) s = _
    simp only [run_bind, run_top s f ⟨_, hfr⟩, hret, run_load s a v hv, run_store_cell s a v _ hv,
      run_endFrame env _ f cb hb hown hcl hnd hnt]
    rw [run_pop _ (.code f) (.unwind W ab af p k :: rest) (by rw [frames_endState]; exact hfr)]
    rfl
  rw [e0]
  unfold deliver
  rw [deepFuel_succ]
  unfold deliver.go
  simp only [run_bind, run_get]
  show StateT.run (ExceptT.run (dropVal v)) _ = _
  exact run_dropVal_flat v _ hfl

/-- Each cell of a frame of `W ++ unwList rest` is a cell of a frame of the unwinding
`.unwind W ..` on `rest`. -/
theorem framesUS_cell_unw {env : Env} {s : State} {W rest : List SFrame} {ab : List Val}
    {af : After} {p : Bool} {k : List Nat} (hU : FramesUS env s (W ++ unwList rest)) :
    ∀ w ∈ W ++ unwList rest, ∀ (l : LocalId) (a : Addr), w.cellOf l = some a →
      ∃ w' ∈ SFrame.unwind W ab af p k :: rest, ∃ l' : LocalId, w'.cellOf l' = some a := by
  intro w hw l a ha
  rcases hU.each w hw with ⟨f, rfl, -⟩ | hm
  · rcases List.mem_append.mp hw with hw' | hw'
    · obtain ⟨l', hl'⟩ := cellOf_unwind_of_mem (ab := ab) (af := af) (p := p) (k := k) hw' ha
      exact ⟨_, List.mem_cons_self .., l', hl'⟩
    · obtain ⟨w', hw'', l', hl'⟩ := cellOf_unwList hw' ha
      exact ⟨w', List.mem_cons_of_mem _ hw'', l', hl'⟩
  · rcases hm with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl, _⟩ | ⟨_, _, rfl⟩ <;> simp [SFrame.cellOf] at ha

/-- The `Return` of the frame of an `on abort` function (U5f.3): no UB, and the unwinding
below it goes on with its invariant. -/
theorem stack_onab_ret (env : Env) (tys : Tys) (B : BodyId → Prop)
    (ann : BodyId → CellAnn × CellAnn) (hP : ProgFrag env tys B ann) (s : State)
    (h0 : StackInv0 env tys B ann s) (hnf : NoFresh s) (hO : Others s)
    (hor : AtOnAbRet env s) :
    Safe (step env) s fun _ s' =>
      (((UnwF env s' ∧ AllAbort env tys B) ∨ UnwD env tys B ann s' ∨ UnwT env tys B s' ∨
        UnwTH env tys B ann s') ∧ Still s s') ∧ OthersStep s s' := by
  obtain ⟨f, ws, bd, hfr, hB, hb, hat, -, hc, hd, -, -, -, -⟩ := h0
  obtain ⟨f', W, ab, af, p, k, rest, bd', blk, hfr', hb', hblk, hst, hkR⟩ := hor
  rw [hfr] at hfr'
  obtain ⟨e1, rfl⟩ := List.cons.inj hfr'
  injection e1 with e1
  subst e1
  rw [hb] at hb'; cases hb'
  obtain ⟨hbase, hkind⟩ := chain_unwind hc
  obtain ⟨-, habv, rfl, rfl, -, hUS, -, hbf0, hlf⟩ := hbase
  have htys := hat.tyEq
  obtain ⟨-, -, ⟨blk', c0, i0, hblk', hc0, hi0, -, -, hinv⟩, -⟩ := hat
  rw [hblk] at hblk'; cases hblk'
  rw [hst] at hinv
  have hfrag := (frag_unique hP f.body bd hB hb).1
  have hlt : f.block < bd.blocks.size := lt_of_getElem? hblk
  have hbe : bd.blocks[f.block] = blk := by
    rw [Array.getElem?_eq_getElem hlt] at hblk; exact Option.some.inj hblk
  -- The result of the frame has a value of a flat shape.
  obtain ⟨-, hrd, -⟩ := (hbe ▸ hfrag.init.2.2 f.block hlt) i0 hi0
  rw [initBlockOpsE, readsOk_append, run_envOps, ← stmtsInit_all, hkR] at hrd
  have hre : envOps bd (TermKind.initOps bd.ret .Return) = [.use bd.ret] := by
    simp [envOps, TermKind.initOps, hfrag.ret]
  rw [hre] at hrd
  have hret : (i0.run (stmtsInit blk blk.stmts.size)).has bd.ret = true := by
    simp only [Bool.and_eq_true] at hrd
    exact readsOk_uses _ [.use bd.ret] (fun o ho => by simp at ho; exact ⟨_, ho⟩) hrd.2 bd.ret
      (by simp)
  obtain ⟨kv, hkcb⟩ := Option.isSome_iff_exists.mp (hlf bd hb).1
  rw [htys] at hkcb
  obtain ⟨a, v, k', ha, hv, hkr, hvk⟩ := hinv.init _ hret (refKindOf_of_kind hkcb)
    (vecOf_of_kind hkcb) (vrefOf_of_kind hkcb) (ownOf_of_kind hkcb) (fnOf_of_kind hkcb)
    (kontOf_of_kind hkcb) (scpOf_of_kind hkcb) (tskOf_of_kind hkcb)
  rw [hkcb] at hkr; cases hkr
  have hfl : Flat v := flat_of_valOk hvk (kindOf_depth hkcb)
  -- The own cells of the frame are no cells of the frames below it or of other tasks.
  let ws := SFrame.unwind W ab af true [] :: rest
  have hdf : ∀ w ∈ ws, Disj (.code f) w := (List.pairwise_cons.mp (hfr ▸ hd)).1
  have hsubm : ∀ w ∈ ws, w ∈ s.frames := fun w hw => by
    rw [hfr]; exact List.mem_cons_of_mem _ hw
  have hnfR : ∀ (w : SFrame), w ∈ ws ++ taskFrames s → ∀ (l' : LocalId) (x : Addr),
      w.cellOf l' = some x → x ∉ ownList (storeCell s a .moved) bd f ∧ x ≠ a := by
    intro w hw l' x hx
    rcases List.mem_append.mp hw with hw | hw
    · refine ⟨fun hm => ?_, fun he' => ?_⟩
      · obtain ⟨j, hjf, hj⟩ := mem_ownList_fg hm
        exact hdf w hw j l' x (ownCell_code (hinv.notLent (upvarL_of_foreign hjf)) hj) hx
      · subst he'; exact hdf w hw bd.ret l' x (ownCell_code (hinv.notLent hfrag.uret) ha) hx
    refine ⟨fun hm => ?_, fun he' => ?_⟩
    · obtain ⟨j, hj⟩ := mem_ownList hm
      exact hO.not_frame hw hx (by rw [hfr]; exact List.mem_cons_self ..) j
        ((cellOf_code f j x).mpr hj)
    · subst he'
      exact hO.not_frame hw hx (by rw [hfr]; exact List.mem_cons_self ..) bd.ret
        ((cellOf_code f _ x).mpr ha)
  have hax : a < s.heap.size := addr_lt hinv ha
  have hca : IsCell s a := isCell_top hinv.top ha
  have ht1 : TopIs (storeCell s a .moved) f := topIs_storeCell s f a .moved hinv.top
  have hown1 : OwnInv (storeCell s a .moved) := own_store_flat hinv.own hca hax flat_moved
  have hcl1 : ∀ x ∈ ownList (storeCell s a .moved) bd f, IsCell (storeCell s a .moved) x :=
    fun x hx => by obtain ⟨j, hj⟩ := mem_ownList hx; exact isCell_top ht1 hj
  have hnd1 : (ownList (storeCell s a .moved) bd f).Nodup := ownList_nodup hinv.distinct
  have hcb : ∀ x, IsCell (storeCell s a .moved) x → ∀ y ∈ ownList (storeCell s a .moved) bd f,
      x ∉ bufsAt (storeCell s a .moved).heap y :=
    fun x hx y hy hm => (hown1.out y x (hcl1 y hy) hm).1 hx
  have hcsR : ∀ w ∈ ws ++ taskFrames s, ∀ (l' : LocalId) (x : Addr),
      w.cellOf l' = some x → IsCell (storeCell s a .moved) x := by
    intro w hw l' x hx
    rcases List.mem_append.mp hw with hw | hw
    · exact .inl ⟨w, hsubm w hw, l', hx⟩
    · exact .inr ⟨w, List.mem_append_right _ hw, l', hx⟩
  have hnc : contFrames s = [] := hnf.frames
  -- The state after the step.
  let P := popState (storeCell s a .moved) bd f ws
  have hPh : ∀ x : Addr, x ∉ ownList (storeCell s a .moved) bd f → x ≠ a →
      (∀ y ∈ ownList (storeCell s a .moved) bd f, x ∉ bufsAt (storeCell s a .moved).heap y) →
      P.heap[x]? = s.heap[x]? := by
    intro x hx hxa hxb
    show (endState (storeCell s a .moved) (ownList (storeCell s a .moved) bd f)).heap[x]? = _
    rw [heap_endState _ _ _ hx hxb]
    have hne : ¬ a = x := fun h => hxa h.symm
    simp only [storeCell, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds, hne,
      ↓reduceIte]
  have hPw : ∀ w ∈ ws ++ taskFrames s, ∀ (l' : LocalId) (x : Addr), w.cellOf l' = some x →
      P.heap[x]? = s.heap[x]? := fun w hw l' x hx =>
    hPh x (hnfR w hw l' x hx).1 (hnfR w hw l' x hx).2 (hcb x (hcsR w hw l' x hx))
  have hPk : P.kept = s.kept := by
    show (endState (storeCell s a .moved) (ownList (storeCell s a .moved) bd f)).kept = _
    rw [kept_endState]; rfl
  have hPc : P.capture = s.capture := by
    show (endState (storeCell s a .moved) (ownList (storeCell s a .moved) bd f)).capture = _
    rw [capture_endState]; rfl
  have hPs : P.heap.size = s.heap.size := by
    show (endState (storeCell s a .moved) (ownList (storeCell s a .moved) bd f)).heap.size = _
    rw [size_endState, storeCell_size]
  have hPf : P.frames = ws := rfl
  have hPl : P.lins = s.lins := by
    show (endState (storeCell s a .moved) (ownList (storeCell s a .moved) bd f)).lins = _
    rw [lins_endState]; rfl
  have hPct : P.conts = s.conts := by
    show (endState (storeCell s a .moved) (ownList (storeCell s a .moved) bd f)).conts = _
    rw [endState_eq]; rfl
  have hPn : P.nextId = s.nextId := by
    show (endState (storeCell s a .moved) (ownList (storeCell s a .moved) bd f)).nextId = _
    rw [endState_eq]; rfl
  have hPx : P.expired = s.expired := by
    show (endState (storeCell s a .moved) (ownList (storeCell s a .moved) bd f)).expired = _
    rw [endState_eq]; rfl
  have hPz : s.sims.size ≤ P.sims.size := Nat.le_of_eq (by
    show _ = (endState (storeCell s a .moved) (ownList (storeCell s a .moved) bd f)).sims.size
    rw [endState_eq]; rfl)
  have hPsc : ScopesKeep s P :=
    ScopesKeep.of_eq (by show (endState _ _).scopes = _; rw [endState_eq]; rfl)
      (by show (endState _ _).cur = _; rw [endState_eq]; rfl)
      (.of_eq (by show (endState _ _).tasks = _; rw [endState_eq]; rfl))
  have hPr : RootOf P = RootOf s := by
    show RootOf (endState _ _) = _; unfold RootOf; rw [endState_eq]; rfl
  have htP : taskFrames P = taskFrames s := by
    show taskFrames (endState (storeCell s a .moved) (ownList (storeCell s a .moved) bd f)) = _
    rw [taskFrames_endState, taskFrames_storeCell]
  have hncP : contFrames P = [] := by
    unfold contFrames at hnc ⊢; rw [hPct]; exact hnc
  have frR : ∀ x, IsCell P x →
      ∃ w ∈ ws ++ taskFrames s, ∃ l' : LocalId, w.cellOf l' = some x := by
    intro x hx
    have h := hx.frT hncP
    rwa [hPf, htP] at h
  -- The pop frees only own cells of the frame: the buffers of the other cells stay.
  have hownP : OwnInv P := by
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
  -- The capture cells keep their values.
  have hcapa : s.capture.getD a false = false := hinv.own.capC a hca
  have hkc : ∀ x : Addr, s.capture.getD x false = true →
      Keeps s P x ∧ P.capture.getD x false = true := by
    intro x hx
    refine ⟨keeps_of_eq (hPh x (fun hm => ?_) (fun e => ?_) fun y hy hm => ?_), by rw [hPc]; exact hx⟩
    · have h2 : (storeCell s a .moved).capture.getD x false = false := hown1.capC x (hcl1 x hm)
      rw [show (storeCell s a .moved).capture = s.capture from rfl] at h2
      rw [h2] at hx; cases hx
    · subst e; rw [hcapa] at hx; cases hx
    · have h2 : (storeCell s a .moved).capture.getD x false = false :=
        hown1.capB y x (hcl1 y hy) hm
      rw [show (storeCell s a .moved).capture = s.capture from rfl] at h2
      rw [h2] at hx; cases hx
  have hks : P.kept.size ≤ P.heap.size := by rw [hPk, hPs]; exact hinv.ksz
  -- The frames of the unwinding and below it.
  have hcu := framesUS_cell_unw (ab := ab) (af := af) (p := true) (k := []) hUS
  have hFU : FramesU env P (W ++ unwList rest) := by
    refine ⟨own_subC hownP rfl rfl rfl (fun x ⟨w, hw, l', hl'⟩ => by
        obtain ⟨w', hw', l'', hl''⟩ := hcu w hw l' x hl'
        exact .inl ⟨w', hw', l'', hl''⟩) (linsUp_of_eq rfl) (contsSame_of_eq rfl),
      hUS.disj, fun w hw => ?_, noFresh_congr hnf hPct, ?_, ?_⟩
    · rcases hUS.each w hw with ⟨g', rfl, hU⟩ | hm
      · refine .inl ⟨g', rfl, frameU_keep hU (fun l' x hx => keeps_of_eq ?_)
          (fun _ _ _ => linKeepAt_of_eq hPl)⟩
        obtain ⟨w', hw', l'', hl''⟩ := hcu _ hw l' x ((cellOf_code g' l' x).mpr hx)
        exact hPw w' (List.mem_append_left _ hw') l'' x hl''
      · exact .inr (hm.keepSz (by first | (apply linsUp_of_eq; rw [hPct]; done) | (apply linsUp_of_eq; rw [hPct]; rfl) | (rw [hPct]; exact Nat.le_refl _)))
    · have hOP : Others P := by
        refine hO.step (fun w hw l' x hx => .inl ⟨w, ?_, l', hx⟩) htP (Nat.le_of_eq hPs.symm)
        rw [hncP, List.append_nil] at hw
        rw [hnc, List.append_nil]; exact hsubm w hw
      exact hOP.virt (W := P.frames) (fun w hw l' x hx => hcu w hw l' x hx) rfl rfl
        (Nat.le_refl _)
    · exact hUS.lentIn
  -- The facts for the other tasks.
  have hOS : OthersStep s P := by
    refine ⟨fun w hw l' x hx => ⟨keeps_of_eq (hPw w (List.mem_append_right _ hw) l' x hx),
      by rw [hPk], linKeepAt_of_eq hPl⟩, fun w hw l' x hx => ?_,
      ⟨hkc, by rw [hPct]; exact Nat.le_refl _, by rw [hPn]; exact Nat.le_refl _,
        fun j hj => hj.keep (contsSame_of_eq hPct htP), hPsc, hPz⟩, ?_⟩
    · rw [hncP, List.append_nil] at hw
      exact .inl ⟨w, by rw [hnc, List.append_nil]; exact hsubm w hw, l', hx⟩
    · refine markFrom_flat (fun w hw => .inr (.inr ?_)) (fun x hx => .inl (by rw [hPx]; exact hx))
      rw [hncP, List.append_nil] at hw
      rw [hnc, List.append_nil]
      rcases mem_flatU.mp hw with hw | ⟨fs1, ds, a1, p1, xs1, hu, hm⟩
      · exact mem_flatU.mpr (.inl (hsubm w hw))
      · exact mem_flatU.mpr (.inr ⟨fs1, ds, a1, p1, xs1, hsubm _ hu, hm⟩)
  have hstill : Still s P := by
    show Still s { endState (storeCell s a .moved) (ownList (storeCell s a .moved) bd f) with
      frames := ws }
    rw [Still, endState_eq]
    exact ⟨rfl, rfl⟩
  -- The step.
  unfold Safe
  rw [run_step_code env s f _ bd blk hfr hb hblk]
  simp only [show ¬ f.stmt < blk.stmts.size by omega, ↓reduceDIte, hkR]
  rw [run_onab_return env bd s f W ab af true [] rest a v hfr hb ha hv hown1 hcl1 hnd1
    (ownList_noTask hinv a hax ha (hfrag.noTskAtRet hblk hc0 hkR)) hfl]
  show (((UnwF env P ∧ AllAbort env tys B) ∨ UnwD env tys B ann P ∨ UnwT env tys B P ∨
    UnwTH env tys B ann P) ∧ Still s P) ∧ OthersStep s P
  refine ⟨⟨?_, hstill⟩, hOS⟩
  have hfin : ∀ (af' : After) (rest' : List SFrame), UnwInvR env af' rest' P →
      (∀ w ∈ rest', w ∈ ws) → BotFits rest' →
      (UnwKindL env tys B af' rest' ∨ ∃ g fs, rest' = .code g :: fs ∧
        UnwKindH env tys B ann s af' g fs ∧ Chain env tys B ann s g.body g.henv fs) →
      ((UnwF env P ∧ AllAbort env tys B) ∨ UnwD env tys B ann P ∨ UnwT env tys B P ∨
        UnwTH env tys B ann P) := by
    intro af' rest' hU0 hsubR hbf hk
    rcases hk with (⟨r, rfl, rfl, haa⟩ | ⟨h, rfl, htm, hfh, hne⟩) |
      ⟨g, fs, rfl, ⟨b, hW, hty, hdl⟩, hcg⟩
    · exact .inl ⟨⟨r, hU0, hks⟩, haa⟩
    · exact .inr (.inr (.inl ⟨h, rest', hU0, hks, htm, hfh, hne, hbf⟩))
    -- The frame `g` waits below the unwinding: it keeps its invariant.
    have hgw : ∀ w ∈ (SFrame.code g :: fs), w ∈ ws := hsubR
    have hh : ∀ w ∈ (SFrame.code g :: fs), ∀ (l' : LocalId) (x : Addr), w.cellOf l' = some x →
        Keeps s P x ∧ P.kept.getD x false = s.kept.getD x false := fun w hw l' x hx =>
      ⟨keeps_of_eq (hPw w (List.mem_append_left _ (hgw w hw)) l' x hx), by rw [hPk]⟩
    have hsub : ∀ w ∈ (SFrame.code g :: fs), w ∈ P.frames ∨ w ∈ contFrames P :=
      fun w hw => .inl (hgw w hw)
    have hct : s.conts.size ≤ P.conts.size := by rw [hPct]; exact Nat.le_refl _
    have hW' : Waits env tys B ann P g fs b :=
      waits_keep g fs _ hW hh hkc hks hownP hsub (fun _ _ _ _ _ => linKeepAt_of_eq hPl) hct hPsc
    have hC' : Chain env tys B ann P g.body g.henv fs :=
      chain_keep fs g.body g.henv hcg (fun w hw => hh w (List.mem_cons_of_mem _ hw)) hkc hks
        hownP (fun w hw => hsub w (List.mem_cons_of_mem _ hw))
        (fun _ _ _ _ _ => linKeepAt_of_eq hPl) hct (by first | (apply linsUp_of_eq; rw [hPn]; done) | (apply linsUp_of_eq; rw [hPn]; rfl) | (rw [hPn]; exact Nat.le_refl _))
        (fun j hj => hj.keep (contsSame_of_eq hPct htP)) hPsc (fun h => h.of_eq hPr)
    rcases hdl with ⟨v', bdg, l, n, kk, rfl, hid, hbg, hpg, hkl, hvk'⟩ |
      ⟨rfl, hatg, htm⟩
    · exact .inr (.inl ⟨v', g, fs, b, bdg, l, n, kk, hU0, hW', hC',
        fun q hq => by rw [hPn]; exact hid q hq, hks, hbg, hpg, hkl, hvk', hty⟩)
    · exact .inr (.inr (.inr ⟨g, fs, b, hU0, hW', hatg, hC', hks, htm, hty⟩))
  rcases hkind with ⟨hnu, hk⟩ | ⟨g, fs, rfl, rfl, rfl, hCg, ⟨fs0, af0, rest0, rfl, hnu0⟩, hC0⟩
  · rw [unwList_of_noU hnu] at hFU
    exact hfin af rest (unwInvR_one hPf habv (.inl rfl) hFU)
      (fun w hw => List.mem_cons_of_mem _ hw) hbf0 hk
  -- An `on abort` function of a value of `UnwindValue` (U5f.4): the inner unwinding on the
  -- frame `g` in chain mode, on the outer unwinding.
  have hFU3 : FramesU env P (.code g :: (fs0 ++ rest0)) := by
    simpa [unwList_cons_code, unwList_cons_unwind, unwList_of_noU hnu0] using hFU
  obtain ⟨⟨-, -, -, -, -, -, -, hbf1, -⟩, hk0⟩ := chain_unwind hC0
  rcases hk0 with ⟨-, hk0⟩ | ⟨g', fs', rfl, -, -, -, ⟨fs1, af1, rest1, rfl, -⟩, -⟩
  · exact hfin af0 rest0 (unwInvR_three hPf habv hCg hFU3)
      (fun w hw => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw))) hbf1 hk0
  · exact absurd (hnu0 _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))) (by simp [isUnwind])

/-- The frames `W` of an unwinding, with the frames `rest` below it, have no cell in common
as a list with the unwinding frame in place of `W`: the code frames inside it have no
lent cell (U5f.4c). -/
theorem pairwise_unwind {env : Env} {s : State} {W rest : List SFrame}
    (hU : FramesU env s (W ++ rest)) (ab : List Val) (af : After) (p : Bool) (k : List Nat) :
    List.Pairwise Disj (.unwind W ab af p k :: rest) := by
  obtain ⟨-, hpr, hWr⟩ := List.pairwise_append.mp hU.disj
  refine List.pairwise_cons.mpr ⟨fun y hy l₁ l₂ a h₁ h₂ => ?_, hpr⟩
  obtain ⟨w, hw, l', hl'⟩ := cellOf_unwind_mem
    (show (SFrame.unwind W ab af p k).cellOf l₁ = some a from h₁)
  rcases hU.each w (List.mem_append_left _ hw) with ⟨g, rfl, hg⟩ | hm
  · have hnl : l' ∉ g.lent := by rw [hg.lent_nil]; simp
    exact hWr _ hw y hy l' l₂ a (ownCell_code hnl ((cellOf_code g l' a).mp hl')) h₂
  · rcases hm with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl, _⟩ | ⟨_, _, rfl⟩ <;> cases hl'

/-! ## The frame of an `on abort` function (U5f.4c) -/

/-- A step of an unwinding with the abort list `v :: more` and no child task runs the
`on abort` function of `v`: its frame goes on the unwinding with the list `more`. -/
theorem run_onab_push (env : Env) (s : State) (W : List SFrame) (a : AdtId) (fs : List Val)
    (n : Nat) (more : List Val) (after : After) (rest : List SFrame) (ob : BodyId) (cb : Body)
    (hfr : s.frames = .unwind W (.strct a fs (some n) :: more) after true [] :: rest)
    (hob : onAbFnOf env a = some ob) (he : EntryOk env ob cb)
    (hlen : (parsOf cb).length = 1) :
    StateT.run (ExceptT.run (step env)) s =
      (.ok (), pushState ob cb [] [.strct a fs none]
        { s with frames := .unwind W more after true [] :: rest }) := by
  have e0 : StateT.run (ExceptT.run (step env)) s =
      StateT.run (ExceptT.run (unwindStep env)) s := by
    unfold step; simp only [run_bind, run_get, hfr]
  rw [e0]
  unfold unwindStep
  simp only [run_bind, run_get, hfr, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [run_filterM_nil]
  simp only [List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte, run_bind,
    run_modify]
  unfold runOnAbort
  have hf : (((env.tys.adts[a]?.bind (·.on_abort)).bind fun n =>
      env.prog.fns.toList.find? (fun d => d.name == n && d.body.isSome)).bind (·.body)) =
      some ob := hob
  simp only [hf]
  rw [run_bind, run_mkFrame' env ob cb [.strct a fs none] [] #[] _ he hlen]
  unfold pushCode push enterBlock enterAt
  simp only [run_bind, run_modify]
  rw [run_top _ (entryFrame ob cb [] _) ⟨_, rfl⟩]
  dsimp only
  rw [find_region_none env (entryFrame ob cb [] _) _ he.reg]
  simp only [run_pure]
  rw [run_setTop _ (entryFrame ob cb [] _) _ ⟨_, rfl⟩]
  rfl

/-- A step of an unwinding with the abort list `v :: more` and no child task: the frame of
the `on abort` function of `v` goes on top, with the argument `v` with no linear id, and the
stack has the invariant `StackInv0` (U5f.4c). `hC` gives the chain below the new frame for
each body of `B` that is a leaf, and `hd` the disjoint cells of the frames below. -/
theorem stack_onab_push (env : Env) (tys : Tys) (B : BodyId → Prop)
    (ann : BodyId → CellAnn × CellAnn) (hP : ProgFrag env tys B ann) (s : State)
    (W : List SFrame) (v : Val) (more : List Val) (after : After) (rest : List SFrame)
    (hfr : s.frames = .unwind W (v :: more) after true [] :: rest)
    (hv : AbV env v) (htys : env.tys = tys)
    (hC : ∀ ob, B ob → LeafB env ob →
      Chain env tys B ann s ob [] (.unwind W more after true [] :: rest))
    (hd : List.Pairwise Disj (.unwind W more after true [] :: rest))
    (hown : OwnInv s) (hks : s.kept.size ≤ s.heap.size) (hnf : NoFresh s) (hO : Others s) :
    Safe (step env) s fun _ s' =>
      ((StackInv0 env tys B ann s' ∧ NoFresh s') ∧ Still s s') ∧ OthersStep s s' := by
  obtain ⟨a, fs, n, ks, rfl, hfl, hvk, ob, cb, p, hob, he, hlf, hpar, hlin, hz⟩ := hv
  have hB : B ob := hP.onAb a ks ob ⟨ob, cb, p, hob, he, hlf, hpar, hlin, hz⟩ hob
  have hlen : (parsOf cb).length = 1 := by rw [hpar]; rfl
  unfold Safe
  rw [run_onab_push env s W a fs n more after rest ob cb hfr hob he hlen]
  let s1 : State := { s with frames := .unwind W more after true [] :: rest }
  let v' : Val := .strct a fs none
  let S := pushState ob cb [] [v'] s1
  let G := entryFrame ob cb [] (argCells cb [v'] s1)
  let ws : List SFrame := .unwind W more after true [] :: rest
  show ((StackInv0 env tys B ann S ∧ NoFresh S) ∧ Still s S) ∧ OthersStep s S
  have hc1 : ∀ w ∈ s1.frames, ∀ (l : LocalId) (x : Addr), w.cellOf l = some x →
      ∃ w0 ∈ s.frames, ∃ l0 : LocalId, w0.cellOf l0 = some x := by
    intro w hw l x hx
    rcases List.mem_cons.mp hw with rfl | hw
    · exact ⟨.unwind W (.strct a fs (some n) :: more) after true [],
        by rw [hfr]; exact List.mem_cons_self .., l, hx⟩
    · exact ⟨w, by rw [hfr]; exact List.mem_cons_of_mem _ hw, l, hx⟩
  have hown1 : OwnInv s1 := own_subC hown rfl rfl rfl
    (fun x ⟨w, hw, l, hl⟩ => .inl (hc1 w hw l x hl)) (linsUp_of_eq rfl) (contsSame_of_eq rfl rfl)
  have hty : ∀ x ∈ (parsOf cb).zip [v'], Flat x.2 ∧ linIdOf x.2 = none ∧ ArgK tys cb x.1 x.2 := by
    rw [hpar]
    intro x hx
    simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_singleton] at hx
    subst hx
    refine ⟨flat_strct_id hfl, rfl, .inr ⟨.lin a ks, ?_, rfl, hvk⟩⟩
    rw [← htys]; exact (linOf_own hlin).1
  obtain ⟨hG, -, hold, hnew, hlins⟩ := push_inv env tys ob cb [] [v'] s1 he hks hlen hty hown1
  have hSf : S.frames = .code G :: ws := by
    show SFrame.code G :: (allocState (argCells cb [v'] s1).2 .moved).frames = _
    simp only [allocState]
    rw [frames_argCells]
  have hcalm : Calm s S := calm_argCells cb [v'] s1
  have hlt := chain_lt ws ob (hC ob hB hlf)
  have hbelow : ∀ w ∈ ws, ∀ (l : LocalId) (x : Addr), w.cellOf l = some x →
      Keeps s S x ∧ S.kept.getD x false = s.kept.getD x false := fun w hw l x hx =>
    ⟨keeps_of_eq (hold x (hlt w hw l x hx)).1, (hold x (hlt w hw l x hx)).2.1⟩
  have hcapk : ∀ x : Addr, s.capture.getD x false = true →
      Keeps s S x ∧ S.capture.getD x false = true := fun x hca =>
    have hxl : x < s.heap.size := lt_of_capture hown hca
    ⟨keeps_of_eq (hold x hxl).1, (hold x hxl).2.2.trans hca⟩
  have hC' : Chain env tys B ann S ob [] ws :=
    chain_keep ws ob [] (hC ob hB hlf) hbelow hcapk hG.ksz hG.own
      (fun w hw => .inl (by rw [hSf]; exact List.mem_cons_of_mem _ hw))
      (fun _ _ _ _ _ => linKeepAt_of_eq hlins) (Nat.le_of_eq hcalm.conts.size.symm) hcalm.nextId
      (fun _ h => h.keep hcalm.conts) hcalm.scopesLe (fun h => h.of_eq (rootOf_of_view hcalm.1))
  have hfc := (frag_unique hP ob cb hB he.body).1
  refine ⟨⟨⟨⟨G, ws, cb, hSf, hB, he.body, ?_, rfl, hC', ?_, ?_,
    .inr (fun l c hl j hj e he' => by
      have hc := envViews_caps _ _ _ _ hl
      subst hc
      exact absurd hj (by simp)), fun q hq => by simp [G, entryFrame] at hq, rfl⟩,
    hnf.keep hcalm.conts⟩, ⟨hcalm.1, hcalm.2.1⟩⟩, ?_⟩
  · exact at_entry env tys cb _ _ S G he.body he.reg htys hfc rfl rfl he.entry
      (fun t ht => hP.envFree ob cb hB he.body _ t (.inl ht))
      (fun t ht => hP.envFree ob cb hB he.body _ t (.inr ht)) he.noUp hG
  · rw [hSf]
    refine List.pairwise_cons.mpr ⟨fun w hw l₁ l₂ x h₁ h₂ => ?_, hd⟩
    have hge := hnew l₁ x ((cellOf_code G l₁ x).mp (ownCell_cellOf h₁))
    exact absurd (hlt w hw l₂ x h₂) (Nat.not_lt.mpr hge)
  · exact views_entry (by rw [← htys]; simp [hz]) (fun j hj => absurd hj (by simp))
      (fun x hx => by simp at hx) (fun j hj => absurd hj (by simp))
  refine ⟨fun w hw l x hx => ?_, fun w hw l x hx => ?_, bgKeep_of_calm hcapk hcalm, ?_⟩
  · obtain ⟨hlt', -⟩ := hO w hw l x hx
    exact ⟨keeps_of_eq (hold x hlt').1, (hold x hlt').2.1, linKeepAt_of_eq hlins⟩
  · rw [hSf, hcalm.conts.frames] at hw
    rcases List.mem_append.mp hw with hw | hw
    · rcases List.mem_cons.mp hw with rfl | hw
      · exact .inr (hnew l x ((cellOf_code G l x).mp hx))
      · obtain ⟨w0, hw0, l0, h0⟩ := hc1 w hw l x hx
        exact .inl ⟨w0, List.mem_append_left _ hw0, l0, h0⟩
    · exact .inl ⟨w, List.mem_append_right _ hw, l, hx⟩
  · refine MarkFrom.trans (s2 := s1) (markFrom_ab (X := []) (by rw [hfr]; rfl) rfl rfl
      (fun x hx => hx)) (markFrom_sub (fun w hw => ?_) (fun x hx => .inl (by
        rw [hcalm.expired]; exact hx))) (Nat.le_refl _) hcalm.nextId
    rw [hSf, hcalm.conts.frames] at hw
    rcases List.mem_append.mp hw with hw | hw
    · rcases List.mem_cons.mp hw with rfl | hw
      · exact .inl rfl
      · exact .inr (List.mem_append_left _ hw)
    · exact .inr (List.mem_append_right _ hw)

/-- A chain on an unwinding frame from its base facts and its kind (the converse of
`chain_unwind`). -/
theorem chain_of_unwind {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} {b : BodyId} {h : HEnv} {W : List SFrame}
    {ab : List Val} {af : After} {p : Bool} {k : List Nat} {rest : List SFrame}
    (hb : OnAbBase env B s b h W ab p k rest) (hk : UnwKinds env tys B ann s b W af rest) :
    Chain env tys B ann s b h (.unwind W ab af p k :: rest) := by
  rcases hk with ⟨hnu, hk⟩ | ⟨g, fs, rfl, hW, haf, hga, hfs, hc⟩
  · rcases hk with hL | ⟨g, fs, rfl, hH, hc⟩
    · cases rest with
      | nil => exact ⟨hb, hnu, hL⟩
      | cons x r =>
        cases x with
        | code g => exact ⟨hb, .inl ⟨hnu.tail, .inl hL⟩⟩
        | _ => exact ⟨hb, hnu, hL⟩
    · exact ⟨hb, .inl ⟨hnu.tail, .inr ⟨hH, hc⟩⟩⟩
  · exact ⟨hb, .inr ⟨hW, haf, hga, hfs, hc⟩⟩

/-- A frame of an unwinding is not an unwinding. -/
theorem FramesU.noU {env : Env} {s : State} {W : List SFrame} (h : FramesU env s W) : NoU W := by
  intro w hw
  rcases h.each w hw with ⟨g, rfl, -⟩ | hm
  · rfl
  · rcases hm with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl, _⟩ | ⟨_, _, rfl⟩ <;> rfl

/-- A step of an unwinding of `UnwInvR` with an abort list that is not empty runs an
`on abort` function: no UB, and `StackInv0` after it (U5f.4c). The kind of the unwinding
gives the chain below the new frame. -/
theorem unw_onab (env : Env) (tys : Tys) (B : BodyId → Prop)
    (ann : BodyId → CellAnn × CellAnn) (hP : ProgFrag env tys B ann) (s : State)
    (after : After) (rest : List SFrame) (hU : UnwInvR env after rest s) (hab : UnwAb s)
    (htys : env.tys = tys)
    (hK : UnwKindL env tys B after rest ∨ ∃ g fs, rest = .code g :: fs ∧
      UnwKindH env tys B ann s after g fs ∧ Chain env tys B ann s g.body g.henv fs)
    (hbf : BotFits rest) (hks : s.kept.size ≤ s.heap.size) :
    Safe (step env) s fun _ s' =>
      ((StackInv0 env tys B ann s' ∧ NoFresh s') ∧ Still s s') ∧ OthersStep s s' := by
  have hown := unwInvR_own hU
  have hO := unwInvR_others hU
  obtain ⟨W', hA, hFU⟩ := hU
  obtain ⟨W, v, more, af, p0, k, r, hfr'⟩ := hab
  rcases hA with ⟨fs, ab, pre, hfr, habv, hp, rfl⟩ | ⟨g, fs, hfr, -, -⟩ |
    ⟨g, fs, ab, hfr, habv, hCg, rfl⟩
  · rw [hfr] at hfr'
    simp only [List.cons.injEq, SFrame.unwind.injEq] at hfr'
    obtain ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl⟩ := hfr'
    have hpre : pre = true := hp.resolve_right (by simp)
    subst hpre
    have hnu : NoU rest := fun w hw => hFU.noU w (List.mem_append_right _ hw)
    refine stack_onab_push env tys B ann hP s fs v more after rest hfr
      (habv v (List.mem_cons_self ..)) htys (fun ob hB hlf => chain_of_unwind
        ⟨rfl, fun x hx => habv x (List.mem_cons_of_mem _ hx), rfl, rfl, hB,
          by rw [unwList_of_noU hnu]; exact ⟨hFU.disj, hFU.each, hFU.lentIn⟩,
          LentIn.suffix fs hFU.lentIn, hbf, hlf⟩ (.inl ⟨hnu, hK⟩))
      (pairwise_unwind hFU _ _ _ _) hown hks hFU.nf hO
  · rw [hfr] at hfr'; cases hfr'
  · rw [hfr] at hfr'
    simp only [List.cons.injEq, SFrame.unwind.injEq] at hfr'
    obtain ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl⟩ := hfr'
    have hnu : NoU rest := fun w hw => hFU.noU w (List.mem_cons_of_mem _ (List.mem_append_right _ hw))
    have hF2 : FramesU env s (fs ++ rest) := framesU_tail hFU
    have hgU : FrameU env s g := by
      rcases hFU.each _ (List.mem_cons_self ..) with ⟨g', e, hg⟩ | hm
      · cases e; exact hg
      · exact hm.not_code.elim
    have hdg := (List.pairwise_cons.mp hFU.disj).1
    have hUS : FramesUS env s ([] ++ unwList (.code g :: .unwind fs [] after true [] :: rest)) := by
      simpa [unwList_cons_code, unwList_cons_unwind, unwList_of_noU hnu] using
        (⟨hFU.disj, hFU.each, hFU.lentIn⟩ : FramesUS env s (.code g :: (fs ++ rest)))
    have hLI : LentIn (.code g :: .unwind fs [] after true [] :: rest) :=
      ⟨fun g' e => (by cases e; rw [hgU.lent_nil]; simp),
        fun g' (e : SFrame.unwind fs [] after true [] = SFrame.code g') => (by cases e),
        LentIn.suffix fs hF2.lentIn⟩
    have hBF : BotFits (.code g :: .unwind fs [] after true [] :: rest) := fun b => by
      have := @lastBody_unw fs [] after true [] g.body g rest hbf
      simpa [botBody] using this
    refine stack_onab_push env tys B ann hP s [] v more (.deliver .unit)
      (.code g :: .unwind fs [] after true [] :: rest) hfr
      (habv v (List.mem_cons_self ..)) htys (fun ob hB hlf => chain_of_unwind
        ⟨rfl, fun x hx => habv x (List.mem_cons_of_mem _ hx), rfl, rfl, hB, hUS, hLI, hBF, hlf⟩
        (.inr ⟨g, _, rfl, rfl, rfl, hCg, ⟨fs, after, rest, rfl, hnu⟩, chain_of_unwind
          ⟨rfl, abVs_nil, rfl, rfl, hB,
            by rw [unwList_of_noU hnu]; exact ⟨hF2.disj, hF2.each, hF2.lentIn⟩,
            LentIn.suffix fs hF2.lentIn, hbf, hlf⟩ (.inl ⟨hnu, hK⟩)⟩))
      ?_ hown hks hFU.nf hO
    refine List.pairwise_cons.mpr ⟨fun y _ l₁ l₂ x h₁ _ => by
        simp [SFrame.ownCell] at h₁, List.pairwise_cons.mpr ⟨fun y hy l₁ l₂ x h₁ h₂ => ?_,
        pairwise_unwind hF2 _ _ _ _⟩⟩
    rcases List.mem_cons.mp hy with rfl | hy
    · obtain ⟨w, hw, l', hl'⟩ := cellOf_unwind_mem h₂
      exact hdg w (List.mem_append_left _ hw) l₁ l' x h₁ hl'
    · exact hdg y (List.mem_append_right _ hy) l₁ l₂ x h₁ h₂

end Weft.Safety
