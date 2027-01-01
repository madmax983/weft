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

/-- The unwindings below an inner unwinding of a chain (U5g.6a): the frames below it have
`UnwCtx` on the frames `rest'` of the outermost unwinding, with the kind of that
unwinding. -/
theorem chain_nest {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} (n : Nat) :
    ∀ {b : BodyId} {h : HEnv} {fs0 : List SFrame} {ab0 : List Val} {af0 : After} {p0 : Bool}
      {k0 : List Nat} {rest0 : List SFrame}, rest0.length < n →
      Chain env tys B ann s b h (.unwind fs0 ab0 af0 p0 k0 :: rest0) →
      ∃ af' rest', UnwCtx env af' rest' rest0 (unwList rest0) af0 ∧ BotFits rest' ∧
        (UnwKindL env tys B af' rest' ∨ ∃ g fs, rest' = .code g :: fs ∧
          UnwKindH env tys B ann s af' g fs ∧ Chain env tys B ann s g.body g.henv fs) := by
  induction n with
  | zero => intro _ _ _ _ _ _ _ _ hn; cases hn
  | succ n ih =>
    intro b h fs0 ab0 af0 p0 k0 rest0 hn hc
    obtain ⟨hB, hK⟩ := chain_unwind hc
    have hbf : BotFits rest0 := hB.2.2.2.2.2.2.2.1
    rcases hK with ⟨hnu, hk⟩ | ⟨g, fs, rfl, rfl, hCg, ⟨fs1, af1, rest1, rfl⟩, hc'⟩
    · exact ⟨af0, rest0, by rw [unwList_of_noU hnu]; exact .base, hbf, hk⟩
    · obtain ⟨af', rest', hY, hb', hk'⟩ := ih (by simp at hn; omega) hc'
      refine ⟨af', rest', ?_, hb', hk'⟩
      rw [unwList_cons_code, unwList_cons_unwind]
      exact .inner hCg hY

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
  · rw [hm.no_cell] at ha; cases ha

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
    (kontOf_of_kind hkcb) (scpOf_of_kind hkcb) (tskOf_of_kind hkcb) (itrOf_of_kind hkcb) (srefOf_of_kind hkcb)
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
  -- The buffers of the cells below the frame and of other tasks keep their values.
  have hPB : ∀ w ∈ ws ++ taskFrames s, ∀ (l' : LocalId) (x : Addr), w.cellOf l' = some x →
      ∀ y ∈ bufsAt s.heap x, P.heap[y]? = s.heap[y]? := by
    intro w hw l' x hx y hy
    have hxc1 := hcsR w hw l' x hx
    have hn := hnfR w hw l' x hx
    have hy1 : y ∈ bufsAt (storeCell s a .moved).heap x := by
      rw [bufsAt_store_other hinv.own hxc1 hca hn.2]; exact hy
    have hyc := (hown1.out x y hxc1 hy1).1
    exact hPh y (fun hm => hyc (hcl1 y hm)) (fun e => hyc (by rw [e]; exact isCell_top ht1 ha))
      fun z hz hm => hown1.disj x z hxc1 (hcl1 z hz) (fun e => hn.1 (e ▸ hz)) y hy1 hm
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
  have hPcur : P.cur = s.cur := by
    show (endState (storeCell s a .moved) (ownList (storeCell s a .moved) bd f)).cur = _
    rw [endState_eq]; rfl
  have hncP : contFrames P = [] := by
    rw [contFrames_of_conts hPct hPcur]; exact hnc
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
          (fun _ _ _ => linKeepAt_of_eq hPl)
          (MarksLe.of hPsc hPz).tsk⟩
        obtain ⟨w', hw', l'', hl''⟩ := hcu _ hw l' x ((cellOf_code g' l' x).mpr hx)
        exact hPw w' (List.mem_append_left _ hw') l'' x hl''
      · exact .inr (hm.keepSz (by first | (apply linsUp_of_eq; rw [hPct]; done) | (apply linsUp_of_eq; rw [hPct]; rfl) | (rw [hPct]; exact Nat.le_refl _)) (.of hPsc hPz))
    · have hOP : Others P := by
        refine hO.step (fun w hw l' x hx => .inl ⟨w, ?_, l', hx⟩) htP (Nat.le_of_eq hPs.symm)
        rw [hncP, List.append_nil] at hw
        rw [hnc, List.append_nil]; exact hsubm w hw
      exact hOP.virt (W := P.frames) (fun w hw l' x hx => hcu w hw l' x hx) rfl rfl
        (Nat.le_refl _)
    · exact hUS.lentIn
  -- The facts for the other tasks.
  have hOS : OthersStep s P := by
    refine ⟨fun w hw _ l' x hx => ⟨keeps_of_eq (hPw w (List.mem_append_right _ hw) l' x hx),
      by rw [hPk], linKeepAt_of_eq hPl,
      fun b hb => keeps_of_eq (hPB w (List.mem_append_right _ hw) l' x hx b hb)⟩, fun w hw l' x hx => ?_,
      ⟨hkc, by rw [hPct]; exact Nat.le_refl _, by rw [hPn]; exact Nat.le_refl _,
        fun j _ hj => hj.keep (contsSame_of_eq hPct htP), hPsc, hPz, templEq_of_conts hPct, KMineAll.of_eq hPct⟩, ?_⟩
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
    rcases hk with (⟨r, rfl, rfl, haa, her⟩ | ⟨m, h, rfl, htm, hfh, hne⟩) |
      ⟨g, fs, rfl, ⟨b, hW, hty, hdl⟩, hcg⟩
    · exact .inl ⟨⟨r, hU0, hks, her⟩, haa⟩
    · exact .inr (.inr (.inl ⟨m, h, rest', hU0, hks, htm, hfh, hne, hbf⟩))
    -- The frame `g` waits below the unwinding: it keeps its invariant.
    have hgw : ∀ w ∈ (SFrame.code g :: fs), w ∈ ws := hsubR
    have hobP : OthersHoldB s P := othersHoldB_of_kept hinv.own hOS.1
      (fun w hw => by rw [htP]; exact List.mem_append_left _ hw)
      fun _ hb => hb.congr (by show (endState _ _).cur = _; rw [endState_eq]; rfl)
        (by show (endState _ _).tasks = _; rw [endState_eq]; rfl)
        (.of_eq (by show (endState _ _).scopes = _; rw [endState_eq]; rfl))
    have hh : ∀ w ∈ (SFrame.code g :: fs), ∀ (l' : LocalId) (x : Addr), w.cellOf l' = some x →
        Keeps s P x ∧ P.kept.getD x false = s.kept.getD x false := fun w hw l' x hx =>
      ⟨keeps_of_eq (hPw w (List.mem_append_left _ (hgw w hw)) l' x hx), by rw [hPk]⟩
    have hsub : ∀ w ∈ (SFrame.code g :: fs), w ∈ P.frames ∨ w ∈ contFrames P :=
      fun w hw => .inl (hgw w hw)
    have hct : s.conts.size ≤ P.conts.size := by rw [hPct]; exact Nat.le_refl _
    have hkmP : KMineUp s P := KMineUp.of_eq hPct hPcur
    have hW' : WaitsK env tys B ann P g fs b :=
      waitsK_keep (hob := hobP) (hkm := hkmP) g fs _ hW hh hkc hks hownP hsub (fun _ _ _ _ _ => linKeepAt_of_eq hPl) hct hPsc
    have hC' : Chain env tys B ann P g.body g.henv fs :=
      chain_keep (hob := hobP) (hkm := hkmP) fs g.body g.henv hcg (fun w hw => hh w (List.mem_cons_of_mem _ hw)) hkc hks
        hownP (fun w hw => hsub w (List.mem_cons_of_mem _ hw))
        (fun _ _ _ _ _ => linKeepAt_of_eq hPl) hct (by first | (apply linsUp_of_eq; rw [hPn]; done) | (apply linsUp_of_eq; rw [hPn]; rfl) | (rw [hPn]; exact Nat.le_refl _))
        (fun j _ hj => hj.keep (contsSame_of_eq hPct htP)) hPsc (fun h => h.of_eq hPr)
    rcases hdl with ⟨haa, hW1, v', bdg, l, n, kk, rfl, hid, hbg, hpg, hkl, hvk'⟩ |
      ⟨⟨m, rfl⟩, hatg, htm⟩
    · have hW1' : Waits env tys B ann P g fs b :=
        waits_keep (hob := hobP) (hkm := hkmP) g fs _ hW1 hh hkc hks hownP hsub (fun _ _ _ _ _ => linKeepAt_of_eq hPl) hct hPsc
      exact .inr (.inl ⟨v', g, fs, b, bdg, l, n, kk, hU0, hW1', hC',
        fun q hq => by rw [hPn]; exact hid q hq, hks, hbg, hpg, hkl, hvk', hty, haa⟩)
    · exact .inr (.inr (.inr ⟨m, g, fs, b, hU0, hW', hatg, hC', hks, htm, hty⟩))
  rcases hkind with ⟨hnu, hk⟩ | ⟨g, fs, rfl, rfl, hCg, ⟨fs0, af0, rest0, rfl⟩, hC0⟩
  · rw [unwList_of_noU hnu] at hFU
    exact hfin af rest (unwInvR_one hPf (habv.mono (MarksLe.of hPsc hPz).tsk) (.inl rfl) hFU)
      (fun w hw => List.mem_cons_of_mem _ hw) hbf0 hk
  -- An `on abort` function of a value of `UnwindValue` (U5f.4): the inner unwinding on the
  -- frame `g` in chain mode, on the outer unwinding.
  -- The frames below the inner unwinding have `UnwCtx` on the frames of the outermost
  -- unwinding (U5g.6a).
  obtain ⟨af', rest', hY, hbf1, hk0⟩ := chain_nest _ (Nat.lt_succ_self _) hC0
  have hFU3 : FramesU env P (W ++ .code g :: (fs0 ++ unwList rest0)) := by
    simpa [unwList_cons_code, unwList_cons_unwind] using hFU
  obtain ⟨⟨Q, hQ⟩, -⟩ := hY.suffix
  exact hfin af' rest' (unwInvR_inner hPf hY (habv.mono (MarksLe.of hPsc hPz).tsk) (.inl rfl) hCg hFU3)
    (fun w hw => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (by rw [hQ]; exact List.mem_append_right _ hw)))) hbf1 hk0

/-- The frames `W` of an unwinding, with the frames `rest` below it, have no cell in common
as a list with the unwinding frame in place of `W`: the unwinding owns only the own cells
of the code frames inside it (stage UL). -/
theorem pairwise_unwind {env : Env} {s : State} {W rest : List SFrame}
    (hU : FramesU env s (W ++ rest)) (ab : List Val) (af : After) (p : Bool) (k : List Nat) :
    List.Pairwise Disj (.unwind W ab af p k :: rest) := by
  obtain ⟨-, hpr, hWr⟩ := List.pairwise_append.mp hU.disj
  refine List.pairwise_cons.mpr ⟨fun y hy l₁ l₂ a h₁ h₂ => ?_, hpr⟩
  obtain ⟨w, hw, l', hl'⟩ := ownCell_unwind_mem h₁
  exact hWr _ hw y hy l' l₂ a hl' h₂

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
  simp only [run_modify]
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
the `on abort` function of the struct `v` goes on top, with the argument `v` with no linear id, and the
stack has the invariant `StackInv0` (U5f.4c). `hC` gives the chain below the new frame for
each body of `B` that is a leaf, and `hd` the disjoint cells of the frames below. -/
theorem stack_onab_push (env : Env) (tys : Tys) (B : BodyId → Prop)
    (ann : BodyId → CellAnn × CellAnn) (hP : ProgFrag env tys B ann) (s : State)
    (W : List SFrame) (v : Val) (more : List Val) (after : After) (rest : List SFrame)
    (hfr : s.frames = .unwind W (v :: more) after true [] :: rest)
    (hv : AbV env s v) (hnt : ∀ k, v ≠ .task k) (htys : env.tys = tys)
    (hC : ∀ ob, B ob → LeafB env ob →
      Chain env tys B ann s ob [] (.unwind W more after true [] :: rest))
    (hd : List.Pairwise Disj (.unwind W more after true [] :: rest))
    (hown : OwnInv s) (hks : s.kept.size ≤ s.heap.size) (hnf : NoFresh s) (hO : Others s) :
    Safe (step env) s fun _ s' =>
      ((StackInv0 env tys B ann s' ∧ NoFresh s') ∧ Still s s') ∧ OthersStep s s' := by
  obtain ⟨a, fs, n, ks, rfl, hfl, hvk, ob, cb, p, hob, he, hlf, hpar, hlin, hz⟩ :=
    hv.resolve_right fun ⟨k, e, _⟩ => hnt k e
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
    chain_keep (hob := othersHoldB_of_hold hown hcalm.forkHeld fun y hy => (hold y hy).1)
      ws ob [] (hC ob hB hlf) hbelow hcapk hG.ksz hG.own
      (fun w hw => .inl (by rw [hSf]; exact List.mem_cons_of_mem _ hw))
      (fun _ _ _ _ _ => linKeepAt_of_eq hlins) (Nat.le_of_eq hcalm.conts.size.symm) hcalm.nextId
      (fun _ _ h => h.keep hcalm.conts) hcalm.scopesLe (fun h => h.of_eq (rootOf_of_view hcalm.1))
  have hfc := (frag_unique hP ob cb hB he.body).1
  refine ⟨⟨⟨⟨G, ws, cb, hSf, hB, he.body, ?_, rfl, hC', ?_, ?_,
    .inr (fun l c hl j hj e he' => by
      have hc := envViews_caps _ _ _ _ hl
      subst hc
      exact absurd hj (by simp)), fun q hq => by simp [G, entryFrame] at hq, rfl,
      topKont_of_ne (fun _ _ h => by simp [ws] at h) fun bd' hb' => by
        have e : env.prog.bodies[G.body]? = some cb := he.body
        rw [e] at hb'; cases hb'; exact he.kont⟩,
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
  refine ⟨fun w hw _ l x hx => ?_, fun w hw l x hx => ?_, bgKeep_of_calm hcapk hcalm, ?_⟩
  · obtain ⟨hlt', -⟩ := hO w hw l x hx
    exact ⟨keeps_of_eq (hold x hlt').1, (hold x hlt').2.1, linKeepAt_of_eq hlins, fun b hb =>
      keeps_of_eq (hold b (hown.out x b (.inr ⟨w, List.mem_append_right _ hw, l, hx⟩) hb).2.1).1⟩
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
  rcases hk with ⟨hnu, hk⟩ | ⟨g, fs, rfl, haf, hga, hfs, hc⟩
  · rcases hk with hL | ⟨g, fs, rfl, hH, hc⟩
    · cases rest with
      | nil => exact ⟨hb, hnu, hL⟩
      | cons x r =>
        cases x with
        | code g => exact ⟨hb, .inl ⟨hnu.tail, .inl hL⟩⟩
        | _ => exact ⟨hb, hnu, hL⟩
    · exact ⟨hb, .inl ⟨hnu.tail, .inr ⟨hH, hc⟩⟩⟩
  · exact ⟨hb, .inr ⟨haf, hga, hfs, hc⟩⟩

/-- A frame of an unwinding is not an unwinding. -/
theorem FramesU.noU {env : Env} {s : State} {W : List SFrame} (h : FramesU env s W) : NoU W := by
  intro w hw
  rcases h.each w hw with ⟨g, rfl, -⟩ | hm
  · rfl
  · exact hm.noU

/-- `FramesUS` of a suffix. -/
theorem FramesUS.suffix {env : Env} {s : State} (A : List SFrame) {X : List SFrame}
    (h : FramesUS env s (A ++ X)) : FramesUS env s X :=
  ⟨(List.pairwise_append.mp h.disj).2.1, fun w hw => h.each w (List.mem_append_right _ hw),
    LentIn.suffix A h.lentIn⟩

/-- The frames of `UnwCtx` with their unwindings in place of them are the frames `R`. -/
theorem UnwCtx.unwList {env : Env} {after af : After} {rest Y R : List SFrame}
    (h : UnwCtx env after rest Y R af) (hnu : NoU rest) : _root_.Weft.Safety.unwList Y = R := by
  induction h with
  | base => exact unwList_of_noU hnu
  | @inner g fs Y R af _ _ ih =>
    rw [unwList_cons_code, unwList_cons_unwind, ih]

/-- The frames of `UnwCtx` have no cell in common when the frames `R` have none (U5g.6a). -/
theorem UnwCtx.disj {env : Env} {after af : After} {rest Y R : List SFrame}
    (h : UnwCtx env after rest Y R af) (hR : List.Pairwise Disj R) :
    List.Pairwise Disj Y := by
  induction h with
  | base => exact hR
  | @inner g fs Y R af _ hY ih =>
    obtain ⟨hg, hfR⟩ := List.pairwise_cons.mp hR
    obtain ⟨-, hR2, hfsR⟩ := List.pairwise_append.mp hfR
    refine List.pairwise_cons.mpr ⟨fun y hy l₁ l₂ a h₁ h₂ => ?_,
      List.pairwise_cons.mpr ⟨fun y hy l₁ l₂ a h₁ h₂ => ?_, ih hR2⟩⟩
    · rcases List.mem_cons.mp hy with rfl | hy
      · obtain ⟨w, hw, l', hl'⟩ := cellOf_unwind_mem h₂
        exact hg w (List.mem_append_left _ hw) l₁ l' a h₁ hl'
      · obtain ⟨w, hw, l', hl'⟩ := hY.cells y hy l₂ a h₂
        exact hg w (List.mem_append_right _ hw) l₁ l' a h₁ hl'
    · obtain ⟨w, hw, l'', ho⟩ := ownCell_unwind_mem h₁
      obtain ⟨w', hw', l3, hl3⟩ := hY.cells y hy l₂ a h₂
      exact hfsR w hw w' hw' l'' l3 a ho hl3

/-- A chain on an unwinding on frames of `UnwCtx` (U5g.6a): each inner unwinding is on a
frame `g` in chain mode, and the outermost one has the kind of `rest`. -/
theorem chain_of_ctx {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} {after : After} {rest : List SFrame}
    (hK : UnwKindL env tys B after rest ∨ ∃ g fs, rest = .code g :: fs ∧
      UnwKindH env tys B ann s after g fs ∧ Chain env tys B ann s g.body g.henv fs)
    (hbf : BotFits rest) (hnu : NoU rest) {Y R : List SFrame} {af : After}
    (hY : UnwCtx env after rest Y R af) :
    ∀ {b : BodyId} {W : List SFrame} {ab : List Val}, B b → LeafB env b → AbVs env s ab →
      FramesUS env s (W ++ R) → Chain env tys B ann s b [] (.unwind W ab af true [] :: Y) ∧
        LentIn Y ∧ BotFits Y := by
  induction hY with
  | base =>
    intro b W ab hB hlf hab hU
    have hLI : LentIn rest := LentIn.suffix W hU.lentIn
    refine ⟨chain_of_unwind ⟨rfl, hab, rfl, rfl, hB, by rw [unwList_of_noU hnu]; exact hU,
      hLI, hbf, hlf⟩ (.inl ⟨hnu, hK⟩), hLI, hbf⟩
  | @inner g fs Y R af hCg hY ih =>
    intro b W ab hB hlf hab hU
    have hU2 : FramesUS env s (fs ++ R) := FramesUS.suffix (W ++ [.code g]) (by simpa using hU)
    obtain ⟨hC, hLI, hBF⟩ := ih hB hlf abVs_nil hU2
    have hgU : FrameU env s g := by
      rcases hU.each (.code g) (List.mem_append_right _ (List.mem_cons_self ..)) with
        ⟨g', e, hg⟩ | hm
      · cases e; exact hg
      · exact hm.not_code.elim
    have hYR := hY.unwList hnu
    have hLI' : LentIn (.code g :: .unwind fs [] af true [] :: Y) :=
      ⟨⟨fun g' e => by
          cases e
          exact code_unw_lentIn (by rw [hYR]; exact FramesUS.suffix W hU) [] af true [],
        fun _ _ _ _ _ e => by cases e⟩,
        ⟨fun g' (e : SFrame.unwind fs [] af true [] = SFrame.code g') => (by cases e),
          fun _ _ _ _ _ e => by cases e; exact unwind_lentIn (by rw [hYR]; exact hU2)⟩, hLI⟩
    have hBF' : BotFits (.code g :: .unwind fs [] af true [] :: Y) := fun b => by
      have := @lastBody_unw fs [] af true [] g.body g Y hBF
      simpa [botBody] using this
    have hR : _root_.Weft.Safety.unwList (.code g :: .unwind fs [] af true [] :: Y) =
        .code g :: (fs ++ R) := by
      rw [unwList_cons_code, unwList_cons_unwind, hY.unwList hnu]
    refine ⟨chain_of_unwind ⟨rfl, hab, rfl, rfl, hB, by rw [hR]; exact hU, hLI', hBF', hlf⟩
      (.inr ⟨g, _, rfl, rfl, hCg, ⟨fs, af, Y, rfl⟩, hC⟩), hLI', hBF'⟩

/-- A step of an unwinding of `UnwInvR` with an abort list that is not empty runs an
`on abort` function: no UB, and `StackInv0` after it (U5f.4c). `hkw`: the next value of the
abort list is not a task handle (stage X3). The kind of the unwinding
gives the chain below the new frame. -/
theorem unw_onab (env : Env) (tys : Tys) (B : BodyId → Prop)
    (ann : BodyId → CellAnn × CellAnn) (hP : ProgFrag env tys B ann) (s : State)
    (after : After) (rest : List SFrame) (hU : UnwInvR env after rest s) (hab : UnwAb s) (hkw : NoWait s)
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
  rcases hA with ⟨fs, ab, af1, pre, Y, R, hfr, hY, habv, hp, rfl⟩ | ⟨g, fs, af1, Y, R, hfr, -, -, -⟩
  · rw [hfr] at hfr'
    simp only [List.cons.injEq, SFrame.unwind.injEq] at hfr'
    obtain ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl⟩ := hfr'
    have hpre : pre = true := hp.resolve_right (by simp)
    subst hpre
    obtain ⟨-, ⟨Q, hQ⟩⟩ := hY.suffix
    have hnu : NoU rest := fun w hw =>
      hFU.noU w (List.mem_append_right _ (by rw [hQ]; exact List.mem_append_right _ hw))
    have hUS : FramesUS env s (fs ++ R) := ⟨hFU.disj, hFU.each, hFU.lentIn⟩
    obtain ⟨-, hR2, hfsR⟩ := List.pairwise_append.mp hFU.disj
    have hd : List.Pairwise Disj (.unwind fs more af1 true [] :: Y) := by
      refine List.pairwise_cons.mpr ⟨fun y hy l₁ l₂ a h₁ h₂ => ?_, hY.disj hR2⟩
      obtain ⟨w, hw, l'', ho⟩ := ownCell_unwind_mem h₁
      obtain ⟨w', hw', l3, hl3⟩ := hY.cells y hy l₂ a h₂
      exact hfsR w hw w' hw' l'' l3 a ho hl3
    exact stack_onab_push env tys B ann hP s fs v more af1 Y hfr
      (habv v (List.mem_cons_self ..))
      (fun k e => (hkw _ _ _ _ _ hfr).2.2 k more (by rw [e])) htys (fun ob hB hlf =>
        (chain_of_ctx hK hbf hnu hY hB hlf (fun x hx => habv x (List.mem_cons_of_mem _ hx))
          hUS).1)
      hd hown hks hFU.nf hO
  · rw [hfr] at hfr'; cases hfr'

end Weft.Safety
