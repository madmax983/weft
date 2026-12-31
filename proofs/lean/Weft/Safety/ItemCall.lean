/-
The item of a task of a parallel chain (Track M, stage C2 part 2).

A call `Slice.par_item(move t)`, where `t` is a slice reference local (`srefOf`), gives a
reference to the first element of the slice. The slice is a part of a buffer of a cell of
a parent task that waits at its `fork` mark (`ForkHeld`). The destination is an item
reference local (`irefL`): after the step, it holds an element reference (`ERefAt`) into
that buffer. An empty slice gives a fault, not UB.
-/
import Weft.Safety.Push
import Weft.Safety.RefStmt

namespace Weft.Safety

open Weft.Sem Weft.IR

variable {O : Addr → Prop}

/-- `derefVal` of a reference to a cell with a slice. -/
theorem run_derefVal_slice (s : State) (c buf lo hi : Nat)
    (hc : s.heap[c]? = some (some (.slice buf lo hi))) :
    StateT.run (ExceptT.run (derefVal (.ref ⟨c, []⟩))) s = (.ok (.slice buf lo hi), s) := by
  unfold derefVal
  rw [deepFuel_succ]
  unfold derefVal.go
  simp only [run_bind, run_load_path s c _ _ [] hc rfl]
  rfl

/-- `Slice.par_item` of a slice with an element: a reference to its first element. -/
theorem run_native_item (env : Env) (dest : Place) (s : State) (c buf lo hi : Nat)
    (hc : s.heap[c]? = some (some (.slice buf lo hi))) (hlt : lo < hi) :
    StateT.run (ExceptT.run (native env "Slice.par_item" [.ref ⟨c, []⟩] dest)) s =
      (.ok (.ref ⟨buf, [lo]⟩), s) := by
  unfold native elemsOf
  simp only [run_bind, List.getD_cons_zero, run_derefVal_slice s c buf lo hi hc, run_pure,
    show ¬ hi ≤ lo from Nat.not_le.mpr hlt, ge_iff_le, ↓reduceIte]

/-- `Slice.par_item` of an empty slice is a fault, not UB. -/
theorem run_native_item_nil (env : Env) (dest : Place) (s : State) (c buf lo hi : Nat)
    (hc : s.heap[c]? = some (some (.slice buf lo hi))) (hle : hi ≤ lo) :
    ∃ m, StateT.run (ExceptT.run (native env "Slice.par_item" [.ref ⟨c, []⟩] dest)) s =
      (.error (.fault m), s) := by
  refine ⟨"internal: a task of a chain has no item", ?_⟩
  unfold native elemsOf
  simp only [run_bind, List.getD_cons_zero, run_derefVal_slice s c buf lo hi hc, run_pure,
    ge_iff_le, hle, ↓reduceIte]
  rfl

/-- A call of the native function `Slice.par_item` runs the native step. -/
theorem run_callFn_item (env : Env) (fn : FnId) (d : FnDecl) (args : List Val)
    (dest : Place) (next : Option BlockId) (s : State) (f : Frame) (ht : TopIs s f)
    (hd : env.prog.fns[fn]? = some d) (hdb : d.body = none) (hi : d.intrinsic = none)
    (hx : env.externs.find? (·.f == fn) = none) (hn : d.name = "Slice.par_item") :
    StateT.run (ExceptT.run (callFn env fn args dest next)) s =
      StateT.run (ExceptT.run (native env d.name args dest >>= fun v =>
        await dest next >>= fun _ => deliver env v)) s := by
  unfold callFn
  simp only [run_bind, hd, hdb, run_top s f ht, hi]
  rw [hn]
  split <;> all_goals (try (rename_i h; simp at h; done))
  all_goals simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, hx, run_bind]

/-- An element reference stays good after a change of the top frame that keeps the heap,
the cells of the frame, the frames below and `ForkHeld`. -/
theorem eRefAt_move {tys : Tys} {bd : Body} {s s' : State} {f g : Frame} {l : LocalId} {v : Val}
    (h : ERefAt tys bd s f l v) (hheap : s'.heap = s.heap) (hcells : g.cells = f.cells)
    (htl : s'.frames.tail = s.frames.tail) (hfh : ∀ b, ForkHeld s b → ForkHeld s' b) :
    ERefAt tys bd s' g l v := by
  obtain ⟨k, b, buf, j, xs, y, hsl, hk, hv, hbuf, hxs, hy, hok, hel, hil⟩ := h
  refine ⟨k, b, buf, j, xs, y, hsl, hk, hv, by rw [hheap]; exact hbuf, by rw [hheap]; exact hxs,
    hy, hok, ?_, fun hi => ⟨fun x => by rw [hcells]; exact (hil hi).1 x, hfh b (hil hi).2⟩⟩
  rcases hel with ⟨x, hx, hxb, hs⟩ | ⟨hnf, hw | hf⟩
  · exact .inl ⟨x, hx, by rw [hcells]; exact hxb, hs⟩
  · exact .inr ⟨fun x => by rw [hcells]; exact hnf x, .inl (by rw [htl]; exact hw)⟩
  · exact .inr ⟨fun x => by rw [hcells]; exact hnf x, .inr (hfh b hf)⟩

/-- The end of a step of a frame at a terminator with a reference destination local `l`
and a next block `n` (`dest_tail` for an element reference `v`): the frame waits for `v`,
the value goes to the cell of the local, and the frame goes on at block `n`. Only the cell
of the destination changes. -/
theorem ref_dest_tail (env : Env) (tys : Tys) (bd : Body) (ca ia : CellAnn) (s : State)
    (f : Frame) (fs : List SFrame) (hfrag : Frag tys bd ca ia)
    (hb : env.prog.bodies[f.body]? = some bd) (hr : NoRegion env f.body) (htys : env.tys = tys)
    (blk : Block) (c0 i0 : Cells) (hblk : bd.blocks[f.block]? = some blk)
    (hc0 : ca[f.block]? = some (some c0)) (hi0 : ia[f.block]? = some (some i0))
    (hcl : blk.cleanup = false) (l : LocalId) (n : BlockId)
    (hug : UsesOnly blk.term.kind.useOps) (hmu : CellOp.use l ∈ blk.term.kind.useOps)
    (henv : isEnvL bd l = false) (hn : n ∈ blk.term.kind.normalSuccs)
    (hed : blk.term.kind.edgeOps n = Place.writeOps ⟨l, #[]⟩)
    (hfr : s.frames = .code f :: fs) (hch : f.chain = false) (hup : upvarL bd l = false)
    (hinv : FrameInv tys bd s f (c0.run (stmtsOps bd blk blk.stmts.size))
      ((i0.run (stmtsInit blk blk.stmts.size)).run (blk.term.kind.initOps bd.ret)))
    (k : VTy) (hkl : refKindOf tys bd l = some k) (v : Val) (hv : ERefAt tys bd s f l v) :
    Safe (await ⟨l, #[]⟩ (some n) >>= fun _ => deliver env v) s fun _ s' =>
      (∃ g, At env tys bd ca ia s' g ∧ g.cells = f.cells ∧ g.body = f.body ∧
        g.chain = f.chain ∧ Moved bd f g) ∧ FootP f O s s' := by
  have hlt : f.block < bd.blocks.size := lt_of_getElem? hblk
  have hbe : bd.blocks[f.block] = blk := by
    rw [Array.getElem?_eq_getElem hlt] at hblk; exact Option.some.inj hblk
  -- The cell of the destination.
  obtain ⟨-, hops, -, -⟩ := (hbe ▸ hfrag.cells.2.2 f.block hlt) c0 hc0
  rw [blockOpsE, opsOk_append, run_envOps, ← stmtsOps_all] at hops
  have hcl' : (c0.run (stmtsOps bd blk blk.stmts.size)).has l = true := by
    simp only [Bool.and_eq_true] at hops
    refine opsOk_uses bd _ _ (fun op ho => hug op (List.mem_filter.mp ho).1) hops.2 l
      (mem_envOps hmu henv)
  obtain ⟨b, hbc⟩ := hinv.cell l hcl'
  have hsz : l < ((i0.run (stmtsInit blk blk.stmts.size)).run (blk.term.kind.initOps bd.ret)).size := by
    rw [← hinv.fsz]; exact lt_of_getElem? hbc
  -- The frame waits.
  let g1 : Frame := { f with pending := some ⟨⟨l, #[]⟩, some n⟩ }
  let W := withTop s g1
  have hfrW : W.frames = .code g1 :: fs := by
    show (withTop s g1).frames = _
    simp only [withTop, hfr]
  have hinvW : FrameInv tys bd W g1 (c0.run (stmtsOps bd blk blk.stmts.size))
      ((i0.run (stmtsInit blk blk.stmts.size)).run (blk.term.kind.initOps bd.ret)) :=
    inv_move hinv ⟨fs, hfrW⟩ rfl rfl rfl (heap_withTop _ _) (kept_withTop _ _)
      (capture_withTop _ _) (by rw [hfrW]; show fs = s.frames.tail; rw [hfr]; rfl)
      (lins_withTop _ _)
  obtain ⟨-, old, ho, hcv⟩ := hinvW.live l b hbc
  have hold : Flat old := hcv.flat (vecOf_of_ref hkl) (ownOf_of_ref hkl) (fnOf_of_ref hkl)
    (tskOf_of_ref hkl)
  have hBW : bufsAt W.heap b = [] := by
    simp only [bufsAt, ho, flat_tree _ hold, Option.getD_some]
  have hdrop : dropBufs W.heap W b = W := by simp [dropBufs, dropAt_nil hBW]
  have hvW : RefAt tys bd W g1 l v :=
    .inr (eRefAt_move hv (heap_withTop _ _) rfl (by rw [hfrW, hfr]; rfl)
      fun _ hb => hb.congr (cur_withTop _ _) (tasks_withTop _ _) (.of_eq (scopes_withTop _ _)))
  have hst := ref_store_inv hinvW l b hbc v hvW hsz
  have e : StateT.run (ExceptT.run (await ⟨l, #[]⟩ (some n) >>= fun _ => deliver env v)) s =
      StateT.run (ExceptT.run (deliver env v)) W := by
    unfold await
    simp only [run_bind, run_top s f ⟨fs, hfr⟩]
    rw [run_setTop s f g1 ⟨fs, hfr⟩]
  have hd2 := deliver_dropN env W g1 fs v l b old n hfrW hch rfl
    (plain_of_inv hinvW hbc) ho hinvW.own hr hold.notTask
  rw [hdrop] at hd2
  suffices hW : Safe (deliver env v) W fun _ s' =>
      (∃ g, At env tys bd ca ia s' g ∧ g.cells = f.cells ∧ g.body = f.body ∧
        g.chain = f.chain ∧ Moved bd f g) ∧ FootP f O s s' by
    unfold Safe at hW ⊢; rw [e]; exact hW
  refine safe_mono _ _ _ _ hd2 ?_
  rintro _ s' ⟨htop, hheap, hkept, hcapt, htl, hli, hcm, -⟩
  have h3 := inv_move (s' := s')
    (g := { g1 with pending := none, chain := false, block := n, stmt := 0 })
    hst htop rfl rfl rfl hheap (by rw [hkept]; rfl) (by rw [hcapt]; rfl)
    (by rw [htl]; show fs = W.frames.tail; rw [hfrW]; rfl) (by rw [hli]; rfl)
  obtain ⟨-, -, -, hsucc⟩ := (hbe ▸ hfrag.cells.2.2 f.block hlt) c0 hc0
  have hns : n ∈ blk.term.kind.succs := List.mem_append_left _ hn
  obtain ⟨t, ht, hsub⟩ := hsucc n hns
  obtain ⟨-, -, hisucc⟩ := (hbe ▸ hfrag.init.2.2 f.block hlt) i0 hi0
  obtain ⟨t', ht', -, hsub'⟩ := hisucc n hns
  have hnl : n < bd.blocks.size := hfrag.cells.1 ▸ lt_of_getElem? ht
  have hncl : bd.blocks[n].cleanup = false := by
    obtain ⟨b', hb', hc'⟩ := (hfrag.blocks f.block blk c0 i0 hblk hc0 hi0 hcl).2.2.1 n hn
    rw [Array.getElem?_eq_getElem hnl] at hb'; cases hb'; exact hc'
  rw [Body.blockOps, run_append, run_usesOnly _ _ hug, ← stmtsOps_all] at hsub
  rw [Body.initBlockOps, run_append, ← stmtsInit_all, hed] at hsub'
  simp only [Place.writeOps, Array.isEmpty_empty, ↓reduceIte] at hsub'
  have htc := hfrag.tedges f.block blk c0 hblk hc0 n hns t ht
  rw [Body.blockOps, run_append, run_usesOnly _ _ hug, ← stmtsOps_all] at htc
  have h4 := inv_sub h3 hsub hsub' (hfrag.closed n t' ht') htc
  refine ⟨⟨{ g1 with pending := none, chain := false, block := n, stmt := 0 },
    ⟨hb, hr, ⟨bd.blocks[n], t, t', Array.getElem?_eq_getElem hnl, ht, ht', hncl, Nat.zero_le _,
      by simp only [stmtsOps, stmtsInit, List.take_zero, List.flatMap_nil]; exact h4⟩, htys,
      noGuard_start rfl⟩,
    rfl, rfl, by simp [hch],
    ⟨rfl, rfl, rfl, Or.inr ⟨blk, hblk, hns, rfl⟩, rfl⟩⟩, ?_⟩
  -- The footprint: only the cell of `l` changes.
  have hSz : s'.heap.size = s.heap.size := by
    rw [hheap]; simp only [storeCell, Array.size_set!]; exact congrArg Array.size (heap_withTop _ _)
  refine ⟨by rw [hSz]; exact Nat.le_refl _, fun x hx hnf _ => ⟨keeps_of_eq ?_, ?_⟩,
    by rw [htl, hfr]; rfl, hcm.trans (calm_withTop s g1),
    linFoot_of_eq (by rw [hli]; exact lins_withTop _ _)⟩
  · have hxb : x ≠ b := fun e' => hnf l (hinv.notLent hup) (e' ▸ hbc)
    rw [hheap, storeCell_heap]
    simp only [Ne.symm hxb, false_and, ↓reduceIte]
    exact congrArg (·[x]?) (heap_withTop _ _)
  · exact ⟨by rw [hkept]; exact congrArg (·.getD x false) (kept_withTop _ _),
      by rw [hcapt]; exact congrArg (·.getD x false) (capture_withTop' _ _)⟩

/-- The end of a step of a frame at a call of a native function with an element reference
as its result (`native_tail` for `ref_dest_tail`). -/
theorem ref_native_tail (env : Env) (tys : Tys) (bd : Body) (ca ia : CellAnn) (s : State)
    (f : Frame) (fs : List SFrame) (hfrag : Frag tys bd ca ia)
    (hb : env.prog.bodies[f.body]? = some bd) (hr : NoRegion env f.body) (htys : env.tys = tys)
    (blk : Block) (c0 i0 : Cells) (hblk : bd.blocks[f.block]? = some blk)
    (hc0 : ca[f.block]? = some (some c0)) (hi0 : ia[f.block]? = some (some i0))
    (hcl : blk.cleanup = false) (fn : FnId) (ty : Array TyId) (args : Array Operand)
    (l : LocalId) (caps : CapArgs) (n : BlockId) (u : Option BlockId)
    (hk : blk.term.kind = .Call (.Fn fn ty) args ⟨l, #[]⟩ caps (some n) u)
    (hfr : s.frames = .code f :: fs) (hch : f.chain = false)
    (hinv : FrameInv tys bd s f (c0.run (stmtsOps bd blk blk.stmts.size))
      ((i0.run (stmtsInit blk blk.stmts.size)).run (operandsInit args)))
    (k : VTy) (hkl : refKindOf tys bd l = some k) (v : Val) (hv : ERefAt tys bd s f l v) :
    Safe (await ⟨l, #[]⟩ (some n) >>= fun _ => deliver env v) s fun _ s' =>
      (∃ g, At env tys bd ca ia s' g ∧ g.cells = f.cells ∧ g.body = f.body ∧
        g.chain = f.chain ∧ Moved bd f g) ∧ FootP f O s s' :=
  ref_dest_tail env tys bd ca ia s f fs hfrag hb hr htys blk c0 i0 hblk hc0 hi0 hcl l n
    (by
      rw [hk]
      exact usesOnly_append (usesOnly_append (fun _ h => by cases h) (usesOnly_flatMap _))
        (usesOnly_place _))
    (by rw [hk]; simp [TermKind.useOps, Place.useOps]) (hfrag.dests _ _ hblk _ _ _ _ _ _ hk)
    (by rw [hk]; simp [TermKind.normalSuccs]) (by rw [hk]; simp [TermKind.edgeOps])
    hfr hch (hfrag.udests _ _ hblk _ (by rw [hk]; rfl))
    (by rw [hk]; simpa [TermKind.initOps] using hinv) k hkl v hv

/-- A call `Slice.par_item(move t)` whose result goes to a whole item reference local `l`
(stage C2): `t` is a slice reference local with a value, of the target shape of `l`. -/
def ItemOk (tys : Tys) (bd : Body) (i : Cells) (args : Array Operand) (l : LocalId) : Prop :=
  ∃ t e, args = #[.Move ⟨t, #[]⟩] ∧ i.has t = true ∧ srefOf tys bd t = some e ∧
    freeOf (targets tys bd) i t = true ∧ keptL bd t = false ∧ upvarL bd t = false ∧
    refKindOf tys bd l = some e ∧ irefL tys bd l = true

/-- A step of a frame of the fragment at a call of `Slice.par_item` has no UB (stage C2):
local `l` gets a reference to the first element of the slice, and the frame goes on at the
next block. An empty slice gives a fault. -/
theorem item_step (env : Env) (tys : Tys) (bd : Body) (ca ia : CellAnn)
    (s : State) (f : Frame) (hfrag : Frag tys bd ca ia) (hat : At env tys bd ca ia s f)
    (blk : Block) (hblk : bd.blocks[f.block]? = some blk) (hend : f.stmt = blk.stmts.size)
    (fn : FnId) (ty : Array TyId) (args : Array Operand) (l : LocalId) (caps : CapArgs)
    (n : BlockId) (u : Option BlockId)
    (hk : blk.term.kind = .Call (.Fn fn ty) args ⟨l, #[]⟩ caps (some n) u)
    (d : FnDecl) (hd : env.prog.fns[fn]? = some d) (hdb : d.body = none)
    (hi : d.intrinsic = none) (hx : env.externs.find? (·.f == fn) = none)
    (hn : d.name = "Slice.par_item") (hch : f.chain = false)
    (hok : ∀ i0, ia[f.block]? = some (some i0) →
      ItemOk tys bd (i0.run (stmtsInit blk blk.stmts.size)) args l) :
    Safe (step env) s fun _ s' =>
      (∃ g, At env tys bd ca ia s' g ∧ NewCells f g s ∧ g.body = f.body ∧ g.chain = f.chain ∧ Moved bd f g) ∧
        FootP f O s s' := by
  obtain ⟨hb, hr, ⟨blk', c0, i0, hblk', hc0, hi0, hcl, -, hinv⟩, htys⟩ := hat
  rw [hblk] at hblk'; cases hblk'
  rw [hend] at hinv
  obtain ⟨fs, hfr⟩ := hinv.top
  obtain ⟨t, e, rfl, hit, hse, hfree, hkt, hut, hrl, hil⟩ := hok i0 hi0
  -- The slice reference, its capture cell and the buffer of the parent task.
  obtain ⟨ta, c, hta, hav, b, ⟨-, buf, lo, up, xs, hcv, hbuf, hfh, hxs, hle, hxok⟩, hnf⟩ :=
    hinv.srefs t e hit hse
  -- The move of the slice reference.
  let s1 := storeCell s ta .moved
  obtain ⟨hinv1, hf1⟩ := kill_inv (O := O) hinv t hit ta hta hfree (.inr hkt) hut
  have hatz : ta < s.heap.size := addr_lt hinv hta
  have hac : ta ≠ c := fun e1 => by rw [e1, hcv] at hav; cases hav
  have hab : ta ≠ buf := fun e1 => by rw [e1, hxs] at hav; cases hav
  have h1c : s1.heap[c]? = some (some (.slice buf lo up)) := by
    show (storeCell s ta .moved).heap[c]? = _
    rw [heap_storeCell s ta c _ hatz]; simp [hac, hcv]
  have h1x : s1.heap[buf]? = some (some (.list (some e) xs)) := by
    show (storeCell s ta .moved).heap[buf]? = _
    rw [heap_storeCell s ta buf _ hatz]; simp [hab, hxs]
  have hbk : BufKeep s s1 b :=
    bufKeep_storeCell hinv.own (isCell_top hinv.top hta) hfh.isCell fun e1 => hnf t (e1 ▸ hta)
  have hbuf1 : buf ∈ bufsAt s1.heap b := by rw [hbk.1]; exact hbuf
  have hfh1 : ForkHeld s1 b := hfh.congr rfl rfl
  -- The run of the step.
  refine (safe_congr _ _ s _ (run_step_code env s f fs bd blk hfr hb hblk)).mpr ?_
  simp only [show ¬ f.stmt < blk.stmts.size by omega, ↓reduceDIte, hk]
  show Safe ((#[.Move ⟨t, #[]⟩] : Array Operand).toList.mapM readOperand >>= fun vs =>
    callFn env fn vs ⟨l, #[]⟩ (some n)) s _
  simp only [List.mapM_cons, List.mapM_nil, bind_assoc, pure_bind]
  refine safe_bind _ _ s _ (fun v s' => v = .ref ⟨c, []⟩ ∧ s' = s1) ?_ ?_
  · unfold Safe
    rw [run_readOperand_move s f t ta _ hinv.top (plain_of_inv hinv hta) hav]
    exact ⟨rfl, rfl⟩
  rintro v1 s1' ⟨rfl, hs1⟩
  rw [hs1]
  have hfr1 : s1.frames = .code f :: fs := by simp only [s1, storeCell]; exact hfr
  have hops : operandsInit #[.Move ⟨t, #[]⟩] = Operand.initOps (.Move ⟨t, #[]⟩) := by
    simp [operandsInit]
  have hi1 : (i0.run (stmtsInit blk blk.stmts.size)).run [.kill t] =
      (i0.run (stmtsInit blk blk.stmts.size)).run (operandsInit #[.Move ⟨t, #[]⟩]) := by
    rw [hops, run_kill_use]
  rw [hi1] at hinv1
  by_cases hlu : lo < up
  · -- The first element of the slice.
    obtain ⟨y, hy⟩ : ∃ y, xs[lo]? = some y := ⟨xs[lo]'(Nat.lt_of_lt_of_le hlu hle), List.getElem?_eq_getElem _⟩
    have hvy : ValOk e y := hxok y (List.mem_of_getElem? hy)
    have hER : ERefAt tys bd s1 f l (.ref ⟨buf, [lo]⟩) :=
      ⟨e, b, buf, lo, xs, y, .inr hil, hrl, rfl, hbuf1, h1x, hy, hvy, .inr ⟨hnf, .inr hfh1⟩,
        fun _ => ⟨hnf, hfh1⟩⟩
    have ht := ref_native_tail (O := O) env tys bd ca ia _ f fs hfrag hb hr htys blk c0 i0 hblk
      hc0 hi0 hcl fn ty _ l caps n u hk hfr1 hch hinv1 e hrl _ hER
    have e2 : StateT.run (ExceptT.run (callFn env fn [.ref ⟨c, []⟩] ⟨l, #[]⟩ (some n))) s1 =
        StateT.run (ExceptT.run (await ⟨l, #[]⟩ (some n) >>= fun _ =>
          deliver env (.ref ⟨buf, [lo]⟩))) s1 := by
      rw [run_callFn_item env fn d _ _ _ s1 f ⟨fs, hfr1⟩ hd hdb hi hx hn, hn, run_bind,
        run_native_item env _ s1 c buf lo up h1c hlu]
    have ht' := safe_mono _ _ _ (fun _ s' =>
        (∃ g, At env tys bd ca ia s' g ∧ NewCells f g s ∧ g.body = f.body ∧ g.chain = f.chain ∧
          Moved bd f g) ∧ FootP f O s s') ht fun _ s' ⟨⟨g, hg, hgc, hgb, hgch⟩, hf4⟩ =>
        ⟨⟨g, hg, fun l' a' h => Or.inl ⟨l', by rw [← hgc]; exact h, fun hm => hgch.2.2.2.2.2 ▸ hm⟩,
          hgb, hgch⟩, footP_trans hf1 hf4⟩
    unfold Safe at ht' ⊢
    rw [e2]; exact ht'
  · -- An empty slice gives a fault.
    obtain ⟨m, hm⟩ := run_native_item_nil env ⟨l, #[]⟩ s1 c buf lo up h1c (Nat.not_lt.mp hlu)
    have e2 : StateT.run (ExceptT.run (callFn env fn [.ref ⟨c, []⟩] ⟨l, #[]⟩ (some n))) s1 =
        (.error (.fault m), s1) := by
      rw [run_callFn_item env fn d _ _ _ s1 f ⟨fs, hfr1⟩ hd hdb hi hx hn, hn, run_bind, hm]
    unfold Safe; rw [e2]; trivial

end Weft.Safety
