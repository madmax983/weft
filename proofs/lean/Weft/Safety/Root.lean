/-
The `perform` that the root handler takes (Track M, stage M9).

An operation of the standard effect `Log`, or `Clock.now`, that no handler of the
program takes goes to the root handler. The root handler faults when there is no run
time. Else it gives back a unit or a `Duration`, and the frame goes on at its next block
(`perform_tail`, `safe_rootOp_root`).
-/
import Weft.Safety.Late

namespace Weft.Safety

open Weft.Sem Weft.IR

/-- The end of a `perform` that the root handler takes: the frame waits, the value goes
to its destination, and the frame goes on at the next block. Only the cell of the
destination changes. -/
theorem perform_tail {O : Addr → Prop} (env : Env) (tys : Tys) (bd : Body) (ca ia : CellAnn) (s : State)
    (f : Frame) (fs : List SFrame) (hfrag : Frag tys bd ca ia)
    (hb : env.prog.bodies[f.body]? = some bd) (hr : NoRegion env f.body) (htys : env.tys = tys)
    (blk : Block) (c0 i0 : Cells) (hblk : bd.blocks[f.block]? = some blk)
    (hc0 : ca[f.block]? = some (some c0)) (hi0 : ia[f.block]? = some (some i0))
    (hcl : blk.cleanup = false) (cap : CapOperand) (op : OpIdx) (args : Array Operand)
    (l : LocalId) (n : BlockId) (u : Option BlockId)
    (hk : blk.term.kind = .Perform cap op args ⟨l, #[]⟩ n u)
    (hfr : s.frames = .code f :: fs) (hch : f.chain = false)
    (hinv : FrameInv tys bd s f (c0.run (stmtsOps bd blk blk.stmts.size))
      (((i0.run (stmtsInit blk blk.stmts.size)).run (capOps cap)).run (operandsInit args)))
    (k : VTy) (hkl : kindOf tys bd l = some k) (v : Val) (hv : ValOk k v) :
    Safe (deliver env v) (withTop s { f with pending := some ⟨⟨l, #[]⟩, some n⟩ }) fun _ s' =>
      (∃ g, At env tys bd ca ia s' g ∧ g.cells = f.cells ∧ g.body = f.body ∧
        g.chain = f.chain ∧ Moved bd f g ∧ g.block = n) ∧ FootP f O s s' ∧
        (f.block < n → s'.flow = s.flow) := by
  have hlt : f.block < bd.blocks.size := lt_of_getElem? hblk
  have hbe : bd.blocks[f.block] = blk := by
    rw [Array.getElem?_eq_getElem hlt] at hblk; exact Option.some.inj hblk
  have hug : UsesOnly blk.term.kind.useOps := by
    rw [hk]
    refine usesOnly_append (usesOnly_append ?_ (usesOnly_flatMap _)) (usesOnly_place _)
    cases cap with
    | Local p => exact usesOnly_place p
    | Row _ => exact fun _ h => by cases h
  -- The cell of the destination.
  obtain ⟨-, hops, -, -⟩ := (hbe ▸ hfrag.cells.2.2 f.block hlt) c0 hc0
  rw [blockOpsE, opsOk_append, run_envOps, ← stmtsOps_all] at hops
  have hcl' : (c0.run (stmtsOps bd blk blk.stmts.size)).has l = true := by
    simp only [Bool.and_eq_true] at hops
    refine opsOk_uses bd _ _ (fun op ho => hug op (List.mem_filter.mp ho).1) hops.2 l
      (mem_envOps ?_ (hfrag.pdests _ _ hblk _ _ _ _ _ _ hk))
    rw [hk]; simp [TermKind.useOps, Place.useOps]
  obtain ⟨b, hbc⟩ := hinv.cell l hcl'
  have hsz : l < (((i0.run (stmtsInit blk blk.stmts.size)).run (capOps cap)).run
      (operandsInit args)).size := by
    rw [← hinv.fsz]; exact lt_of_getElem? hbc
  -- The frame waits.
  let g1 : Frame := { f with pending := some ⟨⟨l, #[]⟩, some n⟩ }
  let W := withTop s g1
  have hfrW : W.frames = .code g1 :: fs := by
    show (withTop s g1).frames = _
    simp only [withTop, hfr]
  have hinvW : FrameInv tys bd W g1 (c0.run (stmtsOps bd blk blk.stmts.size))
      (((i0.run (stmtsInit blk blk.stmts.size)).run (capOps cap)).run (operandsInit args)) :=
    inv_move hinv ⟨fs, hfrW⟩ rfl rfl rfl (heap_withTop _ _) (kept_withTop _ _)
      (capture_withTop _ _) (by rw [hfrW]; show fs = s.frames.tail; rw [hfr]; rfl)
      (lins_withTop _ _)
  obtain ⟨-, old, ho, hcv⟩ := hinvW.live l b hbc
  have hold : Flat old := hcv.flat (vecOf_of_kind hkl) (ownOf_of_kind hkl) (fnOf_of_kind hkl) (tskOf_of_kind hkl)
  have hBW : bufsAt W.heap b = [] := by
    simp only [bufsAt, ho, flat_tree _ hold, Option.getD_some]
  have hdrop : dropBufs W.heap W b = W := by simp [dropBufs, dropAt_nil hBW]
  have hst := store_inv hinvW l b hbc k hkl v hv hsz
  have hd2 := deliver_dropN env W g1 fs v l b old n hfrW hch rfl
    (plain_of_inv hinvW hbc) ho hinvW.own hr hold.notTask
  rw [hdrop] at hd2
  refine safe_mono _ _ _ _ hd2 ?_
  rintro _ s' ⟨htop, hheap, hkept, hcapt, htl, hli, hcm, hfw⟩
  have h3 := inv_move (s' := s')
    (g := { g1 with pending := none, chain := false, block := n, stmt := 0 })
    hst htop rfl rfl rfl hheap (by rw [hkept]; rfl) (by rw [hcapt]; rfl)
    (by rw [htl]; show fs = W.frames.tail; rw [hfrW]; rfl) (by rw [hli]; rfl)
  obtain ⟨-, -, -, hsucc⟩ := (hbe ▸ hfrag.cells.2.2 f.block hlt) c0 hc0
  obtain ⟨t, ht, hsub⟩ := hsucc n (by rw [hk]; simp [TermKind.succs, TermKind.normalSuccs])
  obtain ⟨-, -, hisucc⟩ := (hbe ▸ hfrag.init.2.2 f.block hlt) i0 hi0
  obtain ⟨t', ht', -, hsub'⟩ := hisucc n (by rw [hk]; simp [TermKind.succs, TermKind.normalSuccs])
  have hnl : n < bd.blocks.size := hfrag.cells.1 ▸ lt_of_getElem? ht
  have hncl : bd.blocks[n].cleanup = false := by
    obtain ⟨b', hb', hc'⟩ := (hfrag.blocks f.block blk c0 i0 hblk hc0 hi0 hcl).2.2.1 n
      (by rw [hk]; simp [TermKind.normalSuccs])
    rw [Array.getElem?_eq_getElem hnl] at hb'; cases hb'; exact hc'
  rw [Body.blockOps, run_append, run_usesOnly _ _ hug, ← stmtsOps_all] at hsub
  rw [Body.initBlockOps, run_append, ← stmtsInit_all, hk] at hsub'
  simp only [TermKind.initOps, TermKind.edgeOps, ↓reduceIte,
    Place.writeOps, Array.isEmpty_empty, run_append] at hsub'
  have htc := hfrag.tedges f.block blk c0 hblk hc0 n
    (by rw [hk]; simp [TermKind.succs, TermKind.normalSuccs]) t ht
  rw [Body.blockOps, run_append, run_usesOnly _ _ hug, ← stmtsOps_all] at htc
  have h4 := inv_sub h3 hsub hsub' (hfrag.closed n t' ht') htc
  refine ⟨⟨{ g1 with pending := none, chain := false, block := n, stmt := 0 },
    ⟨hb, hr, ⟨bd.blocks[n], t, t', Array.getElem?_eq_getElem hnl, ht, ht', hncl, Nat.zero_le _,
      by simp only [stmtsOps, stmtsInit, List.take_zero, List.flatMap_nil]; exact h4⟩, htys,
      noGuard_start rfl⟩,
    rfl, rfl, by simp [hch],
    ⟨rfl, rfl, rfl, Or.inr ⟨blk, hblk, by rw [hk]; simp [TermKind.succs, TermKind.normalSuccs], rfl⟩, rfl⟩,
    rfl⟩,
    ?_, fun hl => (hfw hl).trans (calm_withTop s g1).2.1⟩
  -- The footprint: only the cell of `l` changes.
  have hSz : s'.heap.size = s.heap.size := by
    rw [hheap]; simp only [storeCell, Array.size_set!]; exact congrArg Array.size (heap_withTop _ _)
  refine ⟨by rw [hSz]; exact Nat.le_refl _, fun x hx hnf _ => ⟨keeps_of_eq ?_, ?_⟩,
    by rw [htl, hfr]; rfl, hcm.trans (calm_withTop s g1),
    linFoot_of_eq (by rw [hli]; exact lins_withTop _ _)⟩
  · have hxb : x ≠ b := fun e' =>
      hnf l (hinv.notLent (hfrag.udests _ _ hblk _ (by rw [hk]; rfl))) (e' ▸ hbc)
    rw [hheap, storeCell_heap]
    simp only [Ne.symm hxb, false_and, ↓reduceIte]
    exact congrArg (·[x]?) (heap_withTop _ _)
  · exact ⟨by rw [hkept]; exact congrArg (·.getD x false) (kept_withTop _ _),
      by rw [hcapt]; exact congrArg (·.getD x false) (capture_withTop' _ _)⟩

/-- An operation of `Log` or of `Clock.now` that no handler takes: the root handler
faults (no run time) or gives back a value of kind `k`. -/
theorem safe_rootOp_root (env : Env) (e : EffectId) (op : OpIdx) (vs : List Val) (s : State)
    (d : EffectDecl) (t : Weft.Sem.Task) (hd : env.tys.effects[e]? = some d)
    (hstd : isStd env e = true) (ht : s.tasks[s.cur]? = some t) (k : VTy)
    (hk : RootKind d op k) (Q : Unit → State → Prop)
    (hQ : ∀ v, ValOk k v → Safe (deliver env v) s Q) :
    Safe (rootOp env e op vs) s Q := by
  have e1 : StateT.run (ExceptT.run (taskOf s.cur)) s = (.ok t, s) := by
    unfold taskOf; simp only [run_bind, run_get, ht]; rfl
  obtain ⟨sm, e2⟩ : ∃ sm, StateT.run (ExceptT.run (simOf s.cur)) s = (.ok sm, s) := by
    unfold simOf framesOf
    simp only [run_bind, run_get, beq_self_eq_true, ↓reduceIte, run_pure]
    cases simIn s.frames <;> exact ⟨_, rfl⟩
  unfold rootOp
  simp only [hd, hstd, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  unfold Safe
  simp only [run_bind, run_get, e1, e2]
  rcases hk with ⟨hn, rfl⟩ | ⟨hn, hop, rfl⟩
  · simp only [hn]
    by_cases hc : (env.noRuntime && sm.isNone && !("Log" == "Fail" && t.scope.isSome)) = true
    · simp only [hc, ↓reduceIte, run_bind]; exact trivial
    simp only [Bool.not_eq_true] at hc
    simp only [hc, Bool.false_eq_true, ↓reduceIte]
    exact hQ .unit trivial
  · simp only [hn, hop, Option.getD_some]
    by_cases hc : (env.noRuntime && sm.isNone && !("Clock" == "Fail" && t.scope.isSome)) = true
    · simp only [hc, ↓reduceIte, run_bind]; exact trivial
    simp only [Bool.not_eq_true] at hc
    simp only [hc, Bool.false_eq_true, ↓reduceIte, run_bind, run_get]
    exact hQ _ trivial

/-- The effect of a capability operand is unique. -/
theorem capAt_unique {tys : Tys} {bd : Body} {i : Cells} {cap : CapOperand} {e e' : EffectId}
    (h : CapAt tys bd i cap e) (h' : CapAt tys bd i cap e') : e = e' := by
  rcases h with rfl | ⟨x, rfl, hk, -⟩ | ⟨x, j, rfl, -, hk⟩ <;>
    rcases h' with h' | ⟨x', h', hk', -⟩ | ⟨x', j', h', -, hk'⟩
  · cases h'; rfl
  · cases h'
  · cases h'
  · cases h'
  · cases h'; rw [hk] at hk'; cases hk'; rfl
  · cases h'
  · cases h'
  · cases h'
  · cases h'; rw [hk] at hk'; cases hk'; rfl

end Weft.Safety
