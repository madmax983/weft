/-
Stage AP: a call `Vec.append(move r, move x)` of a receiver `r` of a `Vec` and a whole
`Vec` local `x` with the same element shape. The elements of `x` go to the end of the
buffer of the target of `r`, and the buffer of `x` gets an empty list.
-/
import Weft.Safety.Push
import Weft.Safety.EntryMove

namespace Weft.Safety

open Weft.IR Weft.Sem

variable {O : Addr → Prop}

theorem run_derefVal_vecv (s : State) (c : Addr) (t : Option VTy) :
    StateT.run (ExceptT.run (derefVal (.vec c t))) s = (.ok (.vec c t), s) := rfl

/-- `Vec.append` of a receiver of a `Vec` with buffer `a` and a `Vec` with another buffer
`c`: the buffer `c` gets an empty list, and `a` gets the elements of both lists. -/
theorem run_native_append (env : Env) (dest : Place) (s : State) (b a c : Addr)
    (t t2 : Option VTy) (w : Val) (ps : List Nat) (xs ys : List Val)
    (hb : s.heap[b]? = some (some w)) (hg : w.get? ps = some (.vec a t))
    (ha : s.heap[a]? = some (some (.list t xs))) (hc : s.heap[c]? = some (some (.list t2 ys)))
    (hac : a ≠ c) :
    StateT.run (ExceptT.run (native env "Vec.append" [.ref ⟨b, ps⟩, .vec c t2] dest)) s =
      (.ok .unit, storeCell (storeCell s c (.list t2 [])) a (.list t (xs ++ ys))) := by
  have ha' : (storeCell s c (.list t2 [])).heap[a]? = some (some (.list t xs)) := by
    rw [storeCell_heap]; simp [Ne.symm hac, ha]
  unfold native elemsOf
  simp only [run_bind, List.getD_cons_zero, List.getD_cons_succ, run_derefVal_vec s b a t w ps hb hg,
    run_load s a _ ha, run_derefVal_vecv, run_load s c _ hc, run_pure]
  rw [run_store_cell s c _ _ hc]
  simp only [run_bind, run_load _ a _ ha']
  rw [run_store_cell _ a _ _ ha']
  rfl

/-- A call of `Vec.append`: the native runs, then the frame waits for its result. -/
theorem run_callFn_append (env : Env) (fn : FnId) (d : FnDecl) (args : List Val)
    (dest : Place) (next : Option BlockId) (s : State) (f : Frame) (ht : TopIs s f)
    (hd : env.prog.fns[fn]? = some d) (hdb : d.body = none) (hi : d.intrinsic = none)
    (hx : env.externs.find? (·.f == fn) = none) (hn : d.name = "Vec.append") :
    StateT.run (ExceptT.run (callFn env fn args dest next)) s =
      StateT.run (ExceptT.run (native env d.name args dest >>= fun v =>
        await dest next >>= fun _ => deliver env v)) s := by
  unfold callFn
  simp only [run_bind, hd, hdb, run_top s f ht, hi]
  rw [hn]
  split <;> all_goals (try (rename_i h; simp at h; done))
  all_goals simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, hx, run_bind]

/-- A cell that holds `.moved` has no buffer. -/
theorem bufsAt_moved {h : Array (Option Val)} {y : Addr} (hy : h[y]? = some (some .moved)) :
    bufsAt h y = [] := by
  simp [bufsAt, hy, treeDepth, treeBufs]

/-- The cell of the target of a receiver is not the cell of a local `x` that is no target
of the receiver. -/
theorem vref_target_ne {tys : Tys} {bd : Body} {s : State} {f : Frame} {c i : Cells}
    {r x : LocalId} {e : VTy} {v : Val} {b ax : Addr} {ps : List Nat}
    (hinv : FrameInv tys bd s f c i)
    (hre : vrefOf tys bd r = some (.vec e))
    (hra : VRefAt tys bd s f i r v ∨ VRefBelow tys bd s f r v)
    (hv : v = .ref ⟨b, ps⟩) (hax : f.cells[x]? = some (some ax))
    (hnt : x ∉ (targets tys bd).getD r [])
    (htg : ∀ y ∈ (targets tys bd).getD r [], i.has y = true) : b ≠ ax := by
  intro hb
  subst hb
  rcases hra with ⟨e', x0, b0, ps0, hre', hxt, hxe, hv0, hxc⟩ | ⟨e', b0, ps0, -, hv0, -, hnf, -⟩
  · rw [hv] at hv0; cases hv0
    rw [hre] at hre'; cases hre'
    obtain ⟨hxb, -⟩ := vecIn_target hinv hxe (vrefOf_heavy hre) (htg x0 hxt) hxc
    exact hnt (by rw [hinv.distinct x x0 _ hax hxb]; exact hxt)
  · rw [hv] at hv0; cases hv0
    exact hnf x hax

/-- A call `Vec.append(move r, move x)` whose result goes to a whole local of kind `unit`
(stage AP). -/
def AppendOk (tys : Tys) (bd : Body) (i : Cells) (args : Array Operand) (l : LocalId) : Prop :=
  ∃ r x e, args = #[.Move ⟨r, #[]⟩, .Move ⟨x, #[]⟩] ∧ i.has r = true ∧
    vrefOf tys bd r = some (.vec e) ∧ e.flat ∧ freeOf (targets tys bd) i r = true ∧
    (∀ y ∈ (targets tys bd).getD r [], i.has y = true) ∧ keptL bd r = false ∧
    upvarL bd r = false ∧ i.has x = true ∧ vecOf tys bd x = some e ∧
    freeOf (targets tys bd) i x = true ∧ freeOf (targets tys bd) (i.run [.kill r]) x = true ∧
    upvarL bd x = false ∧ kindOf tys bd l = some .unit ∧ erefFree tys bd i = true

/-- A store to a buffer that no cell owns (the buffer of a moved `Vec`) keeps the frame
invariant. -/
theorem inv_storeFree {tys : Tys} {bd : Body} {s : State} {f : Frame} {c i : Cells}
    {y : Addr} {x : Val} (hinv : FrameInv tys bd s f c i) (hnc : ¬ IsCell s y)
    (hnb : ∀ a, IsCell s a → y ∉ bufsAt s.heap a) (hcp : s.capture.getD y false = false) :
    FrameInv tys bd (storeCell s y x) f c i := by
  have hne : ∀ a : Addr, IsCell s a → (storeCell s y x).heap[a]? = s.heap[a]? :=
    fun a ha => by
      rw [storeCell_heap]
      have : y ≠ a := fun e => hnc (e ▸ ha)
      simp [this]
  obtain ⟨fs, hfs⟩ := hinv.top
  exact inv_keep (s' := storeCell s y x) hinv ⟨fs, hfs⟩
    (fun l a ha => ⟨keeps_of_eq (hne a (isCell_top hinv.top ha)), rfl⟩)
    (by rw [storeCell_size]; exact hinv.ksz) rfl
    (fun w hw l a ha => keeps_of_eq (hne a (.inl ⟨w, by
      rw [hfs] at hw ⊢; exact List.mem_cons_of_mem _ hw, l, ha⟩)))
    (own_storeOut hinv.own hnc hnb)
    (fun a ha => ⟨keeps_of_eq (by
      rw [storeCell_heap]
      have : y ≠ a := fun e => by rw [e, ha] at hcp; cases hcp
      simp [this]), ha⟩)
    (hbs := fun _ a z ha hz => by
      rw [storeCell_heap]
      have : y ≠ z := fun e => hnb a ha (e ▸ hz)
      simp [this])
    (hot := fun _ b h => ⟨h, fun _ => by
      obtain ⟨w, hw, l, hl⟩ := h.task
      exact keeps_of_eq (hne b (.inr ⟨w, List.mem_append_right _ hw, l, hl⟩))⟩)

/-- The store to a buffer that no cell owns has the footprint of `f` if the buffer is in `O`. -/
theorem foot_storeFree (f : Frame) (s : State) (y : Addr) (x : Val) (hO : O y) :
    Foot f O s (storeCell s y x) := foot_bufStore f s y x hO

/-- A step of a frame of the fragment at a call of `Vec.append` has no UB (stage AP): the
elements of the moved `Vec` go to the end of the buffer of the receiver, the buffer of the
moved `Vec` gets an empty list, and the frame goes on at the next block. -/
theorem append_step (env : Env) (tys : Tys) (bd : Body) (ca ia : CellAnn)
    (s : State) (f : Frame) (hfrag : Frag tys bd ca ia) (hat : At env tys bd ca ia s f)
    (blk : Block) (hblk : bd.blocks[f.block]? = some blk) (hend : f.stmt = blk.stmts.size)
    (fn : FnId) (ty : Array TyId) (args : Array Operand) (l : LocalId) (caps : CapArgs)
    (n : BlockId) (u : Option BlockId)
    (hk : blk.term.kind = .Call (.Fn fn ty) args ⟨l, #[]⟩ caps (some n) u)
    (d : FnDecl) (hd : env.prog.fns[fn]? = some d) (hdb : d.body = none)
    (hi : d.intrinsic = none) (hx : env.externs.find? (·.f == fn) = none)
    (hn : d.name = "Vec.append") (hch : f.chain = false)
    (hok : ∀ i0, ia[f.block]? = some (some i0) →
      AppendOk tys bd (i0.run (stmtsInit blk blk.stmts.size)) args l)
    (hO : ∀ a : Addr, IsCellS s a → ∀ x ∈ bufsAt s.heap a, O x) :
    Safe (step env) s fun _ s' =>
      (∃ g, At env tys bd ca ia s' g ∧ NewCells f g s ∧ g.body = f.body ∧ g.chain = f.chain ∧ Moved bd f g) ∧
        FootP f O s s' := by
  obtain ⟨hb, hr, ⟨blk', c0, i0, hblk', hc0, hi0, hcl, -, hinv⟩, htys⟩ := hat
  rw [hblk] at hblk'; cases hblk'
  rw [hend] at hinv
  obtain ⟨fs, hfr⟩ := hinv.top
  obtain ⟨r, x, e, rfl, hir, hre, hef0, hfree, htg, hkr, hur, hix, hxe, hfx, hfx1, hux, hkl, hef⟩ := hok i0 hi0
  -- The receiver, its target and the buffer.
  obtain ⟨ar, _, har, hvr, hra0⟩ := hinv.vrefs r hir (by simp [hre])
  obtain ⟨b, ps, w, a, rfl, hbv, hga, hdw, hcb, hrb, hxk, k0, hwk0, hok0⟩ := vref_target hinv hre har hra0 htg
  have hab : a ∈ bufsAt s.heap b ∧ ∃ vs, s.heap[a]? = some (some (.list (some e) vs)) := by
    rcases hinv.own.treeC b hcb.isCell w hbv with ⟨bs, hbs⟩ | ⟨tk, htk⟩
    · rw [bufsAt_some hbv hbs]; exact get_vec_tree _ ps _ w bs a _ hbs hga
    · subst htk; cases ps <;> simp [Val.get?, Val.part?] at hga
  obtain ⟨hab, vs, hav⟩ := hab
  have hna : ¬ IsCell s a := (hinv.own.out b a hcb.isCell hab).1
  have hra : ar ≠ a := fun e1 => hna (e1 ▸ isCell_top hinv.top har)
  -- The moved `Vec`, its cell and its buffer.
  obtain ⟨ax, c, hax, hxv⟩ := hinv.vecs x hix (by simp [hxe])
  rw [hxe] at hxv
  have hcx := isCellS_top hinv.top hax
  have hcb' : c ∈ bufsAt s.heap ax ∧ ∃ ys, s.heap[c]? = some (some (.list (some e) ys)) := by
    rcases hinv.own.treeC ax hcx.isCell _ hxv with ⟨bs, hbs⟩ | ⟨tk, htk⟩
    · rw [bufsAt_some hxv hbs]; exact get_vec_tree _ [] _ _ bs c _ hbs rfl
    · cases htk
  obtain ⟨hcbx, ys, hcv⟩ := hcb'
  have hnc : ¬ IsCell s c := (hinv.own.out ax c hcx.isCell hcbx).1
  have hnt : x ∉ (targets tys bd).getD r [] := fun h => not_target hfx hir h
  have hbx : b ≠ ax := vref_target_ne hinv hre hra0 rfl hax hnt htg
  have hac : a ≠ c := fun e1 => hinv.own.disj b ax hcb.isCell hcx.isCell hbx a hab (e1 ▸ hcbx)
  have hrx : ar ≠ ax := fun e1 => by
    have := hinv.distinct r x ar har (e1 ▸ hax)
    subst this; rw [vecOf_of_vref hre] at hxe; cases hxe
  -- The move of the receiver.
  let s1 := storeCell s ar .moved
  obtain ⟨hinv1, hf1⟩ := kill_inv (O := O) hinv r hir ar har hfree (.inr hkr) hur
  have harz : ar < s.heap.size := addr_lt hinv har
  have e1 : ∀ y, y ≠ ar → s1.heap[y]? = s.heap[y]? := fun y hy => by
    show (storeCell s ar .moved).heap[y]? = _
    rw [heap_storeCell s ar y _ harz]; simp [Ne.symm hy]
  -- The move of the `Vec`.
  have hix1 : (i0.run (stmtsInit blk blk.stmts.size) |>.run [.kill r]).has x = true := by
    simp only [Cells.run, List.foldl]
    rw [Cells.has_step]
    have : r ≠ x := fun e2 => by subst e2; rw [vecOf_of_vref hre] at hxe; cases hxe
    simp only [this]
    exact hix
  let s2 := storeCell s1 ax .moved
  obtain ⟨hinv2, hf2⟩ := kill_inv (O := O) hinv1 x hix1 ax hax hfx1 (.inl (notFits_of_vec hxe)) hux
  have haxz : ax < s1.heap.size := addr_lt hinv1 hax
  have e2 : ∀ y, y ≠ ax → s2.heap[y]? = s1.heap[y]? := fun y hy => by
    show (storeCell s1 ax .moved).heap[y]? = _
    rw [heap_storeCell s1 ax y _ haxz]; simp [Ne.symm hy]
  have h2b : s2.heap[b]? = some (some w) := by rw [e2 b hbx, e1 b (Ne.symm hrb)]; exact hbv
  have h2a : s2.heap[a]? = some (some (.list (some e) vs)) := by
    rw [e2 a (fun e3 => hna (e3 ▸ hcx.isCell)), e1 a (Ne.symm hra)]; exact hav
  have h2c : s2.heap[c]? = some (some (.list (some e) ys)) := by
    rw [e2 c (fun e3 => hnc (e3 ▸ hcx.isCell)), e1 c (fun e3 => hnc (e3 ▸ isCell_top hinv.top har))]
    exact hcv
  have h1x : s1.heap[ax]? = some (some (.vec c (some e))) := by rw [e1 ax (Ne.symm hrx)]; exact hxv
  -- No cell of `s2` owns the buffer `c`.
  have hnb1 : ∀ y, IsCell s1 y → y ≠ ax → c ∉ bufsAt s1.heap y := by
    intro y hy hyx hc
    by_cases hyr : y = ar
    · subst hyr
      have : s1.heap[y]? = some (some .moved) := by
        show (storeCell s y .moved).heap[y]? = _
        rw [heap_storeCell s y y _ harz]; simp
      rw [bufsAt_moved this] at hc; cases hc
    · have e4 : bufsAt s1.heap y = bufsAt s.heap y := bufsAt_store_other hinv.own hy
        (isCell_top hinv.top har) hyr
      rw [e4] at hc
      exact hinv.own.disj ax y hcx.isCell hy (Ne.symm hyx) c hcbx hc
  have hnb2 : ∀ y, IsCell s2 y → c ∉ bufsAt s2.heap y := by
    intro y hy hc
    by_cases hyx : y = ax
    · subst hyx
      have : s2.heap[y]? = some (some .moved) := by
        show (storeCell s1 y .moved).heap[y]? = _
        rw [heap_storeCell s1 y y _ haxz]; simp
      rw [bufsAt_moved this] at hc; cases hc
    · have e4 : bufsAt s2.heap y = bufsAt s1.heap y := bufsAt_store_other hinv1.own hy
        (isCell_top hinv1.top hax) hyx
      rw [e4] at hc
      exact hnb1 y hy hyx hc
  have hcp2 : s2.capture.getD c false = false := hinv.own.capB ax c hcx.isCell hcbx
  -- The store of an empty list to `c`.
  let s3 := storeCell s2 c (.list (some e) [])
  have hinv3 := inv_storeFree (x := .list (some e) []) hinv2 hnc hnb2 hcp2
  have hczs : c < s2.heap.size := lt_of_getElem? h2c
  have e3 : ∀ y, y ≠ c → s3.heap[y]? = s2.heap[y]? := fun y hy => by
    show (storeCell s2 c _).heap[y]? = _
    rw [heap_storeCell s2 c y _ hczs]; simp [Ne.symm hy]
  have h3b : s3.heap[b]? = some (some w) := by
    rw [e3 b (fun e4 => hnc (e4 ▸ hcb.isCell))]; exact h2b
  have h3a : s3.heap[a]? = some (some (.list (some e) vs)) := by rw [e3 a hac]; exact h2a
  have hab3 : a ∈ bufsAt s3.heap b := by
    rcases hinv3.own.treeC b hcb.isCell w h3b with ⟨bs, hbs⟩ | ⟨tk, htk⟩
    · rw [bufsAt_some h3b hbs]; exact (get_vec_tree _ ps _ w bs a _ hbs hga).1
    · subst htk; cases ps <;> simp [Val.get?, Val.part?] at hga
  -- The store of both lists to `a`.
  have hel : ∀ z ∈ vs ++ ys, ElemOk (some e) z := fun z hz => by
    rcases List.mem_append.mp hz with hz | hz
    · exact hinv.own.nolin b a hcb.isCell hab vs hav z hz
    · exact hinv.own.nolin ax c hcx.isCell hcbx ys hcv z hz
  have hops : operandsInit #[.Move ⟨r, #[]⟩, .Move ⟨x, #[]⟩] =
      Operand.initOps (.Move ⟨r, #[]⟩) ++ Operand.initOps (.Move ⟨x, #[]⟩) := by
    simp [operandsInit]
  have hi2 : ((i0.run (stmtsInit blk blk.stmts.size)).run [.kill r]).run [.kill x] =
      (i0.run (stmtsInit blk blk.stmts.size)).run (operandsInit #[.Move ⟨r, #[]⟩, .Move ⟨x, #[]⟩]) := by
    rw [hops, show ∀ (u : Cells) (p q : List CellOp), u.run (p ++ q) = (u.run p).run q from
      fun u p q => by simp only [Cells.run, List.foldl_append], run_kill_use, run_kill_use]
  have hef2 : erefFree tys bd (((i0.run (stmtsInit blk blk.stmts.size)).run [.kill r]).run [.kill x]) = true :=
    erefFree_mono (erefFree_mono hef fun _ h => has_kill_of h) fun _ h => has_kill_of h
  have hinv4 := inv_bufSet (ys := vs ++ ys) hinv3 hcb.isCell h3b hdw hab3 h3a hel
    (hinv3.own.tagsFlat hcb.isCell h3b hwk0 (hok0 hef0)) hef2
  rw [hi2] at hinv4
  let s4 := storeCell s3 a (.list (some e) (vs ++ ys))
  have hfr4 : s4.frames = .code f :: fs := by
    simp only [s4, s3, s2, s1, storeCell]; exact hfr
  have ht := native_tail (O := O) env tys bd ca ia _ f fs hfrag hb hr htys blk c0 i0 hblk hc0 hi0 hcl
    fn ty _ l caps n u hk hfr4 hch hinv4 .unit hkl .unit trivial
  -- The run of the step.
  refine (safe_congr _ _ s _ (run_step_code env s f fs bd blk hfr hb hblk)).mpr ?_
  simp only [show ¬ f.stmt < blk.stmts.size by omega, ↓reduceDIte, hk]
  show Safe ((#[.Move ⟨r, #[]⟩, .Move ⟨x, #[]⟩] : Array Operand).toList.mapM readOperand >>= fun vs =>
    callFn env fn vs ⟨l, #[]⟩ (some n)) s _
  simp only [List.mapM_cons, List.mapM_nil, bind_assoc, pure_bind]
  refine safe_bind _ _ s _ (fun v s' => v = .ref ⟨b, ps⟩ ∧ s' = s1) ?_ ?_
  · unfold Safe
    rw [run_readOperand_move s f r ar _ hinv.top (plain_of_inv hinv har) hvr]
    exact ⟨rfl, rfl⟩
  rintro v1 s1' ⟨rfl, hs1⟩
  rw [hs1]
  refine safe_bind _ _ s1 _ (fun v s' => v = .vec c (some e) ∧ s' = s2) ?_ ?_
  · unfold Safe
    rw [run_readOperand_move s1 f x ax _ hinv1.top (plain_of_inv hinv1 hax) h1x]
    exact ⟨rfl, rfl⟩
  rintro v2 s2' ⟨rfl, hs2⟩
  rw [hs2]
  have hfr2 : s2.frames = .code f :: fs := by simp only [s2, s1, storeCell]; exact hfr
  have e5 : StateT.run (ExceptT.run (callFn env fn [.ref ⟨b, ps⟩, .vec c (some e)] ⟨l, #[]⟩ (some n))) s2 =
      StateT.run (ExceptT.run (await ⟨l, #[]⟩ (some n) >>= fun _ => deliver env .unit)) s4 := by
    rw [run_callFn_append env fn d _ _ _ s2 f ⟨fs, hfr2⟩ hd hdb hi hx hn, hn, run_bind,
      run_native_append env _ s2 b a c _ _ w ps vs ys h2b hga h2a h2c hac]
  have ht' := safe_mono _ _ _ (fun _ s' =>
      (∃ g, At env tys bd ca ia s' g ∧ NewCells f g s ∧ g.body = f.body ∧ g.chain = f.chain ∧ Moved bd f g) ∧
        FootP f O s s') ht fun _ s' ⟨⟨g, hg, hgc, hgb, hgch⟩, hf4⟩ =>
      ⟨⟨g, hg, fun l' a' h => Or.inl ⟨l', by rw [← hgc]; exact h, fun hm => hgch.2.2.2.2.2 ▸ hm⟩,
        hgb, hgch⟩,
        footP_trans hf1 (footP_trans hf2 (footP_trans (foot_bufStore f s2 c _ (hO ax hcx c hcbx))
          (footP_trans (foot_bufStore f s3 a _ (hO b hcb a hab)) hf4)))⟩
  unfold Safe at ht' ⊢
  rw [e5]; exact ht'

end Weft.Safety
