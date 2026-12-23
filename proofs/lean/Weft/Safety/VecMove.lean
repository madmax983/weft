/-
Moves of whole `Vec` locals (Track M, stage M6 part 4, step C).

`l = move x`, where `l` and `x` are `Vec` locals with the same element shape, moves
the buffers of `x` to `l`. The old value of `l` is dropped first, so its buffers are
freed. `store_vec_inv` gives the frame invariant after the store of a `Vec` value whose
buffers no cell owns, and `vec_assign_step` gives the step of the statement.
-/
import Weft.Safety.RefWrite

namespace Weft.Safety

open Weft.Sem Weft.IR

variable {O : Addr → Prop}

/-- The store of a `Vec` value `.vec a0` with the buffers `bx` to the cell of a `Vec`
local `l`, after the drop of its old value, keeps the frame invariant, and `l` has a
value after it. No cell owns a buffer of `bx`. -/
theorem store_vec_inv {tys : Tys} {bd : Body} {s : State} {f : Frame} {c i : Cells}
    (h : FrameInv tys bd s f c i) (l : LocalId) (b : Addr) (hb : f.cells[l]? = some (some b))
    (e : VTy) (he : vecOf tys bd l = some e) (hsz : l < i.size) (a0 : Addr) (bx : List Addr)
    (hx : treeBufs s.heap treeDepth (.vec a0) = some bx) (hn : bx.Nodup)
    (hd : ∀ a', IsCell s a' → ∀ y ∈ bx, y ∉ bufsAt s.heap a')
    (ho : ∀ y ∈ bx, ¬ IsCell s y ∧ y < s.heap.size ∧ s.kept.getD y false = false)
    (hcp : ∀ y ∈ bx, s.capture.getD y false = false)
    (hfx : BufsFlat s bx) :
    FrameInv tys bd (storeCell (dropBufs s.heap s b) b (.vec a0)) f c (i.run (setOps l)) := by
  have hfr := freed_dropBufs s.heap s b
  have hbsz : b < s.heap.size := addr_lt h hb
  have hcb : IsCell s b := isCell_top h.top hb
  -- A cell of a frame is not a buffer of `b`.
  have hnB : ∀ x, IsCell s x → x ∉ bufsAt s.heap b := fun x hx hm => (h.own.out b x hcb hm).1 hx
  have hSo : ∀ y, y ≠ b → y ∉ bufsAt s.heap b →
      (storeCell (dropBufs s.heap s b) b (.vec a0)).heap[y]? = s.heap[y]? := by
    intro y hy hyB
    rw [storeCell_heap, hfr.2.2 y]
    simp [Ne.symm hy, not_mem_dropAt hyB]
  have hSb : (storeCell (dropBufs s.heap s b) b (.vec a0)).heap[b]? = some (some (.vec a0)) := by
    rw [storeCell_heap, hfr.2.1]; simp [hbsz]
  have hSk : (storeCell (dropBufs s.heap s b) b (.vec a0)).kept = s.kept := by
    show (dropBufs s.heap s b).kept = s.kept
    rw [hfr.1]
  have hSf : (storeCell (dropBufs s.heap s b) b (.vec a0)).frames = s.frames := by
    show (dropBufs s.heap s b).frames = s.frames
    rw [hfr.1]
  have hSz : (storeCell (dropBufs s.heap s b) b (.vec a0)).heap.size = s.heap.size := by
    simp [storeCell, hfr.2.1]
  -- The other cells of the frame keep their values.
  have hcell : ∀ (x : LocalId) (a : Addr), f.cells[x]? = some (some a) → x ≠ l →
      (storeCell (dropBufs s.heap s b) b (.vec a0)).heap[a]? = s.heap[a]? := by
    intro x a hx ne
    exact hSo a (fun e' => ne (h.distinct x l a hx (e' ▸ hb))) (hnB a (isCell_top h.top hx))
  have hvl : (vecOf tys bd l).isSome = true := by simp [he]
  refine ⟨?_, h.noEnv, ?_, h.distinct, h.cell, ?_, ?_, ?_, by rw [size_run]; exact h.fsz,
    by rw [size_run]; exact h.csz, ?_, ?_, ?_, ?_, ?_,
    h.konts.keep (fun x hx hkx => ?_) (fun _ _ _ => rfl) (fun x a hx hkx ha => ?_)
      (by simp [storeCell, conts_dropBufs]),
    h.scps.keep (fun x hx hkx => ?_) (fun _ _ _ => rfl) (fun x a hx hkx ha => ?_)
      (ScopesKeep.of_eq (by simp [storeCell, scopes_dropBufs]) (by simp [storeCell, cur_dropBufs])),
    h.tsks.keep (fun x hx hkx => ?_) (fun _ _ => rfl) (fun x a hkx ha => ?_) (fun _ _ hc => hc)
      (ScopesKeep.of_eq (by simp [storeCell, scopes_dropBufs]) (by simp [storeCell, cur_dropBufs])),
    lent_mono h.lent (TailSub.of_eq (by rw [hSf])) rfl (fun _ _ => rfl), ?_⟩
  · obtain ⟨fs, hfs⟩ := h.top; exact ⟨fs, by rw [hSf]; exact hfs⟩
  · intro x a hx
    rw [hSk]
    obtain ⟨hk, v, hv, hcv⟩ := h.live x a hx
    by_cases ex : x = l
    · subst ex
      rw [hb] at hx; cases hx
      exact ⟨hk, .vec a0, hSb, .inr (.inl ⟨hvl, a0, rfl⟩)⟩
    · exact ⟨hk, v, by rw [hcell x a hx ex]; exact hv, hcv⟩
  · intro x hx hn hvn hvr ho hf hkt hsct htkt
    have ne : x ≠ l := fun e' => by subst e'; rw [he] at hvn; cases hvn
    rw [has_setOps i l x hsz] at hx
    simp only [Ne.symm ne, ↓reduceIte] at hx
    obtain ⟨a, v, k, ha, hv, hk, hvk⟩ := h.init x hx hn hvn hvr ho hf hkt hsct htkt
    exact ⟨a, v, k, ha, by rw [hcell x a ha ne]; exact hv, hk, hvk⟩
  · intro r hr hrk
    have ne : r ≠ l := fun e' => by
      subst e'
      obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hrk
      rw [vecOf_of_ref hk] at he; cases he
    rw [has_setOps i l r hsz] at hr
    simp only [Ne.symm ne, ↓reduceIte] at hr
    obtain ⟨a, v, ha, hv, hra⟩ := h.refs r hr hrk
    refine ⟨a, v, ha, by rw [hcell r a ha ne]; exact hv,
      refAt_frame hra (.of_eq (by rw [hSf])) (fun _ _ => rfl) (fun x b' hb' => Or.inl hb') ?_ ?_⟩
    · intro b' _ _ hnf ⟨w, hw, x, hx⟩
      refine keeps_of_eq (hSo b' (fun e' => hnf l (e' ▸ hb)) (hnB b' ?_))
      exact .inl ⟨w, List.mem_of_mem_tail hw, x, hx⟩
    · intro x _ a k hx hk
      have nx : x ≠ l := fun e' => by subst e'; rw [vecOf_of_kind hk] at he; cases he
      exact keeps_of_eq (hcell x a hx nx)
  · rw [hSk, hSz]; exact h.ksz
  · exact own_store_drop h.own hcb hbsz hx hn hd ho hcp (linOk_none rfl) hfx
  · intro x hx hvx
    by_cases ex : x = l
    · subst ex; exact ⟨b, a0, hb, hSb⟩
    · rw [has_setOps i l x hsz] at hx
      simp only [Ne.symm ex, ↓reduceIte] at hx
      obtain ⟨a, b', ha, hv⟩ := h.vecs x hx hvx
      exact ⟨a, b', ha, by rw [hcell x a ha ex]; exact hv⟩
  · intro r hr hv
    have ne : r ≠ l := fun e' => by subst e'; rw [vrefOf_of_vec he] at hv; cases hv
    rw [has_setOps i l r hsz] at hr
    simp only [Ne.symm ne, ↓reduceIte] at hr
    obtain ⟨ar, v, har, hv', hra⟩ := h.vrefs r hr hv
    rcases hra with ⟨e1, x, b1, ps, hre, hxt, hxe, rfl, hpk, hxc⟩ | hbl
    rotate_left
    · refine ⟨ar, v, har, by rw [hcell r ar har ne]; exact hv',
        .inr (hbl.keepAt (.of_eq (by rw [hSf])) (fun x b' hx => .inl hx) ?_)⟩
      intro b' u hnf _ ⟨w, hw, y, hy⟩
      exact hSo b' (fun e' => hnf l (e' ▸ hb))
        (hnB b' (.inl ⟨w, List.mem_of_mem_tail hw, y, hy⟩))
    refine ⟨ar, .ref ⟨b1, ps⟩, har, by rw [hcell r ar har ne]; exact hv',
      .inl ⟨e1, x, b1, ps, hre, hxt, hxe, rfl, hpk, ?_⟩⟩
    rcases hxc with hc | ⟨hc, hb1⟩
    · exact .inl hc
    · refine .inr ⟨hc, fun hxi => ?_⟩
      by_cases ex : x = l
      · subst ex; rw [hb] at hc; cases hc
        obtain ⟨rfl, -⟩ := hxe.nil (ownOf_of_vec he)
        exact vecIn_nil.mpr ⟨a0, hSb⟩
      · rw [has_setOps i l x hsz] at hxi
        simp only [Ne.symm ex, ↓reduceIte] at hxi
        obtain ⟨w1, a1, h1, hg1⟩ := hb1 hxi
        exact ⟨w1, a1, by rw [hcell x b1 hc ex]; exact h1, hg1⟩
  · intro x k hx ho
    have ne : x ≠ l := fun e' => by subst e'; rw [ownOf_of_vec he] at ho; cases ho
    rw [has_setOps i l x hsz] at hx
    simp only [Ne.symm ne, ↓reduceIte] at hx
    obtain ⟨a, v, ha, hv, hvk, hlv⟩ := h.owns x k hx ho
    exact ⟨a, v, ha, by rw [hcell x a ha ne]; exact hv, hvk, linLive_of_eq (by simp [lins_dropBufs, storeCell]) hlv⟩
  · intro x hx ho
    have ne : x ≠ l := fun e' => by subst e'; rw [fnOf_of_vec he] at ho; cases ho
    rw [has_setOps i l x hsz] at hx
    simp only [Ne.symm ne, ↓reduceIte] at hx
    obtain ⟨a, v, ha, hv, hvk, hko⟩ := h.fns x hx ho
    refine ⟨a, v, ha, by rw [hcell x a ha ne]; exact hv, hvk,
      hko.mono (fun _ y _ _ _ _ hy hya => ⟨hya, has_setOps_mono hsz hy⟩) fun _ _ ac hC =>
        hC.keep (fun hcf => ⟨keeps_of_eq ?_, ?_⟩) (fun y _ _ => ⟨rfl, fun b' hb' hyi hold => ?_⟩)
          (.of_eq (by rw [hSf])) (fun x b' hx => .inl hx) ?_⟩
    · refine hSo ac (fun e' => ?_) fun hm => ?_
      · rw [e', h.own.capC b hcb] at hcf; cases hcf
      · rw [h.own.capB b ac hcb hm] at hcf; cases hcf
    · show (dropBufs s.heap s b).capture.getD ac false = true
      rw [hfr.1]; exact hcf
    · by_cases ey : y = l
      · subst ey; rw [hb] at hb'; cases hb'; exact ⟨a0, hSb⟩
      · rw [has_setOps i l y hsz] at hyi
        simp only [Ne.symm ey, ↓reduceIte] at hyi
        obtain ⟨u, hu⟩ := hold hyi
        exact ⟨u, by rw [hcell y b' hb' ey]; exact hu⟩
    · intro b' hnf ⟨w, hw, y, hy⟩ _
      refine keeps_of_eq ?_
      exact hSo b' (fun e' => hnf l (e' ▸ hb))
        (hnB b' (.inl ⟨w, List.mem_of_mem_tail hw, y, hy⟩))
  · have ne : x ≠ l := fun e' => by subst e'; rw [kontOf_of_vec he] at hkx; cases hkx
    rw [has_setOps i l x hsz] at hx
    simpa [Ne.symm ne] using hx
  · have ne : x ≠ l := fun e' => by subst e'; rw [kontOf_of_vec he] at hkx; cases hkx
    exact keeps_of_eq (hcell x a ha ne)
  · have ne : x ≠ l := fun e' => by subst e'; rw [scpOf_of_vec he] at hkx; cases hkx
    rw [has_setOps i l x hsz] at hx
    simpa [Ne.symm ne] using hx
  · have ne : x ≠ l := fun e' => by subst e'; rw [scpOf_of_vec he] at hkx; cases hkx
    exact keeps_of_eq (hcell x a ha ne)
  · have ne : x ≠ l := fun e' => by subst e'; rw [tskOf_of_vec he] at hkx; cases hkx
    rw [has_setOps i l x hsz] at hx
    simpa [Ne.symm ne] using hx
  · have ne : x ≠ l := fun e' => by subst e'; rw [tskOf_of_vec he] at hkx; cases hkx
    exact keeps_of_eq (hcell x a ha ne)
  · intro x a v k hx hv hk hf
    by_cases ne : x = l
    · subst ne; rw [kindOf_of_vec he] at hk; cases hk
    · rw [hcell x a hx ne] at hv; exact h.flatv x a v k hx hv hk hf

/-- The drop of the buffers of a cell, with the buffers in `O`, has the footprint of
each frame. -/
theorem foot_dropBufs (f : Frame) (s : State) (a : Addr) (hO : ∀ b ∈ bufsAt s.heap a, O b) :
    Foot f O s (dropBufs s.heap s a) := by
  have hfr := freed_dropBufs s.heap s a
  refine ⟨by rw [hfr.2.1]; exact Nat.le_refl _, fun b _ _ ho => ⟨keeps_of_eq ?_, by rw [hfr.1], by rw [hfr.1]⟩,
    by rw [hfr.1], by rw [hfr.1]; exact calm_same rfl rfl, linFoot_of_eq (by rw [hfr.1])⟩
  rw [hfr.2.2 b]
  have : b ∉ bufsAt s.heap a := fun hm => ho (hO b hm)
  simp [not_mem_dropAt this]

/-- `l = move x` of two `Vec` locals with the same element shape: `x` has a value and no
reference with a value can point to it. -/
def vecRvOk (tys : Tys) (bd : Body) (i : Cells) (l : LocalId) : Rvalue → Bool
  | .Use (.Move ⟨x, px⟩) =>
    px.isEmpty && i.has x && (vecOf tys bd l).isSome && vecOf tys bd x == vecOf tys bd l &&
      freeOf (targets tys bd) i x && !upvarL bd x
  | _ => false

/-- An assignment of an rvalue of `vecRvOk` to a whole `Vec` local with a cell: no UB,
the frame invariant with the init ops of the statement, and a footprint in the frame
and the buffers of its cells. -/
theorem vec_assign_step (env : Env) {tys : Tys} {bd : Body} {s : State} {f : Frame}
    {c i : Cells} (hinv : FrameInv tys bd s f c i) (l : LocalId) (rv : Rvalue)
    (hcl : c.has l = true) (hsz : l < i.size) (hu : upvarL bd l = false)
    (h : vecRvOk tys bd i l rv = true)
    (hO : ∀ (l : LocalId) (a : Addr), f.cells[l]? = some (some a) → ∀ x ∈ bufsAt s.heap a, O x) :
    Safe (execStmt env bd (.Assign ⟨l, #[]⟩ rv)) s fun _ s' =>
      FrameInv tys bd s' f c (i.run (StmtKind.initOps (.Assign ⟨l, #[]⟩ rv))) ∧
        Foot f O s s' := by
  match rv, h with
  | .Use (.Move ⟨x, px⟩), h =>
    simp only [vecRvOk, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨hp, hi⟩, hvl⟩, hxl⟩, hfree⟩, hux⟩ := h
    have hp' : px = #[] := by simpa using hp
    subst hp'
    obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp hvl
    have hvx : (vecOf tys bd x).isSome = true := by rw [hxl]; exact hvl
    obtain ⟨ax, b0, hax, hb0, hinv1, hf1⟩ :=
      move_vec_inv (O := O) hinv x hi hvx hfree (by simpa using hux)
    have haxz : ax < s.heap.size := lt_of_getElem? hb0
    have hcx : IsCell s ax := isCell_top hinv.top hax
    -- The buffers of `x` before the move.
    rcases hinv.own.treeC ax hcx _ hb0 with ⟨bs, hbs⟩ | ⟨tk, htk⟩
    rotate_left
    · cases htk
    have hB : bufsAt s.heap ax = bs := bufsAt_some hb0 hbs
    have hout : ∀ y ∈ bs, ¬ IsCell s y ∧ y < s.heap.size ∧ s.kept.getD y false = false :=
      fun y hy => hinv.own.out ax y hcx (hB ▸ hy)
    let s1 := storeCell s ax .moved
    have hc1 : ∀ y, IsCell s1 y ↔ IsCell s y := fun _ => Iff.rfl
    have hs1 : ∀ y, y ≠ ax → s1.heap[y]? = s.heap[y]? := by
      intro y hy
      show (storeCell s ax .moved).heap[y]? = _
      rw [storeCell_heap]; simp [Ne.symm hy]
    have hB1x : bufsAt s1.heap ax = [] :=
      bufsAt_store_self hcx haxz (flat_tree _ flat_moved) (by simp)
    have hB1 : ∀ y, IsCell s y → y ≠ ax → bufsAt s1.heap y = bufsAt s.heap y :=
      fun y hy ne => bufsAt_store_other hinv.own hy hcx ne
    have hx1 : treeBufs s1.heap treeDepth (.vec b0) = some bs :=
      treeBufs_congr _ _ _ _ _ hbs fun y hy => hs1 y fun e' => (hout y hy).1 (e' ▸ hcx)
    have hd1 : ∀ a', IsCell s1 a' → ∀ y ∈ bs, y ∉ bufsAt s1.heap a' := by
      intro a' ha' y hy hm
      by_cases ea : a' = ax
      · subst ea; rw [hB1x] at hm; cases hm
      · rw [hB1 a' ha' ea] at hm
        exact hinv.own.disj ax a' hcx ha' (Ne.symm ea) y (hB ▸ hy) hm
    have ho1 : ∀ y ∈ bs, ¬ IsCell s1 y ∧ y < s1.heap.size ∧ s1.kept.getD y false = false := by
      intro y hy
      obtain ⟨o1, o2, o3⟩ := hout y hy
      exact ⟨o1, by simpa [s1, storeCell] using o2, o3⟩
    have hn1 : bs.Nodup := hB ▸ hinv.own.nodup ax hcx
    -- The run.
    have e1 : StateT.run (ExceptT.run (execStmt env bd (.Assign ⟨l, #[]⟩ (.Use (.Move ⟨x, #[]⟩))))) s =
        StateT.run (ExceptT.run (evalRvalue env (.Use (.Move ⟨x, #[]⟩)) >>= fun v =>
          evalPlace ⟨l, #[]⟩ >>= fun p => load p >>= fun old => dropVal old >>= fun _ =>
            store p v)) s := rfl
    have hops : StmtKind.initOps (.Assign ⟨l, #[]⟩ (.Use (.Move ⟨x, #[]⟩))) =
        Operand.initOps (.Move ⟨x, #[]⟩) ++ setOps l := by
      simp [StmtKind.initOps, Place.writeOps, Rvalue.initOps]
    rw [hops, show i.run (Operand.initOps (.Move ⟨x, #[]⟩) ++ setOps l) =
        (i.run (Operand.initOps (.Move ⟨x, #[]⟩))).run (setOps l) by
      simp only [Cells.run, List.foldl_append], run_kill_use]
    refine (safe_congr _ _ s _ e1).mpr ?_
    refine safe_bind _ _ s _ (fun v s' => v = .vec b0 ∧ s' = s1) ?_ ?_
    · unfold Safe
      simp only [evalRvalue]
      rw [run_readOperand_move s f x ax _ hinv.top (plain_of_inv hinv hax) hb0]
      exact ⟨rfl, rfl⟩
    rintro v s' ⟨rfl, rfl⟩
    obtain ⟨al, hal⟩ := hinv1.cell l hcl
    obtain ⟨-, old, ho, hco⟩ := hinv1.live l al hal
    have hcl1 : IsCell s1 al := isCell_top hinv1.top hal
    have hfr := freed_dropBufs s1.heap s1 al
    have ho2 : (dropBufs s1.heap s1 al).heap[al]? = some (some old) := by
      rw [hfr.2.2 al]
      have : al ∉ bufsAt s1.heap al := fun hm => (hinv1.own.out al al hcl1 hm).1 hcl1
      simp [not_mem_dropAt this]
      exact ho
    unfold Safe
    simp only [run_bind, evalPlace, deepFuel_succ,
      run_evalPlace_local s1 f l al 99999 hinv1.top (plain_of_inv hinv1 hal),
      run_load s1 al old ho, run_dropVal_cell s1 al old hinv1.own hcl1 ho (hco.notTask (tskOf_of_vec he)),
      run_store_cell _ al old (.vec b0) ho2]
    have hO1 : ∀ y ∈ bufsAt s1.heap al, O y := by
      intro y hy
      by_cases ea : al = ax
      · rw [ea, hB1x] at hy; cases hy
      · rw [hB1 al hcl1 ea] at hy; exact hO l al hal y hy
    refine ⟨store_vec_inv hinv1 l al hal e he (by rw [size_run]; exact hsz) b0 bs hx1 hn1 hd1 ho1
      (fun y hy => hinv.own.capB ax y hcx (hB ▸ hy)) (fun y hy xs hxs z hz => by
        rw [hs1 y fun e' => (hout y hy).1 (e' ▸ hcx)] at hxs
        exact hinv.own.nolin ax y hcx (hB ▸ hy) xs hxs z hz),
      foot_trans hf1 (foot_trans (foot_dropBufs f s1 al hO1) (foot_storeCell f _ l al _ hal))⟩
  | .Use (.Copy _), h => simp [vecRvOk] at h
  | .Use (.Const _), h => simp [vecRvOk] at h
  | .Ref _, h | .Binary .., h | .Unary .., h | .Aggregate .., h | .Len _, h
  | .Discriminant _, h | .ClosureIs .., h | .Concat _, h | .Iter _, h => simp [vecRvOk] at h

/-- `r = &x` of a receiver local `r` and a whole `Vec` local `x` with a value, of the
same element shape, where `x` is a target of `r`. Or `r = &x.j` of a field `j` of an
owning local `x` with a value, where the field holds a `Vec` of the element shape of
`r`, `x` is a target of `r` and no closure keeps `r` (stage O5). -/
def vrefRvOk (tys : Tys) (bd : Body) (i : Cells) (r : LocalId) : Rvalue → Bool
  | .Ref ⟨x, px⟩ =>
    px.isEmpty && i.has x && (vrefOf tys bd r).isSome && vecOf tys bd x == vrefOf tys bd r &&
      ((targets tys bd).getD r []).contains x ||
    (match px.toList, ownOf tys bd x, vrefOf tys bd r with
     | [.Field j], some k, some e => i.has x && !keptL bd r && pathKind k [j] == some (.vec e) &&
         ((targets tys bd).getD r []).contains x
     | _, _, _ => false)
  | _ => false

/-- A store of a good reference to the cell of receiver local `r` keeps the frame
invariant, and `r` has a value after it. -/
theorem vref_store_inv {tys : Tys} {bd : Body} {s : State} {f : Frame} {c i : Cells}
    (h : FrameInv tys bd s f c i) (r : LocalId) (a : Addr) (ha : f.cells[r]? = some (some a))
    (v : Val) (hv : VRefAt tys bd s f i r v ∨ VRefBelow tys bd s f r v) (hsz : r < i.size) :
    FrameInv tys bd (storeCell s a v) f c (i.run (setOps r)) := by
  have hasz : a < s.heap.size := addr_lt h ha
  obtain ⟨e0, b0, ps0, hrv, hvb0⟩ := vref_val hv
  -- The cell of a `Vec` local, of an owning local or of a local of a value shape is not `a`.
  have hvec : ∀ (x : LocalId) (b : Addr),
      (vecOf tys bd x).isSome = true ∨ (ownOf tys bd x).isSome = true →
      f.cells[x]? = some (some b) → a ≠ b := by
    intro x b hx hb e
    have := h.distinct x r b hb (e ▸ ha)
    subst this; rw [vecOf_of_vref hrv, ownOf_of_vref hrv] at hx; simp at hx
  have hval : ∀ (x : LocalId) (b : Addr) (k : VTy), kindOf tys bd x = some k →
      f.cells[x]? = some (some b) → a ≠ b := by
    intro x b k hk hb e
    have := h.distinct x r b hb (e ▸ ha)
    subst this; rw [kindOf_of_vref hrv] at hk; cases hk
  have hvt : ∀ (e : VTy) (x : LocalId) (b : Addr) (ps : List Nat), VecPath tys bd x ps e →
      f.cells[x]? = some (some b) → VecIn s b ps → VecIn (storeCell s a v) b ps := by
    intro e x b ps hxe hxb ⟨w1, a1, hb, hg⟩
    exact ⟨w1, a1, by rw [heap_storeCell s a b v hasz]; simp [hvec x b hxe.isSome hxb, hb], hg⟩
  refine ⟨topIs_storeCell s f a v h.top, h.noEnv, ?_, h.distinct, h.cell, ?_, ?_,
    by simpa [storeCell] using h.ksz, by rw [size_run]; exact h.fsz,
    by rw [size_run]; exact h.csz,
    own_store_flat h.own (isCell_top h.top ha) hasz
      (by rw [hvb0]; exact flat_ref _) (linOk_none (by rw [hvb0]; rfl)) (by rw [hvb0]; kont_ok),
    vecs_storeCell h ha hasz (.inl (vecOf_of_vref hrv))
      (fun l' hl' hne => by rw [has_setOps i r l' hsz] at hl'; simpa [Ne.symm hne] using hl'), ?_,
    owns_storeCell h ha hasz (.inl (ownOf_of_vref hrv))
      (fun l' hl' hne => by rw [has_setOps i r l' hsz] at hl'; simpa [Ne.symm hne] using hl'),
    fns_storeCell h ha hasz (.inl (fnOf_of_vref hrv))
      (fun l' hl' hne => by rw [has_setOps i r l' hsz] at hl'; simpa [Ne.symm hne] using hl')
      (fun _ hx => has_setOps_mono hsz hx)
      (fun hx _ => by rw [vecOf_of_vref hrv] at hx; cases hx),
    kontsAt_storeCell h ha hasz (.inl (kontOf_of_vref hrv))
      (fun l' hl' hne => by rw [has_setOps i r l' hsz] at hl'; simpa [Ne.symm hne] using hl'),
    scpsAt_storeCell h ha hasz (.inl (scpOf_of_vref hrv))
      (fun l' hl' hne => by rw [has_setOps i r l' hsz] at hl'; simpa [Ne.symm hne] using hl'),
    tsksAt_storeCell h ha hasz (.inl (tskOf_of_vref hrv))
      (fun l' hl' hne => by rw [has_setOps i r l' hsz] at hl'; simpa [Ne.symm hne] using hl')
      (by rw [hvb0]; intro _ e; cases e) (.inl (tskOf_of_vref hrv)), h.lent,
    flatv_storeCell h ha hasz fun k' hk' _ => by rw [kindOf_of_vref hrv] at hk'; cases hk'⟩
  · intro l' a' ha'
    obtain ⟨hk', v', hv', hf'⟩ := h.live l' a' ha'
    refine ⟨hk', ?_⟩
    rw [heap_storeCell s a a' v hasz]
    by_cases he : a = a'
    · subst he
      subst hvb0
      exact ⟨.ref ⟨b0, ps0⟩, by simp, .inl (noLin_ref _)⟩
    · simp only [he, ↓reduceIte]; exact ⟨v', hv', hf'⟩
  · intro l' hl' hn hvn hvr ho hf hkt hsct htkt
    have hne : r ≠ l' := by
      intro e; subst e; rw [hvr] at hrv; cases hrv
    rw [has_setOps i r l' hsz] at hl'
    simp only [hne, ↓reduceIte] at hl'
    obtain ⟨a', v', k', ha', hv', hk', hvk⟩ := h.init l' hl' hn hvn hvr ho hf hkt hsct htkt
    refine ⟨a', v', k', ha', ?_, hk', hvk⟩
    rw [heap_storeCell s a a' v hasz]
    simp only [hval l' a' k' hk' ha', ↓reduceIte]; exact hv'
  · intro l' hl' hrk'
    have hne : r ≠ l' := fun e => by subst e; rw [refKindOf_of_vref hrv] at hrk'; cases hrk'
    rw [has_setOps i r l' hsz] at hl'
    simp only [hne, ↓reduceIte] at hl'
    obtain ⟨b, w, hb, hw, hra⟩ := h.refs l' hl' hrk'
    have hab : a ≠ b := fun e => hne (h.distinct r l' a ha (e ▸ hb))
    refine ⟨b, w, hb, by rw [heap_storeCell s a b v hasz]; simp [hab, hw], refAt_heap hra (.of_eq rfl) ?_ ?_⟩
    · intro b' _ _ hb' _
      have : a ≠ b' := fun hh => hb' r (hh ▸ ha)
      refine keeps_of_eq ?_; rw [heap_storeCell s a b' v hasz]; simp [this]
    · intro x _ a' k' w' hxa hxk hw' hwk
      rw [heap_storeCell s a a' v hasz]
      simp only [hval x a' k' hxk hxa, ↓reduceIte]; exact ⟨w', hw', hwk⟩
  · have hT : ∀ (r' : LocalId) (w : Val), VRefAt tys bd s f i r' w ∨ VRefBelow tys bd s f r' w →
        VRefAt tys bd (storeCell s a v) f (i.run (setOps r)) r' w ∨
          VRefBelow tys bd (storeCell s a v) f r' w := by
      rintro r' w (⟨e1, x, b, ps, hre, hxt, hxe, hw, hpk, hxc⟩ | hbl)
      rotate_left
      · exact .inr (hbl.storeCell ha hasz)
      refine .inl ⟨e1, x, b, ps, hre, hxt, hxe, hw, hpk, ?_⟩
      rcases hxc with hc | ⟨hc, hb⟩
      · exact .inl hc
      · refine .inr ⟨hc, fun hxi => ?_⟩
        have hxr : x ≠ r := fun e' => by
          subst e'; exact vecPath_none (vecOf_of_vref hrv) (ownOf_of_vref hrv) hxe
        rw [has_setOps i r x hsz] at hxi
        simp only [Ne.symm hxr, ↓reduceIte] at hxi
        exact hvt e1 x b ps hxe hc (hb hxi)
    intro r' hr' hv'
    by_cases e : r' = r
    · subst e
      exact ⟨a, v, ha, by rw [heap_storeCell s a a v hasz]; simp, hT _ v hv⟩
    · rw [has_setOps i r r' hsz] at hr'
      simp only [Ne.symm e, ↓reduceIte] at hr'
      obtain ⟨ar, w, har, hw, hvw⟩ := h.vrefs r' hr' hv'
      have har' : a ≠ ar := fun h' => e (h.distinct r' r ar har (h' ▸ ha))
      exact ⟨ar, w, har, by rw [heap_storeCell s a ar _ hasz]; simp [har', hw], hT r' w hvw⟩

/-- An assignment of an rvalue of `vrefRvOk` to a whole receiver local with a cell: no UB,
the frame invariant with the init ops of the statement, and a footprint in the frame. -/
theorem vref_assign_step (env : Env) {tys : Tys} {bd : Body} {s : State} {f : Frame}
    {c i : Cells} (hinv : FrameInv tys bd s f c i) (r : LocalId) (rv : Rvalue)
    (hcl : c.has r = true) (hsz : r < i.size) (hu : upvarL bd r = false)
    (h : vrefRvOk tys bd i r rv = true) :
    Safe (execStmt env bd (.Assign ⟨r, #[]⟩ rv)) s fun _ s' =>
      FrameInv tys bd s' f c (i.run (StmtKind.initOps (.Assign ⟨r, #[]⟩ rv))) ∧
        Foot f O s s' := by
  match rv, h with
  | .Ref ⟨x, px⟩, h =>
    simp only [vrefRvOk, Bool.or_eq_true] at h
    rcases h with h | h
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨⟨⟨hp, hx⟩, hrs⟩, hxr⟩, hxt⟩ := h
      have hp' : px = #[] := by simpa using hp
      subst hp'
      obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp hrs
      rw [he] at hxr
      obtain ⟨ax, b0, hax, hb0⟩ := hinv.vecs x hx (by simp [hxr])
      have e1 : StateT.run (ExceptT.run (execStmt env bd (.Assign ⟨r, #[]⟩ (.Ref ⟨x, #[]⟩)))) s =
          StateT.run (ExceptT.run (evalRvalue env (.Ref ⟨x, #[]⟩) >>= fun v =>
            evalPlace ⟨r, #[]⟩ >>= fun p => load p >>= fun old => dropVal old >>= fun _ =>
              store p v)) s := rfl
      have hops : StmtKind.initOps (.Assign ⟨r, #[]⟩ (.Ref ⟨x, #[]⟩)) =
          Rvalue.initOps (.Ref ⟨x, #[]⟩) ++ setOps r := by
        simp [StmtKind.initOps, Place.writeOps]
      have hi : i.run (Rvalue.initOps (.Ref ⟨x, #[]⟩)) = i := by
        simp only [Rvalue.initOps, Place.readOps]
        exact run_usesOnly i _ (fun o ho => by simp at ho; exact ⟨x, ho⟩)
      rw [hops, show i.run (Rvalue.initOps (.Ref ⟨x, #[]⟩) ++ setOps r) =
          (i.run (Rvalue.initOps (.Ref ⟨x, #[]⟩))).run (setOps r) by
        simp only [Cells.run, List.foldl_append], hi]
      refine (safe_congr _ _ s _ e1).mpr ?_
      refine safe_bind _ _ s _ (fun v s' => v = .ref ⟨ax, []⟩ ∧ s' = s) ?_ ?_
      · unfold Safe
        rw [run_ref_path env s f x ax hinv.top (plain_of_inv hinv hax) #[] [] rfl]
        exact ⟨rfl, rfl⟩
      rintro v s' ⟨rfl, hs⟩
      rw [hs]
      obtain ⟨ar, har⟩ := hinv.cell r hcl
      obtain ⟨-, old, ho, hflat⟩ := hinv.live r ar har
      unfold Safe
      simp only [run_bind, evalPlace, deepFuel_succ,
        run_evalPlace_local s f r ar 99999 hinv.top (plain_of_inv hinv har),
        run_load s ar old ho, run_dropVal_flat old s (hflat.flat (vecOf_of_vref he) (ownOf_of_vref he) (fnOf_of_vref he) (tskOf_of_vref he)),
        run_store_cell s ar old _ ho]
      exact ⟨vref_store_inv hinv r ar har _
        (.inl ⟨e, x, ax, [], he, List.mem_of_elem_eq_true hxt, .inl ⟨rfl, hxr⟩, rfl, .inl rfl,
          .inr ⟨hax, fun _ => vecIn_nil.mpr ⟨b0, hb0⟩⟩⟩) hsz,
        foot_storeCell f s r ar _ har⟩
    -- `r = &x.j` of a `Vec` field `j` of an owning local `x` (stage O5).
    split at h
    · rename_i j k e hpx hk he
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h
      obtain ⟨⟨⟨hx, hkr⟩, hpk⟩, hxt⟩ := h
      have hpx' : px = #[.Field j] := by
        cases px; simp only at hpx ⊢; rw [hpx]
      subst hpx'
      obtain ⟨ax, w, hax, hw, hwk, -⟩ := hinv.owns x k hx hk
      obtain ⟨a0, hg⟩ := valOk_vecPath hk hwk (.inr ⟨k, j, rfl, hk, hpk⟩)
      have e1 : StateT.run (ExceptT.run (execStmt env bd (.Assign ⟨r, #[]⟩ (.Ref ⟨x, #[.Field j]⟩)))) s =
          StateT.run (ExceptT.run (evalRvalue env (.Ref ⟨x, #[.Field j]⟩) >>= fun v =>
            evalPlace ⟨r, #[]⟩ >>= fun p => load p >>= fun old => dropVal old >>= fun _ =>
              store p v)) s := rfl
      have hops : StmtKind.initOps (.Assign ⟨r, #[]⟩ (.Ref ⟨x, #[.Field j]⟩)) =
          Rvalue.initOps (.Ref ⟨x, #[.Field j]⟩) ++ setOps r := by
        simp [StmtKind.initOps, Place.writeOps]
      have hi : i.run (Rvalue.initOps (.Ref ⟨x, #[.Field j]⟩)) = i := by
        simp only [Rvalue.initOps, Place.readOps]
        exact run_usesOnly i _ (fun o ho => by simp at ho; exact ⟨x, ho⟩)
      rw [hops, show i.run (Rvalue.initOps (.Ref ⟨x, #[.Field j]⟩) ++ setOps r) =
          (i.run (Rvalue.initOps (.Ref ⟨x, #[.Field j]⟩))).run (setOps r) by
        simp only [Cells.run, List.foldl_append], hi]
      refine (safe_congr _ _ s _ e1).mpr ?_
      refine safe_bind _ _ s _ (fun v s' => v = .ref ⟨ax, [j]⟩ ∧ s' = s) ?_ ?_
      · unfold Safe
        rw [run_ref_path env s f x ax hinv.top (plain_of_inv hinv hax) #[.Field j] [j] rfl]
        exact ⟨rfl, rfl⟩
      rintro v s' ⟨rfl, hs⟩
      rw [hs]
      obtain ⟨ar, har⟩ := hinv.cell r hcl
      obtain ⟨-, old, ho, hflat⟩ := hinv.live r ar har
      unfold Safe
      simp only [run_bind, evalPlace, deepFuel_succ,
        run_evalPlace_local s f r ar 99999 hinv.top (plain_of_inv hinv har),
        run_load s ar old ho, run_dropVal_flat old s (hflat.flat (vecOf_of_vref he) (ownOf_of_vref he) (fnOf_of_vref he) (tskOf_of_vref he)),
        run_store_cell s ar old _ ho]
      exact ⟨vref_store_inv hinv r ar har _
        (.inl ⟨e, x, ax, [j], he, List.mem_of_elem_eq_true hxt, .inr ⟨k, j, rfl, hk, hpk⟩, rfl,
          .inr hkr, .inr ⟨hax, fun _ => ⟨w, a0, hw, hg⟩⟩⟩) hsz,
        foot_storeCell f s r ar _ har⟩
    · cases h
  | .Use _, h => simp [vrefRvOk] at h
  | .Binary .., h | .Unary .., h | .Aggregate .., h | .Len _, h
  | .Discriminant _, h | .ClosureIs .., h | .Concat _, h | .Iter _, h => simp [vrefRvOk] at h

end Weft.Safety
