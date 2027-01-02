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
    (e : VTy) (he : vecOf tys bd l = some e) (hsz : l < i.size)
    (hit : itrFree tys bd i l = true) (a0 : Addr) (bx : List Addr)
    (hx : treeBufs s.heap treeDepth (.vec a0 (some e)) = some bx) (hn : bx.Nodup)
    (hd : ∀ a', IsCell s a' → ∀ y ∈ bx, y ∉ bufsAt s.heap a')
    (ho : ∀ y ∈ bx, ¬ IsCell s y ∧ y < s.heap.size ∧ s.kept.getD y false = false)
    (hcp : ∀ y ∈ bx, s.capture.getD y false = false)
    (hfx : BufsFlat s bx) :
    FrameInv tys bd (storeCell (dropBufs s.heap s b) b (.vec a0 (some e))) f c (i.run (setOps l)) := by
  have hfr := freed_dropBufs s.heap s b
  have hbsz : b < s.heap.size := addr_lt h hb
  have hcb : IsCell s b := isCell_top h.top hb
  -- A cell of a frame is not a buffer of `b`.
  have hnB : ∀ x, IsCell s x → x ∉ bufsAt s.heap b := fun x hx hm => (h.own.out b x hcb hm).1 hx
  have hSo : ∀ y, y ≠ b → y ∉ bufsAt s.heap b →
      (storeCell (dropBufs s.heap s b) b (.vec a0 (some e))).heap[y]? = s.heap[y]? := by
    intro y hy hyB
    rw [storeCell_heap, hfr.2.2 y]
    simp [Ne.symm hy, not_mem_dropAt hyB]
  have hSb : (storeCell (dropBufs s.heap s b) b (.vec a0 (some e))).heap[b]? = some (some (.vec a0 (some e))) := by
    rw [storeCell_heap, hfr.2.1]; simp [hbsz]
  have hSk : (storeCell (dropBufs s.heap s b) b (.vec a0 (some e))).kept = s.kept := by
    show (dropBufs s.heap s b).kept = s.kept
    rw [hfr.1]
  have hSf : (storeCell (dropBufs s.heap s b) b (.vec a0 (some e))).frames = s.frames := by
    show (dropBufs s.heap s b).frames = s.frames
    rw [hfr.1]
  have hSz : (storeCell (dropBufs s.heap s b) b (.vec a0 (some e))).heap.size = s.heap.size := by
    simp [storeCell, hfr.2.1]
  -- The other cells of the frame keep their values.
  have hcell : ∀ (x : LocalId) (a : Addr), f.cells[x]? = some (some a) → x ≠ l →
      (storeCell (dropBufs s.heap s b) b (.vec a0 (some e))).heap[a]? = s.heap[a]? := by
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
    lent_mono h.lent (TailSub.of_eq (by rw [hSf])) rfl (fun _ _ => rfl), ?_, ?_, ?_,
    kmall_of h.kmall (by simp [storeCell, conts_dropBufs]) (by simp [storeCell, cur_dropBufs])
      fun x a k hx hv => by
        by_cases ne : x = l
        · subst ne; rw [hb] at hx; cases hx; rw [hSb] at hv; cases hv
        · exact ⟨hx, by rw [← hcell x a hx ne]; exact hv⟩⟩
  · obtain ⟨fs, hfs⟩ := h.top; exact ⟨fs, by rw [hSf]; exact hfs⟩
  · intro x a hx
    rw [hSk]
    obtain ⟨hk, v, hv, hcv⟩ := h.live x a hx
    by_cases ex : x = l
    · subst ex
      rw [hb] at hx; cases hx
      exact ⟨hk, .vec a0 (some e), hSb, .inr (.inl ⟨hvl, a0, _, rfl⟩)⟩
    · exact ⟨hk, v, by rw [hcell x a hx ex]; exact hv, hcv⟩
  · intro x hx hn hvn hvr ho hf hkt hsct htkt hitr hsr
    have ne : x ≠ l := fun e' => by subst e'; rw [he] at hvn; cases hvn
    rw [has_setOps i l x hsz] at hx
    simp only [Ne.symm ne, ↓reduceIte] at hx
    obtain ⟨a, v, k, ha, hv, hk, hvk⟩ := h.init x hx hn hvn hvr ho hf hkt hsct htkt hitr hsr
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
      refAt_frame hra (.of_eq (by rw [hSf])) (fun _ _ => rfl) (fun x b' hb' => Or.inl hb') ?_ ?_ ?_⟩
    · intro b' _ _ hnf ⟨w, hw, x, hx⟩
      refine keeps_of_eq (hSo b' (fun e' => hnf l (e' ▸ hb)) (hnB b' ?_))
      exact .inl ⟨w, List.mem_of_mem_tail hw, x, hx⟩
    · intro x _ a k hx hk
      have nx : x ≠ l := fun e' => by subst e'; rw [vecOf_of_kind hk] at he; cases he
      exact keeps_of_eq (hcell x a hx nx)
    · intro hre b' hl _
      exact bufKeep_drop h.own hcb (hl.isCell h.top)
        (Ne.symm (hl.ne_itr hb (fun x y h1 h2 => h.distinct x l y h1 h2) hit hr hre)) hSo
  · rw [hSk, hSz]; exact h.ksz
  · exact own_store_drop h.own hcb hbsz hx hn hd ho hcp (linOk_none rfl) hfx
  · intro x hx hvx
    by_cases ex : x = l
    · subst ex; exact ⟨b, a0, hb, by rw [he]; exact hSb⟩
    · rw [has_setOps i l x hsz] at hx
      simp only [Ne.symm ex, ↓reduceIte] at hx
      obtain ⟨a, b', ha, hv⟩ := h.vecs x hx hvx
      exact ⟨a, b', ha, by rw [hcell x a ha ex]; exact hv⟩
  · intro r hr hv
    have ne : r ≠ l := fun e' => by subst e'; rw [vrefOf_of_vec he] at hv; cases hv
    rw [has_setOps i l r hsz] at hr
    simp only [Ne.symm ne, ↓reduceIte] at hr
    obtain ⟨ar, v, har, hv', hra⟩ := h.vrefs r hr hv
    rcases hra with ⟨e1, x, b1, ps, hre, hxt, hxe, rfl, hxc⟩ | hbl
    rotate_left
    · refine ⟨ar, v, har, by rw [hcell r ar har ne]; exact hv',
        .inr (hbl.keepAt (.of_eq (by rw [hSf])) (fun x b' hx => .inl hx) ?_)⟩
      intro b' u hnf _ ⟨w, hw, y, hy⟩
      exact hSo b' (fun e' => hnf l (e' ▸ hb))
        (hnB b' (.inl ⟨w, List.mem_of_mem_tail hw, y, hy⟩))
    refine ⟨ar, .ref ⟨b1, ps⟩, har, by rw [hcell r ar har ne]; exact hv',
      .inl ⟨e1, x, b1, ps, hre, hxt, hxe, rfl, ?_⟩⟩
    rcases hxc with hc | ⟨hc, hb1⟩
    · exact .inl hc
    · refine .inr ⟨hc, fun hxi => ?_⟩
      have hh := vrefOf_heavy hre
      by_cases ex : x = l
      · subst ex; rw [hb] at hc; cases hc
        obtain ⟨rfl, e', he', rfl⟩ := hxe.nil (ownOf_of_vec he)
        rw [he] at he'; cases he'
        exact (vecIn_nil hh).mpr ⟨a0, hSb⟩
      · rw [has_setOps i l x hsz] at hxi
        simp only [Ne.symm ex, ↓reduceIte] at hxi
        exact (hb1 hxi).of_eq (hcell x b1 hc ex)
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
      · subst ey; rw [hb] at hb'; cases hb'; exact ⟨a0, by rw [he]; exact hSb⟩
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
  · refine itrs_frame h (.of_eq (by rw [hSf])) (fun r hr hv => ?_) (fun _ _ hx => .inl hx)
      fun b' _ hnf ⟨w, hw, x, hx⟩ => keeps_of_eq (hSo b' (fun e' => hnf l (e' ▸ hb))
        (hnB b' (.inl ⟨w, List.mem_of_mem_tail hw, x, hx⟩)))
    have ne : r ≠ l := fun e' => by subst e'; rw [itrOf_of_vec he] at hv; cases hv
    rw [has_setOps i l r hsz] at hr
    simp only [Ne.symm ne, ↓reduceIte] at hr
    exact ⟨hr, rfl, fun a ha => keeps_of_eq (hcell r a ha ne), fun x hx => ⟨rfl, fun a ha _ =>
      keeps_of_eq (hcell x a ha fun e' => itrFree_spec hit r hr hv (e' ▸ hx))⟩⟩
  · refine srefs_frame h (fun r hr hv => ?_) (fun _ _ hx => .inl hx) (fun x hx => ?_)
      (fun _ b' hb' hnf _ => bufKeep_drop h.own hcb hb'.isCell (fun e' => hnf l (e' ▸ hb)) hSo)
      (fun _ b' hb' => by simpa only [forkHeld_storeCell, forkHeld_dropBufs] using hb')
    · have ne : r ≠ l := fun e' => by subst e'; rw [srefOf_of_vec he] at hv; cases hv
      rw [has_setOps i l r hsz] at hr
      simp only [Ne.symm ne, ↓reduceIte] at hr
      exact ⟨hr, rfl, fun a ha => keeps_of_eq (hcell r a ha ne)⟩
    · have hxb : x ≠ b := fun e' => by rw [e', h.own.capC b hcb] at hx; cases hx
      have hxB : x ∉ bufsAt s.heap b := fun hm => by rw [h.own.capB b x hcb hm] at hx; cases hx
      refine ⟨keeps_of_eq (hSo x hxb hxB), ?_⟩
      show (dropBufs s.heap s b).capture.getD x false = true
      rw [hfr.1]; exact hx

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
      freeOf (targets tys bd) i x && !upvarL bd x && itrFree tys bd i l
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
    obtain ⟨⟨⟨⟨⟨⟨hp, hi⟩, hvl⟩, hxl⟩, hfree⟩, hux⟩, hit⟩ := h
    have hp' : px = #[] := by simpa using hp
    subst hp'
    obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp hvl
    have hvx : (vecOf tys bd x).isSome = true := by rw [hxl]; exact hvl
    obtain ⟨ax, b0, hax, hb0, hinv1, hf1⟩ :=
      move_vec_inv (O := O) hinv x hi hvx hfree (by simpa using hux)
    have haxz : ax < s.heap.size := lt_of_getElem? hb0
    have hcx : IsCell s ax := isCell_top hinv.top hax
    -- The buffers of `x` before the move.
    rw [hxl, he] at hb0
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
    have hx1 : treeBufs s1.heap treeDepth (.vec b0 (some e)) = some bs :=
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
    refine safe_bind _ _ s _ (fun v s' => v = .vec b0 (some e) ∧ s' = s1) ?_ ?_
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
      run_store_cell _ al old (.vec b0 (some e)) ho2]
    have hO1 : ∀ y ∈ bufsAt s1.heap al, O y := by
      intro y hy
      by_cases ea : al = ax
      · rw [ea, hB1x] at hy; cases hy
      · rw [hB1 al hcl1 ea] at hy; exact hO l al hal y hy
    refine ⟨store_vec_inv hinv1 l al hal e he (by rw [size_run]; exact hsz)
      (itrFree_mono hit fun r hr => (has_kill_of hr)) b0 bs hx1 hn1 hd1 ho1
      (fun y hy => hinv.own.capB ax y hcx (hB ▸ hy)) (fun y hy _ xs hxs z hz => by
        rw [hs1 y fun e' => (hout y hy).1 (e' ▸ hcx)] at hxs
        exact hinv.own.elemF hcx (hB ▸ hy) (hinv.own.tagsFlat_vec hcx hb0 (vecOf_flat he)) hxs z hz),
      foot_trans hf1 (foot_trans (foot_dropBufs f s1 al hO1) (foot_storeCell f _ l al _ hal))⟩
  | .Use (.Copy _), h => simp [vecRvOk] at h
  | .Use (.Const _), h => simp [vecRvOk] at h
  | .Ref _, h | .Binary .., h | .Unary .., h | .Aggregate .., h | .Len _, h
  | .Discriminant _, h | .ClosureIs .., h | .Concat _, h | .Iter _, h => simp [vecRvOk] at h

/-- The rvalues that a receiver local `r` can take (stages O4 and O5):
- `&x.ps` of a `Vec` local or an owning local `x` with a value, with `Field` steps `ps` to
  a part of the shape of `r`, where `x` is a target of `r`;
- `&(*x).ps` of a receiver local `x` with a value, with `Field` steps `ps` to a part of the
  shape of `r`, where each target of `x` is a target of `r`;
- a copy of a whole receiver local with a value, of the same shape, where each target of
  it is a target of `r`. -/
def vrefRvOk (tys : Tys) (bd : Body) (i : Cells) (r : LocalId) : Rvalue → Bool
  | .Ref ⟨x, px⟩ =>
    i.has x &&
    ((match fieldPath px.toList, heavyOf tys bd x, vrefOf tys bd r with
      | some js, some k0, some k => heavyPath k0 js == some k &&
          ((targets tys bd).getD r []).contains x
      | _, _, _ => false) ||
     (match derefPath px.toList, vrefOf tys bd x, vrefOf tys bd r with
      | some js, some k0, some k => heavyPath k0 js == some k &&
          ((targets tys bd).getD x []).all (fun y => ((targets tys bd).getD r []).contains y)
      | _, _, _ => false))
  | .Use (.Copy ⟨x, px⟩) =>
    px.isEmpty && i.has x && (vrefOf tys bd r).isSome && vrefOf tys bd x == vrefOf tys bd r &&
      ((targets tys bd).getD x []).all (fun y => ((targets tys bd).getD r []).contains y)
  | _ => false

/-- A part of a local with a heavy root shape is a `VecPath` of the local. -/
theorem vecPath_of_heavy {tys : Tys} {bd : Body} {x : LocalId} {k0 k : VTy} {ps : List Nat}
    (h0 : heavyOf tys bd x = some k0) (hp : heavyPath k0 ps = some k) :
    VecPath tys bd x ps k := by
  unfold heavyOf at h0
  split at h0
  · rename_i e he
    cases h0
    cases ps with
    | nil => simp only [heavyPath, Option.some.injEq] at hp; exact .inl ⟨rfl, e, he, hp.symm⟩
    | cons _ _ => simp [heavyPath] at hp
  · exact .inr ⟨k0, h0, hp⟩

/-- A part of a part of a local is a part of the local. -/
theorem VecPath.append {tys : Tys} {bd : Body} {x : LocalId} {k0 k : VTy} {ps js : List Nat}
    (h : VecPath tys bd x ps k0) (hp : heavyPath k0 js = some k) :
    VecPath tys bd x (ps ++ js) k := by
  rcases h with ⟨rfl, e, he, rfl⟩ | ⟨kr, hkr, h⟩
  · exact vecPath_of_heavy (by simp [heavyOf, he]) hp
  · exact .inr ⟨kr, hkr, by rw [heavyPath_append, h]; exact hp⟩

/-- A part with a `Vec` of a part at a path is a part at the longer path. -/
theorem VecIn.append {s : State} {b : Addr} {k0 k : VTy} {ps js : List Nat}
    (h : VecIn s b ps k0) (hk : k.vecPart = true) (hp : heavyPath k0 js = some k) :
    VecIn s b (ps ++ js) k := by
  obtain ⟨w, hw, -, kr, hh, hv, hpk⟩ := h
  exact ⟨w, hw, hk, kr, hh, hv, by rw [heavyPath_append, hpk]; exact hp⟩

/-- A reference to a part of the target of a good receiver is good for a receiver of the
shape of the part, whose targets include the targets of the first one. -/
theorem vref_part {tys : Tys} {bd : Body} {s : State} {f : Frame} {i : Cells} {x r : LocalId}
    {b : Addr} {qs js : List Nat} {k0 k : VTy}
    (h : VRefAt tys bd s f i x (.ref ⟨b, qs⟩) ∨ VRefBelow tys bd s f x (.ref ⟨b, qs⟩))
    (hx : vrefOf tys bd x = some k0) (hr : vrefOf tys bd r = some k)
    (hp : heavyPath k0 js = some k)
    (hsub : ∀ y ∈ (targets tys bd).getD x [], y ∈ (targets tys bd).getD r []) :
    VRefAt tys bd s f i r (.ref ⟨b, qs ++ js⟩) ∨ VRefBelow tys bd s f r (.ref ⟨b, qs ++ js⟩) := by
  have hkv := (vrefOf_heavy hr).vecPart
  rcases h with ⟨e, y, b', ps, hre, hyt, hye, hv, hyc⟩ | ⟨e, b', ps, hre, hv, hb, hnf, hw⟩
  · rw [hx] at hre; cases hre; cases hv
    refine .inl ⟨k, y, b, qs ++ js, hr, hsub y hyt, hye.append hp, rfl, ?_⟩
    rcases hyc with hc | ⟨hc, hb⟩
    · exact .inl hc
    · exact .inr ⟨hc, fun hyi => (hb hyi).append hkv hp⟩
  · rw [hx] at hre; cases hre; cases hv
    exact .inr ⟨k, b, qs ++ js, hr, rfl, hb.append hkv hp, hnf, hw⟩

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
      f.cells[x]? = some (some b) → VecIn s b ps e → VecIn (storeCell s a v) b ps e := by
    intro e x b ps hxe hxb hb
    exact hb.of_eq (by rw [heap_storeCell s a b v hasz]; simp [hvec x b hxe.isSome hxb])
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
    flatv_storeCell h ha hasz (fun k' hk' _ => by rw [kindOf_of_vref hrv] at hk'; cases hk'),
    itrs_set h ha hasz hsz (itrOf_of_vref hrv)
      fun _ _ _ _ => not_heavyL (vecOf_of_vref hrv) (ownOf_of_vref hrv),
    srefs_set h ha hasz hsz (srefOf_of_vref hrv),
    kmall_storeCell h.kmall hasz ha h.distinct (by rw [hvb0]; kont_no)⟩
  · intro l' a' ha'
    obtain ⟨hk', v', hv', hf'⟩ := h.live l' a' ha'
    refine ⟨hk', ?_⟩
    rw [heap_storeCell s a a' v hasz]
    by_cases he : a = a'
    · subst he
      subst hvb0
      exact ⟨.ref ⟨b0, ps0⟩, by simp, cellVal_ref _⟩
    · simp only [he, ↓reduceIte]; exact ⟨v', hv', hf'⟩
  · intro l' hl' hn hvn hvr ho hf hkt hsct htkt hitr hsr
    have hne : r ≠ l' := by
      intro e; subst e; rw [hvr] at hrv; cases hrv
    rw [has_setOps i r l' hsz] at hl'
    simp only [hne, ↓reduceIte] at hl'
    obtain ⟨a', v', k', ha', hv', hk', hvk⟩ := h.init l' hl' hn hvn hvr ho hf hkt hsct htkt hitr hsr
    refine ⟨a', v', k', ha', ?_, hk', hvk⟩
    rw [heap_storeCell s a a' v hasz]
    simp only [hval l' a' k' hk' ha', ↓reduceIte]; exact hv'
  · intro l' hl' hrk'
    have hne : r ≠ l' := fun e => by subst e; rw [refKindOf_of_vref hrv] at hrk'; cases hrk'
    rw [has_setOps i r l' hsz] at hl'
    simp only [hne, ↓reduceIte] at hl'
    obtain ⟨b, w, hb, hw, hra⟩ := h.refs l' hl' hrk'
    have hab : a ≠ b := fun e => hne (h.distinct r l' a ha (e ▸ hb))
    refine ⟨b, w, hb, by rw [heap_storeCell s a b v hasz]; simp [hab, hw], refAt_heap hra (.of_eq rfl) ?_ ?_ ?_⟩
    · intro b' _ _ hb' _
      have : a ≠ b' := fun hh => hb' r (hh ▸ ha)
      refine keeps_of_eq ?_; rw [heap_storeCell s a b' v hasz]; simp [this]
    · intro x _ a' k' w' hxa hxk hw' hwk
      rw [heap_storeCell s a a' v hasz]
      simp only [hval x a' k' hxk hxa, ↓reduceIte]; exact ⟨w', hw', hwk⟩
    · intro _ b' hl _
      exact bufKeep_storeCell h.own (isCell_top h.top ha) (hl.isCell h.top)
        (hl.ne ha (fun x y h1 h2 => h.distinct x r y h1 h2) fun _ hh => by
          rw [vecOf_of_vref hrv, ownOf_of_vref hrv] at hh; simp at hh)
  · have hT : ∀ (r' : LocalId) (w : Val), VRefAt tys bd s f i r' w ∨ VRefBelow tys bd s f r' w →
        VRefAt tys bd (storeCell s a v) f (i.run (setOps r)) r' w ∨
          VRefBelow tys bd (storeCell s a v) f r' w := by
      rintro r' w (⟨e1, x, b, ps, hre, hxt, hxe, hw, hxc⟩ | hbl)
      rotate_left
      · exact .inr (hbl.storeCell ha hasz)
      refine .inl ⟨e1, x, b, ps, hre, hxt, hxe, hw, ?_⟩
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

/-- An rvalue of `vrefRvOk` gives a good reference for `r`, with no change of the state. -/
theorem vref_rv_step (env : Env) {tys : Tys} {bd : Body} {s : State} {f : Frame}
    {c i : Cells} (hinv : FrameInv tys bd s f c i) (r : LocalId) (rv : Rvalue)
    (h : vrefRvOk tys bd i r rv = true) :
    i.run rv.initOps = i ∧ Safe (evalRvalue env rv) s fun v s' =>
      (VRefAt tys bd s' f i r v ∨ VRefBelow tys bd s' f r v) ∧ s' = s := by
  match rv, h with
  | .Ref ⟨x, px⟩, h =>
    refine ⟨by simp only [Rvalue.initOps]; exact run_usesOnly i _ (usesOnly_readOps _), ?_⟩
    simp only [vrefRvOk, Bool.and_eq_true, Bool.or_eq_true] at h
    obtain ⟨hx, h | h⟩ := h
    · -- `&x.ps`: a reference to a part of the cell of `x`.
      split at h
      · rename_i js k0 k hfp hk0 hkr
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨hpk, hxt⟩ := h
        obtain ⟨a, -, ha, -, -⟩ := heavy_cell hinv hx hk0
        have hvp := vecPath_of_heavy hk0 hpk
        have hin := (vecIn_target (P := True) hinv hvp (vrefOf_heavy hkr) hx (.inr ⟨ha, trivial⟩)).2
        unfold Safe
        rw [run_ref_path env s f x a hinv.top (plain_of_inv hinv ha) px js hfp]
        exact ⟨.inl ⟨k, x, a, js, hkr, List.mem_of_elem_eq_true hxt, hvp, rfl,
          .inr ⟨ha, fun _ => hin⟩⟩, rfl⟩
      · cases h
    · -- `&(*x).ps`: a reference to a part of the target of `x`.
      split at h
      · rename_i js k0 k hdp hk0 hkr
        simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.contains_iff_mem] at h
        obtain ⟨hpk, hsub⟩ := h
        obtain ⟨a, v, ha, hv, hra⟩ := hinv.vrefs x hx (by simp [hk0])
        obtain ⟨-, b, qs, -, rfl⟩ := vref_val hra
        unfold Safe
        rw [run_reborrow_path env s f x a ⟨b, qs⟩ hinv.top (plain_of_inv hinv ha) hv px js hdp]
        exact ⟨vref_part hra hk0 hkr hpk hsub, rfl⟩
      · cases h
  | .Use (.Copy ⟨x, px⟩), h =>
    simp only [vrefRvOk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
      List.contains_iff_mem] at h
    obtain ⟨⟨⟨⟨hp, hx⟩, hrs⟩, hxr⟩, hsub⟩ := h
    have hp' : px = #[] := by simpa using hp
    subst hp'
    obtain ⟨k, hkr⟩ := Option.isSome_iff_exists.mp hrs
    rw [hkr] at hxr
    refine ⟨?_, ?_⟩
    · simp only [Rvalue.initOps, Operand.initOps, Place.readOps]
      exact run_usesOnly i _ (fun o ho => by simp at ho; exact ⟨x, ho⟩)
    obtain ⟨a, v, ha, hv, hra⟩ := hinv.vrefs x hx (by simp [hxr])
    obtain ⟨-, b, qs, -, rfl⟩ := vref_val hra
    unfold Safe
    rw [show evalRvalue env (.Use (.Copy ⟨x, #[]⟩)) = readOperand (.Copy ⟨x, #[]⟩) from rfl,
      run_readOperand_copy s f x a _ hinv.top (plain_of_inv hinv ha) hv]
    exact ⟨by simpa using vref_part (js := []) hra hxr hkr rfl hsub, rfl⟩
  | .Use (.Move _), h | .Use (.Const _), h => simp [vrefRvOk] at h
  | .Binary .., h | .Unary .., h | .Aggregate .., h | .Len _, h
  | .Discriminant _, h | .ClosureIs .., h | .Concat _, h | .Iter _, h => simp [vrefRvOk] at h

/-- An assignment to a whole receiver local with a cell of an rvalue that gives a good
reference for the local with no UB and no change of the state. -/
theorem vref_assign_of (env : Env) {tys : Tys} {bd : Body} {s : State} {f : Frame}
    {c i : Cells} (hinv : FrameInv tys bd s f c i) (r : LocalId) (rv : Rvalue)
    (hcl : c.has r = true) (hsz : r < i.size) (hu : upvarL bd r = false)
    (hi : i.run rv.initOps = i)
    (hrv : Safe (evalRvalue env rv) s fun v s' =>
      (VRefAt tys bd s' f i r v ∨ VRefBelow tys bd s' f r v) ∧ s' = s) :
    Safe (execStmt env bd (.Assign ⟨r, #[]⟩ rv)) s fun _ s' =>
      FrameInv tys bd s' f c (i.run (StmtKind.initOps (.Assign ⟨r, #[]⟩ rv))) ∧
        Foot f O s s' := by
  have e : StateT.run (ExceptT.run (execStmt env bd (.Assign ⟨r, #[]⟩ rv))) s =
      StateT.run (ExceptT.run (evalRvalue env rv >>= fun v =>
        evalPlace ⟨r, #[]⟩ >>= fun p => load p >>= fun old => dropVal old >>= fun _ =>
          store p v)) s := rfl
  have hops : StmtKind.initOps (.Assign ⟨r, #[]⟩ rv) = rv.initOps ++ setOps r := by
    simp [StmtKind.initOps, Place.writeOps]
  rw [hops, show i.run (rv.initOps ++ setOps r) = (i.run rv.initOps).run (setOps r) by
    simp only [Cells.run, List.foldl_append], hi]
  refine (safe_congr _ _ s _ e).mpr ?_
  refine safe_bind _ _ s _ _ hrv ?_
  rintro v s' ⟨hv, hs⟩
  rw [hs] at hv ⊢
  obtain ⟨a, ha⟩ := hinv.cell r hcl
  obtain ⟨-, old, ho, hflat⟩ := hinv.live r a ha
  obtain ⟨k, -, -, hrk, -⟩ := vref_val hv
  unfold Safe
  simp only [run_bind, evalPlace, deepFuel_succ,
    run_evalPlace_local s f r a 99999 hinv.top (plain_of_inv hinv ha),
    run_load s a old ho,
    run_dropVal_flat old s (hflat.flat (vecOf_of_vref hrk) (ownOf_of_vref hrk) (fnOf_of_vref hrk)
      (tskOf_of_vref hrk)),
    run_store_cell s a old v ho]
  exact ⟨vref_store_inv hinv r a ha v hv hsz, foot_storeCell f s r a v ha⟩

/-- An assignment of an rvalue of `vrefRvOk` to a whole receiver local with a cell: no UB,
the frame invariant with the init ops of the statement, and a footprint in the frame. -/
theorem vref_assign_step (env : Env) {tys : Tys} {bd : Body} {s : State} {f : Frame}
    {c i : Cells} (hinv : FrameInv tys bd s f c i) (r : LocalId) (rv : Rvalue)
    (hcl : c.has r = true) (hsz : r < i.size) (hu : upvarL bd r = false)
    (h : vrefRvOk tys bd i r rv = true) :
    Safe (execStmt env bd (.Assign ⟨r, #[]⟩ rv)) s fun _ s' =>
      FrameInv tys bd s' f c (i.run (StmtKind.initOps (.Assign ⟨r, #[]⟩ rv))) ∧
        Foot f O s s' :=
  have h1 := vref_rv_step env hinv r rv h
  vref_assign_of env hinv r rv hcl hsz hu h1.1 h1.2

end Weft.Safety
