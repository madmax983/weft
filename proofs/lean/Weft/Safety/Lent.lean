import Weft.Safety.Inv

/-!
# Lent cells (M10, upvar locals, step R2)

A body that `Scope` starts gets, for each upvar local, the cell of its source local in
the site frame (`bindsFor`, `mkFrame`). The child frame lends the cell: the local is in
`Frame.lent`, the frame does not own the cell, and no step of the child writes it (step
R1). `bind_inv` adds one lent cell to a frame at its entry and keeps `FrameInv`.
-/

namespace Weft.Safety
open Weft.Sem Weft.IR

theorem has_live (u : Cells) (l j : LocalId) (hl : l < u.size) :
    (u.run [.live l]).has j = if l = j then true else u.has j := by
  simp only [Cells.run, List.foldl]
  rw [Cells.has_step]
  by_cases h : l = j
  · subst h; simp [hl]
  · simp [h]

/-- The frame `f` with the lent cell `a` for its upvar local `l`. -/
def lendCell (f : Frame) (l : LocalId) (a : Addr) : Frame :=
  { f with cells := f.cells.set! l (some a), lent := l :: f.lent }

theorem lendCell_cells {f : Frame} {l : LocalId} {a : Addr} (hl : l < f.cells.size) (j : LocalId) :
    (lendCell f l a).cells[j]? = if l = j then some (some a) else f.cells[j]? := by
  simp only [lendCell]
  rw [cells_set _ _ _ _ hl]

/-- A lent cell for an upvar local `l` with no cell keeps the frame invariant. The cell
`a` is a cell of a frame below, with a value of the kind of `l` and no `kept` mark. The
other locals with a value are not references, receivers or function locals (the frame is
at its entry). -/
theorem bind_inv {tys : Tys} {bd : Body} {s : State} {f : Frame} {c i : Cells}
    {l : LocalId} {a : Addr} {k : VTy} {v : Val}
    (hinv : FrameInv tys bd s f c i) (hi : l < i.size)
    (hnone : ∀ b : Addr, f.cells[l]? ≠ some (some b))
    (hu : upvarL bd l = true) (henv : isEnvL bd l = false) (hk : kindOf tys bd l = some k)
    (hv : s.heap[a]? = some (some v)) (hvk : ValOk k v) (hka : s.kept.getD a false = false)
    (hnot : ∀ j : LocalId, f.cells[j]? ≠ some (some a))
    (hbelow : ∃ w ∈ s.frames.tail, ∃ l' : LocalId, w.cellOf l' = some a)
    (hni : ∀ r : LocalId, i.has r = true → (refKindOf tys bd r).isSome = false ∧
      (vrefOf tys bd r).isSome = false ∧ fnOf tys bd r = false) :
    FrameInv tys bd (withTop s (lendCell f l a)) (lendCell f l a)
      (c.run [.live l]) (i.run [.live l]) := by
  have hl : l < f.cells.size := hinv.fsz ▸ hi
  have hlc : l < c.size := hinv.csz ▸ hi
  have hC := lendCell_cells (a := a) hl
  have hH := heap_withTop s (lendCell f l a)
  have hK := kept_withTop s (lendCell f l a)
  have hkd := kindOf_depth hk
  refine ⟨topIs_withTop s f _ hinv.top, hinv.noEnv.cells rfl rfl (fun l' a' ha' _ => ?_), ?_, ?_,
    ?_, ?_, ?_, by rw [hH, hK]; exact hinv.ksz, by simp [lendCell, size_run, hinv.fsz],
    by simp [size_run, hinv.csz], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hC] at ha'
    by_cases he : l = l'
    · subst he; exact .inr henv
    · simp only [he, ↓reduceIte] at ha'; exact .inl ha'
  · intro l' a' ha'
    rw [hC] at ha'
    rw [hH, hK]
    by_cases he : l = l'
    · simp only [he, ↓reduceIte, Option.some.injEq] at ha'
      subst ha'
      exact ⟨.inl hka, v, hv, .inl (noLin_of_valOk' hvk hkd)⟩
    · simp only [he, ↓reduceIte] at ha'
      exact hinv.live l' a' ha'
  · intro l₁ l₂ b h₁ h₂
    rw [hC] at h₁ h₂
    by_cases e1 : l = l₁ <;> by_cases e2 : l = l₂
    · exact e1 ▸ e2
    · simp only [e2, ↓reduceIte] at h₂
      simp only [e1, ↓reduceIte, Option.some.injEq] at h₁
      subst h₁; exact absurd h₂ (hnot l₂)
    · simp only [e1, ↓reduceIte] at h₁
      simp only [e2, ↓reduceIte, Option.some.injEq] at h₂
      subst h₂; exact absurd h₁ (hnot l₁)
    · simp only [e1, e2, ↓reduceIte] at h₁ h₂
      exact hinv.distinct l₁ l₂ b h₁ h₂
  · intro l' hl'
    rw [has_live c l l' hlc] at hl'
    rw [hC]
    by_cases he : l = l'
    · exact ⟨a, by simp [he]⟩
    · simp only [he, ↓reduceIte] at hl' ⊢
      exact hinv.cell l' hl'
  · intro l' hl' hn hvn hvr ho hf hkt hsct htkt
    rw [has_live i l l' hi] at hl'
    rw [hC, hH]
    by_cases he : l = l'
    · subst he
      exact ⟨a, v, k, by simp, hv, hk, hvk⟩
    · simp only [he, ↓reduceIte] at hl' ⊢
      exact hinv.init l' hl' hn hvn hvr ho hf hkt hsct htkt
  · intro r hr hrk
    rw [has_live i l r hi] at hr
    by_cases he : l = r
    · subst he; rw [refKindOf_of_kind hk] at hrk; cases hrk
    · simp only [he, ↓reduceIte] at hr
      rw [(hni r hr).1] at hrk; cases hrk
  · refine own_cells hinv.own (heap_withTop' _ _) (kept_withTop' _ _) (capture_withTop' _ _)
      fun b hb => .inl ?_
    rcases isCell_withTop hinv.top hb with h | ⟨j, hj⟩
    · exact h
    · rw [hC] at hj
      by_cases he : l = j
      · simp only [he, ↓reduceIte, Option.some.injEq] at hj
        subst hj
        obtain ⟨w, hw, l', hw'⟩ := hbelow
        exact .inl ⟨w, List.mem_of_mem_tail hw, l', hw'⟩
      · simp only [he, ↓reduceIte] at hj
        exact isCell_top hinv.top hj
  · intro l' hl' hv0
    rw [has_live i l l' hi] at hl'
    by_cases he : l = l'
    · subst he; rw [vecOf_of_kind hk] at hv0; cases hv0
    · simp only [he, ↓reduceIte] at hl'
      obtain ⟨a', b', ha', hv'⟩ := hinv.vecs l' hl' hv0
      exact ⟨a', b', by rw [hC]; simp [he, ha'], by rw [hH]; exact hv'⟩
  · intro r hr hv0
    rw [has_live i l r hi] at hr
    by_cases he : l = r
    · subst he; rw [vrefOf_of_kind hk] at hv0; cases hv0
    · simp only [he, ↓reduceIte] at hr
      rw [(hni r hr).2.1] at hv0; cases hv0
  · intro l' kO hl' ho
    rw [has_live i l l' hi] at hl'
    by_cases he : l = l'
    · subst he; rw [ownOf_of_kind hk] at ho; cases ho
    · simp only [he, ↓reduceIte] at hl'
      obtain ⟨a', v', ha', hv', hvk', hlv⟩ := hinv.owns l' kO hl' ho
      exact ⟨a', v', by rw [hC]; simp [he, ha'], by rw [hH]; exact hv', hvk',
        linLive_of_eq (by lins_eq) hlv⟩
  · intro l' hl' ho
    rw [has_live i l l' hi] at hl'
    by_cases he : l = l'
    · subst he; rw [fnOf_of_kind hk] at ho; cases ho
    · simp only [he, ↓reduceIte] at hl'
      rw [(hni l' hl').2.2] at ho; cases ho
  · refine hinv.konts.keep (fun l' hl' hkl => ?_) (fun l' hl' hkl => ?_)
      (fun l' a' _ _ ha' => keeps_of_eq (by rw [hH])) (by simp [conts_withTop])
    · have he : l ≠ l' := fun e => by subst e; rw [kontOf_of_kind hk] at hkl; cases hkl
      rw [has_live i l l' hi] at hl'; simpa [he] using hl'
    · have he : l ≠ l' := fun e => by subst e; rw [kontOf_of_kind hk] at hkl; cases hkl
      rw [hC]; simp [he]
  · refine hinv.scps.keep (fun l' hl' hkl => ?_) (fun l' hl' hkl => ?_)
      (fun l' a' _ _ ha' => keeps_of_eq (by rw [hH]))
      (ScopesKeep.of_eq (by rw [scopes_withTop]) (by rw [cur_withTop]))
    · have he : l ≠ l' := fun e => by subst e; rw [scpOf_of_kind hk] at hkl; cases hkl
      rw [has_live i l l' hi] at hl'; simpa [he] using hl'
    · have he : l ≠ l' := fun e => by subst e; rw [scpOf_of_kind hk] at hkl; cases hkl
      rw [hC]; simp [he]
  · have hne : ∀ l', tskOf tys bd l' = true → l ≠ l' := fun l' hkl e => by
      subst e; rw [tskOf_of_kind hk] at hkl; cases hkl
    refine ⟨fun l' hl' hkl => ?_, fun l' a' t hkl ha' hb => ?_, fun l' a' w hkl ha' hb => ?_,
      fun l' a' t hkl ha' hb => ?_⟩
    · rw [has_live i l l' hi] at hl'
      simp only [hne l' hkl, ↓reduceIte] at hl'
      obtain ⟨a', t, ha', hb⟩ := hinv.tsks.1 l' hl' hkl
      exact ⟨a', t, by rw [hC]; simp [hne l' hkl, ha'], by rw [hH]; exact hb⟩
    · rw [hC] at ha'; rw [hH] at hb
      simp only [hne l' hkl, ↓reduceIte] at ha'
      exact has_live_mono c l l' (hinv.tsks.2 l' a' t hkl ha' hb)
    · rw [hC] at ha'; rw [hH] at hb
      simp only [hne l' hkl, ↓reduceIte] at ha'
      exact hinv.tsks.val l' a' w hkl ha' hb
    · rw [hC] at ha'; rw [hH] at hb
      simp only [hne l' hkl, ↓reduceIte] at ha'
      exact (hinv.tsks.res l' a' t hkl ha' hb).keep
        (ScopesKeep.of_eq (scopes_withTop _ _) (cur_withTop _ _))
  · intro j hj
    simp only [lendCell, List.mem_cons] at hj
    rcases hj with rfl | hj
    · obtain ⟨w, hw, l', hw'⟩ := hbelow
      exact ⟨hu, a, by rw [hC]; simp, w, by rw [tail_withTop']; exact hw, l', hw'⟩
    · obtain ⟨hu', b, hb, hw⟩ := hinv.lent j hj
      have hne : l ≠ j := fun e => hnone b (e ▸ hb)
      exact ⟨hu', b, by rw [hC]; simp [hne, hb], by rw [tail_withTop']; exact hw⟩

end Weft.Safety
