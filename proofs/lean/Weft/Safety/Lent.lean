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

/-- A lent cell for a local that is not an environment local keeps `EnvOk`. -/
theorem EnvOk.lend {bd : Body} {f : Frame} {l : LocalId} {a : Addr} (h : EnvOk bd f)
    (hl : l < f.cells.size) (henv : isEnvL bd l = false) : EnvOk bd (lendCell f l a) := by
  refine ⟨h.1, fun l' hl' => ?_, fun l' a' hu ha => ?_⟩
  · obtain ⟨he, hna⟩ := h.2.1 l' hl'
    refine ⟨he, fun a'' ha'' => ?_⟩
    rw [lendCell_cells hl] at ha''
    by_cases e : l = l'
    · subst e; rw [henv] at he; cases he
    · simp only [e, ↓reduceIte] at ha''; exact hna a'' ha''
  · rw [lendCell_cells hl] at ha
    show l' ∈ l :: f.lent
    by_cases e : l = l'
    · subst e; exact List.mem_cons_self ..
    · simp only [e, ↓reduceIte] at ha; exact List.mem_cons_of_mem _ (h.2.2 l' a' hu ha)

/-- A lent cell for an upvar local `l` with no cell keeps the frame invariant. The cell
`a` is a cell of a frame below, with a value of the kind of `l`. The
other locals with a value are not references, receivers or function locals (the frame is
at its entry). -/
theorem bind_inv {tys : Tys} {bd : Body} {s : State} {f : Frame} {c i : Cells}
    {l : LocalId} {a : Addr} {k : VTy} {v : Val}
    (hinv : FrameInv tys bd s f c i) (hi : l < i.size)
    (hnone : ∀ b : Addr, f.cells[l]? ≠ some (some b))
    (hu : upvarL bd l = true) (henv : isEnvL bd l = false) (hk : kindOf tys bd l = some k)
    (hv : s.heap[a]? = some (some v)) (hvk : ValOk k v)
    (hnot : ∀ j : LocalId, f.cells[j]? ≠ some (some a))
    (hbelow : ∃ w ∈ s.frames.tail, ∃ l' : LocalId, w.cellOf l' = some a)
    (hni : ∀ r : LocalId, i.has r = true → (refKindOf tys bd r).isSome = false ∧
      (vrefOf tys bd r).isSome = false ∧ fnOf tys bd r = false ∧ (itrOf tys bd r).isSome = false ∧
      (srefOf tys bd r).isSome = false) :
    FrameInv tys bd (withTop s (lendCell f l a)) (lendCell f l a)
      (c.run [.live l]) (i.run [.live l]) := by
  have hl : l < f.cells.size := hinv.fsz ▸ hi
  have hlc : l < c.size := hinv.csz ▸ hi
  have hC := lendCell_cells (a := a) hl
  have hH := heap_withTop s (lendCell f l a)
  have hK := kept_withTop s (lendCell f l a)
  have hkd := kindOf_depth hk
  refine ⟨topIs_withTop s f _ hinv.top, hinv.noEnv.lend hl henv, ?_, ?_,
    ?_, ?_, ?_, by rw [hH, hK]; exact hinv.ksz, by simp [lendCell, size_run, hinv.fsz],
    by simp [size_run, hinv.csz], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    kmall_of hinv.kmall (conts_withTop _ _) (by rw [cur_withTop]) fun j b kk hb hvb => by
      rw [hC] at hb; rw [hH] at hvb
      by_cases he : l = j
      · simp only [he, ↓reduceIte, Option.some.injEq] at hb
        subst hb; rw [hv] at hvb; cases hvb
        exact absurd rfl (noKont_of_valOk hvk hkd kk)
      · simp only [he, ↓reduceIte] at hb
        exact ⟨hb, hvb⟩⟩
  · intro l' a' ha'
    rw [hC] at ha'
    rw [hH, hK]
    by_cases he : l = l'
    · simp only [he, ↓reduceIte, Option.some.injEq] at ha'
      subst ha'
      exact ⟨.inr (.inr (he ▸ plainL_of_kind hk)), v, hv,
        he ▸ cellVal_of (noLin_of_valOk' hvk hkd) (vrefOf_of_kind hk)⟩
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
  · intro l' hl' hn hvn hvr ho hf hkt hsct htkt hitr hsr
    rw [has_live i l l' hi] at hl'
    rw [hC, hH]
    by_cases he : l = l'
    · subst he
      exact ⟨a, v, k, by simp, hv, hk, hvk⟩
    · simp only [he, ↓reduceIte] at hl' ⊢
      exact hinv.init l' hl' hn hvn hvr ho hf hkt hsct htkt hitr hsr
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
      rw [(hni l' hl').2.2.1] at ho; cases ho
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
  · intro l' a' v' k' ha' hv' hk' hf'
    rw [hC] at ha'
    rw [hH] at hv'
    by_cases he : l = l'
    · simp only [he, ↓reduceIte, Option.some.injEq] at ha'
      subst ha' he
      rw [hv] at hv'; cases hv'
      rw [hk] at hk'; cases hk'
      exact addrFree_of_flat hf' hvk
    · simp only [he, ↓reduceIte] at ha'
      exact hinv.flatv l' a' v' k' ha' hv' hk' hf'
  · intro r hr hv0
    rw [has_live i l r hi] at hr
    by_cases he : l = r
    · subst he; rw [itrOf_of_kind hk] at hv0; cases hv0
    · simp only [he, ↓reduceIte] at hr
      rw [(hni r hr).2.2.2.1] at hv0; cases hv0
  · intro r e hr hv0
    rw [has_live i l r hi] at hr
    by_cases he : l = r
    · subst he; rw [srefOf_of_kind hk] at hv0; cases hv0
    · simp only [he, ↓reduceIte] at hr
      have := (hni r hr).2.2.2.2
      rw [hv0] at this; cases this

/-- The frame `f` with the lent cells `ps` (one `lendCell` for each pair, in order). -/
def lendAll (f : Frame) (ps : List (LocalId × Addr)) : Frame :=
  ps.foldl (fun g p => lendCell g p.1 p.2) f

/-- The `live` operations of the lent locals `ps`. -/
def lendOps (ps : List (LocalId × Addr)) : List CellOp := ps.map fun p => .live p.1

theorem withTop_withTop {s : State} {f : Frame} (ht : TopIs s f) (g h : Frame) :
    withTop (withTop s g) h = withTop s h := by
  obtain ⟨fs, hfs⟩ := ht
  simp [withTop, hfs]

theorem lendCell_size (f : Frame) (l : LocalId) (a : Addr) :
    (lendCell f l a).cells.size = f.cells.size := by
  simp [lendCell]

theorem lendAll_size (f : Frame) (ps : List (LocalId × Addr)) :
    (lendAll f ps).cells.size = f.cells.size := by
  induction ps generalizing f with
  | nil => rfl
  | cons p ps ih => simp only [lendAll, List.foldl_cons] at ih ⊢; rw [ih, lendCell_size]

/-- The cells of `lendAll`: a lent local has its lent cell, another local keeps its
cell. -/
theorem lendAll_cells (f : Frame) (ps : List (LocalId × Addr))
    (hlt : ∀ p ∈ ps, p.1 < f.cells.size) (j : LocalId) :
    (lendAll f ps).cells[j]? =
      match (ps.reverse.lookup j) with
      | some a => some (some a)
      | none => f.cells[j]? := by
  induction ps generalizing f with
  | nil => simp [lendAll]
  | cons p ps ih =>
    simp only [lendAll, List.foldl_cons] at ih ⊢
    have hp : p.1 < f.cells.size := hlt p (List.mem_cons_self ..)
    rw [ih (lendCell f p.1 p.2) (fun q hq => by rw [lendCell_size]; exact hlt q (List.mem_cons_of_mem _ hq))]
    rw [List.reverse_cons, List.lookup_append]
    cases ps.reverse.lookup j with
    | some a => rfl
    | none =>
      simp only [Option.none_or]
      rw [lendCell_cells hp]
      by_cases e : p.1 = j
      · simp [List.lookup, e]
      · have : (j == p.1) = false := by simp [Ne.symm e]
        simp [List.lookup, this, e]

theorem lendAll_lent (f : Frame) (ps : List (LocalId × Addr)) :
    (lendAll f ps).lent = (ps.map Prod.fst).reverse ++ f.lent := by
  induction ps generalizing f with
  | nil => rfl
  | cons p ps ih =>
    simp only [lendAll, List.foldl_cons] at ih ⊢
    rw [ih]; simp [lendCell]

/-- Lent cells for a list of upvar locals keep the frame invariant (`bind_inv` for each
pair). The locals are distinct, and so are the cells. -/
theorem bindAll_inv {tys : Tys} {bd : Body} (ps : List (LocalId × Addr)) :
    ∀ (s : State) (f : Frame) (c i : Cells),
    FrameInv tys bd s f c i →
    (ps.map Prod.fst).Nodup → (ps.map Prod.snd).Nodup →
    (∀ p ∈ ps, p.1 < i.size ∧ (∀ b : Addr, f.cells[p.1]? ≠ some (some b)) ∧
      upvarL bd p.1 = true ∧ isEnvL bd p.1 = false ∧
      (∃ k v, kindOf tys bd p.1 = some k ∧ s.heap[p.2]? = some (some v) ∧ ValOk k v) ∧
      (∀ j : LocalId, f.cells[j]? ≠ some (some p.2)) ∧
      ∃ w ∈ s.frames.tail, ∃ l' : LocalId, w.cellOf l' = some p.2) →
    (∀ r : LocalId, i.has r = true → (refKindOf tys bd r).isSome = false ∧
      (vrefOf tys bd r).isSome = false ∧ fnOf tys bd r = false ∧ (itrOf tys bd r).isSome = false ∧
      (srefOf tys bd r).isSome = false) →
    FrameInv tys bd (withTop s (lendAll f ps)) (lendAll f ps)
      (c.run (lendOps ps)) (i.run (lendOps ps)) := by
  induction ps with
  | nil =>
    intro s f c i hinv _ _ _ _
    obtain ⟨fs, hfs⟩ := hinv.top
    have : withTop s f = s := by
      cases s; simp only [withTop] at hfs ⊢; rw [hfs]
    simpa [lendAll, lendOps, Cells.run, this] using hinv
  | cons p ps ih =>
    intro s f c i hinv hn1 hn2 hps hni
    obtain ⟨hi, hnone, hu, henv, ⟨k, v, hk, hv, hvk⟩, hnot, hbelow⟩ := hps p (List.mem_cons_self ..)
    have B := bind_inv hinv hi hnone hu henv hk hv hvk hnot hbelow hni
    have ht := hinv.top
    have hl : p.1 < f.cells.size := hinv.fsz ▸ hi
    have hC := lendCell_cells (a := p.2) hl
    rw [List.map_cons] at hn1 hn2
    have hn1' := (List.nodup_cons.mp hn1).2
    have hn2' := (List.nodup_cons.mp hn2).2
    have hn1h : p.1 ∉ ps.map Prod.fst := (List.nodup_cons.mp hn1).1
    have hn2h : p.2 ∉ ps.map Prod.snd := (List.nodup_cons.mp hn2).1
    have R := ih _ _ _ _ B hn1' hn2' (fun q hq => ?_) (fun r hr => ?_)
    · rw [withTop_withTop ht] at R
      exact R
    · obtain ⟨hi', hnone', hu', henv', ⟨k', v', hk', hv', hvk'⟩, hnot', hbelow'⟩ :=
        hps q (List.mem_cons_of_mem _ hq)
      have hq1 : p.1 ≠ q.1 := fun e => hn1h (e ▸ List.mem_map_of_mem hq)
      have hq2 : p.2 ≠ q.2 := fun e => hn2h (e ▸ List.mem_map_of_mem hq)
      refine ⟨by rw [size_run]; exact hi', fun b => ?_, hu', henv',
        ⟨k', v', hk', by rw [heap_withTop]; exact hv', hvk'⟩,
        fun j => ?_, by rw [tail_withTop']; exact hbelow'⟩
      · rw [hC]; simp only [hq1, ↓reduceIte]; exact hnone' b
      · rw [hC]
        by_cases e : p.1 = j
        · simp only [e, ↓reduceIte]; intro h; simp at h; exact hq2 h
        · simp only [e, ↓reduceIte]; exact hnot' j
    · rw [has_live i p.1 r hi] at hr
      by_cases e : p.1 = r
      · subst e
        exact ⟨by rw [refKindOf_of_kind hk]; rfl, by rw [vrefOf_of_kind hk]; rfl,
          fnOf_of_kind hk, by rw [itrOf_of_kind hk]; rfl,
        by rw [srefOf_of_kind hk]; rfl⟩
      · simp only [e, ↓reduceIte] at hr; exact hni r hr

end Weft.Safety
