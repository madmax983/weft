import Weft.Safety.MultiChain

/-!
# The `resume` of a `multi` continuation (stage MM, MM-e4b step 3)

A `resume` of a `multi` continuation keeps its frames as the template of the
continuation, and it puts a copy of them on top of the clause frame (`copyFrames`). The
copy has new cells with the values of the cells of the template. This file shows that
the copies have the facts of the parked frames: `Parked` for the frame at the `perform`
and `Chain` for the frames below it, from the facts of the template (`TParked`) and
`FrameF.copy`.
-/

namespace Weft.Safety
open Weft.Sem Weft.IR

/-- The copy of a code frame with the pairs `m` of a copy. -/
def cpF (m : List (Addr × Addr)) (g : Frame) : Frame :=
  { g with cells := (g.cells.map (·.map (cpA m))), views := (g.views.map fun (l, arr) => (l, arr.map (cpA m))), owned := (g.owned.map (cpA m)) }

theorem copyFr_code (m : List (Addr × Addr)) (km : List (Nat × Nat)) (g : Frame) :
    copyFr m km (.code g) = .code (cpF m g) := rfl

theorem copyFr_handle_nil (m : List (Addr × Addr)) (km : List (Nat × Nat)) (i : Nat)
    (c : List Clause) (o : HEnv) (hc : ∀ cl ∈ c, cl.binds = []) :
    copyFr m km (.handle i c o) = .handle i c o := by
  simp only [copyFr]
  congr 1
  conv => rhs; rw [← List.map_id c]
  refine List.map_congr_left fun cl hcl => ?_
  have e := hc cl hcl
  cases cl
  simp only at e
  subst e; rfl

/-- A copy of a frame of a flat body with the facts `FrameF` has the frame invariant, in
each state whose top frame is the copy. A cell of a foreign local is not copied: it is a
cell of a frame below, with the facts `LentCell`. -/
theorem frameF_copyInv {tys : Tys} {bd : Body} {s s2 : State} {g : Frame} {c i : Cells}
    (h : FrameF tys bd s g c i) (hfl : FlatShape tys bd) (m : List (Addr × Addr))
    (hv0 : g.views = [])
    (hcp : ∀ (l : LocalId) (x : Addr), bd.foreign l = false → g.cells[l]? = some (some x) →
      s2.heap[cpA m x]? = (s.heap[x]?).map (Option.map (cpV m)) ∧
        (s2.kept.getD (cpA m x) false = true → s.kept.getD x false = true))
    (hlc : ∀ (l : LocalId) (x : Addr), bd.foreign l = true → g.cells[l]? = some (some x) →
      cpA m x = x ∧ LentCell tys bd s2 l x ∧ ∃ w ∈ s2.frames.tail, ∃ l', w.cellOf l' = some x)
    (hinj : ∀ (l₁ l₂ : LocalId) (x y : Addr), g.cells[l₁]? = some (some x) →
      g.cells[l₂]? = some (some y) → cpA m x = cpA m y → x = y)
    (htop : TopIs s2 (cpF m g)) (hown : OwnInv s2) (hks : s2.kept.size ≤ s2.heap.size) :
    FrameInv tys bd s2 (cpF m g) c i :=
  h.copy hfl m rfl (by simp [cpF, hv0]) rfl rfl hv0 hcp hlc hinj htop hown hks

theorem cpF_cells (m : List (Addr × Addr)) (g : Frame) (l : LocalId) (a : Addr) :
    (cpF m g).cells[l]? = some (some a) ↔ ∃ x, g.cells[l]? = some (some x) ∧ a = cpA m x := by
  simp only [cpF, Array.getElem?_map]
  cases e : g.cells[l]? with
  | none => simp
  | some o =>
    cases o with
    | none => simp
    | some x => simp [eq_comm]

/-- The copy of a frame of a template that waits at a `perform` is parked: `Parked` from
`ParkedF`. -/
theorem parkedF_copy {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s s2 : State} {g : Frame} {vk : VTy}
    {ws : List SFrame} {S : List BodyId}
    (h : ParkedF env tys B ann s g vk) (hS : FlatClosed env tys ann S) (hgS : g.body ∈ S)
    (hv0 : g.views = []) (m : List (Addr × Addr))
    (hcp : ∀ bd, env.prog.bodies[g.body]? = some bd → ∀ (l : LocalId) (x : Addr),
      bd.foreign l = false → g.cells[l]? = some (some x) →
      s2.heap[cpA m x]? = (s.heap[x]?).map (Option.map (cpV m)) ∧
        (s2.kept.getD (cpA m x) false = true → s.kept.getD x false = true))
    (hlc : ∀ bd, env.prog.bodies[g.body]? = some bd → ∀ (l : LocalId) (x : Addr),
      bd.foreign l = true → g.cells[l]? = some (some x) →
      cpA m x = x ∧ LentCell tys bd s2 l x ∧ ∃ w ∈ ws, ∃ l', w.cellOf l' = some x)
    (hinj : ∀ (l₁ l₂ : LocalId) (x y : Addr), g.cells[l₁]? = some (some x) →
      g.cells[l₂]? = some (some y) → cpA m x = cpA m y → x = y)
    (hhd : ∀ k rest, ws ≠ .clause k :: rest)
    (hown : OwnInv { s2 with frames := .code (cpF m g) :: ws })
    (hks : s2.kept.size ≤ s2.heap.size) :
    Parked env tys B ann s2 (cpF m g) ws vk := by
  obtain ⟨hB, hwo, her, bd, blk, c0, i0, cap, op, args, l, n, u, h1, h2, h3, h4, h0, h5, h6,
    h7, h8, h11, hinv⟩ := h
  obtain ⟨bd', hbd', hfl, -, hloc, -, hkn, -⟩ := hS g.body hgS
  rw [h1] at hbd'; cases hbd'
  refine ⟨fun bd' hb' => ?_, hB, by simp [cpF, hwo], .inl (topKont_of_ne hhd (fun bd' hb' => by
      change env.prog.bodies[g.body]? = _ at hb'
      rw [h1] at hb'; cases hb'; exact hkn)), her, bd, blk, c0, i0, cap, op,
    args, l, n, u, h1, h2, h3, h4, h0, h5, h6, h7, h8, h11, ?_⟩
  · change env.prog.bodies[g.body]? = _ at hb'
    rw [h1] at hb'; cases hb'
    exact viewsOk_nil (by simp [cpF, hv0]) fun l => (hloc l).1
  · exact frameF_copyInv hinv hfl m hv0 (fun l x hf hx => hcp bd h1 l x hf hx)
      (fun l x hf hx => by
        obtain ⟨e1, e2, e3⟩ := hlc bd h1 l x hf hx
        exact ⟨e1, e2.keep (keeps_of_eq rfl) rfl, e3⟩) hinj ⟨ws, rfl⟩ hown hks

/-- The copy of a frame of a template that waits for body `b`: `Waits` from `WaitsF`. -/
theorem waitsF_copy {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s s2 : State} {g : Frame} {b : BodyId}
    {ws : List SFrame} {S : List BodyId}
    (h : WaitsF env tys B ann s g b) (hS : FlatClosed env tys ann S) (hgS : g.body ∈ S)
    (hv0 : g.views = []) (m : List (Addr × Addr))
    (hcp : ∀ bd, env.prog.bodies[g.body]? = some bd → ∀ (l : LocalId) (x : Addr),
      bd.foreign l = false → g.cells[l]? = some (some x) →
      s2.heap[cpA m x]? = (s.heap[x]?).map (Option.map (cpV m)) ∧
        (s2.kept.getD (cpA m x) false = true → s.kept.getD x false = true))
    (hlc : ∀ bd, env.prog.bodies[g.body]? = some bd → ∀ (l : LocalId) (x : Addr),
      bd.foreign l = true → g.cells[l]? = some (some x) →
      cpA m x = x ∧ LentCell tys bd s2 l x ∧ ∃ w ∈ ws, ∃ l', w.cellOf l' = some x)
    (hinj : ∀ (l₁ l₂ : LocalId) (x y : Addr), g.cells[l₁]? = some (some x) →
      g.cells[l₂]? = some (some y) → cpA m x = cpA m y → x = y)
    (hhd : ∀ k rest, ws ≠ .clause k :: rest)
    (hown : OwnInv { s2 with frames := .code (cpF m g) :: ws })
    (hks : s2.kept.size ≤ s2.heap.size) :
    Waits env tys B ann s2 (cpF m g) ws b := by
  obtain ⟨hB, hwo, hed, her, bd, blk, c0, i0, args, l, n, cb, h1, h2, h3, h4, h0, h5, h6,
    h7, h8, h11, h12, hinv⟩ := h
  obtain ⟨bd', hbd', hfl, -, hloc, -, hkn, -⟩ := hS g.body hgS
  rw [h1] at hbd'; cases hbd'
  refine ⟨fun bd' hb' => ?_, hB, by simp [cpF, hwo], topKont_of_ne hhd (fun bd' hb' => by
      change env.prog.bodies[g.body]? = _ at hb'
      rw [h1] at hb'; cases hb'; exact hkn), hed, her, bd, blk, c0, i0, args, l,
    n, cb, h1, h2, h3, h4, h0, h5, h6, h7, h8, h11, h12, ?_⟩
  · change env.prog.bodies[g.body]? = _ at hb'
    rw [h1] at hb'; cases hb'
    exact viewsOk_nil (by simp [cpF, hv0]) fun l => (hloc l).1
  · exact frameF_copyInv hinv hfl m hv0 (fun l x hf hx => hcp bd h1 l x hf hx)
      (fun l x hf hx => by
        obtain ⟨e1, e2, e3⟩ := hlc bd h1 l x hf hx
        exact ⟨e1, e2.keep (keeps_of_eq rfl) rfl, e3⟩) hinj ⟨ws, rfl⟩ hown hks

/-- The copies of the frames `Q` of a template and its `handle` mark, on top of the frame
`f1` that resumes: `Chain` from `ChainT`. -/
theorem chainT_copy {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s s2 : State} {i : Nat} {c : List Clause} {o : HEnv}
    {S : List BodyId} (hS : FlatClosed env tys ann S) (m : List (Addr × Addr)) (f1 : Frame)
    (ws1 : List SFrame)
    (hW : ∀ h' b W, (∀ cl ∈ c, cl.binds = []) → MarkOk env tys B ann s2 h' i c o o b W
      (.code f1 :: ws1) →
      MarkOk env tys B ann s2 h' i c o f1.henv b (Waits env tys B ann s2 f1 ws1) (.code f1 :: ws1))
    (hcf1 : Chain env tys B ann s2 f1.body f1.henv ws1) (hn : s.nextId ≤ s2.nextId)
    (hown : OwnInv s2) (hks : s2.kept.size ≤ s2.heap.size) :
    ∀ (Q : List SFrame) (b : BodyId) (h : HEnv), ChainT env tys B ann s i c o b h Q →
      (∀ w ∈ Q, ∃ cf, w = .code cf ∧ cf.body ∈ S ∧ cf.views = []) →
      (∀ w ∈ Q.map (copyFr m []) ++ .handle i c o :: .code f1 :: ws1, ∀ (l : LocalId) (a : Addr),
        w.cellOf l = some a → IsCell s2 a) →
      (∀ g, SFrame.code g ∈ Q → ∀ bd, env.prog.bodies[g.body]? = some bd →
        ∀ (l : LocalId) (x : Addr), bd.foreign l = false → g.cells[l]? = some (some x) →
        s2.heap[cpA m x]? = (s.heap[x]?).map (Option.map (cpV m)) ∧
          (s2.kept.getD (cpA m x) false = true → s.kept.getD x false = true)) →
      (∀ g, SFrame.code g ∈ Q → ∀ bd, env.prog.bodies[g.body]? = some bd →
        ∀ (l : LocalId) (x : Addr), bd.foreign l = true → g.cells[l]? = some (some x) →
        cpA m x = x ∧ LentCell tys bd s2 l x ∧ ∃ w ∈ ws1, ∃ l', w.cellOf l' = some x) →
      (∀ g, SFrame.code g ∈ Q → ∀ (l₁ l₂ : LocalId) (x y : Addr), g.cells[l₁]? = some (some x) →
        g.cells[l₂]? = some (some y) → cpA m x = cpA m y → x = y) →
      Chain env tys B ann s2 b h (Q.map (copyFr m []) ++ .handle i c o :: .code f1 :: ws1)
  | [], _, _, ⟨hf, _, hc⟩, _, _, _, _, _ => ⟨hW _ _ _ hf (hc.flat hf hn (List.mem_cons_self ..)), hcf1⟩
  | .code g :: Q, b, h, ⟨hw, he, hc⟩, hQS, hcell, hcp, hlc, hinj => by
    obtain ⟨cf, e, hgS, hv0⟩ := hQS _ (List.mem_cons_self ..)
    cases e
    have hhd : ∀ k rest, Q.map (copyFr m []) ++ .handle i c o :: .code f1 :: ws1 ≠
        .clause k :: rest := by
      intro k rest e
      cases Q with
      | nil => simp at e
      | cons q Q =>
        obtain ⟨cq, eq, -⟩ := hQS q (List.mem_cons_of_mem _ (List.mem_cons_self ..))
        subst eq
        simp [copyFr_code] at e
    refine ⟨waitsF_copy hw hS hgS hv0 m (hcp _ (List.mem_cons_self ..))
      (fun bd hb l x hf hx => by
        obtain ⟨e1, e2, w, hw', l', hl'⟩ := hlc _ (List.mem_cons_self ..) bd hb l x hf hx
        exact ⟨e1, e2, w, List.mem_append_right _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ hw')), l', hl'⟩)
      (hinj _ (List.mem_cons_self ..)) hhd (own_subC hown rfl rfl rfl fun a ⟨w, hw', l, hl⟩ =>
        hcell w (by simpa [copyFr_code] using hw') l a hl) hks, he, ?_⟩
    exact chainT_copy hS m f1 ws1 hW hcf1 hn hown hks Q _ _ hc
      (fun w hw => hQS w (List.mem_cons_of_mem _ hw))
      (fun w hw => hcell w (by simp only [List.map_cons, List.cons_append]; exact List.mem_cons_of_mem _ hw))
      (fun g hg => hcp g (List.mem_cons_of_mem _ hg))
      (fun g hg => hlc g (List.mem_cons_of_mem _ hg))
      (fun g hg => hinj g (List.mem_cons_of_mem _ hg))
  | .handle .. :: _, _, _, hc, _, _, _, _, _ => hc.elim
  | .clause .. :: _, _, _, hc, _, _, _, _, _ => hc.elim
  | .scope .. :: _, _, _, hc, _, _, _, _, _ => hc.elim
  | .timeout .. :: _, _, _, hc, _, _, _, _, _ => hc.elim
  | .sim .. :: _, _, _, hc, _, _, _, _, _ => hc.elim
  | .unwind .. :: _, _, _, hc, _, _, _, _, _ => hc.elim

theorem NoLin.linId {v : Val} (h : NoLin v) : linIdOf v = none := by
  cases v with
  | strct a vs l => exact (by simpa [NoLin, NoLinD, flatDepth] using h : l = none ∧ _).1
  | _ => rfl

/-- The value of a cell of a local of a flat shape has no linear part. -/
theorem cellVal_noLin {tys : Tys} {bd : Body} {l : LocalId} {v : Val} {k : VTy}
    (h : CellVal tys bd l v) (hk : kindOf tys bd l = some k) : NoLin v := by
  rcases h with ⟨h, -⟩ | ⟨hv, -⟩ | ⟨k', ho, -⟩ | ⟨hf, -⟩ | ⟨ht, -⟩
  · exact h
  · rw [vecOf_of_kind hk] at hv; cases hv
  · rw [ownOf_of_kind hk] at ho; cases ho
  · rw [fnOf_of_kind hk] at hf; cases hf
  · rw [tskOf_of_kind hk] at ht; cases ht

/-- A cell at or above the old heap size after a copy is a new cell: it holds the value
of a copied cell. -/
theorem copyOut_new {s s1 : State} {xs : List Addr} (hco : CopyOut s s1 xs) {a : Addr}
    {v : Val} (ha : s.heap.size ≤ a) (hv : s1.heap[a]? = some (some v)) :
    ∃ (j : Nat) (hj : j < xs.length), a = s.heap.size + j ∧ ∃ v0,
      s.heap[xs[j]]? = some (some v0) ∧ v = cpV (pairsFrom s.heap.size xs) v0 := by
  have hlt : a < s.heap.size + xs.length := by
    rw [← hco.size]; exact (Array.getElem?_eq_some_iff.mp hv).1
  have ha' : (s.heap.size : Nat) ≤ (a : Nat) := ha
  have e : s.heap.size + (a - s.heap.size) = a := Nat.add_sub_cancel' ha'
  have hj : a - s.heap.size < xs.length := Nat.sub_lt_left_of_lt_add ha' hlt
  refine ⟨a - s.heap.size, hj, e.symm, ?_⟩
  have h := hco.new _ hj
  rw [e, hv] at h
  cases e' : s.heap[xs[a - s.heap.size]]? with
  | none => rw [e'] at h; cases h
  | some o =>
    cases o with
    | none => rw [e'] at h; cases h
    | some v0 =>
      rw [e'] at h
      simp only [Option.map_some, Option.some.injEq] at h
      exact ⟨v0, rfl, h⟩

/-- A copy of a value with no linear part has no linear part. -/
theorem NoLin.cpV {v : Val} (h : NoLin v) (m : List (Addr × Addr)) : NoLin (cpV m v) := by
  cases v <;> simp_all [Weft.Safety.cpV, NoLin, NoLinD]

/-- `OwnInv` after a copy of cells whose values have no linear part: the new cells own no
buffer and hold no linear id. -/
theorem own_copyNew {s s1 S : State} {xs : List Addr} (h : OwnInv s) (hco : CopyOut s s1 xs)
    (hxc : ∀ x ∈ xs, IsCell s x)
    (hxv : ∀ x ∈ xs, ∀ v, s.heap[x]? = some (some v) → NoLin v)
    (hh : S.heap = s1.heap) (hk : S.kept = s1.kept) (hcp : S.capture = s1.capture)
    (hl : S.lins = s.lins) (hcz : s.conts.size ≤ S.conts.size)
    (hc : ∀ a, IsCell S a → IsCell s a ∨ s.heap.size ≤ a) : OwnInv S := by
  have new : ∀ a v, s.heap.size ≤ a → S.heap[a]? = some (some v) →
      ∃ (j : Nat) (hj : j < xs.length), a = s.heap.size + j ∧
        (∀ k, v = .kont k → s.heap[xs[j]]? = some (some (.kont k))) ∧ NoLin v := by
    intro a v ha hv
    rw [hh] at hv
    obtain ⟨j, hj, e, v0, hx, rfl⟩ := copyOut_new hco ha hv
    refine ⟨j, hj, e, fun k hk => ?_, (hxv _ (List.getElem_mem hj) v0 hx).cpV _⟩
    cases v0 <;> simp_all [cpV]
  have hcs : S.capture.size = s.heap.size + xs.length := by
    rw [hcp, hco.flags.2, h.csz]
  refine own_extend h (by rw [hh, hco.size]; omega) (fun a ha => ?_) (fun a ha v hv => ?_) hc
    (fun a ha => ?_) (fun a ha => by rw [hcp]; exact hco.capOld a ha)
    (by rw [hcs, hh, hco.size]) (fun a n ha hge hn => ?_) (linsUp_of_eq hl)
    (fun a k ha hv => ?_) hcz
  · rw [hh, hk]; exact ⟨hco.old a ha, hco.keptOld a ha⟩
  · obtain ⟨-, -, -, -, hn⟩ := new a v ha hv
    exact hn.flat
  · rcases Nat.lt_or_ge a s.heap.size with hlt | hge
    · rw [hcp, hco.capOld a hlt]
      exact h.capC a ((hc a ha).resolve_right (Nat.not_le.mpr hlt))
    · rcases Nat.lt_or_ge a (s.heap.size + xs.length) with hlt2 | hge2
      · cases e : S.capture.getD a false with
        | false => rfl
        | true =>
          have ha' : (s.heap.size : Nat) ≤ (a : Nat) := hge
          rw [hcp, ← Nat.add_sub_cancel' ha'] at e
          have := hco.capNew _ (Nat.sub_lt_left_of_lt_add ha' hlt2) e
          rw [h.capC _ (hxc _ (List.getElem_mem _))] at this
          cases this
      · have hle : S.capture.size ≤ a := by rw [hcs]; exact hge2
        simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none hle]
  · cases e : S.heap[a]? with
    | none => simp [cellId, e] at hn
    | some o =>
      cases o with
      | none => simp [cellId, e] at hn
      | some v =>
        obtain ⟨-, -, -, -, hnl⟩ := new a v hge e
        rw [cellId_some e, hnl.linId] at hn
        cases hn
  · obtain ⟨j, hj, -, hx, -⟩ := new a _ ha hv
    exact Nat.lt_of_lt_of_le (h.kont _ k (hxc _ (List.getElem_mem hj)) (hx k rfl)) hcz

/-! ## The facts of a template from the facts of the parked frames -/

/-- A frame of a body with no foreign local has no lent cell. -/
theorem FrameInv.lent_nil {tys : Tys} {bd : Body} {s : State} {f : Frame} {c i : Cells}
    (h : FrameInv tys bd s f c i) (hl : ∀ l, bd.foreign l = false) : f.lent = [] := by
  cases e : f.lent with
  | nil => rfl
  | cons l rest =>
    exact absurd (e ▸ List.mem_cons_self ..) (h.notLent (upvarL_of_foreign (hl l)))

/-- The frame invariant of a frame of a flat shape that waits with the init state `WaitI`
gives `FrameF`: each foreign local has a cell, and no receiver local has a value. -/
theorem FrameInv.toW {tys : Tys} {bd : Body} {s : State} {f : Frame} {c i : Cells}
    (h : FrameInv tys bd s f c i) (hfl : FlatShape tys bd) (hw : WaitI tys bd i) :
    FrameF tys bd s f c i := by
  refine h.toF (fun l hf hi => ?_) fun r hr => (hw r).2 hr
  cases hv : vecOf tys bd l with
  | none =>
    obtain ⟨a, -, -, ha, -⟩ := h.init l hi (hfl l).1 hv ((hw l).2 hi) (hfl l).2.2.1
      (hfl l).2.2.2.1 (hfl l).2.2.2.2.1 (hfl l).2.2.2.2.2.1 (hfl l).2.2.2.2.2.2.1
      (hfl l).2.2.2.2.2.2.2.1 (hfl l).2.2.2.2.2.2.2.2
    exact ⟨a, ha⟩
  | some _ =>
    obtain ⟨a, b, ha, -⟩ := h.vecs l hi (by rw [hv]; rfl)
    exact ⟨a, ha⟩

/-- `FrameF` in a state with other frames. -/
theorem FrameInv.toFS {tys : Tys} {bd : Body} {s : State} {f : Frame} {c i : Cells}
    {fs : List SFrame} (h : FrameInv tys bd { s with frames := fs } f c i) (hfl : FlatShape tys bd)
    (hw : WaitI tys bd i) : FrameF tys bd s f c i :=
  (h.toW hfl hw).keep fun _ _ _ _ => ⟨keeps_of_eq rfl, rfl⟩

/-- The facts of a parked frame of a flat body that a template keeps. -/
theorem Parked.toF {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} {g : Frame} {ws : List SFrame} {vk : VTy}
    {S : List BodyId} (h : Parked env tys B ann s g ws vk) (hS : FlatClosed env tys ann S)
    (hgS : g.body ∈ S) : ParkedF env tys B ann s g vk := by
  obtain ⟨-, hB, hwo, -, her, bd, blk, c0, i0, cap, op, args, l, n, u, h1, h2, h3, h4, h0, h5, h6,
    h7, h8, h11, hinv⟩ := h
  obtain ⟨bd', hbd', hfl, -, -, -, -, hwa⟩ := hS g.body hgS
  rw [h1] at hbd'; cases hbd'
  exact ⟨hB, hwo, her, bd, blk, c0, i0, cap, op, args, l, n, u,
    h1, h2, h3, h4, h0, h5, h6, h7, h8, h11,
    hinv.toFS hfl ((hwa _ blk i0 h2 h4 h0).1 cap op args _ n u h6)⟩

/-- The facts of a waiting frame of a flat body that a template keeps. -/
theorem Waits.toF {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} {g : Frame} {ws : List SFrame} {b : BodyId}
    {S : List BodyId} (h : Waits env tys B ann s g ws b) (hS : FlatClosed env tys ann S)
    (hgS : g.body ∈ S) : WaitsF env tys B ann s g b := by
  obtain ⟨-, hB, hwo, -, hed, her, bd, blk, c0, i0, args, l, n, cb, h1, h2, h3, h4, h0, h5, h6,
    h7, h8, h11, h12, hinv⟩ := h
  obtain ⟨bd', hbd', hfl, -, -, hterm, -, hwa⟩ := hS g.body hgS
  rw [h1] at hbd'; cases hbd'
  have hft := hterm blk (Array.mem_toList_iff.mpr (Array.mem_of_getElem? h2))
  have hwi : WaitI tys bd ((i0.run (stmtsInit blk blk.stmts.size)).run
      (args.toList.flatMap Operand.initOps)) := by
    rcases h6 with ⟨callee, caps, u, he, -⟩ | ⟨_, _, _, he, -⟩ | ⟨_, _, _, _, _, he, -⟩ |
        ⟨_, _, _, he, -⟩
    · exact (hwa _ blk i0 h2 h4 h0).2 callee args _ caps _ u he
    all_goals (rw [he] at hft; exact absurd hft (by simp [FlatTerm]))
  exact ⟨hB, hwo, hed, her, bd, blk, c0, i0, args, l, n, cb,
    h1, h2, h3, h4, h0, h5, h6, h7, h8, h11, h12, hinv.toFS hfl hwi⟩

/-- The chain of the frames `Q` of a template down to its `handle` mark, from the chain of
the parked frames. -/
theorem Chain.toT {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} {i : Nat} {c : List Clause} {o : HEnv}
    {g : Frame} {fs : List SFrame} {S : List BodyId} (hS : FlatClosed env tys ann S)
    (hf : ∀ cl ∈ c, cl.binds = []) :
    ∀ (Q : List SFrame) (b : BodyId) (h : HEnv),
      Chain env tys B ann s b h (Q ++ .handle i c o :: .code g :: fs) →
      (∀ w ∈ Q, ∃ cf, w = .code cf ∧ cf.body ∈ S) →
      ChainT env tys B ann s i c o b h Q
  | [], _, _, ⟨⟨hid, hd, h1, h2, h3, h4, _, h6, h7, h8, _⟩, _⟩, _ =>
    ⟨hf, _, hid, hd, h1, h2, h3, h4, rfl, h6, h7, h8, fun _ _ => trivial⟩
  | .code g' :: Q, _, _, ⟨hw, he, hc⟩, hQ => by
    obtain ⟨cf, e, hS'⟩ := hQ _ (List.mem_cons_self ..)
    cases e
    exact ⟨hw.toF hS hS', he, Chain.toT hS hf Q _ _ hc fun w hw => hQ w (List.mem_cons_of_mem _ hw)⟩
  | .handle .. :: _, _, _, _, hQ => by
    obtain ⟨cf, e, -⟩ := hQ _ (List.mem_cons_self ..); cases e
  | .clause .. :: _, _, _, _, hQ => by
    obtain ⟨cf, e, -⟩ := hQ _ (List.mem_cons_self ..); cases e
  | .scope .. :: _, _, _, _, hQ => by
    obtain ⟨cf, e, -⟩ := hQ _ (List.mem_cons_self ..); cases e
  | .timeout .. :: _, _, _, _, hQ => by
    obtain ⟨cf, e, -⟩ := hQ _ (List.mem_cons_self ..); cases e
  | .sim .. :: _, _, _, _, hQ => by
    obtain ⟨cf, e, -⟩ := hQ _ (List.mem_cons_self ..); cases e
  | .unwind .. :: _, _, _, _, hQ => by
    obtain ⟨cf, e, -⟩ := hQ _ (List.mem_cons_self ..); cases e

/-- A lent cell of a waiting frame has the facts `LentCell`: the frame invariant gives
them where the frame waits (`WaitI`: each foreign local has a value). -/
theorem FrameInv.lentCell {tys : Tys} {bd : Body} {s : State} {f : Frame} {c i : Cells}
    (h : FrameInv tys bd s f c i) (hw : WaitI tys bd i) {l : LocalId} {a : Addr}
    (hf : bd.foreign l = true) (ha : f.cells[l]? = some (some a)) : LentCell tys bd s l a := by
  refine ⟨h.live l a ha, fun hr hv hvr ho hfn hk hsc ht hit hsr => ?_, fun hv => ?_,
    fun v k hv hk hfl => h.flatv l a v k ha hv hk hfl, fun k hv => (h.kmall l a k ha hv).1⟩
  · obtain ⟨a', v, k, ha', hv', hk', hok⟩ := h.init l ((hw l).1 hf) hr hv hvr ho hfn hk hsc ht hit hsr
    rw [ha] at ha'; cases ha'
    exact ⟨v, k, hv', hk', hok⟩
  · obtain ⟨a', b, ha', hb⟩ := h.vecs l ((hw l).1 hf) hv
    rw [ha] at ha'; cases ha'
    exact ⟨b, hb⟩

/-- A cell of an upvar local of a frame is a cell of a frame below it (`UpLent`, `LentOk`). -/
theorem FrameInv.lentBelow {tys : Tys} {bd : Body} {s : State} {f : Frame} {c i : Cells}
    {ws : List SFrame} (h : FrameInv tys bd { s with frames := .code f :: ws } f c i)
    {l : LocalId} {a : Addr} (hu : upvarL bd l = true) (ha : f.cells[l]? = some (some a)) :
    ∃ w ∈ ws, ∃ l', w.cellOf l' = some a := by
  obtain ⟨-, a', ha', w, hw, l', hl'⟩ := h.lent l (h.noEnv.2.2 l a hu ha)
  rw [ha] at ha'; cases ha'
  exact ⟨w, hw, l', hl'⟩

/-- The facts of a lent cell of a parked frame of a flat body. -/
theorem Parked.lentCell {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} {g : Frame} {ws : List SFrame} {vk : VTy}
    {S : List BodyId} (h : Parked env tys B ann s g ws vk) (hS : FlatClosed env tys ann S)
    (hgS : g.body ∈ S) {bd : Body} (hbd : env.prog.bodies[g.body]? = some bd) {l : LocalId}
    {a : Addr} (hf : bd.foreign l = true) (ha : g.cells[l]? = some (some a)) :
    LentCell tys bd s l a ∧ ∃ w ∈ ws, ∃ l', w.cellOf l' = some a := by
  obtain ⟨-, -, -, -, -, bd', blk, c0, i0, cap, op, args, l0, n, u, h1, h2, h3, h4, h0, h5, h6,
    -, -, -, hinv⟩ := h
  rw [hbd] at h1; cases h1
  obtain ⟨bd', hbd', -, -, hloc, -, -, hwa⟩ := hS g.body hgS
  rw [hbd] at hbd'; cases hbd'
  have hwi := (hwa _ blk i0 h2 h4 h0).1 cap op args _ n u h6
  exact ⟨(hinv.lentCell hwi hf ha).keep (keeps_of_eq rfl) rfl,
    hinv.lentBelow ((hloc l).2.1 hf).1 ha⟩

/-- The facts of a lent cell of a waiting frame of a flat body. -/
theorem Waits.lentCell {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} {g : Frame} {ws : List SFrame} {b : BodyId}
    {S : List BodyId} (h : Waits env tys B ann s g ws b) (hS : FlatClosed env tys ann S)
    (hgS : g.body ∈ S) {bd : Body} (hbd : env.prog.bodies[g.body]? = some bd) {l : LocalId}
    {a : Addr} (hf : bd.foreign l = true) (ha : g.cells[l]? = some (some a)) :
    LentCell tys bd s l a ∧ ∃ w ∈ ws, ∃ l', w.cellOf l' = some a := by
  obtain ⟨-, -, -, -, -, -, bd', blk, c0, i0, args, l0, n, cb, h1, h2, h3, h4, h0, h5, h6,
    -, -, -, -, hinv⟩ := h
  rw [hbd] at h1; cases h1
  obtain ⟨bd', hbd', -, -, hloc, hterm, -, hwa⟩ := hS g.body hgS
  rw [hbd] at hbd'; cases hbd'
  have hft := hterm blk (Array.mem_toList_iff.mpr (Array.mem_of_getElem? h2))
  have hwi : WaitI tys bd ((i0.run (stmtsInit blk blk.stmts.size)).run
      (args.toList.flatMap Operand.initOps)) := by
    rcases h6 with ⟨callee, caps, u, he, -⟩ | ⟨_, _, _, he, -⟩ | ⟨_, _, _, _, _, he, -⟩ |
        ⟨_, _, _, he, -⟩
    · exact (hwa _ blk i0 h2 h4 h0).2 callee args _ caps _ u he
    all_goals (rw [he] at hft; exact absurd hft (by simp [FlatTerm]))
  exact ⟨(hinv.lentCell hwi hf ha).keep (keeps_of_eq rfl) rfl,
    hinv.lentBelow ((hloc l).2.1 hf).1 ha⟩

/-- The body of the frame above a waiting frame of a flat body is not a handled body or a
clause body (`NotHB`): the flat frame waits at a call. -/
theorem waits_notHB {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} {g : Frame} {ws : List SFrame} {b : BodyId}
    {S : List BodyId} (h : Waits env tys B ann s g ws b) (hS : FlatClosed env tys ann S)
    (hgS : g.body ∈ S) : NotHB env b := by
  obtain ⟨-, -, -, -, -, -, bd, blk, c0, i0, args, l0, n, cb, h1, h2, -, -, -, -, h6,
    -, -, -, -, -⟩ := h
  obtain ⟨bd', hbd', -, -, -, hterm, -⟩ := hS g.body hgS
  rw [h1] at hbd'; cases hbd'
  have hft := hterm blk (Array.mem_toList_iff.mpr (Array.mem_of_getElem? h2))
  rcases h6 with ⟨callee, caps, u, he, hco, hcb⟩ | ⟨_, _, _, he, -⟩ | ⟨_, _, _, _, _, he, -⟩ |
      ⟨_, _, _, he, -⟩
  · rw [he] at hft
    rcases hco with ⟨fn, ty, rfl, hnat⟩ | ⟨x, rfl⟩
    · obtain ⟨d, hd, ⟨bb, hbb, -, hnb⟩ | ⟨hbn, hin, -⟩⟩ := hft
      · rw [hcb fn ty d bb rfl hd hbb]; exact hnb
      · exact absurd hin (hnat d hd hbn)
    · exact absurd hft (by simp [FlatTerm])
  all_goals (rw [he] at hft; exact absurd hft (by simp [FlatTerm]))

/-- A body of the flat set that is not a handled body has no foreign local. -/
theorem notHB_foreign {env : Env} {tys : Tys} {ann : BodyId → CellAnn × CellAnn}
    {S : List BodyId} {b : BodyId} {bd : Body} (hS : FlatClosed env tys ann S) (hbS : b ∈ S)
    (hn : NotHB env b) (hbd : env.prog.bodies[b]? = some bd) (l : LocalId) :
    bd.foreign l = false := by
  obtain ⟨bd', hbd', -, -, hloc, -⟩ := hS b hbS
  rw [hbd] at hbd'; cases hbd'
  cases hf : bd.foreign l with
  | false => rfl
  | true =>
    obtain ⟨hid, hd, hh, e⟩ := ((hloc l).2.1 hf).2
    exact absurd e (hn hid hd hh).1

/-- The lent cells of the frames `Q` above the `handle` mark of a template are cells of the
frames `G` below the mark. Only the frame right above the mark (the handled body) can
have lent cells: the other frames run bodies that are not handled bodies. -/
theorem chain_lentG {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} {i : Nat} {c : List Clause} {o : HEnv}
    {G : List SFrame} {S : List BodyId} (hS : FlatClosed env tys ann S) :
    ∀ (Q : List SFrame) (b : BodyId) (h : HEnv),
      Chain env tys B ann s b h (Q ++ .handle i c o :: G) →
      (∀ w ∈ Q, ∃ cf, w = .code cf ∧ cf.body ∈ S) →
      (Q ≠ [] → NotHB env b) ∧ ∀ cf, SFrame.code cf ∈ Q → ∀ bd,
        env.prog.bodies[cf.body]? = some bd → ∀ (l : LocalId) (x : Addr), bd.foreign l = true →
        cf.cells[l]? = some (some x) → LentCell tys bd s l x ∧ ∃ w ∈ G, ∃ l', w.cellOf l' = some x
  | [], _, _, _, _ => ⟨fun h => absurd rfl h, fun _ hcf => by cases hcf⟩
  | .code g' :: Q, _, _, ⟨hw, _, hc⟩, hQ => by
    obtain ⟨cf, e, hS'⟩ := hQ _ (List.mem_cons_self ..)
    cases e
    have ih := chain_lentG hS Q _ _ hc fun w hw => hQ w (List.mem_cons_of_mem _ hw)
    refine ⟨fun _ => waits_notHB hw hS hS', fun cf hcf bd hbd l x hf hx => ?_⟩
    rcases List.mem_cons.mp hcf with e | hcf
    · cases e
      by_cases hQn : Q = []
      · subst hQn
        obtain ⟨h1, w, hw', l', hl'⟩ := hw.lentCell hS hS' hbd hf hx
        rcases List.mem_cons.mp hw' with rfl | hw'
        · simp [SFrame.cellOf] at hl'
        · exact ⟨h1, w, hw', l', hl'⟩
      · rw [notHB_foreign hS hS' (ih.1 hQn) hbd l] at hf; cases hf
    · exact ih.2 cf hcf bd hbd l x hf hx
  | .handle .. :: _, _, _, _, hQ => by
    obtain ⟨cf, e, -⟩ := hQ _ (List.mem_cons_self ..); cases e
  | .clause .. :: _, _, _, _, hQ => by
    obtain ⟨cf, e, -⟩ := hQ _ (List.mem_cons_self ..); cases e
  | .scope .. :: _, _, _, _, hQ => by
    obtain ⟨cf, e, -⟩ := hQ _ (List.mem_cons_self ..); cases e
  | .timeout .. :: _, _, _, _, hQ => by
    obtain ⟨cf, e, -⟩ := hQ _ (List.mem_cons_self ..); cases e
  | .sim .. :: _, _, _, _, hQ => by
    obtain ⟨cf, e, -⟩ := hQ _ (List.mem_cons_self ..); cases e
  | .unwind .. :: _, _, _, _, hQ => by
    obtain ⟨cf, e, -⟩ := hQ _ (List.mem_cons_self ..); cases e

/-- The own parts of two frames with `Disj` have no cell in common. -/
theorem Disj.strip {x y : SFrame} (h : Disj x y) : DisjR (stripF x) (stripF y) := by
  intro l₁ l₂ a h₁ h₂
  rw [cellOf_stripF] at h₁ h₂
  exact h l₁ l₂ a h₁ (ownCell_cellOf h₂)

/-- `DisjR` for the own part of the first frame. -/
theorem DisjR.stripL {x y : SFrame} (h : DisjR x y) : DisjR (stripF x) y := by
  intro l₁ l₂ a h₁ h₂
  rw [cellOf_stripF] at h₁
  exact h l₁ l₂ a (ownCell_cellOf h₁) h₂

/-- The value of a receiver local of a flat shape that is not foreign is `.moved` or a
reference. -/
theorem cellVal_vref {tys : Tys} {bd : Body} {l : LocalId} {v : Val} (hfl : FlatShape tys bd)
    (hf : bd.foreign l = false) (hr : (vrefOf tys bd l).isSome = true)
    (h : CellVal tys bd l v) : RefOrFree v := by
  rcases h with ⟨-, h⟩ | ⟨hv, -⟩ | ⟨k', ho, -⟩ | ⟨hfn, -⟩ | ⟨ht, -⟩
  · rcases h hr with rfl | ⟨p, rfl⟩
    · exact .inl (addrFree_moved _)
    · exact .inr ⟨p, rfl⟩
  · rcases (hfl l).2.1 with e | e
    · rw [e] at hv; cases hv
    · rw [hf] at e; cases e
  · rw [(hfl l).2.2.1] at ho; cases ho
  · rw [(hfl l).2.2.2.1] at hfn; cases hfn
  · rw [(hfl l).2.2.2.2.2.2.1] at ht; cases ht

/-- The value of a local of a flat shape that is not foreign has no linear part. -/
theorem cellVal_noLinF {tys : Tys} {bd : Body} {l : LocalId} {v : Val} (hfl : FlatShape tys bd)
    (hf : bd.foreign l = false) (h : CellVal tys bd l v) : NoLin v := by
  rcases h with ⟨h, -⟩ | ⟨hv, -⟩ | ⟨k', ho, -⟩ | ⟨hfn, -⟩ | ⟨ht, -⟩
  · exact h
  · rcases (hfl l).2.1 with e | e
    · rw [e] at hv; cases hv
    · rw [hf] at e; cases e
  · rw [(hfl l).2.2.1] at ho; cases ho
  · rw [(hfl l).2.2.2.1] at hfn; cases hfn
  · rw [(hfl l).2.2.2.2.2.2.1] at ht; cases ht

/-- Each own cell of a frame of a flat body holds a value with no address or a reference,
if the init state of the frame has a flag for each local. -/
theorem FrameF.refOrFree {env : Env} {tys : Tys} {ann : BodyId → CellAnn × CellAnn}
    {S : List BodyId} {bd : Body} {s : State}
    {g : Frame} {c i : Cells} (h : FrameF tys bd s g c i) (hS : FlatClosed env tys ann S)
    (hgS : g.body ∈ S) (hb : env.prog.bodies[g.body]? = some bd) (hsz : i.size = bd.locals.size)
    (l : LocalId) (a : Addr) (v : Val) (hf : bd.foreign l = false)
    (ha : g.cells[l]? = some (some a))
    (hv : s.heap[a]? = some (some v)) : RefOrFree v := by
  obtain ⟨bd', hbd', hfl, hkd, hloc, -⟩ := hS g.body hgS
  rw [hb] at hbd'; cases hbd'
  have hl : l < bd.locals.size := by
    rw [← hsz, ← h.fsz]; exact (Array.getElem?_eq_some_iff.mp ha).1
  rcases hkd l hl hf with hk | hr
  · obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hk
    exact .inl (h.flatv l a v k hf ha hv hk ((hloc l).2.2 k hk))
  · obtain ⟨-, v', hv', hcv⟩ := h.live l a hf ha
    rw [hv] at hv'; cases hv'
    exact cellVal_vref hfl hf hr hcv

/-- Each own cell of a parked frame of a flat body holds a value with no address or a
reference. -/
theorem ParkedF.refOrFree {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} {g : Frame} {vk : VTy} {S : List BodyId}
    {bd : Body} (hP : ProgFrag env tys B ann) (h : ParkedF env tys B ann s g vk)
    (hS : FlatClosed env tys ann S) (hgS : g.body ∈ S) (hb : env.prog.bodies[g.body]? = some bd)
    (l : LocalId) (a : Addr) (v : Val) (hf : bd.foreign l = false)
    (ha : g.cells[l]? = some (some a)) (hv : s.heap[a]? = some (some v)) : RefOrFree v := by
  obtain ⟨hB, -, -, bd', blk, c0, i0, _, _, _, _, _, _, h1, h2, -, h4, -, -, -, -, -, -, hinv⟩ := h
  rw [h1] at hb; cases hb
  have hfr := (frag_unique hP g.body bd hB h1).1
  have hlt : g.block < bd.blocks.size := lt_of_getElem? h2
  have e : bd.blocks[g.block] = blk := by
    rw [Array.getElem?_eq_getElem hlt] at h2; exact Option.some.inj h2
  have hsz := ((e ▸ hfr.init.2.2 g.block hlt) i0 h4).1
  exact hinv.refOrFree hS hgS h1 (by rw [size_run, size_run]; exact hsz) l a v hf ha hv

/-- Each own cell of a waiting frame of a flat body holds a value with no address or a
reference. -/
theorem WaitsF.refOrFree {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} {g : Frame} {b : BodyId} {S : List BodyId}
    {bd : Body} (hP : ProgFrag env tys B ann) (h : WaitsF env tys B ann s g b)
    (hS : FlatClosed env tys ann S) (hgS : g.body ∈ S) (hb : env.prog.bodies[g.body]? = some bd)
    (l : LocalId) (a : Addr) (v : Val) (hf : bd.foreign l = false)
    (ha : g.cells[l]? = some (some a)) (hv : s.heap[a]? = some (some v)) : RefOrFree v := by
  obtain ⟨hB, -, -, -, bd', blk, c0, i0, _, _, _, _, h1, h2, -, h4, -, -, -, -, -, -, -, hinv⟩ := h
  rw [h1] at hb; cases hb
  have hfr := (frag_unique hP g.body bd hB h1).1
  have hlt : g.block < bd.blocks.size := lt_of_getElem? h2
  have e : bd.blocks[g.block] = blk := by
    rw [Array.getElem?_eq_getElem hlt] at h2; exact Option.some.inj h2
  have hsz := ((e ▸ hfr.init.2.2 g.block hlt) i0 h4).1
  exact hinv.refOrFree hS hgS h1 (by rw [size_run, size_run]; exact hsz) l a v hf ha hv

/-- An own cell of a frame of a flat template holds a value with no linear part. -/
theorem FrameF.noLin {env : Env} {tys : Tys} {ann : BodyId → CellAnn × CellAnn}
    {S : List BodyId} {bd : Body} {s : State}
    {g : Frame} {c i : Cells} (h : FrameF tys bd s g c i) (hS : FlatClosed env tys ann S)
    (hgS : g.body ∈ S) (hb : env.prog.bodies[g.body]? = some bd)
    (l : LocalId) (a : Addr) (v : Val) (hf : bd.foreign l = false)
    (ha : g.cells[l]? = some (some a))
    (hv : s.heap[a]? = some (some v)) : NoLin v := by
  obtain ⟨bd', hbd', hfl, -⟩ := hS g.body hgS
  rw [hb] at hbd'; cases hbd'
  obtain ⟨-, v', hv', hcv⟩ := h.live l a hf ha
  rw [hv] at hv'; cases hv'
  exact cellVal_noLinF hfl hf hcv

/-- An own cell of a parked frame of a flat template holds a value with no linear part. -/
theorem ParkedF.noLin {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} {g : Frame} {vk : VTy} {S : List BodyId}
    {bd : Body} (h : ParkedF env tys B ann s g vk)
    (hS : FlatClosed env tys ann S) (hgS : g.body ∈ S) (hb : env.prog.bodies[g.body]? = some bd)
    (l : LocalId) (a : Addr) (v : Val) (hf : bd.foreign l = false)
    (ha : g.cells[l]? = some (some a)) (hv : s.heap[a]? = some (some v)) : NoLin v := by
  obtain ⟨-, -, -, bd', blk, c0, i0, _, _, _, _, _, _, h1, -, -, -, -, -, -, -, -, -, hinv⟩ := h
  rw [h1] at hb; cases hb
  exact hinv.noLin hS hgS h1 l a v hf ha hv

/-- An own cell of a waiting frame of a flat template holds a value with no linear part. -/
theorem WaitsF.noLin {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} {g : Frame} {b : BodyId} {S : List BodyId}
    {bd : Body} (h : WaitsF env tys B ann s g b)
    (hS : FlatClosed env tys ann S) (hgS : g.body ∈ S) (hb : env.prog.bodies[g.body]? = some bd)
    (l : LocalId) (a : Addr) (v : Val) (hf : bd.foreign l = false)
    (ha : g.cells[l]? = some (some a)) (hv : s.heap[a]? = some (some v)) : NoLin v := by
  obtain ⟨-, -, -, -, bd', blk, c0, i0, _, _, _, _, h1, -, -, -, -, -, -, -, -, -, -, hinv⟩ := h
  rw [h1] at hb; cases hb
  exact hinv.noLin hS hgS h1 l a v hf ha hv

/-! ## The flat facts of a new template (`TemplRec`) -/

theorem ownPredK_cell {s : State} {bd : Body} {cf : Frame} {l : LocalId} {a : Addr}
    (h : ownPredK s bd cf l = some a) : cf.cells[l]? = some (some a) := by
  unfold ownPredK at h
  split at h
  · cases h
  · split at h
    · rename_i a' e
      split at h
      · cases h; exact e
      · cases h
    · cases h

/-- A cell that a copy of a frame copies is a cell of the frame. -/
theorem copyOwn_cell {env : Env} {s : State} {w : SFrame} {a : Addr} (h : a ∈ copyOwn env s w) :
    ∃ l : LocalId, w.cellOf l = some a := by
  cases w with
  | code cf =>
    simp only [copyOwn] at h
    split at h
    · obtain ⟨l, -, hl⟩ := List.mem_filterMap.mp h
      exact ⟨l, (cellOf_code cf l a).mpr (ownPredK_cell hl)⟩
    · cases h
  | _ => simp [copyOwn] at h

/-- In frames of the copy shape, a cell that a copy copies is an own cell of the frame. -/
theorem copyOwn_own {env : Env} {s : State} {fs : List SFrame} (hsh : CopyShape env fs)
    {w : SFrame} (hw : w ∈ fs) {a : Addr} (h : a ∈ copyOwn env s w) :
    ∃ l : LocalId, w.ownCell l = some a := by
  cases w with
  | code cf =>
    cases hb : env.prog.bodies[cf.body]? with
    | none => simp only [copyOwn, hb] at h; cases h
    | some bd =>
      simp only [copyOwn, hb] at h
      obtain ⟨l, -, hl⟩ := List.mem_filterMap.mp h
      cases hf : bd.foreign l with
      | true => unfold ownPredK at hl; simp only [hf, ↓reduceIte] at hl; cases hl
      | false => exact ⟨l, ownCell_of_shape hsh hw hb hf (ownPredK_cell hl)⟩
  | _ => simp [copyOwn] at h

/-- The cells that a copy of a frame copies are all different, if the locals of the frame
have different cells. -/
theorem copyOwn_nodup {env : Env} {s : State} {cf : Frame}
    (hd : ∀ (l₁ l₂ : LocalId) (a : Addr), cf.cells[l₁]? = some (some a) →
      cf.cells[l₂]? = some (some a) → l₁ = l₂) : (copyOwn env s (.code cf)).Nodup := by
  simp only [copyOwn]
  split
  · exact nodup_filterMap _ (fun l₁ l₂ a h₁ h₂ => hd l₁ l₂ a (ownPredK_cell h₁) (ownPredK_cell h₂))
      _ (List.pairwise_reverse.mpr (List.nodup_range.imp Ne.symm))
  · exact List.nodup_nil

theorem nodup_flatMap' {α β : Type} (f : α → List β) :
    ∀ xs : List α, (∀ x ∈ xs, (f x).Nodup) →
      xs.Pairwise (fun x y => ∀ b ∈ f x, b ∉ f y) → (xs.flatMap f).Nodup
  | [], _, _ => List.nodup_nil
  | x :: xs, h, hp => by
    obtain ⟨hp1, hp2⟩ := List.pairwise_cons.mp hp
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨h x (List.mem_cons_self ..), nodup_flatMap' f xs (fun y hy => h y (List.mem_cons_of_mem _ hy)) hp2,
      fun a ha b hb e => ?_⟩
    subst e
    obtain ⟨y, hy, hay⟩ := List.mem_flatMap.mp hb
    exact hp1 y hy a ha hay

/-- The facts of a frame of a template: a parked frame or a waiting frame. -/
def TFr (env : Env) (tys : Tys) (B : BodyId → Prop) (ann : BodyId → CellAnn × CellAnn)
    (s : State) (g : Frame) : Prop :=
  (∃ vk, ParkedF env tys B ann s g vk) ∨ ∃ b, WaitsF env tys B ann s g b

theorem ChainT.mem {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} {i : Nat} {c : List Clause} {o : HEnv} :
    ∀ (Q : List SFrame) (b : BodyId) (h : HEnv), ChainT env tys B ann s i c o b h Q →
      ∀ w ∈ Q, ∃ g, w = .code g ∧ TFr env tys B ann s g
  | [], _, _, _, _, hw => by cases hw
  | .code g :: Q, _, _, ⟨hw, _, hc⟩, w, hm => by
    rcases List.mem_cons.mp hm with rfl | hm
    · exact ⟨g, rfl, .inr ⟨_, hw⟩⟩
    · exact ChainT.mem Q _ _ hc w hm
  | .handle .. :: _, _, _, hc, _, _ => hc.elim
  | .clause .. :: _, _, _, hc, _, _ => hc.elim
  | .scope .. :: _, _, _, hc, _, _ => hc.elim
  | .timeout .. :: _, _, _, hc, _, _ => hc.elim
  | .sim .. :: _, _, _, hc, _, _ => hc.elim
  | .unwind .. :: _, _, _, hc, _, _ => hc.elim

/-- A lent local of a frame of a template is a foreign local. -/
theorem TFr.lentF {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} {g : Frame} {bd : Body}
    (h : TFr env tys B ann s g) (hb : env.prog.bodies[g.body]? = some bd) :
    ∀ l ∈ g.lent, bd.foreign l = true := by
  rcases h with ⟨_, h⟩ | ⟨_, h⟩
  · obtain ⟨_, _, -, bd', _, _, _, _, _, _, _, _, _, h1, _, _, _, _, _, _, _, _, _, hinv⟩ := h
    rw [h1] at hb; cases hb
    exact fun l hl => foreign_of_upvarL (hinv.lentU l hl).1
  · obtain ⟨_, _, _, -, bd', _, _, _, _, _, _, _, h1, _, _, _, _, _, _, _, _, _, _, hinv⟩ := h
    rw [h1] at hb; cases hb
    exact fun l hl => foreign_of_upvarL (hinv.lentU l hl).1

/-- A foreign local of a frame of a template of a flat set with a cell is lent. -/
theorem TFr.foreignLent {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} {g : Frame} {bd : Body} {S : List BodyId}
    (h : TFr env tys B ann s g) (hS : FlatClosed env tys ann S) (hgS : g.body ∈ S)
    (hb : env.prog.bodies[g.body]? = some bd) {l : LocalId} {a : Addr}
    (hf : bd.foreign l = true) (ha : g.cells[l]? = some (some a)) : l ∈ g.lent := by
  obtain ⟨bd', hbd', -, -, hloc, -⟩ := hS g.body hgS
  rw [hb] at hbd'; cases hbd'
  have hu := ((hloc l).2.1 hf).1
  rcases h with ⟨_, h⟩ | ⟨_, h⟩
  · obtain ⟨_, _, -, bd', _, _, _, _, _, _, _, _, _, h1, _, _, _, _, _, _, _, _, _, hinv⟩ := h
    rw [h1] at hb; cases hb
    exact hinv.noEnv.2.2 l a hu ha
  · obtain ⟨_, _, _, -, bd', _, _, _, _, _, _, _, h1, _, _, _, _, _, _, _, _, _, _, hinv⟩ := h
    rw [h1] at hb; cases hb
    exact hinv.noEnv.2.2 l a hu ha

theorem TFr.distinct {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} {g : Frame} (h : TFr env tys B ann s g) :
    ∀ (l₁ l₂ : LocalId) (a : Addr), g.cells[l₁]? = some (some a) →
      g.cells[l₂]? = some (some a) → l₁ = l₂ := by
  rcases h with ⟨_, h⟩ | ⟨_, h⟩
  · obtain ⟨_, _, -, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hinv⟩ := h
    exact hinv.distinct
  · obtain ⟨_, _, _, -, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hinv⟩ := h
    exact hinv.distinct

theorem TFr.refOrFree {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} {g : Frame} {S : List BodyId} {bd : Body}
    (hP : ProgFrag env tys B ann) (h : TFr env tys B ann s g) (hS : FlatClosed env tys ann S)
    (hgS : g.body ∈ S) (hb : env.prog.bodies[g.body]? = some bd) (l : LocalId) (a : Addr)
    (v : Val) (hf : bd.foreign l = false)
    (ha : g.cells[l]? = some (some a)) (hv : s.heap[a]? = some (some v)) :
    RefOrFree v := by
  rcases h with ⟨_, h⟩ | ⟨_, h⟩
  · exact h.refOrFree hP hS hgS hb l a v hf ha hv
  · exact h.refOrFree hP hS hgS hb l a v hf ha hv

/-- An own cell of a frame of a flat template holds a value with no linear part. -/
theorem TFr.noLin {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} {g : Frame} {S : List BodyId} {bd : Body}
    (h : TFr env tys B ann s g) (hS : FlatClosed env tys ann S)
    (hgS : g.body ∈ S) (hb : env.prog.bodies[g.body]? = some bd) (l : LocalId) (a : Addr)
    (v : Val) (hf : bd.foreign l = false)
    (ha : g.cells[l]? = some (some a)) (hv : s.heap[a]? = some (some v)) :
    NoLin v := by
  rcases h with ⟨_, h⟩ | ⟨_, h⟩
  · exact h.noLin hS hgS hb l a v hf ha hv
  · exact h.noLin hS hgS hb l a v hf ha hv

/-- A cell that a copy of a code frame copies is a cell of a local of the frame that is not
foreign. -/
theorem copyOwn_cellF {env : Env} {s : State} {cf : Frame} {a : Addr}
    (h : a ∈ copyOwn env s (.code cf)) : ∃ bd l, env.prog.bodies[cf.body]? = some bd ∧
      bd.foreign l = false ∧ cf.cells[l]? = some (some a) := by
  cases hb : env.prog.bodies[cf.body]? with
  | none => simp only [copyOwn, hb] at h; cases h
  | some bd =>
    simp only [copyOwn, hb] at h
    obtain ⟨l, -, hl⟩ := List.mem_filterMap.mp h
    cases hf : bd.foreign l with
    | true => unfold ownPredK at hl; simp only [hf, ↓reduceIte] at hl; cases hl
    | false => exact ⟨bd, l, rfl, hf, ownPredK_cell hl⟩

/-- A cell that a drop of frames can free is a cell of a local of a code frame that is not
foreign. -/
theorem mem_dropCells_F {env : Env} {fs : List SFrame} {a : Addr} (h : a ∈ dropCells env fs) :
    ∃ cf, SFrame.code cf ∈ fs ∧ ∃ bd l, env.prog.bodies[cf.body]? = some bd ∧
      bd.foreign l = false ∧ cf.cells[l]? = some (some a) := by
  obtain ⟨w, hw, ha⟩ := List.mem_flatMap.mp h
  cases w with
  | code cf =>
    cases hb : env.prog.bodies[cf.body]? with
    | none => simp only [ownLocalCells, hb] at ha; cases ha
    | some bd =>
      simp only [ownLocalCells, hb] at ha
      obtain ⟨l, -, hl⟩ := List.mem_filterMap.mp ha
      cases hf : bd.foreign l with
      | true => simp only [hf, ↓reduceIte] at hl; cases hl
      | false =>
        simp only [hf, Bool.false_eq_true, ↓reduceIte] at hl
        refine ⟨cf, hw, bd, l, hb, hf, ?_⟩
        cases e : cf.cells[l]? with
        | none => rw [e] at hl; cases hl
        | some c => rw [e] at hl; cases c with
          | none => cases hl
          | some x => cases hl; rfl
  | _ => simp [ownLocalCells] at ha

/-- Each frame of a template has the facts of `TFr`, or it is the `handle` mark. -/
theorem TParked.mem {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} {fs : List SFrame}
    (h : TParked env tys B ann s fs) :
    ∀ w ∈ fs, (∃ g, w = .code g ∧ TFr env tys B ann s g) ∨ ∃ i c o, w = .handle i c o := by
  obtain ⟨f0, Q, i, c, o, vk, rfl, -, hpk, -, hch⟩ := h
  intro w hw
  rcases List.mem_cons.mp hw with rfl | hw
  · exact .inl ⟨f0, rfl, .inl ⟨vk, hpk⟩⟩
  rcases List.mem_append.mp hw with hw | hw
  · exact .inl (hch.mem Q _ _ w hw)
  · rw [List.mem_singleton.mp hw]; exact .inr ⟨i, c, o, rfl⟩

/-- The flat facts of a template from its parked facts: the frames are flat, their own
cells are all different and hold values with no address or references. -/
theorem TParked.rec {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} {fs : List SFrame}
    (hP : ProgFrag env tys B ann) (h : TParked env tys B ann s fs) (hd : fs.Pairwise Disj) :
    TemplRec env s fs := by
  obtain ⟨_, _, _, _, _, _, -, ⟨S, hS, hfl⟩, -⟩ := id h
  have hm := h.mem
  have hsh : CopyShape env fs := fun w hw => by
    rcases hfl w hw with ⟨cf, rfl, hcS, hv0, ho0⟩ | ⟨i, c, o, rfl, hb⟩
    · obtain ⟨bd, hbd, -⟩ := hS cf.body hcS
      refine .inl ⟨cf, bd, rfl, hv0, ho0, hbd, fun l hl => ?_⟩
      rcases hm _ hw with ⟨g, e, hg⟩ | ⟨_, _, _, e⟩
      · cases e; exact hg.lentF hbd l hl
      · cases e
    · exact .inr ⟨i, c, o, rfl, hb⟩
  refine ⟨hsh, ?_, fun a ha v hv => ?_⟩
  · refine nodup_flatMap' _ fs (fun w hw => ?_)
      (hd.imp_of_mem fun {x y} hx _ hxy b hb hb' => ?_)
    · rcases hm w hw with ⟨g, rfl, hg⟩ | ⟨i, c, o, rfl⟩
      · exact copyOwn_nodup hg.distinct
      · simp [copyOwn]
    · obtain ⟨l₁, h₁⟩ := copyOwn_own hsh hx hb
      obtain ⟨l₂, h₂⟩ := copyOwn_cell hb'
      exact hxy l₁ l₂ b h₁ h₂
  · obtain ⟨cf, hw, bd, l, hbd, hf, hl⟩ := mem_dropCells_F ha
    rcases hm _ hw with ⟨g, e, hg⟩ | ⟨_, _, _, e⟩
    · cases e
      rcases hfl _ hw with ⟨cf', e, hcS, -⟩ | ⟨_, _, _, e, -⟩
      · cases e
        exact hg.refOrFree hP hS hcS hbd l a v hf hl hv
      · cases e
    · cases e

/-- `TemplRec` of the templates with a new template `R` in the middle: the cells of `R` are
not cells of the other templates. -/
theorem TemplRec.insert {env : Env} {s : State} {A R C : List SFrame}
    (h : TemplRec env s (A ++ C)) (hR : TemplRec env s R)
    (hd : ∀ w ∈ R, ∀ w' ∈ A ++ C, DisjR (stripF w) (stripF w')) : TemplRec env s (A ++ R ++ C) := by
  obtain ⟨hsh, hnd, hv⟩ := h
  obtain ⟨hshR, hndR, hvR⟩ := hR
  have hmem : ∀ {w}, w ∈ A ++ R ++ C → w ∈ R ∨ w ∈ A ++ C := fun {w} hw => by
    simp only [List.mem_append] at hw ⊢
    rcases hw with (h | h) | h
    · exact .inr (.inl h)
    · exact .inl h
    · exact .inr (.inr h)
  refine ⟨fun w hw => (hmem hw).elim (hshR w) (hsh w), ?_, fun a ha v hav => ?_⟩
  · have hA : ownedOf env s (A ++ C) = ownedOf env s A ++ ownedOf env s C := List.flatMap_append
    have e : ownedOf env s (A ++ R ++ C) = ownedOf env s A ++ (ownedOf env s R ++ ownedOf env s C) := by
      simp [ownedOf, List.flatMap_append]
    rw [hA, List.nodup_append] at hnd
    obtain ⟨hnA, hnC, hAC⟩ := hnd
    have dis : ∀ a ∈ ownedOf env s R, ∀ w' ∈ A ++ C, a ∉ copyOwn env s w' := by
      intro a ha w' hw' ha'
      obtain ⟨w, hw, haw⟩ := List.mem_flatMap.mp ha
      obtain ⟨l, hl⟩ := copyOwn_own hshR hw haw
      obtain ⟨l', hl'⟩ := copyOwn_own hsh hw' ha'
      exact hd w hw w' hw' l l' a (by rw [cellOf_stripF]; exact hl) (by rw [cellOf_stripF]; exact hl')
    rw [e, List.nodup_append, List.nodup_append]
    refine ⟨hnA, ⟨hndR, hnC, fun a ha b hb e => ?_⟩, fun a ha b hb e => ?_⟩
    · subst e
      obtain ⟨w', hw', hb'⟩ := List.mem_flatMap.mp hb
      exact dis a ha w' (List.mem_append_right _ hw') hb'
    · subst e
      rcases List.mem_append.mp hb with hb | hb
      · obtain ⟨w', hw', ha'⟩ := List.mem_flatMap.mp ha
        exact dis a hb w' (List.mem_append_left _ hw') ha'
      · exact hAC a ha a hb rfl
  · have e : dropCells env (A ++ R ++ C) = dropCells env A ++ dropCells env R ++ dropCells env C := by
      simp [dropCells, List.flatMap_append]
    rw [e] at ha
    simp only [List.mem_append] at ha
    rcases ha with (ha | ha) | ha
    · exact hv a (by simp [dropCells, List.flatMap_append] at ha ⊢; exact .inl ha) v hav
    · exact hvR a ha v hav
    · exact hv a (by simp [dropCells, List.flatMap_append] at ha ⊢; exact .inr ha) v hav

/-- Each cell of a frame of a template holds a value. -/
theorem TFr.live {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} {g : Frame} {bd : Body}
    (h : TFr env tys B ann s g) (hb : env.prog.bodies[g.body]? = some bd)
    {l : LocalId} {x : Addr} (hf : bd.foreign l = false) (hx : g.cells[l]? = some (some x)) :
    ∃ v, s.heap[x]? = some (some v) := by
  rcases h with ⟨_, h⟩ | ⟨_, h⟩
  · obtain ⟨_, _, -, bd', _, _, _, _, _, _, _, _, _, h1, _, _, _, _, _, _, _, _, _, hinv⟩ := h
    rw [h1] at hb; cases hb
    obtain ⟨-, v, hv, -⟩ := hinv.live l x hf hx
    exact ⟨v, hv⟩
  · obtain ⟨_, _, _, -, bd', _, _, _, _, _, _, _, h1, _, _, _, _, _, _, _, _, _, _, hinv⟩ := h
    rw [h1] at hb; cases hb
    obtain ⟨-, v, hv, -⟩ := hinv.live l x hf hx
    exact ⟨v, hv⟩

/-- A copy of a frame of a flat template copies each cell of a local that is not
foreign. -/
theorem copyOwn_of_cell {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} {g : Frame} {bd : Body}
    (hg : TFr env tys B ann s g) (hb : env.prog.bodies[g.body]? = some bd)
    {l : LocalId} {x : Addr} (hf : bd.foreign l = false) (hx : g.cells[l]? = some (some x)) :
    x ∈ copyOwn env s (.code g) := by
  obtain ⟨v, hv⟩ := hg.live hb hf hx
  have hl : l < g.cells.size := (Array.getElem?_eq_some_iff.mp hx).1
  simp only [copyOwn, hb]
  refine List.mem_filterMap.mpr ⟨l, by simp [hl], ?_⟩
  simp [ownPredK, hf, hx, hv]

/-- A cell that a copy copies gets a new address at or above the old heap size. -/
theorem cpA_ge {H : Nat} {xs : List Addr} (hnd : xs.Nodup) {x : Addr} (hx : x ∈ xs) :
    H ≤ cpA (pairsFrom H xs) x := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
  unfold cpA; rw [lookup_pairsFrom hnd j hj]
  exact Nat.le_add_right _ _

/-- Each own cell of a frame of a flat template is a cell that the copy copies. -/
theorem TParked.owned {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} {fs : List SFrame}
    (h : TParked env tys B ann s fs) :
    ∀ w ∈ fs, ∀ (l : LocalId) (x : Addr), w.ownCell l = some x → x ∈ ownedOf env s fs := by
  obtain ⟨_, _, _, _, _, _, -, ⟨S, hS, hfl⟩, -⟩ := id h
  intro w hw l x hx
  refine List.mem_flatMap.mpr ⟨w, hw, ?_⟩
  rcases h.mem w hw with ⟨g, rfl, hg⟩ | ⟨i, c, o, rfl⟩
  · rcases hfl _ hw with ⟨cf, e, hcS, -⟩ | ⟨_, _, _, e, -⟩
    · cases e
      obtain ⟨hnl, hx'⟩ := ownCell_code_inv hx
      obtain ⟨bd, hbd, -⟩ := hS g.body hcS
      cases hf : bd.foreign l with
      | false => exact copyOwn_of_cell hg hbd hf hx'
      | true => exact absurd (hg.foreignLent hS hcS hbd hf hx') hnl
    · cases e
  · simp [SFrame.ownCell] at hx

/-- Two frames of a template have no own cell in common with any cell of the other
(stage MM-g). A lent cell can be a cell of two frames, but it is not an own cell. -/
def DisjO (x y : SFrame) : Prop := Disj x y ∧ Disj y x

theorem DisjO.symm {x y : SFrame} (h : DisjO x y) : DisjO y x := ⟨h.2, h.1⟩

/-- The own parts of two frames with `DisjO` have no cell in common. -/
theorem DisjO.strip {x y : SFrame} (h : DisjO x y) : DisjR (stripF x) (stripF y) := by
  intro l₁ l₂ a h₁ h₂
  rw [cellOf_stripF] at h₁ h₂
  exact h.1 l₁ l₂ a h₁ (ownCell_cellOf h₂)

/-- `DisjO` for the frames of a template: their own parts have no cell in common, and
a lent cell (a cell that is not an own cell) has a property `P` that no own cell has. -/
theorem pairwise_disjO {fs : List SFrame} {P : Addr → Prop}
    (hd : fs.Pairwise fun x y => DisjR (stripF x) (stripF y))
    (hl : ∀ w ∈ fs, ∀ (l : LocalId) (a : Addr), w.cellOf l = some a → w.ownCell l = none → P a)
    (hn : ∀ w ∈ fs, ∀ (l : LocalId) (a : Addr), w.ownCell l = some a → ¬ P a) :
    fs.Pairwise DisjO := by
  have key : ∀ x ∈ fs, ∀ y ∈ fs, DisjR (stripF x) (stripF y) → Disj x y := by
    intro x hx y hy hxy l₁ l₂ a h₁ h₂
    cases hy' : y.ownCell l₂ with
    | none => exact hn x hx l₁ a h₁ (hl y hy l₂ a h₂ hy')
    | some a' =>
      have e : a' = a := by rw [ownCell_cellOf hy'] at h₂; cases h₂; rfl
      subst e
      exact hxy l₁ l₂ a' (by rw [cellOf_stripF]; exact h₁) (by rw [cellOf_stripF]; exact hy')
  refine hd.imp_of_mem fun {x y} hx hy hxy => ⟨key x hx y hy hxy, key y hy x hx ?_⟩
  intro l₁ l₂ a h₁ h₂
  exact hxy l₂ l₁ a h₂ h₁

/-- An own cell of the copy of a frame is the copy of an own cell of the frame. -/
theorem copyFr_ownCell {m : List (Addr × Addr)} {w : SFrame} {l : LocalId} {a : Addr}
    (hsh : (∃ g, w = .code g) ∨ ∃ i c o, w = .handle i c o)
    (h : (copyFr m [] w).ownCell l = some a) : ∃ x, w.ownCell l = some x ∧ a = cpA m x := by
  rcases hsh with ⟨g, rfl⟩ | ⟨i, c, o, rfl⟩
  · rw [copyFr_code] at h
    obtain ⟨hnl, hc⟩ := ownCell_code_inv h
    obtain ⟨x, hx, e⟩ := (cpF_cells m g l a).mp hc
    exact ⟨x, ownCell_code hnl hx, e⟩
  · simp [copyFr, SFrame.ownCell] at h

theorem pairwise_mem_ne {α : Type} {R : α → α → Prop} (hs : ∀ {a b}, R a b → R b a) :
    ∀ {l : List α}, l.Pairwise R → ∀ {a b}, a ∈ l → b ∈ l → a ≠ b → R a b
  | [], _, _, _, ha, _, _ => by cases ha
  | x :: xs, h, a, b, ha, hb, hne => by
    obtain ⟨h1, h2⟩ := List.pairwise_cons.mp h
    rcases List.mem_cons.mp ha with ea | ha'
    · rcases List.mem_cons.mp hb with eb | hb'
      · exact absurd (ea.trans eb.symm) hne
      · subst ea; exact h1 b hb'
    · rcases List.mem_cons.mp hb with eb | hb'
      · subst eb; exact hs (h1 a ha')
      · exact pairwise_mem_ne hs h2 ha' hb' hne

/-- A cell of a foreign local of a frame of a template is not a cell that the copy
copies: the frames of the template have no cell in common (`DisjR`). -/
theorem TParked.notOwned {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} {fs : List SFrame}
    (h : TParked env tys B ann s fs) (hd : fs.Pairwise DisjO) :
    ∀ cf, SFrame.code cf ∈ fs → ∀ bd, env.prog.bodies[cf.body]? = some bd →
      ∀ (l : LocalId) (x : Addr), bd.foreign l = true → cf.cells[l]? = some (some x) →
      x ∉ ownedOf env s fs := by
  intro cf hcf bd hbd l x hf hx hmem
  obtain ⟨w, hw, hxw⟩ := List.mem_flatMap.mp hmem
  by_cases e : w = SFrame.code cf
  · subst e
    obtain ⟨bd', l'', hbd', hf'', hx''⟩ := copyOwn_cellF hxw
    rw [hbd] at hbd'; cases hbd'
    rcases h.mem _ hcf with ⟨g, eg, hg⟩ | ⟨_, _, _, eg⟩
    · cases eg
      have := hg.distinct l l'' x hx hx''
      subst this
      rw [hf] at hf''; cases hf''
    · cases eg
  · rcases h.mem _ hw with ⟨g', rfl, hg'⟩ | ⟨_, _, _, rfl⟩
    · obtain ⟨bd', l'', hbd', hf'', hx''⟩ := copyOwn_cellF hxw
      have hnl : l'' ∉ g'.lent := fun hl => by rw [hg'.lentF hbd' l'' hl] at hf''; cases hf''
      exact (pairwise_mem_ne DisjO.symm hd hw hcf e).1 l'' l x (ownCell_code hnl hx'')
        ((cellOf_code cf l x).mpr hx)
    · simp [copyOwn] at hxw

/-! ## The run of a `resume` of a fresh `multi` continuation -/

/-- The state after the record `k` of a fresh `multi` continuation becomes resumed: it
keeps its frames as the template. -/
def resumeM (s : State) (k : Nat) (r : ContRec) : State :=
  { s with conts := s.conts.set! k { r with st := .resumed } }

/-- A `resume` of a fresh `multi` continuation makes no record fresh (U5g.3). -/
theorem kmineA0_resumeM (s : State) (k : Nat) (r : ContRec) : KMineAll0 s (resumeM s k r) := by
  intro t j hm0 _ r' hr' hst
  simp only [resumeM, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds] at hr'
  split at hr'
  · split at hr'
    · cases hr'; cases hst
    · cases hr'
  · exact hm0 (Array.getElem?_eq_some_iff.mp hr').1 r' hr' hst

theorem kmineA_resumeM (s : State) (k : Nat) (r : ContRec)
    (hk : s.conts[k]? = some r := by assumption) (ho : r.owner = s.cur := by assumption)
    (hm : r.multi = true) (hf : r.frames ≠ []) :
    KMineAll s (resumeM s k r) := by
  refine ⟨kmineA0_resumeM s k r, fun j r0 hr0 _ hne => ?_, fun hN j r0 hr0 hst => ?_⟩
  rotate_right
  · simp only [resumeM, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds] at hr0
    split at hr0
    · split at hr0
      · cases hr0; exact ⟨by simp, .inr ⟨hm, .inr hf⟩⟩
      · cases hr0
    · exact hN j r0 hr0 hst
  · have hkj : k ≠ j := fun e => by
      subst e; rw [hk] at hr0; cases hr0; exact hne ho
    simp only [resumeM, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds, hkj, ↓reduceIte]
    exact hr0

/-- A `resume` of a fresh `multi` continuation: the record keeps its frames, and a copy of
them goes on top of the stack. -/
theorem run_resume_multi (env : Env) (s : State) (k : Nat) (r : ContRec) (v : Val)
    (hk : s.conts[k]? = some r) (hst : r.st = .fresh) (hm : r.multi = true)
    {fr : List SFrame} {sC : State}
    (hcp : StateT.run (ExceptT.run (copyFrames env r.frames)) (resumeM s k r) = (.ok fr, sC)) :
    StateT.run (ExceptT.run (resume env k v)) s =
      StateT.run (ExceptT.run (deliver env v)) { sC with frames := fr ++ sC.frames } := by
  obtain ⟨m, st, frs⟩ := r
  simp only at hm hst
  subst hm hst
  simp only [resumeM] at hcp
  unfold resume
  simp only [run_bind, run_get, hk, ↓reduceIte, run_modify]
  rw [hcp]

/-- A new `resume` of a `multi` continuation that has resumed: the record stays the same,
and a copy of its template goes on top of the stack. -/
theorem run_resume_again (env : Env) (s : State) (k : Nat) (r : ContRec) (v : Val)
    (hk : s.conts[k]? = some r) (hst : r.st = .resumed) (hm : r.multi = true)
    {fr : List SFrame} {sC : State}
    (hcp : StateT.run (ExceptT.run (copyFrames env r.frames)) s = (.ok fr, sC)) :
    StateT.run (ExceptT.run (resume env k v)) s =
      StateT.run (ExceptT.run (deliver env v)) { sC with frames := fr ++ sC.frames } := by
  obtain ⟨m, st, frs, ow⟩ := r
  simp only at hm hst
  subst hm hst
  have hset : s.conts.set! k ⟨true, .resumed, frs, ow⟩ = s.conts := by
    obtain ⟨hlt, e⟩ := Array.getElem?_eq_some_iff.mp hk
    simp only [Array.set!_eq_setIfInBounds, Array.setIfInBounds, hlt, ↓reduceDIte]
    rw [← e]; exact Array.set_getElem_self hlt
  have hs : ({ s with conts := s.conts.set! k ⟨true, .resumed, frs, ow⟩ } : State) = s := by
    rw [hset]
  unfold resume
  simp only [run_bind, run_get, hk, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    run_modify]
  rw [hs]
  simp only at hcp
  rw [hcp]

/-- The pairs of old and new cells of a copy of the frames `fs` from state `s`. -/
def tmM (env : Env) (s : State) (fs : List SFrame) : List (Addr × Addr) :=
  pairsFrom s.heap.size (ownedOf env s fs)

/-- A cell of a copy of a frame is the copy of a cell of the frame. -/
theorem copyFr_cellOf {m : List (Addr × Addr)} {w : SFrame} {l : LocalId} {a : Addr}
    (hsh : (∃ g, w = .code g) ∨ ∃ i c o, w = .handle i c o)
    (h : (copyFr m [] w).cellOf l = some a) : ∃ x, w.cellOf l = some x ∧ a = cpA m x := by
  rcases hsh with ⟨g, rfl⟩ | ⟨i, c, o, rfl⟩
  · rw [copyFr_code, cellOf_code] at h
    obtain ⟨x, hx, e⟩ := (cpF_cells m g l a).mp h
    exact ⟨x, (cellOf_code g l x).mpr hx, e⟩
  · simp [copyFr, SFrame.cellOf] at h

/-- The chain of a template ends at its `handle` mark: the mark has the facts of
`MarkOk`. -/
theorem ChainT.markOk {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} {i : Nat} {c : List Clause} {o : HEnv} :
    ∀ (Q : List SFrame) (b : BodyId) (h : HEnv), ChainT env tys B ann s i c o b h Q →
      ∃ b' h', (∀ cl ∈ c, cl.binds = []) ∧
        ∃ bl, MarkOk env tys B ann s h' i c o o b' (fun _ => True) bl
  | [], b, h, hc => ⟨b, h, hc⟩
  | .code _ :: Q, _, _, ⟨_, _, hc⟩ => ChainT.markOk Q _ _ hc
  | .handle .. :: _, _, _, hc => hc.elim
  | .clause .. :: _, _, _, hc => hc.elim
  | .scope .. :: _, _, _, hc => hc.elim
  | .timeout .. :: _, _, _, hc => hc.elim
  | .sim .. :: _, _, _, hc => hc.elim
  | .unwind .. :: _, _, _, hc => hc.elim

/-- A cell of a frame of a template that is not an own cell is a cell of a foreign local
of a code frame. -/
theorem TParked.lentCell {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} {fs : List SFrame}
    (h : TParked env tys B ann s fs) :
    ∀ w ∈ fs, ∀ (l : LocalId) (a : Addr), w.cellOf l = some a → w.ownCell l = none →
      ∃ cf bd, w = .code cf ∧ env.prog.bodies[cf.body]? = some bd ∧ bd.foreign l = true ∧
        cf.cells[l]? = some (some a) := by
  obtain ⟨_, _, _, _, _, _, -, ⟨S, hS, hfl⟩, -⟩ := id h
  intro w hw l a hc ho
  rcases h.mem w hw with ⟨g, rfl, hg⟩ | ⟨_, _, _, rfl⟩
  · have hx := (cellOf_code g l a).mp hc
    rcases hfl _ hw with ⟨cf, e, hcS, -⟩ | ⟨_, _, _, e, -⟩
    · cases e
      obtain ⟨bd, hbd, -⟩ := hS g.body hcS
      refine ⟨g, bd, rfl, hbd, ?_, hx⟩
      by_cases hl : l ∈ g.lent
      · exact hg.lentF hbd l hl
      · rw [ownCell_code hl hx] at ho; cases ho
    · cases e
  · simp [SFrame.cellOf] at hc

/-- The lent cells of the template of record `k` from the chain above the clause mark. -/
theorem chain_lentV {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} {b : BodyId} {he : HEnv} {k : Nat}
    {g : Frame} {fs : List SFrame}
    (h : Chain env tys B ann s b he (.clause k :: .code g :: fs)) :
    LentV env tys s k (.code g :: fs) := by
  obtain ⟨-, -, -, -, -, hlv⟩ := h
  exact hlv

/-- The copy of a template with the facts of `TParked` has no fault (stage MM). -/
theorem copy_runs (env : Env) (tys : Tys) (B : BodyId → Prop)
    (ann : BodyId → CellAnn × CellAnn) (hP : ProgFrag env tys B ann) (sR : State)
    (fs : List SFrame) (htp : TParked env tys B ann sR fs) (hdfs : fs.Pairwise Disj)
    (hks : sR.kept.size ≤ sR.heap.size) (hown : OwnInv sR) :
    ∃ fr sC, StateT.run (ExceptT.run (copyFrames env fs)) sR = (.ok fr, sC) := by
  have hrec := htp.rec hP hdfs
  obtain ⟨_, _, _, _, _, _, -, ⟨S, hS, hfl'⟩, -⟩ := id htp
  have hv : ∀ a ∈ ownedOf env sR fs, ∃ v, sR.heap[a]? = some (some v) ∧ RefOrFree v := by
    intro a ha
    obtain ⟨w, hw, haw⟩ := List.mem_flatMap.mp ha
    obtain ⟨v, hv⟩ := copyOwn_mem haw
    refine ⟨v, hv, ?_⟩
    rcases htp.mem w hw with ⟨g, rfl, hg⟩ | ⟨_, _, _, rfl⟩
    · obtain ⟨bd, l, hbd, hf, hl⟩ := copyOwn_cellF haw
      rcases hfl' _ hw with ⟨cf, e, hcS, -⟩ | ⟨_, _, _, e, -⟩
      · cases e
        exact hg.refOrFree hP hS hcS hbd l a v hf hl hv
      · cases e
    · simp [copyOwn] at haw
  obtain ⟨sC, hrun, -⟩ := run_copyFrames_flat env sR fs hrec.1 hrec.2.1 hv hks
    (Nat.le_of_eq hown.csz)
  exact ⟨_, sC, hrun⟩

/-- The `resume` of a template `fs` (stage MM): the copy of `fs` goes on top of the frame
`f1` that resumes, and the value goes to the copy of the parked frame. The stack gets
`StackInv0`. A `resume` of a fresh `multi` continuation and a new `resume` of a
template both come here. -/
theorem copy_resume (env : Env) (tys : Tys) (B : BodyId → Prop)
    (ann : BodyId → CellAnn × CellAnn) (hP : ProgFrag env tys B ann) (sR : State)
    (f1 : Frame) (ws1 : List SFrame) (f0 : Frame) (Q : List SFrame) (i : Nat)
    (c : List Clause) (o : HEnv) (vk : VTy) (v : Val)
    (hfl : FlatTempl env tys ann (.code f0 :: (Q ++ [.handle i c o])))
    (hpkF : ParkedF env tys B ann sR f0 vk) (hid0 : ∀ p ∈ f0.henv, p.2 < sR.nextId)
    (hchT : ChainT env tys B ann sR i c o f0.body f0.henv Q)
    (hdfs : (SFrame.code f0 :: (Q ++ [.handle i c o])).Pairwise DisjO)
    (hfr : sR.frames = .code f1 :: ws1)
    (hcellR : ∀ w ∈ SFrame.code f0 :: (Q ++ [.handle i c o]), ∀ (l : LocalId) (a : Addr),
      w.cellOf l = some a → IsCell sR a)
    (hlv : ∀ cf, SFrame.code cf ∈ SFrame.code f0 :: (Q ++ [.handle i c o]) → ∀ bd,
      env.prog.bodies[cf.body]? = some bd → ∀ (l : LocalId) (x : Addr), bd.foreign l = true →
      cf.cells[l]? = some (some x) → LentCell tys bd sR l x ∧ ∃ w ∈ ws1, ∃ l', w.cellOf l' = some x)
    (hltR : ∀ a, IsCell sR a → a < sR.heap.size) (hdR : sR.frames.Pairwise Disj)
    (hown : OwnInv sR) (hks : sR.kept.size ≤ sR.heap.size) (hNF : NoFresh sR)
    (hW : ∀ h' b W, (∀ cl ∈ c, cl.binds = []) → MarkOk env tys B ann sR h' i c o o b W
      (.code f1 :: ws1) →
      MarkOk env tys B ann sR h' i c o f1.henv b (Waits env tys B ann sR f1 ws1)
        (.code f1 :: ws1))
    (hcf1 : Chain env tys B ann sR f1.body f1.henv ws1)
    (hvv : ValOk vk v) (htys : env.tys = tys) (fr : List SFrame) (sC : State)
    (hcp : StateT.run (ExceptT.run (copyFrames env (.code f0 :: (Q ++ [.handle i c o])))) sR =
      (.ok fr, sC)) :
    (fr = (SFrame.code f0 :: (Q ++ [.handle i c o])).map
        (copyFr (tmM env sR (.code f0 :: (Q ++ [.handle i c o]))) []) ∧
      CopyOut sR sC (ownedOf env sR (.code f0 :: (Q ++ [.handle i c o])))) ∧
    Safe (deliver env v)
      { sC with frames := fr ++ sC.frames } fun _ s' => ∃ s4,
        ((StackInv0 env tys B ann s4 ∧ NoFresh s4) ∧ PreMoveS env tys s4 ∧
          DelivOut (cpF (tmM env sR (.code f0 :: (Q ++ [.handle i c o]))) f0)
            ((Q.map (copyFr (tmM env sR (.code f0 :: (Q ++ [.handle i c o]))) [])) ++
              .handle i c o :: .code f1 :: ws1) { sC with frames := fr ++ sC.frames } s4) ∧
        (s' = s4 ∨ LateFire s4 s') := by
  generalize hfsd : (SFrame.code f0 :: (Q ++ [.handle i c o])) = fs at *
  have htp : TParked env tys B ann sR fs := ⟨f0, Q, i, c, o, vk, hfsd.symm, hfl, hpkF, hid0, hchT⟩
  have hrec := htp.rec hP (hdfs.imp And.left)
  obtain ⟨S, hS, hfl'⟩ := hfl
  generalize hxs : ownedOf env sR fs = xs at *
  have hnd : xs.Nodup := hxs ▸ hrec.2.1
  -- The copy of the template.
  have hv : ∀ a ∈ ownedOf env sR fs, ∃ v, sR.heap[a]? = some (some v) ∧ RefOrFree v := by
    intro a ha
    obtain ⟨w, hw, haw⟩ := List.mem_flatMap.mp ha
    obtain ⟨v, hv⟩ := copyOwn_mem haw
    refine ⟨v, hv, ?_⟩
    rcases htp.mem w hw with ⟨g, rfl, hg⟩ | ⟨_, _, _, rfl⟩
    · obtain ⟨bd, l, hbd, hf, hl⟩ := copyOwn_cellF haw
      rcases hfl' _ hw with ⟨cf, e, hcS, -⟩ | ⟨_, _, _, e, -⟩
      · cases e
        exact hg.refOrFree hP hS hcS hbd l a v hf hl hv
      · cases e
    · simp [copyOwn] at haw
  obtain ⟨sC', hrun, hco⟩ := run_copyFrames_flat env sR fs hrec.1 hrec.2.1 hv hks
    (Nat.le_of_eq hown.csz)
  rw [hcp] at hrun
  injection hrun with e1 e2
  injection e1 with e1
  subst e2
  rw [hxs] at hco
  refine ⟨⟨e1, hco⟩, ?_⟩
  obtain ⟨hh0, hst0, hk0, hc0, hrest⟩ := hco.rest
  have hmemF : ∀ w ∈ fs, (∃ g, w = .code g) ∨ ∃ i c o, w = .handle i c o := fun w hw =>
    (htp.mem w hw).imp (fun ⟨g, e, _⟩ => ⟨g, e⟩) id
  generalize hm : tmM env sR fs = m at *
  have hmx : m = pairsFrom sR.heap.size xs := by rw [← hm, tmM, hxs]
  have hbH : ∀ cl ∈ c, cl.binds = [] := by
    rcases hfl' (.handle i c o) (by rw [← hfsd]; simp) with ⟨_, e, -⟩ | ⟨_, _, _, e, hb⟩
    · cases e
    · cases e; exact hb
  have e1' : fr = fs.map (copyFr m []) := by rw [e1, hmx, hxs]
  have hfrE : fr = .code (cpF m f0) :: (Q.map (copyFr m []) ++ [.handle i c o]) := by
    rw [e1', ← hfsd]
    simp [copyFr_code, copyFr_handle_nil m [] i c o hbH]
  -- The state after the copy.
  generalize hsD : ({ sC with frames := fr ++ sC.frames } : State) = sD
  generalize hWd : Q.map (copyFr m []) ++ .handle i c o :: .code f1 :: ws1 = W
  have hDfr : sD.frames = .code (cpF m f0) :: W := by
    rw [← hsD, ← hWd, hfrE, hrest]; simp [hfr]
  have hDheap : sD.heap = sC.heap := by rw [← hsD]
  have hDkept : sD.kept = sC.kept := by rw [← hsD]
  have hDcap : sD.capture = sC.capture := by rw [← hsD]
  have hDconts : sD.conts = sR.conts := by rw [← hsD, hrest]
  have hDlins : sD.lins = sR.lins := by rw [← hsD, hrest]
  have hDnid : sD.nextId = sR.nextId := by rw [← hsD, hrest]
  have hDtf : taskFrames sD = taskFrames sR := by rw [← hsD, hrest]; rfl
  have hDcf : contFrames sD = contFrames sR :=
    contFrames_of_conts hDconts (by rw [← hsD, hrest])
  have hDpf : parkFrames sD = parkFrames sR := by unfold parkFrames; rw [hDcf, hDtf]
  have hSv : sD.heap.size = sR.heap.size + xs.length := by rw [hDheap]; exact hco.size
  have hDfr2 : sD.frames = fr ++ sR.frames := by rw [← hsD, hrest]
  -- The cells of the template and their copies.
  have hcl : ∀ g, SFrame.code g ∈ fs → TFr env tys B ann sR g ∧ g.body ∈ S := by
    intro g hg
    rcases htp.mem _ hg with ⟨g', e, hg'⟩ | ⟨_, _, _, e⟩
    · cases e
      rcases hfl' _ hg with ⟨cf, e, hcS, -⟩ | ⟨_, _, _, e, -⟩
      · cases e; exact ⟨hg', hcS⟩
      · cases e
    · cases e
  have hinO : ∀ g, SFrame.code g ∈ fs → ∀ bd, env.prog.bodies[g.body]? = some bd →
      ∀ (l : LocalId) (x : Addr), bd.foreign l = false → g.cells[l]? = some (some x) → x ∈ xs :=
    fun g hg bd hb l x hf hx =>
      hxs ▸ List.mem_flatMap.mpr ⟨_, hg, copyOwn_of_cell (hcl g hg).1 hb hf hx⟩
  have hltF : ∀ w ∈ fs, ∀ (l : LocalId) (x : Addr), w.cellOf l = some x → x < sR.heap.size :=
    fun w hw l x hx => hltR x (hcellR w hw l x hx)
  have hcpG : ∀ g, SFrame.code g ∈ fs → ∀ bd, env.prog.bodies[g.body]? = some bd →
      ∀ (l : LocalId) (x : Addr), bd.foreign l = false → g.cells[l]? = some (some x) →
      sD.heap[cpA m x]? = (sR.heap[x]?).map (Option.map (cpV m)) ∧
        (sD.kept.getD (cpA m x) false = true → sR.kept.getD x false = true) := by
    intro g hg bd hb l x hf hx
    have h := cp_cellM hco hnd (hinO g hg bd hb l x hf hx)
    rw [← hmx] at h
    rw [hDheap, hDkept]
    exact h
  have hlcG : ∀ g, SFrame.code g ∈ fs → ∀ bd, env.prog.bodies[g.body]? = some bd →
      ∀ (l : LocalId) (x : Addr), bd.foreign l = true → g.cells[l]? = some (some x) →
      cpA m x = x ∧ LentCell tys bd sD l x ∧ ∃ w ∈ ws1, ∃ l', w.cellOf l' = some x := by
    intro g hg bd hb l x hf hx
    obtain ⟨hlc, w, hw, l', hl'⟩ := hlv g hg bd hb l x hf hx
    have hlt : x < sR.heap.size :=
      hltR x (.inl ⟨w, by rw [hfr]; exact List.mem_cons_of_mem _ hw, l', hl'⟩)
    have hno : x ∉ xs := hxs ▸ htp.notOwned hdfs g hg bd hb l x hf hx
    refine ⟨by rw [hmx]; exact cpA_not hno, ?_, w, hw, l', hl'⟩
    exact hlc.keep (keeps_of_eq (by rw [hDheap]; exact hco.old x hlt))
      (by rw [hDkept]; exact hco.keptOld x hlt)
  have hinjG : ∀ g, SFrame.code g ∈ fs → ∀ (l₁ l₂ : LocalId) (x y : Addr),
      g.cells[l₁]? = some (some x) → g.cells[l₂]? = some (some y) → cpA m x = cpA m y → x = y := by
    intro g hg l₁ l₂ x y hx hy e
    rw [hmx] at e
    exact cp_inj hnd (hltF _ hg l₁ x ((cellOf_code g l₁ x).mpr hx))
      (hltF _ hg l₂ y ((cellOf_code g l₂ y).mpr hy)) e
  -- A cell of a copy is the copy of a cell of the template.
  have hcopyC : ∀ w ∈ fr, ∀ (l : LocalId) (a : Addr), w.cellOf l = some a →
      ∃ w0 ∈ fs, ∃ x, w0.cellOf l = some x ∧ a = cpA m x := by
    intro w hw l a ha
    rw [e1', List.mem_map] at hw
    obtain ⟨w0, hw0, rfl⟩ := hw
    obtain ⟨x, hx, rfl⟩ := copyFr_cellOf (hmemF w0 hw0) ha
    exact ⟨w0, hw0, x, hx, rfl⟩
  -- An own cell of a copy is new: it is at or above the old heap size.
  have hcopyO : ∀ w ∈ fr, ∀ (l : LocalId) (a : Addr), w.ownCell l = some a →
      sR.heap.size ≤ a := by
    intro w hw l a ha
    rw [e1', List.mem_map] at hw
    obtain ⟨w0, hw0, rfl⟩ := hw
    rcases htp.mem w0 hw0 with ⟨g, rfl, -⟩ | ⟨_, _, _, rfl⟩
    · rw [copyFr_code] at ha
      obtain ⟨hnl, hc⟩ := ownCell_code_inv ha
      obtain ⟨x, hx, rfl⟩ := (cpF_cells m g l a).mp hc
      obtain ⟨hg, hgS⟩ := hcl g hw0
      obtain ⟨bd, hbd, -⟩ := hS g.body hgS
      cases hf : bd.foreign l with
      | false => rw [hmx]; exact cpA_ge hnd (hinO g hw0 bd hbd l x hf hx)
      | true => exact absurd (hg.foreignLent hS hgS hbd hf hx) hnl
    · simp [copyFr, SFrame.ownCell] at ha
  have hIsD : ∀ a, IsCell sD a → IsCell sR a ∨ sR.heap.size ≤ a := by
    rintro a (⟨w, hw, l, hl⟩ | ⟨w, hw, l, hl⟩)
    · rw [hDfr2] at hw
      rcases List.mem_append.mp hw with hw | hw
      · obtain ⟨w0, hw0, x, hx, rfl⟩ := hcopyC w hw l a hl
        by_cases hm : x ∈ xs
        · rw [hmx]; exact .inr (cpA_ge hnd hm)
        · rw [hmx, cpA_not hm]; exact .inl (hcellR w0 hw0 l x hx)
      · exact .inl (.inl ⟨w, hw, l, hl⟩)
    · rw [hDpf] at hw
      exact .inl (.inr ⟨w, hw, l, hl⟩)
  have hownD : OwnInv sD := by
    refine own_copyNew hown hco (fun x hx => ?_) (fun x hx v hv => ?_) hDheap hDkept hDcap hDlins
      (by rw [hDconts]; exact Nat.le_refl _) hIsD
    · rw [← hxs] at hx
      obtain ⟨w, hw, hxw⟩ := List.mem_flatMap.mp hx
      obtain ⟨l, hl⟩ := copyOwn_cell hxw
      exact hcellR w hw l x hl
    · rw [← hxs] at hx
      obtain ⟨w, hw, hxw⟩ := List.mem_flatMap.mp hx
      rcases htp.mem w hw with ⟨g, rfl, hg⟩ | ⟨_, _, _, rfl⟩
      · obtain ⟨bd, l, hbd, hf, hl⟩ := copyOwn_cellF hxw
        exact hg.noLin hS (hcl _ hw).2 hbd l x v hf hl hv
      · simp [copyOwn] at hxw
  have hksD : sD.kept.size ≤ sD.heap.size := by
    rw [hSv, hDkept, hco.flags.1]; omega
  have hDsc : sD.scopes = sR.scopes := by rw [← hsD, hrest]
  have hDcur : sD.cur = sR.cur := by rw [← hsD, hrest]
  have hDtk : sD.tasks = sR.tasks := by rw [← hsD, hrest]
  have hDsims : sD.sims = sR.sims := by rw [← hsD, hrest]
  have hscD : ScopesKeep sR sD := ScopesKeep.of_eqT hDsc hDcur (TasksKeep.of_eq hDtk)
  have hcsD : ContsSame sR sD := contsSame_of_eq hDconts hDtf
  -- The stack has no cell in common with the copies.
  have hdD : sD.frames.Pairwise Disj := by
    rw [hDfr2]
    refine List.pairwise_append.mpr ⟨?_, hdR, fun a ha b hb => ?_⟩
    · rw [e1']
      refine List.pairwise_map.mpr (hdfs.imp_of_mem fun {w w'} hw hw' hxy => ?_)
      intro l₁ l₂ z h₁ h₂
      obtain ⟨x, hx, ex⟩ := copyFr_ownCell (hmemF w hw) h₁
      obtain ⟨y, hy, ey⟩ := copyFr_cellOf (hmemF w' hw') h₂
      rw [hmx] at ex ey
      have e := cp_inj hnd (hltF w hw l₁ x (ownCell_cellOf hx)) (hltF w' hw' l₂ y hy)
        (ex.symm.trans ey)
      subst e
      exact hxy.1 l₁ l₂ x hx hy
    · intro l₁ l₂ z h₁ h₂
      have hge := hcopyO a ha l₁ z h₁
      have hlt := hltR z (.inl ⟨b, hb, l₂, h₂⟩)
      exact absurd (Nat.lt_of_lt_of_le hlt hge) (Nat.lt_irrefl _)
  -- The cells of the old frames keep their values.
  have hKe : ∀ a : Addr, a < sR.heap.size →
      Keeps sR sD a ∧ sD.kept.getD a false = sR.kept.getD a false := fun a ha =>
    ⟨keeps_of_eq (by rw [hDheap]; exact hco.old a ha), by rw [hDkept]; exact hco.keptOld a ha⟩
  have hobD : OthersHoldB sR sD := othersHoldB_of_hold hown
    (fun b hb => hb.congr hDcur hDtk (.of_eq hDsc)) fun y hy => by rw [hDheap]; exact hco.old y hy
  have hkcD : ∀ a : Addr, sR.capture.getD a false = true →
      Keeps sR sD a ∧ sD.capture.getD a false = true := by
    intro a ha
    have hlt : a < sR.heap.size := by
      rw [← hown.csz]
      rcases Nat.lt_or_ge a sR.capture.size with h | h
      · exact h
      · simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none h] at ha
    exact ⟨(hKe a hlt).1, by rw [hDcap, hco.capOld a hlt]; exact ha⟩
  have hR1 : ∀ w ∈ SFrame.code f1 :: ws1, w ∈ sD.frames := fun w hw => by
    rw [hDfr2, hfr]; exact List.mem_append_right _ hw
  have hhR : ∀ w ∈ SFrame.code f1 :: ws1, ∀ (l : LocalId) (a : Addr), w.cellOf l = some a →
      Keeps sR sD a ∧ sD.kept.getD a false = sR.kept.getD a false := fun w hw l a ha =>
    hKe a (hltR a (.inl ⟨w, by rw [hfr]; exact hw, l, ha⟩))
  have hW' : ∀ h' b W, (∀ cl ∈ c, cl.binds = []) → MarkOk env tys B ann sD h' i c o o b W
      (.code f1 :: ws1) →
      MarkOk env tys B ann sD h' i c o f1.henv b (Waits env tys B ann sD f1 ws1)
        (.code f1 :: ws1) := by
    intro h' b W' hf hm
    obtain ⟨hid, hd, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
      hW h' b W' hf (hm.flat hf (Nat.le_of_eq hDnid) (List.mem_cons_self ..))
    exact ⟨hid, hd, h1, h2, clausesOk_flat h3 hf (List.mem_cons_self ..), h4, h5,
      by rw [hDnid]; exact h6, h7, h8, fun b' hb' =>
      waits_keep (hob := hobD) f1 ws1 b' (h9 b' hb') hhR hkcD hksD hownD (fun w hw => .inl (hR1 w hw))
        (fun _ _ _ _ _ => linKeepAt_of_eq hDlins) (by rw [hDconts]; exact Nat.le_refl _) hscD⟩
  have hcf1' : Chain env tys B ann sD f1.body f1.henv ws1 :=
    chain_keep (hob := hobD) ws1 f1.body f1.henv hcf1 (fun w hw => hhR w (List.mem_cons_of_mem _ hw)) hkcD hksD
      hownD (fun w hw => .inl (hR1 w (List.mem_cons_of_mem _ hw)))
      (fun _ _ _ _ _ => linKeepAt_of_eq hDlins) (by rw [hDconts]; exact Nat.le_refl _)
      (by rw [hDnid]; exact Nat.le_refl _) (fun _ _ h => h.keep hcsD) hscD
      (fun h => RootFits.of_eq h (by unfold RootOf; rw [hDtk, hDcur]))
      (by rw [hDsims]; exact Nat.le_refl _)
  -- The copies of the frames of the template.
  have hf0m : SFrame.code f0 ∈ fs := by rw [← hfsd]; exact List.mem_cons_self ..
  have hQm : ∀ w ∈ Q, w ∈ fs := fun w hw => by
    rw [← hfsd]; exact List.mem_cons_of_mem _ (List.mem_append_left _ hw)
  obtain ⟨hf0S, hv0⟩ : f0.body ∈ S ∧ f0.views = [] := by
    rcases hfl' _ hf0m with ⟨cf, e, hcS, hv0, -⟩ | ⟨_, _, _, e, -⟩
    · cases e; exact ⟨hcS, hv0⟩
    · cases e
  have hQS : ∀ w ∈ Q, ∃ cf, w = .code cf ∧ cf.body ∈ S ∧ cf.views = [] := by
    intro w hw
    obtain ⟨g, rfl, -⟩ := hchT.mem Q _ _ w hw
    rcases hfl' _ (hQm _ hw) with ⟨cf, e, hcS, hv0, -⟩ | ⟨_, _, _, e, -⟩
    · cases e; exact ⟨_, rfl, hcS, hv0⟩
    · cases e
  have hhd : ∀ k rest, W ≠ .clause k :: rest := by
    intro k rest e
    rw [← hWd] at e
    cases Q with
    | nil => simp at e
    | cons q Q =>
      obtain ⟨cq, rfl, -⟩ := hQS q (List.mem_cons_self ..)
      simp [copyFr_code] at e
  have hDeq : ({ sD with frames := .code (cpF m f0) :: W } : State) = sD := by rw [← hDfr]
  have hpkD : Parked env tys B ann sD (cpF m f0) W vk :=
    parkedF_copy (ws := W) hpkF hS hf0S hv0 m (hcpG f0 hf0m) (fun bd hb l x hf hx => by
      obtain ⟨e1, e2, w, hw, l', hl'⟩ := hlcG f0 hf0m bd hb l x hf hx
      have hwW : w ∈ W := by
        rw [← hWd]
        exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw))
      exact ⟨e1, e2, w, hwW, l', hl'⟩) (hinjG f0 hf0m) hhd (by rw [hDeq]; exact hownD)
      hksD
  have hchD : Chain env tys B ann sD (cpF m f0).body (cpF m f0).henv W := by
    rw [← hWd]
    exact chainT_copy hS m f1 ws1 hW' hcf1' (by rw [hDnid]; exact Nat.le_refl _) hownD hksD Q
      f0.body f0.henv hchT hQS (fun w hw l a ha => .inl ⟨w, by
        rw [hDfr, ← hWd]; exact List.mem_cons_of_mem _ hw, l, ha⟩)
      (fun g hg => hcpG g (hQm _ hg)) (fun g hg => hlcG g (hQm _ hg))
      (fun g hg => hinjG g (hQm _ hg))
  exact deliver_parked env tys B ann hP sD (cpF m f0) W W vk v hDfr hpkD
    (fun w hw => hw) rfl hchD hdD hownD hksD hvv (fun p hp => by rw [hDnid]; exact hid0 p hp)
    (fun k r h ho => hNF k r (by rw [← hDconts]; exact h) (by rw [← hDcur]; exact ho)) htys
    fun b' hb' l b hc hnl e => by
      have hge : sR.heap.size ≤ b :=
        hcopyO (.code (cpF m f0)) (by rw [hfrE]; exact List.mem_cons_self ..) l b (ownCell_code hnl hc)
      obtain ⟨w, hw, l', hl'⟩ := (hb'.congr hDcur.symm hDtk.symm (.of_eq hDsc.symm)).task
      have hlt := hltR b' (.inr ⟨w, List.mem_append_right _ hw, l', hl'⟩)
      exact absurd hge (Nat.not_le.mpr (e ▸ hlt))

/-- A new `resume` of a template (stage MM, step 4): the clause frame resumes the record
of its continuation again. The record holds its template, and the `resume` puts a new
copy of it on top of the clause frame. -/
theorem stack_reresume (env : Env) (tys : Tys) (B : BodyId → Prop)
    (ann : BodyId → CellAnn × CellAnn) (hP : ProgFrag env tys B ann) (s : State)
    (h0 : StackInv0 env tys B ann s) (hnf : NoFresh s) (hO : Others s)
    (hT : TemplsOk env tys B ann s) (hrr : AtReResume env s) :
    Safe (step env) s fun _ s' => ∃ s4,
      ((((StackInv0 env tys B ann s4 ∧ NoFresh s4) ∧ Steady s s4) ∧ OthersStep s s4) ∧
        PreMoveS env tys s4) ∧ (s' = s4 ∨ LateFire s4 s') := by
  obtain ⟨f, ws, bd, hfr, hB, hb, hat, hch, hc, hd, hvw, hpm, hid, hfo, htk⟩ := h0
  obtain ⟨f', ws', bd', blk, kont, arg, dest, n, u, a, k, r, hfr', hb', hblk, hst, hkd, ha, hv, hk,
    hne⟩ := hrr
  rw [hfr] at hfr'
  have e1 := List.cons.inj hfr'
  injection e1.1 with e3
  subst e3; have e2 := e1.2; subst e2
  rw [hb] at hb'; cases hb'
  obtain ⟨-, -, ⟨blk', c0, i0, hblk', hc0, hi0, hcl, -, hinv⟩, -⟩ := id hat
  rw [hblk] at hblk'; cases hblk'
  rw [hst] at hinv
  obtain ⟨a', k', vk, hkont, ha', hv', hlt, hkmk, hvk⟩ := resume_facts hP hB hb hblk hc0 hi0 hcl hinv hkd
  rw [ha] at ha'; cases ha'
  rw [hv] at hv'; cases hv'
  obtain ⟨kl, kp⟩ := kont
  simp only [Place.mk.injEq, true_and] at hkont
  subst hkont
  -- The clause frame is right above the mark of its record `k`.
  have hK := hP.kontRule hB hb
  obtain ⟨t, hkt, hmv⟩ := kont_of_resume hK hblk hkd
  have hRF := hK.res _ blk hblk _ _ _ _ _ hkd
  obtain ⟨k0, rest, hws⟩ := htk.1 bd hb (by rw [hkt]; rfl)
  obtain ⟨-, kl0, t0, a0, h1, h2, h3⟩ := htk.2 k0 rest hws bd hb hK hRF.1
  rw [hkt] at h1; cases h1
  rw [ha] at h2; cases h2
  rw [hv] at h3; cases h3
  rcases chain_cases hc with hnil | ⟨g, fs, hwg, hcg, hcase⟩ | ⟨W, ab, af, p, kk, rest', hu, -⟩
  · rw [hws] at hnil; cases hnil
  rotate_left
  · rw [hws] at hu; cases hu
  rcases hcase with ⟨e, -⟩ | ⟨_, _, _, e, -⟩ | ⟨k1, e, hcd, hhe, hcb⟩ | ⟨_, e, -⟩ | ⟨_, _, e, -⟩ |
      ⟨_, _, e, -⟩
  all_goals (try (rw [hws] at e; cases e; done))
  rw [hws] at e; cases e
  -- The template of record `k` and its facts.
  obtain ⟨r1, hr1, hst1, hto⟩ := hcd
  rw [hk] at hr1; cases hr1
  have hneR : templR r ≠ [] := fun e => hne ((templFr_nil_iff r).mpr e)
  have hpT := hT.2.2.2 k r hk hneR
  have hfrN : r.frames = [] → templFr r = [] := fun e =>
    (templFr_nil_iff r).mpr (by rw [templR_of_ne hst1, e])
  obtain ⟨f0, Q, i, c, o, vk0, htfT, hfl, hpkF, hid0, hchT⟩ := hpT
  have htf : r.frames = .code f0 :: (Q ++ [.handle i c o]) := by
    rw [← templR_of_ne hst1]; exact htfT
  rcases hto with hnil | ⟨f0', Q', i', c', htf', ⟨cl, hclm, hclb⟩, vk1, hpkd, hRA⟩
  · exact absurd (hfrN hnil) hne
  rw [htf] at htf'
  have e4 := List.cons.inj htf'
  injection e4.1 with e5
  subst e5
  obtain ⟨-, e6⟩ := List.append_inj' e4.2 rfl
  simp only [List.cons.injEq, SFrame.handle.injEq, and_true] at e6
  obtain ⟨rfl, rfl, rfl⟩ := e6
  have hmul : r.multi = true := by
    rcases (hnf k r hk (hkmk.rel hk)).2 with ⟨-, h0⟩ | ⟨h1, -⟩
    · exact absurd (hfrN h0) hne
    · exact h1
  -- The kind of the value of the `resume` is the kind of the result of the `perform`.
  have hvk1 : vk1 = vk0 := by
    obtain ⟨bd0, blk0, cap, op, args, l0, n0, u0, h1, h2, h3, h4⟩ := hpkd
    obtain ⟨-, -, -, bd0', blk0', -, -, cap', op', args', l0', n0', u0', h1', h2', -, -, -, -, h3', -,
      -, h4', -⟩ := id hpkF
    rw [h1] at h1'; cases h1'
    rw [h2] at h2'; cases h2'
    rw [h3] at h3'; cases h3'
    rw [h4] at h4'; cases h4'
    rfl
  subst hvk1
  have hvk0 : vk = vk1 := by
    have := hRA bd f.block blk i0 _ arg dest n u hb hblk hi0 hkd
    rw [hvk] at this; cases this; rfl
  subst hvk0
  -- The destination of the `resume` is a whole local.
  obtain ⟨dl, dp⟩ := dest
  have hdp : dp = #[] := by
    obtain ⟨b', h', -, -, hid1, hd1, hh1, hsite, ⟨g0, hcc, -⟩, -⟩ := ChainT.markOk Q _ _ hchT
    obtain ⟨b2, bd2, k2, blk2, c2, i2, dest2, n2, u2, hB2, hb2, hblk2, hc2, hi2, hterm2⟩ := hsite
    obtain ⟨hd2, _, _, hh2, -, -, -, -, -, -, hres, -⟩ :=
      hP.handle b2 bd2 hB2 hb2 k2 blk2 c2 i2 hblk2 hc2 hi2 hid1 dest2 n2 u2 hterm2
    rw [hh1] at hh2; cases hh2
    rw [hcc] at hclm
    have hmem := (mem_siteClauses hclm).1
    rw [hclb] at hmem
    exact (hres _ hmem bd hb f.block blk hblk _ _ _ _ _ hkd).1
  subst hdp
  -- The step: the continuation local, the argument, the wait, and the `resume`.
  refine (safe_congr _ _ s _ (run_step_code env s f ws bd blk hfr hb hblk)).mpr ?_
  simp only [show ¬ f.stmt < blk.stmts.size by omega, ↓reduceDIte, hkd]
  refine (safe_congr _ _ s _ (run_resume_term env bd s f ws kl arg ⟨dl, #[]⟩ n u a k hfr
    (plain_of_inv hinv ha) hv)).mpr ?_
  refine safe_bind _ _ s _ _ (safe_and _ _ _ _ (opKindM_step
    (O := fun b => ∃ a : Addr, IsCellS s a ∧ b ∈ bufsAt s.heap a) hinv arg vk hvk)
    (opKindM_keepCellIf hinv arg vk hvk kl a ha (KontRule env.tys bd) fun _ => hmv)) ?_
  rintro v s1 ⟨⟨hvv, hinv1, hft⟩, hka⟩
  refine safe_bind _ _ s1 _
    (fun _ s' => s' = withTop s1 { f with pending := some ⟨⟨dl, #[]⟩, some n⟩ })
    (by unfold await Safe; simp only [run_bind, run_top s1 f hinv1.top, run_setTop s1 f _ hinv1.top])
    ?_
  rintro _ s2 rfl
  have _hcm1 : Calm s s1 := hft.2.2.2.1
  have hftW := foot_withTop f { f with pending := some ⟨⟨dl, #[]⟩, some n⟩ } s s1 hft
  have hs1f : s1.frames = .code f :: ws := by
    obtain ⟨xs, hxs⟩ := hinv1.top
    have htl := hft.2.2.1
    rw [hxs, hfr] at htl
    simp only [List.tail_cons] at htl
    rw [hxs, htl]
  have hw2 : withTop s1 { f with pending := some ⟨⟨dl, #[]⟩, some n⟩ } =
      { s1 with frames := .code { f with pending := some ⟨⟨dl, #[]⟩, some n⟩ } :: ws } := by
    unfold withTop; rw [hs1f]
  rw [hw2] at hftW ⊢
  obtain ⟨r'', hk'', hr1, hr2, hr3⟩ := _hcm1.conts.2.1 k r hk
  cases hs'' : r''.st with
  | fresh =>
    exfalso
    rcases hr3 with e | ⟨-, e⟩ <;> rw [hs''] at e
    · exact hst1 e.symm
    · cases e
  | dropped =>
    exact safe_resume_done env _ k r'' v _ hk'' (by rw [hs'']; exact fun e => by cases e) (.inr hs'')
  | resumed =>
  generalize hf1 : ({ f with pending := some ⟨⟨dl, #[]⟩, some n⟩ } : Frame) = f1 at hftW ⊢
  have hf1c : f1.cells = f.cells := by rw [← hf1]
  have hf1v : f1.views = f.views := by rw [← hf1]
  have hf1e : f1.copyEnvs = f.copyEnvs := by rw [← hf1]
  have hf1h : f1.henv = f.henv := by rw [← hf1]
  have hf1b : f1.body = f.body := by rw [← hf1]
  have hf1l : f1.lent = f.lent := by rw [← hf1]
  have hRm : r''.multi = true := hr2.trans hmul
  have hRf : r''.frames = .code f0 :: (Q ++ [.handle i c f.henv]) := hr1.trans htf
  have hinvR : FrameInv tys bd { s1 with frames := .code f1 :: ws } f1
      (c0.run (stmtsOps bd blk blk.stmts.size)) ((i0.run (stmtsInit blk blk.stmts.size)).run arg.initOps) :=
    inv_move hinv1 ⟨ws, rfl⟩ hf1c hf1e hf1v rfl rfl rfl (by show ws = s1.frames.tail; rw [hs1f]; rfl)
  obtain ⟨hcR, hdR, hvwR⟩ := frame_keep (g := f1) (hob := othersHoldB_of_view hinv.own
      (othersKept_of_foot hfr hO (notBuf_of_own hinv.own) hftW (fun _ _ _ => ⟨rfl, rfl⟩) rfl hinv.own
        (notTaskBuf_of_own hinv.own hO) (fun _ _ _ => rfl)) _hcm1.1) hfr (show ({ s1 with frames := .code f1 :: ws } : State).frames = _ from rfl)
    hinv.own hinvR.own hinvR.ksz hc hd hvw (fun l' a' h => .inl ⟨l', by rw [← hf1c]; exact h,
      fun h => by rw [hf1l]; exact h⟩)
    ⟨by rw [hf1v], hf1h⟩ hftW
  generalize hSR : ({ s1 with frames := .code f1 :: ws } : State) = sR at hftW hinvR hcR hdR hvwR ⊢
  have hRheap : sR.heap = s1.heap := by rw [← hSR]
  have hRkept : sR.kept = s1.kept := by rw [← hSR]
  have hRlins : sR.lins = s1.lins := by rw [← hSR]
  have hRnid : sR.nextId = s1.nextId := by rw [← hSR]
  have hRfr : sR.frames = .code f1 :: ws := by rw [← hSR]
  have hkR : sR.conts[k]? = some r'' := by rw [← hSR]; exact hk''
  have hcsR : ContsSame s sR := hftW.2.2.2.1.conts
  have hRtask : taskFrames sR = taskFrames s := hcsR.2.2.1
  have hRcf : contFrames sR = [] := by rw [hcsR.frames]; exact hnf.frames
  -- The cells of the template keep their values from `s` to `sR`.
  have hnotO : ∀ x, IsCell s x → ¬ ∃ a' : Addr, IsCellS s a' ∧ x ∈ bufsAt s.heap a' :=
    notBuf_of_own hinv.own
  have hTm : ∀ w ∈ r.frames, stripF w ∈ taskFrames s := fun w hw => by
    unfold taskFrames; exact List.mem_append_right _ (mem_templFrames_of hk hst1 hw)
  have hkeepT : ∀ w ∈ r.frames, ∀ (l : LocalId) (x : Addr), w.ownCell l = some x →
      Keeps s sR x ∧ sR.kept.getD x false = s.kept.getD x false := by
    intro w hw l x hx
    have hx' : (stripF w).cellOf l = some x := by rw [cellOf_stripF]; exact hx
    obtain ⟨hlt, hno⟩ := hO _ (hTm w hw) l x hx'
    have hnf' : ∀ l' : LocalId, l' ∉ f.lent → f.cells[l']? ≠ some (some x) := fun l' _ hl' =>
      hno (.code f) (by rw [hfr]; exact List.mem_append_left _ (List.mem_cons_self ..)) l'
        ((cellOf_code f l' x).mpr hl')
    obtain ⟨k1, k2, -⟩ := hftW.2.1 x hlt hnf' (hnotO x (isCell_task (hTm w hw) hx'))
    exact ⟨k1, k2⟩
  have hnR : s.nextId ≤ sR.nextId := hftW.2.2.2.1.2.2.2
  rw [htfT] at hfl
  rw [htf] at hkeepT hTm
  have hpkR := hpkF.keep (fun l x hx => hkeepT _ (List.mem_cons_self ..) l x hx)
  have hchR := hchT.keep hnR Q _ _ (fun w hw => hkeepT w
    (List.mem_cons_of_mem _ (List.mem_append_left _ hw)))
  have hid0R : ∀ p ∈ f0.henv, p.2 < sR.nextId := fun p hp => Nat.lt_of_lt_of_le (hid0 p hp) hnR
  have htpR : TParked env tys B ann sR (.code f0 :: (Q ++ [.handle i c f.henv])) :=
    ⟨f0, Q, i, c, f.henv, _, rfl, hfl, hpkR, hid0R, hchR⟩
  -- The lent cells of the template are cells of the frames below the clause mark.
  have hlvR : LentV env tys sR k (.code g :: fs) := chain_lentV (hws ▸ hcR)
  have htR : templR r'' = .code f0 :: (Q ++ [.handle i c f.henv]) := by
    rw [templR_of_ne (by rw [hs'']; exact fun e => by cases e), hRf]
  have hlvT : ∀ cf, SFrame.code cf ∈ SFrame.code f0 :: (Q ++ [.handle i c f.henv]) → ∀ bd,
      env.prog.bodies[cf.body]? = some bd → ∀ (l : LocalId) (x : Addr), bd.foreign l = true →
      cf.cells[l]? = some (some x) →
      LentCell tys bd sR l x ∧ ∃ w ∈ ws, ∃ l', w.cellOf l' = some x := by
    intro cf hcf bd hbd l x hf hx
    obtain ⟨h1, w, hw, l', hl'⟩ := hlvR r'' hkR cf (htR ▸ hcf) bd hbd l x hf hx
    exact ⟨h1, w, by rw [hws]; exact List.mem_cons_of_mem _ hw, l', hl'⟩
  have hdfs : (SFrame.code f0 :: (Q ++ [.handle i c f.henv])).Pairwise DisjO := by
    have hmem : r ∈ s.conts.toList := by
      obtain ⟨hlt', e⟩ := Array.getElem?_eq_some_iff.mp hk
      rw [← e]; exact Array.getElem_mem_toList hlt'
    have h1 := (List.pairwise_flatMap.mp hT.2.1).1 r hmem
    rw [templFr_eq, templR_of_ne hst1, htf] at h1
    refine pairwise_disjO (P := fun a => ∃ w ∈ ws, ∃ l, w.cellOf l = some a)
      (List.pairwise_map.mp h1) ?_ ?_
    · intro w hw l a hc ho
      obtain ⟨cf, bd, rfl, hbd, hf, hx⟩ := htpR.lentCell w hw l a hc ho
      exact (hlvT cf hw bd hbd l a hf hx).2
    · rintro w hw l a ho ⟨w', hw', l', hl'⟩
      exact (hO _ (hTm w hw) l a (by rw [cellOf_stripF]; exact ho)).2 w'
        (List.mem_append_left _ (by rw [hfr]; exact List.mem_cons_of_mem _ hw')) l' hl'
  have hcellR : ∀ w ∈ SFrame.code f0 :: (Q ++ [.handle i c f.henv]), ∀ (l : LocalId) (x : Addr),
      w.cellOf l = some x → IsCell sR x := by
    intro w hw l x hx
    cases ho : w.ownCell l with
    | some x' =>
      have e : x' = x := by rw [ownCell_cellOf ho] at hx; cases hx; rfl
      subst e
      exact .inr ⟨stripF w, by unfold parkFrames; rw [hRcf, hRtask, List.nil_append]; exact hTm w hw,
        l, by rw [cellOf_stripF]; exact ho⟩
    | none =>
      obtain ⟨cf, bd, rfl, hbd, hf, hx'⟩ := htpR.lentCell w hw l x hx ho
      obtain ⟨-, w', hw', l', hl'⟩ := hlvT cf hw bd hbd l x hf hx'
      exact .inl ⟨w', by rw [hRfr]; exact List.mem_cons_of_mem _ hw', l', hl'⟩
  have hltR : ∀ x, IsCell sR x → x < sR.heap.size := by
    rintro x (⟨w, hw, y, hy⟩ | ⟨w, hw, y, hy⟩)
    · rw [hRfr] at hw
      rw [hRheap]
      rcases List.mem_cons.mp hw with rfl | hw
      · exact addr_lt hinv1 (by rw [← hf1c]; exact (cellOf_code f1 y x).mp hy)
      · exact Nat.lt_of_lt_of_le (chain_lt ws f.body hc w hw y x hy) hft.1
    · unfold parkFrames at hw
      rw [hRcf, hRtask, List.nil_append] at hw
      rw [hRheap]; exact Nat.lt_of_lt_of_le (hO w hw y x hy).1 hft.1
  -- The clause frame waits for the copy of the handled body.
  have hW : ∀ h' b W, (∀ cl ∈ c, cl.binds = []) → MarkOk env tys B ann sR h' i c f.henv f.henv b W
      (.code f1 :: ws) →
      MarkOk env tys B ann sR h' i c f.henv f1.henv b (Waits env tys B ann sR f1 ws)
        (.code f1 :: ws) := by
    rintro h' b W hfl ⟨hid1, hd1, hh1, hsite, hcc, hh, -, hlt1, hlt2, hhb, -⟩
    refine ⟨hid1, hd1, hh1, hsite, clausesOk_flat hcc hfl (List.mem_cons_self ..), hh, hf1h.symm,
      hlt1, hlt2, hhb, fun b' hb' => ?_⟩
    obtain ⟨b2, bd2, k2, blk2, c2, i2, dest2, n2, u2, hB2, hb2, hblk2, hc2, hi2, hterm2⟩ := hsite
    obtain ⟨hd2, cb, capL, hh2, -, -, hok, -, -, hcls, hres, -⟩ :=
      hP.handle b2 bd2 hB2 hb2 k2 blk2 c2 i2 hblk2 hc2 hi2 hid1 dest2 n2 u2 hterm2
    rw [hh1] at hh2; cases hh2
    have hcl1 := hclm
    obtain ⟨g0, hcs, -⟩ := hcc
    rw [hcs] at hcl1
    have hmem := (mem_siteClauses hcl1).1
    rw [hclb] at hmem
    obtain ⟨-, hroH, hroC⟩ := hres _ hmem bd hb f.block blk hblk _ _ _ _ _ hkd
    obtain ⟨cb', hbody, hro⟩ : ∃ cb', env.prog.bodies[b']? = some cb' ∧ RetOk tys cb' bd dl := by
      rcases hb' with rfl | ⟨op, hop⟩
      · exact ⟨cb, by rw [← hhb]; exact hok.body, hroH⟩
      · obtain ⟨cbb, hcbb, -⟩ := hcls _ hop
        exact ⟨cbb, hcbb, hroC _ hop cbb hcbb⟩
    refine ⟨fun bd' hb'' => ?_, hf1b ▸ hB, by rw [← hf1]; exact hfo, ?_,
      edge_of (bd := bd) (blk := blk) (hf1b ▸ hb) (by rw [← hf1]; exact hblk) (by
        rw [hkd]; exact .inr (.inr (.inr (.inl
        ⟨_, _, _, _, _, hid1, hd1, rfl, hh1, hb'.imp (fun e => hhb.trans e.symm) id,
          ⟨cl.op, by rw [hf1b]; exact hmem⟩⟩)))),
      by rw [← hf1]; exact hP.erefWL hB hb hblk hc0 hi0 hcl (by rw [hkd]; rfl) (by rw [hkd]; rfl),
      bd, blk, c0, i0, #[arg], dl,
      n, cb', hf1b ▸ hb, by rw [← hf1]; exact hblk, by rw [← hf1]; exact hc0,
      by rw [← hf1]; exact hi0, hcl, by rw [← hf1]; exact hst,
      .inr (.inr (.inl ⟨kl, arg, u, hid1, hd1, hkd, rfl, hh1, hb'.imp (fun e => hhb.trans e.symm) id,
        ⟨cl.op, by rw [hf1b]; exact hmem⟩⟩)), by rw [← hf1], by rw [← hf1]; exact hch, hbody, hro, ?_⟩
    · rw [hf1b, hb] at hb''; cases hb''; exact hvwR
    · refine ⟨htk.1.body (by rw [← hf1]; rfl), ?_⟩
      intro k0 rest0 hws' bd' hbd' hK' _
      change env.prog.bodies[f1.body]? = _ at hbd'
      rw [hf1b, hb] at hbd'; cases hbd'
      have hpn : (waitTop f1).block = n := by rw [← hf1]; rfl
      rw [hws] at hws'; cases hws'
      refine ⟨hpn ▸ hRF.2, kl, t, a, hkt, by show f1.cells[kl]? = _; rw [hf1c]; exact ha, ?_⟩
      rw [hRheap, hka hK']; exact hv
    · have e : (#[arg].toList.flatMap Operand.initOps) = arg.initOps := by simp
      rw [e, ← hRfr]; exact hinvR
  -- The `resume` copies the template.
  obtain ⟨fr, sC, hcp⟩ := copy_runs env tys B ann hP sR _
    ⟨f0, Q, i, c, f.henv, _, rfl, hfl, hpkR, hid0R, hchR⟩ (hdfs.imp And.left) hinvR.ksz hinvR.own
  unfold Safe
  rw [run_resume_again env sR k r'' v hkR hs'' hRm (by rw [hRf]; exact hcp)]
  change Safe (deliver env v)
    { sC with frames := fr ++ sC.frames } _
  obtain ⟨⟨hfrE, hco⟩, hsafe⟩ := copy_resume env tys B ann hP sR f1 ws f0 Q i c f.henv _ v hfl hpkR
    hid0R hchR hdfs hRfr hcellR hlvT hltR hdR hinvR.own hinvR.ksz (hnf.keep hcsR) hW (hf1b ▸ hcR) hvv
    hat.tyEq fr sC hcp
  refine safe_mono _ _ _ _ hsafe ?_
  rintro _ s' ⟨s4, ⟨⟨hI4, hN4⟩, hPM4, hDO⟩, hlate⟩
  -- The cells of the copies are new cells.
  have htp : TParked env tys B ann sR (.code f0 :: (Q ++ [.handle i c f.henv])) :=
    ⟨f0, Q, i, c, f.henv, _, rfl, hfl, hpkR, hid0R, hchR⟩
  have hnd := (htp.rec hP (hdfs.imp And.left)).2.1
  generalize hm : tmM env sR (.code f0 :: (Q ++ [.handle i c f.henv])) = m at hDO
  have hmx : m = pairsFrom sR.heap.size (ownedOf env sR (.code f0 :: (Q ++ [.handle i c f.henv]))) := by
    rw [← hm]; rfl
  have hnewF : ∀ w ∈ SFrame.code f0 :: (Q ++ [.handle i c f.henv]), ∀ (l : LocalId) (y : Addr),
      (copyFr m [] w).cellOf l = some y →
        sR.heap.size ≤ y ∨ ∃ w' ∈ ws, ∃ l', w'.cellOf l' = some y := by
    intro w hw l y hy
    obtain ⟨x, hx, rfl⟩ := copyFr_cellOf ((htp.mem w hw).imp (fun ⟨g, e, _⟩ => ⟨g, e⟩) id) hy
    cases ho : w.ownCell l with
    | some x' =>
      have e : x' = x := by rw [ownCell_cellOf ho] at hx; cases hx; rfl
      subst e
      rw [hmx]; exact .inl (cpA_ge hnd (htp.owned w hw l x' ho))
    | none =>
      obtain ⟨cf, bd, rfl, hbd, hf, hx'⟩ := htp.lentCell w hw l x hx ho
      rw [hmx, cpA_not (htp.notOwned hdfs cf hw bd hbd l x hf hx')]
      exact .inr (hlvT cf hw bd hbd l x hf hx').2
  obtain ⟨hcD, hk4, hc4, hl4, hz4, ⟨f0', hfr4, hc0'⟩, l0, b, hb0, hb4⟩ := hDO
  have hbge : sR.heap.size ≤ b := by
    obtain ⟨x, hx, rfl⟩ := copyFr_ownCell (m := m) (w := .code f0) (.inl ⟨f0, rfl⟩)
      (by rw [copyFr_code]; exact hb0)
    rw [hmx]; exact cpA_ge hnd (htp.owned _ (List.mem_cons_self ..) l0 x hx)
  obtain ⟨hh, hstr, hkk, hcc, hsC⟩ := hco.rest
  have hDheap : ({ sC with frames := fr ++ sC.frames } : State).heap = sC.heap := rfl
  have hold : ∀ x : Addr, x < sR.heap.size →
      s4.heap[x]? = sR.heap[x]? ∧ s4.kept.getD x false = sR.kept.getD x false ∧
        s4.capture.getD x false = sR.capture.getD x false := by
    intro x hx
    refine ⟨?_, ?_, ?_⟩
    · rw [hb4 x (fun e => absurd hbge (by rw [← e]; exact Nat.not_le.mpr hx))]; exact hco.old x hx
    · rw [hk4]; exact hco.keptOld x hx
    · rw [hc4]; exact hco.capOld x hx
  have hRD : Calm sR { sC with frames := fr ++ sC.frames } := by
    rw [hsC]; exact calm_same rfl rfl
  have hcp4 : CalmP s s4 := CalmP.trans hcD (hRD.trans hftW.2.2.2.1)
  have hl4' : s4.lins = sR.lins := by rw [hl4, hsC]
  have hcf4 : contFrames s4 = [] := by
    rw [hcp4.conts.frames]; exact hnf.frames
  refine ⟨s4, ⟨⟨⟨⟨hI4, hN4⟩, hcp4.steady⟩, ?_⟩, hPM4⟩, hlate⟩
  -- What the other tasks see.
  have hkc : ∀ x : Addr, s.capture.getD x false = true →
      Keeps s s4 x ∧ s4.capture.getD x false = true := by
    intro x hx
    obtain ⟨h1, h2⟩ := foot_capture hinv.own hfr (fun b' ⟨a', ha', hm'⟩ => hinv.own.capB a' b' ha'.isCell hm')
      hftW x hx
    have hxl : x < sR.heap.size := lt_of_capture hinvR.own h2
    obtain ⟨e1, -, e3⟩ := hold x hxl
    exact ⟨keeps_trans h1 (keeps_of_eq e1), by rw [e3]; exact h2⟩
  have hmem4 : ∀ w ∈ s4.frames, (∃ y, w = .code y ∧ ∀ (l : LocalId) (x : Addr),
      y.cells[l]? = some (some x) → sR.heap.size ≤ x ∨ ∃ w' ∈ ws, ∃ l', w'.cellOf l' = some x) ∨
      (∃ i' c' o', w = .handle i' c' o') ∨
      w = .code f1 ∨ w ∈ ws := by
    intro w hw
    rw [hfr4] at hw
    rcases List.mem_cons.mp hw with rfl | hw
    · refine .inl ⟨f0', rfl, fun l x hx => ?_⟩
      rw [hc0'] at hx
      exact hnewF (.code f0) (List.mem_cons_self ..) l x (by rw [copyFr_code, cellOf_code]; exact hx)
    rcases List.mem_append.mp hw with hw | hw
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hw
      have hqm : q ∈ SFrame.code f0 :: (Q ++ [.handle i c f.henv]) :=
        List.mem_cons_of_mem _ (List.mem_append_left _ hq)
      rcases htp.mem q hqm with ⟨g', rfl, -⟩ | ⟨i', c', o', rfl⟩
      · refine .inl ⟨cpF m g', rfl, fun l x hx => ?_⟩
        exact hnewF _ hqm l x (by rw [copyFr_code, cellOf_code]; exact hx)
      · exact .inr (.inl ⟨_, _, _, rfl⟩)
    rcases List.mem_cons.mp hw with rfl | hw
    · exact .inr (.inl ⟨_, _, _, rfl⟩)
    rcases List.mem_cons.mp hw with rfl | hw
    · exact .inr (.inr (.inl rfl))
    · exact .inr (.inr (.inr hw))
  have hsle : s.heap.size ≤ sR.heap.size := hftW.1
  refine ⟨othersKept_of_foot hfr hO hnotO hftW (fun x hx _ => ⟨(hold x hx).1, (hold x hx).2.1⟩) hl4'
    hinv.own (notTaskBuf_of_own hinv.own hO) (fun b hb _ => (hold b hb).1),
    fun w hw l x hx => ?_, bgKeep_of_calmP hkc hcp4, markFrom_sub (fun w hw => ?_) (fun x hx => .inl ?_)⟩
  · rw [hcf4, List.append_nil] at hw
    rcases hmem4 w hw with ⟨y, rfl, hy⟩ | ⟨_, _, _, rfl⟩ | rfl | hw
    · rcases hy l x ((cellOf_code y l x).mp hx) with hge | ⟨w', hw', l', hl'⟩
      · exact .inr (Nat.le_trans hsle hge)
      · exact .inl ⟨w', by rw [hfr]; exact List.mem_append_left _ (List.mem_cons_of_mem _ hw'),
          l', hl'⟩
    · simp [SFrame.cellOf] at hx
    · refine .inl ⟨.code f, by rw [hfr]; exact List.mem_append_left _ (List.mem_cons_self ..), l, ?_⟩
      rw [cellOf_code] at hx ⊢; rw [← hf1c]; exact hx
    · exact .inl ⟨w, by rw [hfr]; exact List.mem_append_left _ (List.mem_cons_of_mem _ hw), l, hx⟩
  · rw [hcf4, List.append_nil] at hw
    rcases hmem4 w hw with ⟨y, rfl, -⟩ | ⟨_, _, _, rfl⟩ | rfl | hw
    · exact .inl rfl
    · exact .inl rfl
    · exact .inl rfl
    · exact .inr (by rw [hfr]; exact List.mem_append_left _ (List.mem_cons_of_mem _ hw))
  · have e := hcp4.1
    simp only [schedView, Prod.mk.injEq] at e
    rw [e.2.2.2.2.2.2.2.2]; exact hx

/-! ## The first `resume` of a fresh `multi` continuation (stage MM, step 5) -/

/-- The frames of the records after a change of record `k`, for a map `F` of a record to
its frames. -/
theorem flatMap_set_split (F : ContRec → List SFrame) (c : Array ContRec) (k : Nat)
    (hk : k < c.size) (r' : ContRec) :
    ∃ A C : List SFrame, c.toList.flatMap F = A ++ F c[k] ++ C ∧
      (c.set! k r').toList.flatMap F = A ++ F r' ++ C := by
  refine ⟨(c.toList.take k).flatMap F, (c.toList.drop (k+1)).flatMap F, ?_, ?_⟩
  · conv => lhs; rw [← List.take_append_drop k c.toList]
    rw [List.drop_eq_getElem_cons (by simpa using hk)]
    simp
  · rw [Array.set!_eq_setIfInBounds, Array.toList_setIfInBounds, List.set_eq_take_append_cons_drop]
    simp [hk]

theorem resumeM_conts (s : State) (k : Nat) (r : ContRec) (j : Nat) :
    (resumeM s k r).conts[j]? =
      if j = k ∧ k < s.conts.size then some { r with st := .resumed } else s.conts[j]? := by
  simp only [resumeM, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
  by_cases h1 : k = j
  · subst h1
    by_cases h2 : k < s.conts.size
    · simp [h2]
    · simp [h2]
  · have : ¬ j = k := fun e => h1 e.symm
    simp [h1, this]

/-- After the record `k` of a fresh continuation becomes resumed and keeps its frames,
its frames are a template, and they are no longer frames of a fresh continuation. -/
theorem frames_resumeM {s : State} {k : Nat} {r : ContRec} (hk : s.conts[k]? = some r)
    (hst : r.st = .fresh) (ho : r.owner = s.cur) :
    (∃ A C, templRs s = A ++ C ∧ templRs (resumeM s k r) = A ++ r.frames ++ C) ∧
      ∃ A C, contFrames s = A ++ r.frames ++ C ∧ contFrames (resumeM s k r) = A ++ C := by
  have hlt : k < s.conts.size := lt_of_getElem? hk
  have hrk : s.conts[k] = r := by
    rw [Array.getElem?_eq_getElem hlt] at hk; cases hk; rfl
  refine ⟨?_, ?_⟩
  · obtain ⟨A, C, e1, e2⟩ := flatMap_set_split templR s.conts k hlt { r with st := .resumed }
    refine ⟨A, C, ?_, ?_⟩
    · show s.conts.toList.flatMap templR = _
      rw [e1, hrk]; unfold templR; rw [hst]; simp
    · show (s.conts.set! k _).toList.flatMap templR = _
      rw [e2]; rfl
  · obtain ⟨A, C, e1, e2⟩ := flatMap_set_split (freshFrT s.cur) s.conts k hlt
      { r with st := .resumed }
    refine ⟨A, C, ?_, ?_⟩
    · show s.conts.toList.flatMap (freshFrT s.cur) = _
      rw [e1, hrk]; unfold freshFrT freshFr; rw [ite_eq_left ho, hst]
    · show (s.conts.set! k _).toList.flatMap (freshFrT s.cur) = _
      rw [e2]; simp [freshFrT, freshFr]

/-- A clause mark that is done stays done when another record becomes resumed. -/
theorem clauseDone_resumeM {s : State} {k j : Nat} {r : ContRec} {h0 : List SFrame → Prop}
    (hk : ∀ r0, s.conts[k]? = some r0 → r0.st = .fresh)
    (h : ClauseDone s j h0) : ClauseDone (resumeM s k r) j h0 := by
  by_cases e : j = k
  · subst e
    obtain ⟨r0, hr0, h1, -⟩ := h
    exact absurd (hk r0 hr0) h1
  · obtain ⟨r0, hr0, h1, h2⟩ := h
    refine ⟨r0, ?_, h1, h2⟩
    rw [resumeM_conts]
    simp [e, hr0]

/-- A frame with no lent local, or a `handle` mark, has no cell in common with a frame
that does not hold its own cells (`Disj` gives `DisjR`). -/
theorem disjR_of_lentNil {x y : SFrame}
    (hx : (∃ g, x = .code g ∧ g.lent = []) ∨ ∃ i c o, x = .handle i c o) (h : Disj x y) :
    DisjR x y := by
  intro l₁ l₂ a h₁ h₂
  rcases hx with ⟨g, rfl, hg⟩ | ⟨i, c, o, rfl⟩
  · exact h l₁ l₂ a (ownCell_of_cellOf h₁ (fun g' e => by cases e; rw [hg]; exact List.not_mem_nil)
      ⟨g, rfl⟩) h₂
  · simp [SFrame.cellOf] at h₁

/-- A pairwise relation on a list with a list `F` put in the middle. -/
theorem pairwise_insert {R : SFrame → SFrame → Prop} {A F C : List SFrame}
    (hAC : (A ++ C).Pairwise R) (hF : F.Pairwise R) (h1 : ∀ a ∈ A, ∀ x ∈ F, R a x)
    (h2 : ∀ x ∈ F, ∀ c ∈ C, R x c) : (A ++ F ++ C).Pairwise R := by
  obtain ⟨hA, hC, hAC'⟩ := List.pairwise_append.mp hAC
  refine List.pairwise_append.mpr ⟨List.pairwise_append.mpr ⟨hA, hF, h1⟩, hC, fun x hx c hc => ?_⟩
  rcases List.mem_append.mp hx with hx | hx
  · exact hAC' x hx c hc
  · exact h2 x hx c hc

/-- The first `resume` of a fresh `multi` continuation (stage MM, step 5): the record
becomes resumed and keeps its frames as a template, and a copy of them goes on top of the
clause frame. The value goes to the copy of the parked frame. -/
theorem stack_resume_multi (env : Env) (tys : Tys) (B : BodyId → Prop)
    (ann : BodyId → CellAnn × CellAnn) (hP : ProgFrag env tys B ann) (s : State)
    (hs : FreshInv env tys B ann s) (hO : Others s) (hT : TemplsOk env tys B ann s)
    (hmk : ∃ (k : Nat) (r : ContRec), s.conts[k]? = some r ∧ r.st = .fresh ∧ r.multi = true ∧
      r.owner = s.cur)
    (hk0 : ¬ ∀ f ws, s.frames = .code f :: ws → ∀ bd blk, env.prog.bodies[f.body]? = some bd →
      bd.blocks[f.block]? = some blk → f.stmt < blk.stmts.size)
    (hnr : ∀ f ws, s.frames = .code f :: ws → ∀ bd blk, env.prog.bodies[f.body]? = some bd →
      bd.blocks[f.block]? = some blk → blk.term.kind ≠ .Return)
    (hnrt : ∀ f ws, s.frames = .code f :: ws → ∀ bd blk, env.prog.bodies[f.body]? = some bd →
      bd.blocks[f.block]? = some blk → ¬ RootT env bd blk.term.kind)
    (hnj : ∀ f ws, s.frames = .code f :: ws → ∀ bd blk, env.prog.bodies[f.body]? = some bd →
      bd.blocks[f.block]? = some blk → ¬ IsJump blk.term.kind)
    (hns : ∀ f ws, s.frames = .code f :: ws → ∀ bd blk, env.prog.bodies[f.body]? = some bd →
      bd.blocks[f.block]? = some blk → ¬ SleepT env blk.term.kind) :
    Safe (step env) s fun _ s' => ∃ s4,
      ((((StackInv0 env tys B ann s4 ∧ NoFresh s4) ∧ Steady s s4) ∧
        (OthersKept s s4 ∧ Others s4 ∧ BgKeepG (TemplOut env tys B ann) s s4 ∧ MarkFrom s s4)) ∧
        PreMoveS env tys s4) ∧ (s' = s4 ∨ LateFire s4 s') := by
  have hHM0 : HasMulti env := by
    obtain ⟨_, _, _, k, r, _, _, _, _, _, _, _, _, _, ids, n, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, hk, _, hmf0, _, _, hoth, _, _, _, _, _, _, hNW, _⟩ := hs
    obtain ⟨k1, r1, hk1, hst1, hm1, ho1⟩ := hmk
    by_cases e : k1 = k
    · subst e; rw [hk] at hk1; cases hk1
      exact (hmf0.resolve_left (by rw [hm1]; exact Bool.noConfusion)).1
    by_cases hi : k1 ∈ ids
    · rw [(hNW.multi n k1 hi r1 hk1).1] at hm1; cases hm1
    · exact absurd hst1 (hoth k1 r1 e hi hk1 (.inr ho1)).1
  obtain ⟨f, ws, bd, k, r, f0, Q, i, c, o, g, fs, vk, hfr, hws, hB, hb, hat, hch, hvw, hpm, hid, hfo,
    hd, hra, hwg, hhe, hcg, hk, hrst, hmf0, hrf, hcf, hoth, hpk, hcq, hcl0⟩ :=
    hs.toO fun _ _ _ _ _ _ hnm => hnm hHM0
  have hkow : r.owner = s.cur := hcl0.2.2.2.2.2
  have hrm : r.multi = true := by
    obtain ⟨k1, r1, hk1, hst1, hm1, ho1⟩ := hmk
    by_cases e : k1 = k
    · subst e; rw [hk] at hk1; cases hk1; exact hm1
    · exact absurd hst1 (hoth k1 r1 e hk1 (.inr ho1)).1
  obtain ⟨hHM, hflT, hRA, hQc⟩ := hmf0.resolve_left (by rw [hrm]; exact Bool.noConfusion)
  obtain ⟨-, -, ⟨blk, c0, i0, hblk, hc0, hi0, hcl, hle, hinv⟩, -⟩ := id hat
  have hb' := hat.body
  rw [hb] at hb'; cases hb'
  have hst : f.stmt = blk.stmts.size := by
    refine Nat.le_antisymm hle (Nat.not_lt.mp fun h => hk0 fun f' ws' hfr' bd' blk' hb' hblk' => ?_)
    rw [hfr] at hfr'
    have e := List.cons.inj hfr'
    injection e.1 with e1
    subst e1
    rw [hb] at hb'; cases hb'
    rw [hblk] at hblk'; cases hblk'
    exact h
  rw [hst] at hinv
  -- A clause that can not `resume` ends each block with `Return` or a root `perform`.
  have hnrA : ¬ RetAbort env tys B (ann f.body).2 bd := fun ⟨hrt, _⟩ => by
    rcases hrt.not_sleep hblk hcl (hns f ws hfr bd blk hb hblk) with hkR | hkR
    · exact hnr f ws hfr bd blk hb hblk hkR
    · exact hnrt f ws hfr bd blk hb hblk hkR.1
  obtain ⟨P, hPb, hPre⟩ := hra.resolve_right hnrA
  -- The block ends with the `resume`: it is not a jump and not a root `perform`.
  have hra : ResumeIn tys bd (ann f.body).2 vk f.block := by
    rcases hPre.1 f.block blk hPb hblk with h | ⟨-, ⟨n', hk', -⟩ | ⟨on, arms, o', hk', -⟩ | ⟨hR, -⟩ |
        hSP | ⟨_, _, _, _, _, _, _, _, _, _, hnm⟩ |
        ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hnm2⟩⟩
    · exact h
    · exact absurd (.inl ⟨n', hk'⟩) (hnj f ws hfr bd blk hb hblk)
    · exact absurd (.inr ⟨on, arms, o', hk'⟩) (hnj f ws hfr bd blk hb hblk)
    · exact absurd hR.1 (hnrt f ws hfr bd blk hb hblk)
    · exact absurd hSP.sleepT (hns f ws hfr bd blk hb hblk)
    · exact absurd hHM0 hnm.1
    · exact absurd hHM0 hnm2
  -- A clause that can `resume` is not a clause of the `fail` of a timeout (U5e).
  obtain ⟨hpk, hid0⟩ := hpk.resolve_right fun ⟨_, h⟩ => hnrA h
  obtain ⟨blk2, i02, kl, arg, l, n, u, hblk2, hi02, hterm, hvk⟩ := hra
  rw [hblk] at hblk2; cases hblk2
  rw [hi0] at hi02; cases hi02
  obtain ⟨a, k', -, -, ha, hv, hlt, hkmk, -⟩ := resume_facts hP hB hb hblk hc0 hi0 hcl hinv hterm
  -- The frames below the clause frame and the parked frames.
  have hLW := fresh_mem (f0 := f0) (Q := Q) (i := i) (c := c) (o := o) hws (hcf.trans hrf)
  have hLlt : ∀ w ∈ SFrame.code f0 :: (Q ++ .handle i c o :: .code g :: fs), ∀ (l : LocalId)
      (a : Addr), w.cellOf l = some a → a < s.heap.size := by
    intro w hw l a ha
    rcases List.mem_cons.mp hw with rfl | hw
    · obtain ⟨-, -, _, _, _, -, hinv0⟩ := parkedT_inv (X := False) (.inl ⟨hpk, hid0⟩)
      exact addr_lt hinv0 ((cellOf_code _ l a).mp ha)
    · exact chain_lt _ f0.body hcq w hw l a ha
  have hWL : ∀ w ∈ ws ++ contFrames s,
      w = .clause k ∨ w ∈ SFrame.code f0 :: (Q ++ .handle i c o :: .code g :: fs) := by
    intro w hw
    rw [hws, hcf, hrf] at hw
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw ⊢
    rcases hw with (h | h | h) | (h | h | h)
    · exact .inl h
    · exact .inr (.inr (.inr (.inr (.inl h))))
    · exact .inr (.inr (.inr (.inr (.inr h))))
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr (.inl h)))
  have hWlt : ∀ w ∈ ws ++ contFrames s, ∀ (l : LocalId) (a : Addr), w.cellOf l = some a →
      a < s.heap.size := by
    intro w hw l a ha
    rcases hWL w hw with rfl | hw'
    · simp [SFrame.cellOf] at ha
    · exact hLlt w hw' l a ha
  have hcell : ∀ w ∈ ws ++ contFrames s, ∀ (l : LocalId) (a : Addr), w.cellOf l = some a →
      IsCell s a := by
    intro w hw l a ha
    rcases List.mem_append.mp hw with hw | hw
    · exact .inl ⟨w, by rw [hfr]; exact List.mem_cons_of_mem _ hw, l, ha⟩
    · exact .inr ⟨w, park_of_cont hw, l, ha⟩
  have hdis : ∀ w ∈ ws ++ contFrames s, Disj (.code f) w := fun w hw =>
    (List.pairwise_cons.mp hd).1 w ((fresh_rest_mem hws w).mp hw)
  have hlt0 : ∀ a, IsCell s a → a < s.heap.size := by
    rintro a (⟨w, hw, x, hx⟩ | ⟨w, hw, x, hx⟩)
    · rw [hfr] at hw
      rcases List.mem_cons.mp hw with rfl | hw'
      · exact addr_lt hinv ((cellOf_code f x a).mp hx)
      · exact hWlt w (List.mem_append_left _ hw') x a hx
    · rcases List.mem_append.mp hw with hw | hw
      · exact hWlt w (List.mem_append_right _ hw) x a hx
      · exact (hO w hw x a hx).1
  have hnotO : ∀ a, IsCell s a → ¬ ∃ a' : Addr, IsCellS s a' ∧ a ∈ bufsAt s.heap a' := by
    rintro a hca ⟨a', ha', hm⟩
    exact (hinv.own.out a' a ha'.isCell hm).1 hca
  -- The step: the continuation local, the argument, the wait, and the `resume`.
  refine (safe_congr _ _ s _ (run_step_code env s f ws bd blk hfr hb hblk)).mpr ?_
  simp only [show ¬ f.stmt < blk.stmts.size by omega, ↓reduceDIte, hterm]
  refine (safe_congr _ _ s _ (run_resume_term env bd s f ws kl arg ⟨l, #[]⟩ n u a k' hfr
    (plain_of_inv hinv ha) hv)).mpr ?_
  refine safe_bind _ _ s _ _ (safe_and _ _ _ _ (opKindM_step
    (O := fun b => ∃ a : Addr, IsCellS s a ∧ b ∈ bufsAt s.heap a) hinv arg vk hvk)
    (opKindM_keepCellIf hinv arg vk hvk kl a ha (KontRule env.tys bd)
      fun hK => by obtain ⟨_, _, hm⟩ := kont_of_resume hK hblk hterm; exact hm)) ?_
  rintro v s1 ⟨⟨hvv, hinv1, hft⟩, hka⟩
  refine safe_bind _ _ s1 _
    (fun _ s' => s' = withTop s1 { f with pending := some ⟨⟨l, #[]⟩, some n⟩ })
    (by unfold await Safe; simp only [run_bind, run_top s1 f hinv1.top, run_setTop s1 f _ hinv1.top])
    ?_
  rintro _ s2 rfl
  have _hcm1 : Calm s s1 := hft.2.2.2.1
  have hcs2 : ContsSame s (withTop s1 { f with pending := some ⟨⟨l, #[]⟩, some n⟩ }) :=
    _hcm1.conts.eq_right (conts_withTop _ _)
  have hlt2 : k' < (withTop s1 { f with pending := some ⟨⟨l, #[]⟩, some n⟩ }).conts.size := by
    rw [hcs2.size]; exact hlt
  by_cases hkk : k' = k
  rotate_left
  · -- Another continuation was resumed or dropped: a fault.
    obtain ⟨r0, hr0, e1, e2, e3⟩ := hcs2.back (Array.getElem?_eq_getElem hlt2)
    have hrel0 : r0.st ≠ .fresh ∨ r0.owner = s.cur := hkmk.rel hr0
    have hS := Settled.keep (hoth k' r0 hkk hr0 hrel0) ⟨e1, e2, e3⟩
    refine safe_resume_done env _ k' _ v _ (Array.getElem?_eq_getElem hlt2) hS.1 ?_
    cases hm : (withTop s1 { f with pending := some ⟨⟨l, #[]⟩, some n⟩ }).conts[k'].multi
    · exact .inl rfl
    · refine .inr ?_
      -- With a `multi` operation, the cell of the continuation local holds `k`
      -- (`KStrict`). Without one, no record holds a template.
      have hd : r0.st = .dropped := by
        by_cases hmu : HasMulti env
        · exfalso
          rcases hcl0.2.2.2.1 hmu with hrt | ⟨kl0, t0, a0, hk0', hc0', hv0⟩
          · rcases hrt.1 f.block blk hblk hcl with hkR | hkR
            · exact hnr f ws hfr bd blk hb hblk hkR
            · exact hnrt f ws hfr bd blk hb hblk hkR.1
          · obtain ⟨t1, ht1, -⟩ := kont_of_resume (hP.kontRule hB hb) hblk hterm
            rw [ht1] at hk0'; cases hk0'
            rw [ha] at hc0'; cases hc0'
            rw [hv] at hv0; cases hv0
            exact hkk rfl
        · exact hT.dropped hmu hr0 (hoth k' r0 hkk hr0 hrel0) (by rw [← e2, hm])
      rcases e3 with e | ⟨-, e⟩
      · rw [e, hd]
      · exact e
  subst hkk
  obtain ⟨r'', hk'', hr1, hr2, hr3, -⟩ := hcs2.2.1 k' r hk
  have hst'' : r''.st = .fresh := by
    rcases hr3 with e | ⟨hne, -⟩
    · rw [e, hrst]
    · exact absurd hrst hne
  have hRm : r''.multi = true := hr2.trans hrm
  have hr''f : r''.frames = .code f0 :: (Q ++ [.handle i c o]) := hr1.trans hrf
  have hs1f : s1.frames = .code f :: ws := by
    obtain ⟨xs, hxs⟩ := hinv1.top
    have htl := hft.2.2.1
    rw [hxs, hfr] at htl
    simp only [List.tail_cons] at htl
    rw [hxs, htl]
  have hw2 : withTop s1 { f with pending := some ⟨⟨l, #[]⟩, some n⟩ } =
      { s1 with frames := .code { f with pending := some ⟨⟨l, #[]⟩, some n⟩ } :: ws } := by
    unfold withTop; rw [hs1f]
  rw [hw2] at hk'' hcs2 hlt2
  rw [hw2]
  have hcfe1 : contFrames s1 = contFrames s := _hcm1.conts.frames
  generalize hf1 : ({ f with pending := some ⟨⟨l, #[]⟩, some n⟩ } : Frame) = f1 at hk'' hcs2 hlt2 ⊢
  have hf1c : f1.cells = f.cells := by rw [← hf1]
  have hf1v : f1.views = f.views := by rw [← hf1]
  have hf1e : f1.copyEnvs = f.copyEnvs := by rw [← hf1]
  have hf1h : f1.henv = f.henv := by rw [← hf1]
  have hf1b : f1.body = f.body := by rw [← hf1]
  have hf1l : f1.lent = f.lent := by rw [← hf1]
  have hc2 : contFrames { s1 with frames := .code f1 :: ws } = contFrames s := hcfe1
  have ht2 : templFrames { s1 with frames := .code f1 :: ws } = templFrames s := hcs2.templ
  generalize hs2 : ({ s1 with frames := .code f1 :: ws } : State) = s2 at hk'' hcs2 hlt2 hc2 ht2 ⊢
  have h2heap : s2.heap = s1.heap := by rw [← hs2]
  have h2kept : s2.kept = s1.kept := by rw [← hs2]
  have h2cap : s2.capture = s1.capture := by rw [← hs2]
  have h2lins : s2.lins = s1.lins := by rw [← hs2]
  have h2nid : s2.nextId = s1.nextId := by rw [← hs2]
  have h2sv : schedView s2 = schedView s1 := by rw [← hs2]; rfl
  have h2fr : s2.frames = .code f1 :: ws := by rw [← hs2]
  have h2ot : otherTaskFrames s2 = otherTaskFrames s := by
    have e := hcs2.2.2.1
    unfold taskFrames at e
    rw [ht2] at e
    exact List.append_cancel_right e
  -- The outer handlers of the mark of the template are the handlers of the clause frame.
  obtain ⟨-, -, -, -, -, -, -, -, ho1, -⟩ :=
    chain_markAt Q.length Q f0.body f0.henv (Nat.le_refl _) hcl0.2.1 hcq
  have hoe : o = f1.henv := ho1.trans (hf1h.trans hhe).symm
  -- The template is flat.
  rw [hrf] at hflT hQc
  obtain ⟨S, hS, hfl'⟩ := id hflT
  have hQS : ∀ w ∈ Q, ∃ cf, w = .code cf ∧ cf.body ∈ S := by
    intro w hw
    obtain ⟨cf, rfl⟩ := hQc f0 Q i c o rfl w hw
    rcases hfl' _ (List.mem_cons_of_mem _ (List.mem_append_left _ hw)) with
      ⟨cf', e, hcS, -⟩ | ⟨_, _, _, e, -⟩
    · cases e; exact ⟨_, rfl, hcS⟩
    · cases e
  have hf0S : f0.body ∈ S := by
    rcases hfl' _ (List.mem_cons_self ..) with ⟨cf', e, hcS, -⟩ | ⟨_, _, _, e, -⟩
    · cases e; exact hcS
    · cases e
  have hcf0 : ∀ cl ∈ c, cl.binds = [] := by
    rcases hfl' _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_singleton_self _))) with
      ⟨_, e, -⟩ | ⟨_, _, _, e, hb⟩
    · cases e
    · cases e; exact hb
  -- The state after the record becomes resumed.
  have hkow2 : r''.owner = s2.cur := hcs2.owner hk hk'' hkow
  obtain ⟨⟨AR, CR, hRsA, hRR⟩, ⟨A', C', hCA, hCR⟩⟩ := frames_resumeM hk'' hst'' hkow2
  rw [hr''f] at hRR hCA
  have hTA : templFrames s2 = AR.map stripF ++ CR.map stripF := by
    rw [templFrames_eq, hRsA, List.map_append]
  have hTR : templFrames (resumeM s2 k' r'') =
      AR.map stripF ++ (SFrame.code f0 :: (Q ++ [.handle i c o])).map stripF ++
        CR.map stripF := by
    rw [templFrames_eq, hRR, List.map_append, List.map_append]
  have hsRs : templRs s = AR ++ CR := (hcs2.templEq.1).symm.trans hRsA
  generalize hA : AR.map stripF = A at hTA hTR
  generalize hC : CR.map stripF = C at hTA hTR
  have hsT : templFrames s = A ++ C := ht2.symm.trans hTA
  have hA'C' : A' = [] ∧ C' = [] := by
    have e := congrArg List.length (hCA.symm.trans (hc2.trans (hcf.trans hrf)))
    simp only [List.length_append, List.length_cons] at e
    exact ⟨List.eq_nil_of_length_eq_zero (by omega), List.eq_nil_of_length_eq_zero (by omega)⟩
  rw [hA'C'.1, hA'C'.2] at hCR
  have hRsz0 : (resumeM s2 k' r'').conts.size = s.conts.size := by
    show (Array.set! _ _ _).size = _
    rw [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds]
    exact hcs2.size
  have hRk0 : (resumeM s2 k' r'').conts[k']? = some { r'' with st := .resumed } := by
    rw [resumeM_conts]; simp [hlt2]
  have hRot0 : otherTaskFrames (resumeM s2 k' r'') = otherTaskFrames s :=
    (otherTF_conts_set hk'' (by unfold freshFrO; simp [hkow2])).trans h2ot
  have hcdR0 : ∀ j h0, ClauseDone s j h0 → ClauseDone (resumeM s2 k' r'') j h0 := by
    intro j h0 hj
    refine clauseDone_resumeM (fun r0 hr0 => ?_) (hj.keep hcs2)
    rw [hk''] at hr0; cases hr0
    exact hst''
  have hNFR0 : NoFresh (resumeM s2 k' r'') := by
    intro j r' h ho
    rw [resumeM_conts] at h
    split at h
    · cases h
      exact ⟨(fun e => by cases e), .inr ⟨hRm, .inr (by rw [hr''f]; simp)⟩⟩
    · rename_i hn
      by_cases hj : j = k'
      · subst hj; exact absurd ⟨rfl, hlt2⟩ hn
      · exact hcs2.settled_back h ho fun r1 hr1' => hoth j r1 hj hr1'
  have hkmAR : KMineAll s (resumeM s2 k' r'') :=
    hcs2.kmineA.trans (kmineA_resumeM s2 k' r'' hk'' hkow2 hRm (by rw [hr''f]; simp)) (Nat.le_of_eq hcs2.1.symm) hcs2.2.2.2
  have hkmR : KMineUp s (resumeM s2 k' r'') := hkmAR.up hcs2.2.2.2
  have hkm1R : KMineUp s1 (resumeM s2 k' r'') := by
    rw [← hs2]; exact (kmineA0_resumeM _ k' r'').up rfl
  generalize hSR : resumeM s2 k' r'' = sR at hTR hRR hCR hRsz0 hRk0 hRot0 hcdR0 hNFR0 hkmR hkm1R hkmAR
  have hRheap : sR.heap = s1.heap := by rw [← hSR]; exact h2heap
  have hRkept : sR.kept = s1.kept := by rw [← hSR]; exact h2kept
  have hRcap : sR.capture = s1.capture := by rw [← hSR]; exact h2cap
  have hRlins : sR.lins = s1.lins := by rw [← hSR]; exact h2lins
  have hRnid : sR.nextId = s1.nextId := by rw [← hSR]; exact h2nid
  have hRsv : schedView sR = schedView s1 := by rw [← hSR]; exact h2sv
  have hRflow : sR.flow = s1.flow := by rw [← hSR, ← hs2]; rfl
  have hRfr : sR.frames = .code f1 :: ws := by rw [← hSR]; exact h2fr
  have hRcf : contFrames sR = [] := hCR
  have hRtask : taskFrames sR = otherTaskFrames s ++
      (A ++ (SFrame.code f0 :: (Q ++ [.handle i c o])).map stripF ++ C) := by
    unfold taskFrames; rw [hRot0, hTR]
  have hstask : taskFrames s = otherTaskFrames s ++ (A ++ C) := by
    unfold taskFrames; rw [hsT]
  have hReta : ({ sR with frames := .code f1 :: ws } : State) = sR := by rw [← hRfr]
  -- The cells of `sR` are the cells of `s`.
  have hIsR : ∀ a, IsCell sR a → IsCell s a := by
    rintro a (⟨w, hw, x, hx⟩ | ⟨w, hw, x, hx⟩)
    · rw [hRfr] at hw
      rcases List.mem_cons.mp hw with rfl | hw
      · refine .inl ⟨.code f, by rw [hfr]; exact List.mem_cons_self .., x, ?_⟩
        rw [cellOf_code] at hx ⊢; rw [← hf1c]; exact hx
      · exact .inl ⟨w, by rw [hfr]; exact List.mem_cons_of_mem _ hw, x, hx⟩
    · unfold parkFrames at hw
      rw [hRcf, List.nil_append, hRtask] at hw
      simp only [List.mem_append] at hw
      rcases hw with hw | (hw | hw) | hw
      · exact .inr ⟨w, List.mem_append_right _ (by rw [hstask]; exact List.mem_append_left _ hw), x, hx⟩
      · exact .inr ⟨w, List.mem_append_right _ (by rw [hstask]; simp [hw]), x, hx⟩
      · obtain ⟨w0, hw0, rfl⟩ := List.mem_map.mp hw
        rw [cellOf_stripF] at hx
        exact .inr ⟨w0, park_of_cont (by rw [hcf, hrf]; exact hw0), x, ownCell_cellOf hx⟩
      · exact .inr ⟨w, List.mem_append_right _ (by rw [hstask]; simp [hw]), x, hx⟩
  have hIs1 : ∀ a, IsCell s a → IsCell s1 a := by
    rintro a (⟨w, hw, x, hx⟩ | ⟨w, hw, x, hx⟩)
    · exact .inl ⟨w, by rw [hs1f, ← hfr]; exact hw, x, hx⟩
    · exact .inr ⟨w, by rw [_hcm1.conts.park]; exact hw, x, hx⟩
  have hltR : ∀ a, IsCell sR a → a < sR.heap.size := fun a ha => by
    rw [hRheap]; exact Nat.lt_of_lt_of_le (hlt0 a (hIsR a ha)) hft.1
  have hownR : OwnInv sR :=
    own_cells hinv1.own hRheap hRkept hRcap (fun a ha => .inl (hIs1 a (hIsR a ha)))
      (linsUp_of_eq hRlins) (Nat.le_of_eq (by rw [hRsz0]; exact _hcm1.conts.size))
  have hksR : sR.kept.size ≤ sR.heap.size := by rw [hRkept, hRheap]; exact hinv1.ksz
  have hctR : s.conts.size ≤ sR.conts.size := Nat.le_of_eq hRsz0.symm
  have hsc1R : ScopesKeep s1 sR := by
    have e := hRsv; simp only [schedView, Prod.mk.injEq] at e
    first
      | exact ScopesKeep.of_eq e.2.2.2.2.2.1 e.2.1
      | exact ScopesKeep.of_eq e.2.2.2.2.2.1.symm e.2.1.symm
  have hscR : ScopesKeep s sR := _hcm1.scopesLe.trans hsc1R
  have hrtR : RootOf sR = RootOf s := by
    rw [← _hcm1.rootOf]
    first | exact rootOf_of_view hRsv | exact (rootOf_of_view hRsv).symm
  have hnidR : s.nextId ≤ sR.nextId := by rw [hRnid]; exact _hcm1.nextId
  have hszR : s.sims.size ≤ sR.sims.size := by rw [sims_of_view hRsv]; exact _hcm1.simsLe
  -- The cells of the old lists keep their values.
  have hK : ∀ a, Keeps s s1 a → Keeps s sR a := fun a h => by
    unfold Keeps at h ⊢; rw [hRheap]; exact h
  have hbelow : ∀ w ∈ SFrame.code f0 :: (Q ++ .handle i c o :: .code g :: fs), ∀ (x : LocalId)
      (a : Addr), w.cellOf x = some a →
      Keeps s sR a ∧ sR.kept.getD a false = s.kept.getD a false := by
    intro w hw x a ha
    have hw' := hLW w hw
    obtain ⟨h1, h2, -⟩ := hft.2.1 a (hWlt w hw' x a ha)
      (fun x' hnx hx' => hdis w hw' x' x a (ownCell_code hnx hx') ha)
      (hnotO a (hcell w hw' x a ha))
    exact ⟨hK a h1, by rw [hRkept]; exact h2⟩
  have hcapR : ∀ a : Addr, s.capture.getD a false = true →
      Keeps s sR a ∧ sR.capture.getD a false = true := by
    intro a ha
    obtain ⟨h1, h2⟩ := foot_capture hinv.own hfr (fun b ⟨a, ha, hm⟩ => hinv.own.capB a b ha.isCell hm)
      hft a ha
    exact ⟨hK a h1, by rw [hRcap]; exact h2⟩
  have hlkR : ∀ w ∈ SFrame.code f0 :: (Q ++ .handle i c o :: .code g :: fs), ∀ (x : LocalId)
      (a : Addr), w.cellOf x = some a → LinKeepAt s sR a := by
    intro w hw x a ha
    have hw' := hLW w hw
    exact linKeep_below hfr hft.2.2.2.2 hRlins hw' ha (hWlt w hw' x a ha)
      (fun x' hnx hx' => hdis w hw' x' x a (ownCell_code hnx hx') ha)
      (hnotO a (hcell w hw' x a ha))
  have hgL : ∀ w ∈ SFrame.code g :: fs,
      w ∈ SFrame.code f0 :: (Q ++ .handle i c o :: .code g :: fs) := fun w hw =>
    List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ hw))
  have hfL : ∀ w ∈ fs, w ∈ SFrame.code f0 :: (Q ++ .handle i c o :: .code g :: fs) :=
    fun w hw => hgL w (List.mem_cons_of_mem _ hw)
  have hQL : ∀ w ∈ Q, w ∈ SFrame.code f0 :: (Q ++ .handle i c o :: .code g :: fs) := fun w hw =>
    List.mem_cons_of_mem _ (List.mem_append_left _ hw)
  have hgR : ∀ w ∈ SFrame.code g :: fs, w ∈ sR.frames := fun w hw => by
    rw [hRfr, hws]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw)
  have hobR : OthersHoldB s sR := othersHoldB_of_view hinv.own
    (othersKept_of_foot hfr hO hnotO hft (fun _ _ _ => ⟨by rw [hRheap], by rw [hRkept]⟩) hRlins
      hinv.own (notTaskBuf_of_own hinv.own hO) (fun _ _ _ => by rw [hRheap]))
    (hRsv.trans _hcm1.1) (heldFrames_of_otherTF (hRsv.trans _hcm1.1) hRot0)
  have hwgR := waits_keep (hob := hobR) g fs _ hwg (fun w hw => hbelow w (hgL w hw)) hcapR hksR hownR
    (fun w hw => .inl (hgR w hw)) (fun w hw => hlkR w (hgL w hw)) hctR hscR (hkm := hkmR)
  have hcgR := chain_keep (hob := hobR) fs g.body g.henv hcg (fun w hw => hbelow w (hfL w hw)) hcapR hksR hownR
    (fun w hw => .inl (hgR w (List.mem_cons_of_mem _ hw))) (fun w hw => hlkR w (hfL w hw)) hctR
    hnidR hcdR0 hscR (fun h => h.of_eq hrtR) hszR (hkm := hkmR)
  -- The facts of the template in `sR`.
  have hpkR : ParkedF env tys B ann sR f0 vk :=
    (hpk.toF hS hf0S).keep fun x a hx => hbelow _ (List.mem_cons_self ..) x a (ownCell_cellOf hx)
  have hid0R : ∀ p ∈ f0.henv, p.2 < sR.nextId := fun p hp => Nat.lt_of_lt_of_le (hid0 p hp) hnidR
  have hchR : ChainT env tys B ann sR i c o f0.body f0.henv Q :=
    (Chain.toT hS hcf0 Q f0.body f0.henv hcq hQS).keep hnidR Q _ _ fun w hw x a hx =>
      hbelow w (hQL w hw) x a (ownCell_cellOf hx)
  have htpR : TParked env tys B ann sR (.code f0 :: (Q ++ [.handle i c o])) :=
    ⟨f0, Q, i, c, o, vk, rfl, hflT, hpkR, hid0R, hchR⟩
  have hpF : (SFrame.code f0 :: (Q ++ [.handle i c o])).Pairwise Disj := by
    have h1 := (List.pairwise_cons.mp (List.pairwise_cons.mp hd).2).2
    rw [hcf, hrf] at h1
    exact (List.pairwise_append.mp h1).1
  -- The lent cells of the template are cells of the frames below the clause mark.
  have hLs : ∀ cf, SFrame.code cf ∈ SFrame.code f0 :: (Q ++ [.handle i c o]) → ∀ bd,
      env.prog.bodies[cf.body]? = some bd → ∀ (l : LocalId) (x : Addr), bd.foreign l = true →
      cf.cells[l]? = some (some x) →
      LentCell tys bd s l x ∧ ∃ w ∈ SFrame.code g :: fs, ∃ l', w.cellOf l' = some x := by
    intro cf hcf bd hbd l x hf hx
    have hG := chain_lentG (i := i) (c := c) (o := o) (G := SFrame.code g :: fs) hS Q f0.body
      f0.henv hcq hQS
    rcases List.mem_cons.mp hcf with e | hcf
    · cases e
      by_cases hQn : Q = []
      · subst hQn
        obtain ⟨h1, w, hw, l', hl'⟩ := hpk.lentCell hS hf0S hbd hf hx
        rw [List.nil_append] at hw
        rcases List.mem_cons.mp hw with rfl | hw
        · simp [SFrame.cellOf] at hl'
        · exact ⟨h1, w, hw, l', hl'⟩
      · rw [notHB_foreign hS hf0S (hG.1 hQn) hbd l] at hf; cases hf
    · rcases List.mem_append.mp hcf with hcf | hcf
      · exact hG.2 cf hcf bd hbd l x hf hx
      · simp at hcf
  have hlvG : ∀ cf, SFrame.code cf ∈ SFrame.code f0 :: (Q ++ [.handle i c o]) → ∀ bd,
      env.prog.bodies[cf.body]? = some bd → ∀ (l : LocalId) (x : Addr), bd.foreign l = true →
      cf.cells[l]? = some (some x) →
      LentCell tys bd sR l x ∧ ∃ w ∈ SFrame.code g :: fs, ∃ l', w.cellOf l' = some x := by
    intro cf hcf bd hbd l x hf hx
    obtain ⟨h1, w, hw, l', hl'⟩ := hLs cf hcf bd hbd l x hf hx
    obtain ⟨k1, k2⟩ := hbelow w (hgL w hw) l' x hl'
    exact ⟨h1.keep k1 k2, w, hw, l', hl'⟩
  have hlvT : ∀ cf, SFrame.code cf ∈ SFrame.code f0 :: (Q ++ [.handle i c o]) → ∀ bd,
      env.prog.bodies[cf.body]? = some bd → ∀ (l : LocalId) (x : Addr), bd.foreign l = true →
      cf.cells[l]? = some (some x) →
      LentCell tys bd sR l x ∧ ∃ w ∈ ws, ∃ l', w.cellOf l' = some x := by
    intro cf hcf bd hbd l x hf hx
    obtain ⟨h1, w, hw, l', hl'⟩ := hlvG cf hcf bd hbd l x hf hx
    exact ⟨h1, w, by rw [hws]; exact List.mem_cons_of_mem _ hw, l', hl'⟩
  have hLV : LentV env tys sR k' (.code g :: fs) := by
    intro r0 hr0 cf hcf bd hbd l x hf hx
    rw [hRk0] at hr0; cases hr0
    rw [templR_of_ne (fun e => by cases e)] at hcf
    rw [show ({ r'' with st := .resumed } : ContRec).frames = r''.frames from rfl, hr''f] at hcf
    exact hlvG cf hcf bd hbd l x hf hx
  have hTG : ∀ w ∈ SFrame.code f0 :: (Q ++ [.handle i c o]), ∀ w' ∈ SFrame.code g :: fs,
      Disj w w' := by
    intro w hw w' hw'
    have h1 := (List.pairwise_cons.mp (List.pairwise_cons.mp hd).2).2
    rw [hcf, hrf] at h1
    exact (List.pairwise_append.mp h1).2.2 w hw w' hw'
  have hdfs : (SFrame.code f0 :: (Q ++ [.handle i c o])).Pairwise DisjO := by
    refine pairwise_disjO (P := fun a => ∃ w ∈ SFrame.code g :: fs, ∃ l, w.cellOf l = some a)
      (hpF.imp Disj.strip) ?_ ?_
    · intro w hw l a hc ho
      obtain ⟨cf, bd, rfl, hbd, hf, hx⟩ := htpR.lentCell w hw l a hc ho
      exact (hLs cf hw bd hbd l a hf hx).2
    · rintro w hw l a ho ⟨w', hw', l', hl'⟩
      exact hTG w hw w' hw' l l' a ho hl'
  -- No two frames of the template and the stack have a cell in common.
  have hd3 : List.Pairwise Disj ((SFrame.code f0 :: (Q ++ [.handle i c o])) ++ (SFrame.code f1 :: ws)) := by
    have hp1 : List.Pairwise Disj ([SFrame.code f1, .clause k'] ++ (contFrames s ++ .code g :: fs)) := by
      refine pairwise_sameCells (.cons (fun x => ⟨?_, ?_⟩) (forall₂_sameCells_refl _)) hd
      · simp only [SFrame.cellOf]; rw [hf1c]
      · simp only [SFrame.ownCell]; rw [hf1c, hf1l]
    have hA : OwnedIn (SFrame.code f1 :: ws) := by
      refine ownedIn_of_lentIn _ ⟨⟨fun g' e => ?_, fun _ _ _ _ _ e => by cases e⟩, ?_⟩
      · cases e; intro l hl; rw [hf1l] at hl; rw [hf1c]; exact lentIn_head hinv hfr l hl
      · rw [hws]
        exact lentIn_mark (fun _ e => by cases e) (fun _ _ _ _ _ e => by cases e)
          (lentIn_code (waits_lentIn hwg) (chain_lentIn _ fs _ _ (Nat.le_refl _) hcg))
    rw [hws] at hA
    have hp2 := pairwise_swap3 hp1 hA
    rw [← hrf, ← hcf, hws]
    exact hp2
  have hdR : List.Pairwise Disj sR.frames := by rw [hRfr]; exact (List.pairwise_append.mp hd3).2.1
  have hcellR : ∀ w ∈ SFrame.code f0 :: (Q ++ [.handle i c o]), ∀ (x : LocalId) (a : Addr),
      w.cellOf x = some a → IsCell sR a := by
    intro w hw x a hx
    cases ho : w.ownCell x with
    | some a' =>
      have e : a' = a := by rw [ownCell_cellOf ho] at hx; cases hx; rfl
      subst e
      exact .inr ⟨stripF w, by
        unfold parkFrames; rw [hRcf, List.nil_append, hRtask]
        exact List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _
          (List.mem_map_of_mem hw))), x, by rw [cellOf_stripF]; exact ho⟩
    | none =>
      obtain ⟨cf, bd, rfl, hbd, hf, hx'⟩ := htpR.lentCell w hw x a hx ho
      obtain ⟨-, w', hw', l', hl'⟩ := hlvG cf hw bd hbd x a hf hx'
      exact .inl ⟨w', hgR w' hw', l', hl'⟩
  -- The frame invariant of the clause frame in `sR`.
  have hf1inv : FrameInv tys bd sR f1 (c0.run (stmtsOps bd blk blk.stmts.size))
      ((i0.run (stmtsInit blk blk.stmts.size)).run (#[arg].toList.flatMap Operand.initOps)) := by
    have e : (#[arg].toList.flatMap Operand.initOps) = arg.initOps := by simp
    rw [e]
    have h1 := inv_keepT (s' := { sR with frames := .code f :: ws })
      (hbs := fun _ _ _ _ _ => by show sR.heap[_]? = _; rw [hRheap]) hinv1 ⟨ws, rfl⟩
      (fun _ _ _ => ⟨keeps_of_eq (by show sR.heap[_]? = _; rw [hRheap]),
        by show sR.kept.getD _ _ = _; rw [hRkept]⟩) hksR
      (.of_eq (by rw [hs1f])) (fun _ _ _ _ _ => keeps_of_eq (by show sR.heap[_]? = _; rw [hRheap]))
      (own_subC hownR rfl rfl rfl fun a ⟨w, hw, x, hx⟩ => .inl (by
        rcases List.mem_cons.mp hw with rfl | hw
        · refine ⟨.code f1, by rw [hRfr]; exact List.mem_cons_self .., x, ?_⟩
          rw [cellOf_code] at hx ⊢; rw [hf1c]; exact hx
        · exact ⟨w, by rw [hRfr]; exact List.mem_cons_of_mem _ hw, x, hx⟩))
      (fun _ hc => ⟨keeps_of_eq (by show sR.heap[_]? = _; rw [hRheap]),
        by show sR.capture.getD _ _ = _; rw [hRcap]; exact hc⟩)
      (fun _ _ _ => linKeepAt_of_eq hRlins) (by rw [hRsz0, ← _hcm1.conts.size]; exact Nat.le_refl _)
      hsc1R (hkm := hkm1R)
      (hot := fun _ => othersHold_of_heap (fun b hb => schedView_forkHeld hRsv b hb)
        (fun _ _ => by show sR.heap[_]? = _; rw [hRheap]))
    have h2 := inv_move (s' := { sR with frames := .code f1 :: ws }) (g := f1) h1 ⟨ws, rfl⟩ hf1c hf1e
      hf1v rfl rfl rfl rfl rfl (contsSame_of_eq rfl rfl) hf1h
    rw [hReta] at h2
    exact h2
  have hvwR : ViewsOk tys bd sR f1 ws := by
    refine views_keep hvw hf1v (fun x a hx => .inl ⟨x, by rw [← hf1c]; exact hx⟩)
      (fun w hw y a hy => ?_) hcapR (fun _ => hobR)
    rw [hws] at hw
    rcases List.mem_cons.mp hw with rfl | hw
    · simp [SFrame.cellOf] at hy
    · exact (hbelow w (hgL w hw) y a hy).1
  -- The clause frame waits for the copy of the handled body.
  have hW : ∀ h' b W, (∀ cl ∈ c, cl.binds = []) → MarkOk env tys B ann sR h' i c o o b W
      (.code f1 :: ws) →
      MarkOk env tys B ann sR h' i c o f1.henv b (Waits env tys B ann sR f1 ws)
        (.code f1 :: ws) := by
    rintro h' b W hfl ⟨hid1, hd1, hh1, hsite, hcc, hh, -, hlt1, hlt2', hhb, -⟩
    refine ⟨hid1, hd1, hh1, hsite, clausesOk_flat hcc hfl (List.mem_cons_self ..), hh, hoe,
      hlt1, hlt2', hhb, fun b' hb' => ?_⟩
    obtain ⟨b2, bd2, k2, blk2, c2, i2, dest2, n2, u2, hB2, hb2, hblk2, hc2, hi2, hterm2⟩ := hsite
    obtain ⟨hd2, cb, capL, hh2, -, -, hok, -, -, hcls, hres, -⟩ :=
      hP.handle b2 bd2 hB2 hb2 k2 blk2 c2 i2 hblk2 hc2 hi2 hid1 dest2 n2 u2 hterm2
    rw [hh1] at hh2; cases hh2
    obtain ⟨cl, hcl1, hclb⟩ := hcl0.1
    obtain ⟨g0, hcs, -⟩ := hcc
    rw [hcs] at hcl1
    have hmem := (mem_siteClauses hcl1).1
    rw [hclb] at hmem
    obtain ⟨-, hroH, hroC⟩ := hres _ hmem bd hb f.block blk hblk _ _ _ _ _ hterm
    obtain ⟨cb', hbody, hro⟩ : ∃ cb', env.prog.bodies[b']? = some cb' ∧ RetOk tys cb' bd l := by
      rcases hb' with rfl | ⟨op, hop⟩
      · exact ⟨cb, by rw [← hhb]; exact hok.body, hroH⟩
      · obtain ⟨cbb, hcbb, -⟩ := hcls _ hop
        exact ⟨cbb, hcbb, hroC _ hop cbb hcbb⟩
    refine ⟨fun bd' hb' => ?_, hf1b ▸ hB, by rw [← hf1]; exact hfo, ?_,
      edge_of (bd := bd) (blk := blk) (hf1b ▸ hb) (by rw [← hf1]; exact hblk) (by
        rw [hterm]; exact .inr (.inr (.inr (.inl
        ⟨_, _, _, _, _, hid1, hd1, rfl, hh1, hb'.imp (fun e => hhb.trans e.symm) id,
          ⟨cl.op, by rw [hf1b]; exact hmem⟩⟩)))),
      by rw [← hf1]; exact hP.erefWL hB hb hblk hc0 hi0 hcl (by rw [hterm]; rfl) (by rw [hterm]; rfl),
      bd, blk, c0, i0, #[arg], l, n, cb',
      hf1b ▸ hb,
      by rw [← hf1]; exact hblk, by rw [← hf1]; exact hc0, by rw [← hf1]; exact hi0, hcl, by rw [← hf1]; exact hst,
      .inr (.inr (.inl ⟨kl, arg, u, hid1, hd1, hterm, rfl, hh1,
        hb'.imp (fun e => hhb.trans e.symm) id,
        ⟨cl.op, by rw [hf1b]; exact hmem⟩⟩)), by rw [← hf1], by rw [← hf1]; exact hch, hbody, hro,
      by rw [← hRfr]; exact hf1inv⟩
    rotate_left
    · -- The clause frame keeps its continuation in its cell.
      refine ⟨kontTop_clause hws, ?_⟩
      intro k0 rest hws' bd' hbd' hK _
      rw [hws] at hws'; cases hws'
      change env.prog.bodies[f1.body]? = _ at hbd'
      rw [hf1b, hb] at hbd'; cases hbd'
      obtain ⟨t, hkl, -⟩ := kont_of_resume hK hblk hterm
      have hpn : (waitTop f1).block = n := by rw [← hf1]; rfl
      refine ⟨hpn ▸ (hK.res _ blk hblk _ _ _ _ _ hterm).2, kl, t, a, hkl,
        by show f1.cells[kl]? = _; rw [hf1c]; exact ha, ?_⟩
      rw [hRheap, hka hK]; exact hv
    rw [hf1b, hb] at hb'; cases hb'
    exact hvwR
  have hcb1 : ClauseBody env f1.body := by
    obtain ⟨-, -, hid1, hd1, hh1, -, ⟨g0, hcc, -⟩, -⟩ :=
      chain_markAt Q.length Q f0.body f0.henv (Nat.le_refl _) hcl0.2.1 hcq
    obtain ⟨cl, hcl1, hclb⟩ := hcl0.1
    rw [hcc] at hcl1
    exact ⟨hid1, hd1, hh1, cl.op, by rw [hf1b, ← hclb]; exact (mem_siteClauses hcl1).1⟩
  have hcdk : ClauseDone sR k' (TemplFor env tys ann f1.henv f1.body) := by
    obtain ⟨-, -, -, -, -, bd0, blk0, -, -, cap, op, args, l0, n0, u0, hb0, hblk0, -, -, -, -, hterm0, -,
      -, hkl0, -⟩ := hpk
    obtain ⟨cl, hcl1, hclb⟩ := hcl0.1
    refine ⟨{ r'' with st := .resumed }, hRk0, (fun e => by cases e), .inr ⟨f0, Q, i, c, ?_,
      ⟨cl, hcl1, by rw [hf1b]; exact hclb⟩, vk, ⟨bd0, blk0, cap, op, args, l0, n0, u0, hb0, hblk0,
        hterm0, hkl0⟩, by rw [hf1b]; exact hRA⟩⟩
    show r''.frames = _
    rw [hr''f, hoe]
  have hcf1 : Chain env tys B ann sR f1.body f1.henv ws := by
    rw [hws]
    exact ⟨hf1b ▸ hwgR, hcdk, hf1h.trans hhe, hcgR, hcb1, hLV⟩
  -- The `resume` copies the template.
  obtain ⟨fr, sC, hcp⟩ := copy_runs env tys B ann hP sR _ htpR (hdfs.imp And.left) hksR hownR
  unfold Safe
  rw [run_resume_multi env s2 k' r'' v hk'' hst'' hRm (by rw [hSR, hr''f]; exact hcp)]
  change Safe (deliver env v)
    { sC with frames := fr ++ sC.frames } _
  obtain ⟨⟨hfrE, hco⟩, hsafe⟩ := copy_resume env tys B ann hP sR f1 ws f0 Q i c o vk v hflT hpkR
    hid0R hchR hdfs hRfr hcellR hlvT hltR hdR hownR hksR hNFR0 hW hcf1 hvv hat.tyEq fr sC hcp
  refine safe_mono _ _ _ _ hsafe ?_
  rintro _ s' ⟨s4, ⟨⟨hI4, hN4⟩, hPM4, hDO⟩, hlate⟩
  -- The cells of the copies are new cells.
  have hnd := (htpR.rec hP (hdfs.imp And.left)).2.1
  generalize hm : tmM env sR (.code f0 :: (Q ++ [.handle i c o])) = m at hDO
  have hmx : m = pairsFrom sR.heap.size (ownedOf env sR (.code f0 :: (Q ++ [.handle i c o]))) := by
    rw [← hm]; rfl
  have hnewF : ∀ w ∈ SFrame.code f0 :: (Q ++ [.handle i c o]), ∀ (l : LocalId) (y : Addr),
      (copyFr m [] w).cellOf l = some y →
        sR.heap.size ≤ y ∨ ∃ w' ∈ ws, ∃ l', w'.cellOf l' = some y := by
    intro w hw l y hy
    obtain ⟨x, hx, rfl⟩ := copyFr_cellOf ((htpR.mem w hw).imp (fun ⟨g, e, _⟩ => ⟨g, e⟩) id) hy
    cases ho : w.ownCell l with
    | some x' =>
      have e : x' = x := by rw [ownCell_cellOf ho] at hx; cases hx; rfl
      subst e
      rw [hmx]; exact .inl (cpA_ge hnd (htpR.owned w hw l x' ho))
    | none =>
      obtain ⟨cf, bd, rfl, hbd, hf, hx'⟩ := htpR.lentCell w hw l x hx ho
      rw [hmx, cpA_not (htpR.notOwned hdfs cf hw bd hbd l x hf hx')]
      exact .inr (hlvT cf hw bd hbd l x hf hx').2
  obtain ⟨hcD, hk4, hc4, hl4, hz4, ⟨f0', hfr4, hc0'⟩, l0, b, hb0, hb4⟩ := hDO
  have hbge : sR.heap.size ≤ b := by
    obtain ⟨x, hx, rfl⟩ := copyFr_ownCell (m := m) (w := .code f0) (.inl ⟨f0, rfl⟩)
      (by rw [copyFr_code]; exact hb0)
    rw [hmx]; exact cpA_ge hnd (htpR.owned _ (List.mem_cons_self ..) l0 x hx)
  obtain ⟨hh, hstr, hkk, hcc, hsC⟩ := hco.rest
  have hold : ∀ x : Addr, x < sR.heap.size →
      s4.heap[x]? = sR.heap[x]? ∧ s4.kept.getD x false = sR.kept.getD x false ∧
        s4.capture.getD x false = sR.capture.getD x false := by
    intro x hx
    refine ⟨?_, ?_, ?_⟩
    · rw [hb4 x (fun e => absurd hbge (by rw [← e]; exact Nat.not_le.mpr hx))]; exact hco.old x hx
    · rw [hk4]; exact hco.keptOld x hx
    · rw [hc4]; exact hco.capOld x hx
  have hRD : Calm sR { sC with frames := fr ++ sC.frames } := by
    rw [hsC]; exact calm_same rfl rfl
  have hcpR4 : CalmP sR s4 := CalmP.trans hcD hRD
  have hl4' : s4.lins = sR.lins := by rw [hl4, hsC]
  have hcf4 : contFrames s4 = [] := by rw [hcpR4.conts.frames]; exact hRcf
  have hsle : s.heap.size ≤ sR.heap.size := by rw [hRheap]; exact hft.1
  have hz : sR.heap.size ≤ s4.heap.size := by
    rw [hz4]; show sR.heap.size ≤ sC.heap.size; rw [hco.size]; exact Nat.le_add_right _ _
  have hv4 : schedView s4 = schedView s := hcpR4.1.trans (hRsv.trans _hcm1.1)
  have hfl4 : s4.flow = s.flow ∨ s4.flow = .preempt := by
    rcases hcpR4.2.1 with e | e
    · rw [e, hRflow]; exact .inl _hcm1.2.1
    · exact .inr e
  have hSt4 : Steady s s4 :=
    .mk' (sc := s.scopes) (ids := []) (xs := [])
      (by rw [hv4]; simp [schedView, tmDels, tmKeep_nil, filter_all_true]) (.refl _) hfl4
  -- The frames of `s4`.
  have hmem4 : ∀ w ∈ s4.frames, (∃ y, w = .code y ∧ ∀ (l : LocalId) (x : Addr),
      y.cells[l]? = some (some x) → sR.heap.size ≤ x ∨ ∃ w' ∈ ws, ∃ l', w'.cellOf l' = some x) ∨
      (∃ i' c' o', w = .handle i' c' o') ∨
      w = .code f1 ∨ w ∈ ws := by
    intro w hw
    rw [hfr4] at hw
    rcases List.mem_cons.mp hw with rfl | hw
    · refine .inl ⟨f0', rfl, fun l x hx => ?_⟩
      rw [hc0'] at hx
      exact hnewF (.code f0) (List.mem_cons_self ..) l x (by rw [copyFr_code, cellOf_code]; exact hx)
    rcases List.mem_append.mp hw with hw | hw
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hw
      have hqm : q ∈ SFrame.code f0 :: (Q ++ [.handle i c o]) :=
        List.mem_cons_of_mem _ (List.mem_append_left _ hq)
      rcases htpR.mem q hqm with ⟨g', rfl, -⟩ | ⟨i', c', o', rfl⟩
      · refine .inl ⟨cpF m g', rfl, fun l x hx => ?_⟩
        exact hnewF _ hqm l x (by rw [copyFr_code, cellOf_code]; exact hx)
      · exact .inr (.inl ⟨_, _, _, rfl⟩)
    rcases List.mem_cons.mp hw with rfl | hw
    · exact .inr (.inl ⟨_, _, _, rfl⟩)
    rcases List.mem_cons.mp hw with rfl | hw
    · exact .inr (.inr (.inl rfl))
    · exact .inr (.inr (.inr hw))
  have hcells : CellsFrom s s4 := by
    intro w hw l x hx
    rw [hcf4, List.append_nil] at hw
    rcases hmem4 w hw with ⟨y, rfl, hy⟩ | ⟨_, _, _, rfl⟩ | rfl | hw
    · rcases hy l x ((cellOf_code y l x).mp hx) with hge | ⟨w', hw', l', hl'⟩
      · exact .inr (Nat.le_trans hsle hge)
      · exact .inl ⟨w', by rw [hfr]; exact List.mem_append_left _ (List.mem_cons_of_mem _ hw'),
          l', hl'⟩
    · simp [SFrame.cellOf] at hx
    · refine .inl ⟨.code f, by rw [hfr]; exact List.mem_append_left _ (List.mem_cons_self ..), l, ?_⟩
      rw [cellOf_code] at hx ⊢; rw [← hf1c]; exact hx
    · exact .inl ⟨w, by rw [hfr]; exact List.mem_append_left _ (List.mem_cons_of_mem _ hw), l, hx⟩
  -- What the other tasks see.
  have hkcR4 : ∀ x : Addr, sR.capture.getD x false = true →
      Keeps sR s4 x ∧ s4.capture.getD x false = true := by
    intro x hx
    obtain ⟨e1, -, e3⟩ := hold x (lt_of_capture hownR hx)
    exact ⟨keeps_of_eq e1, by rw [e3]; exact hx⟩
  have hkc : ∀ x : Addr, s.capture.getD x false = true →
      Keeps s s4 x ∧ s4.capture.getD x false = true := by
    intro x hx
    obtain ⟨h1, h2⟩ := hcapR x hx
    obtain ⟨h3, h4⟩ := hkcR4 x h2
    exact ⟨keeps_trans h1 h3, h4⟩
  have hOK4 : OthersKept s s4 :=
    othersKept_of_foot hfr hO hnotO hft (fun x hx _ => by
      obtain ⟨e1, e2, -⟩ := hold x (by rw [hRheap]; exact hx)
      exact ⟨e1.trans (by rw [hRheap]), e2.trans (by rw [hRkept])⟩) (hl4'.trans hRlins)
      hinv.own (notTaskBuf_of_own hinv.own hO) (fun b hb _ =>
        (hold b (by rw [hRheap]; exact hb)).1.trans (by rw [hRheap]))
  have hF4 : ∀ w ∈ SFrame.code f0 :: (Q ++ [.handle i c o]), w ∈ contFrames s := fun w hw => by
    rw [hcf, hrf]; exact hw
  have hO4 : Others s4 := by
    intro w hw y a hy
    rw [hcpR4.conts.2.2.1, hRtask] at hw
    have hsplit : w ∈ taskFrames s ∨ w ∈ (SFrame.code f0 :: (Q ++ [.handle i c o])).map stripF := by
      rw [hstask]
      simp only [List.mem_append] at hw ⊢
      rcases hw with hw | (hw | hw) | hw
      · exact .inl (.inl hw)
      · exact .inl (.inr (.inl hw))
      · exact .inr hw
      · exact .inl (.inr (.inr hw))
    rcases hsplit with hw | hw
    · obtain ⟨hlt, hno⟩ := hO w hw y a hy
      refine ⟨Nat.lt_of_lt_of_le hlt (Nat.le_trans hsle hz), fun w' hw' l' hl' => ?_⟩
      rcases hcells w' hw' l' a hl' with ⟨w0, hw0, l0, hl0⟩ | hge
      · exact hno w0 hw0 l0 hl0
      · exact absurd hlt (Nat.not_lt.mpr hge)
    · obtain ⟨w0, hw0, rfl⟩ := List.mem_map.mp hw
      rw [cellOf_stripF] at hy
      have hlt : a < s.heap.size :=
        hlt0 a (.inr ⟨w0, park_of_cont (hF4 w0 hw0), y, ownCell_cellOf hy⟩)
      refine ⟨Nat.lt_of_lt_of_le hlt (Nat.le_trans hsle hz), fun w' hw' l' hl' => ?_⟩
      rw [hcf4, List.append_nil] at hw'
      have hD := (List.pairwise_append.mp hd3).2.2 w0 hw0
      rcases hmem4 w' hw' with ⟨y', rfl, hy'⟩ | ⟨_, _, _, rfl⟩ | rfl | hw'
      · rcases hy' l' a ((cellOf_code y' l' a).mp hl') with hge | ⟨w'', hw'', l'', hl''⟩
        · exact absurd (Nat.lt_of_lt_of_le hlt hsle) (Nat.not_lt.mpr hge)
        · exact hD _ (List.mem_cons_of_mem _ hw'') y l'' a hy hl''
      · simp [SFrame.cellOf] at hl'
      · exact hD _ (List.mem_cons_self ..) y l' a hy hl'
      · exact hD _ (List.mem_cons_of_mem _ hw') y l' a hy hl'
  -- The templates after the step.
  have hkeepT : ∀ w ∈ taskFrames s, ∀ (l : LocalId) (x : Addr), w.cellOf l = some x →
      Keeps s sR x ∧ sR.kept.getD x false = s.kept.getD x false := by
    intro w hw l x hx
    obtain ⟨hlt, hno⟩ := hO w hw l x hx
    have hnf' : ∀ l' : LocalId, l' ∉ f.lent → f.cells[l']? ≠ some (some x) := fun l' _ hl' =>
      hno (.code f) (by rw [hfr]; exact List.mem_append_left _ (List.mem_cons_self ..)) l'
        ((cellOf_code f l' x).mpr hl')
    obtain ⟨k1, k2, -⟩ := hft.2.1 x hlt hnf' (hnotO x (isCell_task hw hx))
    exact ⟨hK x k1, by rw [hRkept]; exact k2⟩
  have hcross : ∀ w ∈ SFrame.code f0 :: (Q ++ [.handle i c o]), ∀ w' ∈ A ++ C, DisjR w w' := by
    intro w hw w' hw' l₁ l₂ a h₁ h₂
    have hw't : w' ∈ taskFrames s := by rw [hstask]; exact List.mem_append_right _ hw'
    exact (hO w' hw't l₂ a h₂).2 w (List.mem_append_right _ (hF4 w hw)) l₁ h₁
  have hTRk : TemplsOk env tys B ann sR := by
    have hrecAC : TemplRec env sR (AR ++ CR) := by
      rw [← hsRs]
      exact hT.1.keep fun w hw l a hl =>
        (hkeepT (stripF w) (List.mem_append_right _ (strip_mem_templFrames hw)) l a
          (by rw [cellOf_stripF]; exact hl)).1
    refine ⟨?_, ?_, fun _ => hHM, ?_⟩
    · rw [hRR]
      refine hrecAC.insert (htpR.rec hP (hdfs.imp And.left)) fun w hw w' hw' => ?_
      refine (hcross w hw _ ?_).stripL
      rw [← hA, ← hC, ← List.map_append]
      exact List.mem_map_of_mem hw'
    · rw [hTR]
      have hpAC := hT.2.1
      rw [hsT] at hpAC
      refine pairwise_insert hpAC (List.pairwise_map.mpr (hdfs.imp DisjO.strip))
        (fun w hw x hx => ?_) (fun x hx w hw => ?_)
      · obtain ⟨x0, hx0, rfl⟩ := List.mem_map.mp hx
        intro l₁ l₂ a h₁ h₂
        exact (hcross x0 hx0 w (List.mem_append_left _ hw)).stripL l₂ l₁ a h₂ h₁
      · obtain ⟨x0, hx0, rfl⟩ := List.mem_map.mp hx
        exact (hcross x0 hx0 w (List.mem_append_right _ hw)).stripL
    · intro j r' hj hne
      rw [← hSR, resumeM_conts] at hj
      split at hj
      · cases hj
        show TParked env tys B ann sR r''.frames
        rw [hr''f]; exact htpR
      · obtain ⟨r0, hr0, hcs0⟩ := hcs2.back hj
        have e := hcs0.frR
        rw [e] at hne ⊢
        have hp0 := hT.2.2.2 j r0 hr0 hne
        refine hp0.keep (fun w hw l a hl => ?_) hnidR
        exact hkeepT _ (List.mem_append_right _ (mem_templFrames_fr hr0 (strip_mem_templFr hw)))
          l a (by rw [cellOf_stripF]; exact hl)
  have hokR4 : OthersKept sR s4 := fun w hw _ l a ha => by
    obtain ⟨e1, e2, -⟩ := hold a (hltR a (.inr ⟨w, List.mem_append_right _ hw, l, ha⟩))
    exact ⟨keeps_of_eq e1, e2, linKeepAt_of_eq hl4', fun b hb => keeps_of_eq
      (hold b (hownR.out a b (.inr ⟨w, List.mem_append_right _ hw, l, ha⟩) hb).2.1).1⟩
  have hT4 : TemplsOk env tys B ann s4 := hTRk.keep (bgKeep_of_calmP hkcR4 hcpR4) hokR4
  have hTF4 : TemplFrom s s4 := by
    intro w hw
    rw [hcpR4.conts.templ, hTR] at hw
    rw [hsT]
    simp only [List.mem_append] at hw ⊢
    rcases hw with (hw | hw) | hw
    · exact .inl (.inl hw)
    · obtain ⟨w0, hw0, rfl⟩ := List.mem_map.mp hw
      exact .inr ⟨w0, hF4 w0 hw0, fun l a h => by rw [cellOf_stripF] at h; exact ownCell_cellOf h⟩
    · exact .inl (.inr hw)
  have hBG4 : BgKeepG (TemplOut env tys B ann) s s4 :=
    ⟨hkc, Nat.le_trans hctR (Nat.le_of_eq hcpR4.conts.size.symm), Nat.le_trans hnidR hcpR4.2.2.2,
      fun j h0 hj => (hcdR0 j h0 hj).keep hcpR4.conts, hscR.trans hcpR4.scopesLe,
      Nat.le_trans hszR hcpR4.simsLe, ⟨hT4, .inr hHM, hTF4,
      hcpR4.conts.held.trans (heldFrames_of_otherTF (hRsv.trans _hcm1.1) hRot0)⟩,
      hkmAR.trans hcpR4.conts.kmineA hctR (by rw [← hSR]; exact hcs2.2.2.2)⟩
  have hMF4 : MarkFrom s s4 := by
    refine markFrom_sub (fun w hw => ?_) (fun x hx => .inl ?_)
    · rw [hcf4, List.append_nil] at hw
      rcases hmem4 w hw with ⟨y, rfl, -⟩ | ⟨_, _, _, rfl⟩ | rfl | hw
      · exact .inl rfl
      · exact .inl rfl
      · exact .inl rfl
      · exact .inr (by rw [hfr]; exact List.mem_append_left _ (List.mem_cons_of_mem _ hw))
    · have e := hv4
      simp only [schedView, Prod.mk.injEq] at e
      rw [e.2.2.2.2.2.2.2.2]; exact hx
  exact ⟨s4, ⟨⟨⟨⟨hI4, hN4⟩, hSt4⟩, hOK4, hO4, hBG4, hMF4⟩, hPM4⟩, hlate⟩

end Weft.Safety
