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
each state whose top frame is the copy. -/
theorem frameF_copyInv {tys : Tys} {bd : Body} {s s2 : State} {g : Frame} {c i : Cells}
    (h : FrameF tys bd s g c i) (hfl : FlatBody tys bd) (m : List (Addr × Addr))
    (hln : g.lent = []) (hv0 : g.views = [])
    (hcp : ∀ (l : LocalId) (x : Addr), g.cells[l]? = some (some x) →
      s2.heap[cpA m x]? = s.heap[x]? ∧
        (s2.kept.getD (cpA m x) false = true → s.kept.getD x false = true))
    (hinj : ∀ (l₁ l₂ : LocalId) (x y : Addr), g.cells[l₁]? = some (some x) →
      g.cells[l₂]? = some (some y) → cpA m x = cpA m y → x = y)
    (htop : TopIs s2 (cpF m g)) (hown : OwnInv s2) (hks : s2.kept.size ≤ s2.heap.size) :
    FrameInv tys bd s2 (cpF m g) c i :=
  h.copy hfl m rfl (by simp [cpF, hv0]) rfl hln hv0 hcp hinj htop hown hks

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
    (h : ParkedF env tys B ann s g vk) (hS : FlatClosed env tys S) (hgS : g.body ∈ S)
    (hv0 : g.views = []) (m : List (Addr × Addr))
    (hcp : ∀ (l : LocalId) (x : Addr), g.cells[l]? = some (some x) →
      s2.heap[cpA m x]? = s.heap[x]? ∧
        (s2.kept.getD (cpA m x) false = true → s.kept.getD x false = true))
    (hinj : ∀ (l₁ l₂ : LocalId) (x y : Addr), g.cells[l₁]? = some (some x) →
      g.cells[l₂]? = some (some y) → cpA m x = cpA m y → x = y)
    (hhd : ∀ k rest, ws ≠ .clause k :: rest)
    (hown : OwnInv { s2 with frames := .code (cpF m g) :: ws })
    (hks : s2.kept.size ≤ s2.heap.size) :
    Parked env tys B ann s2 (cpF m g) ws vk := by
  obtain ⟨hB, hwo, hln, bd, blk, c0, i0, cap, op, args, l, n, u, h1, h2, h3, h4, h0, h5, h6,
    h7, h8, h11, hinv⟩ := h
  obtain ⟨bd', hbd', hfl, -, hloc, -⟩ := hS g.body hgS
  rw [h1] at hbd'; cases hbd'
  refine ⟨fun bd' hb' => ?_, hB, by simp [cpF, hwo], topKont_of_ne hhd, bd, blk, c0, i0, cap, op,
    args, l, n, u, h1, h2, h3, h4, h0, h5, h6, h7, h8, h11, ?_⟩
  · change env.prog.bodies[g.body]? = _ at hb'
    rw [h1] at hb'; cases hb'
    exact viewsOk_nil (by simp [cpF, hv0]) fun l => (hloc l).1
  · exact frameF_copyInv hinv hfl m hln hv0 hcp hinj ⟨ws, rfl⟩ hown hks

/-- The copy of a frame of a template that waits for body `b`: `Waits` from `WaitsF`. -/
theorem waitsF_copy {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s s2 : State} {g : Frame} {b : BodyId}
    {ws : List SFrame} {S : List BodyId}
    (h : WaitsF env tys B ann s g b) (hS : FlatClosed env tys S) (hgS : g.body ∈ S)
    (hv0 : g.views = []) (m : List (Addr × Addr))
    (hcp : ∀ (l : LocalId) (x : Addr), g.cells[l]? = some (some x) →
      s2.heap[cpA m x]? = s.heap[x]? ∧
        (s2.kept.getD (cpA m x) false = true → s.kept.getD x false = true))
    (hinj : ∀ (l₁ l₂ : LocalId) (x y : Addr), g.cells[l₁]? = some (some x) →
      g.cells[l₂]? = some (some y) → cpA m x = cpA m y → x = y)
    (hhd : ∀ k rest, ws ≠ .clause k :: rest)
    (hown : OwnInv { s2 with frames := .code (cpF m g) :: ws })
    (hks : s2.kept.size ≤ s2.heap.size) :
    Waits env tys B ann s2 (cpF m g) ws b := by
  obtain ⟨hB, hwo, hln, bd, blk, c0, i0, args, l, n, cb, h1, h2, h3, h4, h0, h5, h6,
    h7, h8, h11, h12, hinv⟩ := h
  obtain ⟨bd', hbd', hfl, -, hloc, -⟩ := hS g.body hgS
  rw [h1] at hbd'; cases hbd'
  refine ⟨fun bd' hb' => ?_, hB, by simp [cpF, hwo], topKont_of_ne hhd, bd, blk, c0, i0, args, l,
    n, cb, h1, h2, h3, h4, h0, h5, h6, h7, h8, h11, h12, ?_⟩
  · change env.prog.bodies[g.body]? = _ at hb'
    rw [h1] at hb'; cases hb'
    exact viewsOk_nil (by simp [cpF, hv0]) fun l => (hloc l).1
  · exact frameF_copyInv hinv hfl m hln hv0 hcp hinj ⟨ws, rfl⟩ hown hks

/-- The copies of the frames `Q` of a template and its `handle` mark, on top of the frame
`f1` that resumes: `Chain` from `ChainT`. -/
theorem chainT_copy {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s s2 : State} {i : Nat} {c : List Clause} {o : HEnv}
    {S : List BodyId} (hS : FlatClosed env tys S) (m : List (Addr × Addr)) (f1 : Frame)
    (ws1 : List SFrame)
    (hW : ∀ h' b W, MarkOk env B ann s2 h' i c o o b W →
      MarkOk env B ann s2 h' i c o f1.henv b (Waits env tys B ann s2 f1 ws1))
    (hcf1 : Chain env tys B ann s2 f1.body f1.henv ws1) (hn : s.nextId ≤ s2.nextId)
    (hown : OwnInv s2) (hks : s2.kept.size ≤ s2.heap.size) :
    ∀ (Q : List SFrame) (b : BodyId) (h : HEnv), ChainT env tys B ann s i c o b h Q →
      (∀ w ∈ Q, ∃ cf, w = .code cf ∧ cf.body ∈ S ∧ cf.views = []) →
      (∀ w ∈ Q.map (copyFr m []) ++ .handle i c o :: .code f1 :: ws1, ∀ (l : LocalId) (a : Addr),
        w.cellOf l = some a → IsCell s2 a) →
      (∀ g, SFrame.code g ∈ Q → ∀ (l : LocalId) (x : Addr), g.cells[l]? = some (some x) →
        s2.heap[cpA m x]? = s.heap[x]? ∧
          (s2.kept.getD (cpA m x) false = true → s.kept.getD x false = true)) →
      (∀ g, SFrame.code g ∈ Q → ∀ (l₁ l₂ : LocalId) (x y : Addr), g.cells[l₁]? = some (some x) →
        g.cells[l₂]? = some (some y) → cpA m x = cpA m y → x = y) →
      Chain env tys B ann s2 b h (Q.map (copyFr m []) ++ .handle i c o :: .code f1 :: ws1)
  | [], _, _, hc, _, _, _, _ => ⟨hW _ _ _ (MarkOk.nextId hc hn), hcf1⟩
  | .code g :: Q, b, h, ⟨hw, he, hc⟩, hQS, hcell, hcp, hinj => by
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
      (hinj _ (List.mem_cons_self ..)) hhd (own_subC hown rfl rfl rfl fun a ⟨w, hw', l, hl⟩ =>
        hcell w (by simpa [copyFr_code] using hw') l a hl) hks, he, ?_⟩
    exact chainT_copy hS m f1 ws1 hW hcf1 hn hown hks Q _ _ hc
      (fun w hw => hQS w (List.mem_cons_of_mem _ hw))
      (fun w hw => hcell w (by simp only [List.map_cons, List.cons_append]; exact List.mem_cons_of_mem _ hw))
      (fun g hg => hcp g (List.mem_cons_of_mem _ hg))
      (fun g hg => hinj g (List.mem_cons_of_mem _ hg))
  | .handle .. :: _, _, _, hc, _, _, _, _ => hc.elim
  | .clause .. :: _, _, _, hc, _, _, _, _ => hc.elim
  | .scope .. :: _, _, _, hc, _, _, _, _ => hc.elim
  | .timeout .. :: _, _, _, hc, _, _, _, _ => hc.elim
  | .sim .. :: _, _, _, hc, _, _, _, _ => hc.elim
  | .unwind .. :: _, _, _, hc, _, _, _, _ => hc.elim

end Weft.Safety
