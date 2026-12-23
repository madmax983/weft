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

theorem NoLin.linId {v : Val} (h : NoLin v) : linIdOf v = none := by
  cases v with
  | strct a vs l => exact (by simpa [NoLin, NoLinD, flatDepth] using h : l = none ∧ _).1
  | _ => rfl

/-- The value of a cell of a local of a flat shape has no linear part. -/
theorem cellVal_noLin {tys : Tys} {bd : Body} {l : LocalId} {v : Val} {k : VTy}
    (h : CellVal tys bd l v) (hk : kindOf tys bd l = some k) : NoLin v := by
  rcases h with h | ⟨hv, -⟩ | ⟨k', ho, -⟩ | ⟨hf, -⟩ | ⟨ht, -⟩
  · exact h
  · rw [vecOf_of_kind hk] at hv; cases hv
  · rw [ownOf_of_kind hk] at ho; cases ho
  · rw [fnOf_of_kind hk] at hf; cases hf
  · rw [tskOf_of_kind hk] at ht; cases ht

/-- A cell at or above the old heap size after a copy is a new cell: it holds the value
of a copied cell. -/
theorem copyOut_new {s s1 : State} {xs : List Addr} (hco : CopyOut s s1 xs) {a : Addr}
    {v : Val} (ha : s.heap.size ≤ a) (hv : s1.heap[a]? = some (some v)) :
    ∃ (j : Nat) (hj : j < xs.length), a = s.heap.size + j ∧ s.heap[xs[j]]? = some (some v) := by
  have hlt : a < s.heap.size + xs.length := by
    rw [← hco.size]; exact (Array.getElem?_eq_some_iff.mp hv).1
  have ha' : (s.heap.size : Nat) ≤ (a : Nat) := ha
  have e : s.heap.size + (a - s.heap.size) = a := Nat.add_sub_cancel' ha'
  have hj : a - s.heap.size < xs.length := Nat.sub_lt_left_of_lt_add ha' hlt
  refine ⟨a - s.heap.size, hj, e.symm, ?_⟩
  rw [← hco.new _ hj, e]
  exact hv

/-- `OwnInv` after a copy of cells whose values have no linear part: the new cells own no
buffer and hold no linear id. -/
theorem own_copyNew {s s1 S : State} {xs : List Addr} (h : OwnInv s) (hco : CopyOut s s1 xs)
    (hxc : ∀ x ∈ xs, IsCell s x)
    (hxv : ∀ x ∈ xs, ∀ v, s.heap[x]? = some (some v) → NoLin v)
    (hh : S.heap = s1.heap) (hk : S.kept = s1.kept) (hcp : S.capture = s1.capture)
    (hl : S.lins = s.lins) (hcz : s.conts.size ≤ S.conts.size)
    (hc : ∀ a, IsCell S a → IsCell s a ∨ s.heap.size ≤ a) : OwnInv S := by
  have new : ∀ a v, s.heap.size ≤ a → S.heap[a]? = some (some v) →
      ∃ (j : Nat) (hj : j < xs.length), a = s.heap.size + j ∧ s.heap[xs[j]]? = some (some v) ∧
        NoLin v := by
    intro a v ha hv
    rw [hh] at hv
    obtain ⟨j, hj, e, hx⟩ := copyOut_new hco ha hv
    exact ⟨j, hj, e, hx, hxv _ (List.getElem_mem hj) v hx⟩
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
    exact Nat.lt_of_lt_of_le (h.kont _ k (hxc _ (List.getElem_mem hj)) hx) hcz

/-! ## The facts of a template from the facts of the parked frames -/

/-- A frame of a body with no foreign local has no lent cell. -/
theorem FrameInv.lent_nil {tys : Tys} {bd : Body} {s : State} {f : Frame} {c i : Cells}
    (h : FrameInv tys bd s f c i) (hl : ∀ l, bd.foreign l = false) : f.lent = [] := by
  cases e : f.lent with
  | nil => rfl
  | cons l rest =>
    exact absurd (e ▸ List.mem_cons_self ..) (h.notLent (upvarL_of_foreign (hl l)))

/-- `FrameF` in a state with other frames. -/
theorem FrameInv.toFS {tys : Tys} {bd : Body} {s : State} {f : Frame} {c i : Cells}
    {fs : List SFrame} (h : FrameInv tys bd { s with frames := fs } f c i) : FrameF tys bd s f c i :=
  h.toF.keep fun _ _ _ => ⟨keeps_of_eq rfl, rfl⟩

/-- The facts of a parked frame of a flat body that a template keeps. -/
theorem Parked.toF {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} {g : Frame} {ws : List SFrame} {vk : VTy}
    {S : List BodyId} (h : Parked env tys B ann s g ws vk) (hS : FlatClosed env tys S)
    (hgS : g.body ∈ S) : ParkedF env tys B ann s g vk := by
  obtain ⟨-, hB, hwo, -, bd, blk, c0, i0, cap, op, args, l, n, u, h1, h2, h3, h4, h0, h5, h6,
    h7, h8, h11, hinv⟩ := h
  obtain ⟨bd', hbd', -, -, hloc, -⟩ := hS g.body hgS
  rw [h1] at hbd'; cases hbd'
  exact ⟨hB, hwo, hinv.lent_nil fun l => (hloc l).2.1, bd, blk, c0, i0, cap, op, args, l, n, u,
    h1, h2, h3, h4, h0, h5, h6, h7, h8, h11, hinv.toFS⟩

/-- The facts of a waiting frame of a flat body that a template keeps. -/
theorem Waits.toF {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} {g : Frame} {ws : List SFrame} {b : BodyId}
    {S : List BodyId} (h : Waits env tys B ann s g ws b) (hS : FlatClosed env tys S)
    (hgS : g.body ∈ S) : WaitsF env tys B ann s g b := by
  obtain ⟨-, hB, hwo, -, bd, blk, c0, i0, args, l, n, cb, h1, h2, h3, h4, h0, h5, h6,
    h7, h8, h11, h12, hinv⟩ := h
  obtain ⟨bd', hbd', -, -, hloc, -⟩ := hS g.body hgS
  rw [h1] at hbd'; cases hbd'
  exact ⟨hB, hwo, hinv.lent_nil fun l => (hloc l).2.1, bd, blk, c0, i0, args, l, n, cb,
    h1, h2, h3, h4, h0, h5, h6, h7, h8, h11, h12, hinv.toFS⟩

/-- The chain of the frames `Q` of a template down to its `handle` mark, from the chain of
the parked frames. -/
theorem Chain.toT {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} {i : Nat} {c : List Clause} {o : HEnv}
    {g : Frame} {fs : List SFrame} {S : List BodyId} (hS : FlatClosed env tys S) :
    ∀ (Q : List SFrame) (b : BodyId) (h : HEnv),
      Chain env tys B ann s b h (Q ++ .handle i c o :: .code g :: fs) →
      (∀ w ∈ Q, ∃ cf, w = .code cf ∧ cf.body ∈ S) →
      ChainT env tys B ann s i c o b h Q
  | [], _, _, ⟨⟨hid, hd, h1, h2, h3, h4, _, h6, h7, h8, _⟩, _⟩, _ =>
    ⟨hid, hd, h1, h2, h3, h4, rfl, h6, h7, h8, fun _ _ => trivial⟩
  | .code g' :: Q, _, _, ⟨hw, he, hc⟩, hQ => by
    obtain ⟨cf, e, hS'⟩ := hQ _ (List.mem_cons_self ..)
    cases e
    exact ⟨hw.toF hS hS', he, Chain.toT hS Q _ _ hc fun w hw => hQ w (List.mem_cons_of_mem _ hw)⟩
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

/-- Each cell of a frame of a flat body holds a value with no address, if the init state
of the frame has a flag for each local. -/
theorem FrameF.addrFree {env : Env} {tys : Tys} {S : List BodyId} {bd : Body} {s : State}
    {g : Frame} {c i : Cells} (h : FrameF tys bd s g c i) (hS : FlatClosed env tys S)
    (hgS : g.body ∈ S) (hb : env.prog.bodies[g.body]? = some bd) (hsz : i.size = bd.locals.size)
    (l : LocalId) (a : Addr) (v : Val) (ha : g.cells[l]? = some (some a))
    (hv : s.heap[a]? = some (some v)) : AddrFree flatDepth v := by
  obtain ⟨bd', hbd', -, hkd, hloc, -⟩ := hS g.body hgS
  rw [hb] at hbd'; cases hbd'
  have hl : l < bd.locals.size := by
    rw [← hsz, ← h.fsz]; exact (Array.getElem?_eq_some_iff.mp ha).1
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp (hkd l hl)
  exact h.flatv l a v k ha hv hk ((hloc l).2.2 k hk)

/-- Each cell of a parked frame of a flat body holds a value with no address. -/
theorem ParkedF.addrFree {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} {g : Frame} {vk : VTy} {S : List BodyId}
    (hP : ProgFrag env tys B ann) (h : ParkedF env tys B ann s g vk)
    (hS : FlatClosed env tys S) (hgS : g.body ∈ S) (l : LocalId) (a : Addr) (v : Val)
    (ha : g.cells[l]? = some (some a)) (hv : s.heap[a]? = some (some v)) :
    AddrFree flatDepth v := by
  obtain ⟨hB, -, -, bd, blk, c0, i0, _, _, _, _, _, _, h1, h2, -, h4, -, -, -, -, -, -, hinv⟩ := h
  have hfr := (frag_unique hP g.body bd hB h1).1
  have hlt : g.block < bd.blocks.size := lt_of_getElem? h2
  have e : bd.blocks[g.block] = blk := by
    rw [Array.getElem?_eq_getElem hlt] at h2; exact Option.some.inj h2
  have hsz := ((e ▸ hfr.init.2.2 g.block hlt) i0 h4).1
  exact hinv.addrFree hS hgS h1 (by rw [size_run, size_run]; exact hsz) l a v ha hv

/-- Each cell of a waiting frame of a flat body holds a value with no address. -/
theorem WaitsF.addrFree {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} {g : Frame} {b : BodyId} {S : List BodyId}
    (hP : ProgFrag env tys B ann) (h : WaitsF env tys B ann s g b)
    (hS : FlatClosed env tys S) (hgS : g.body ∈ S) (l : LocalId) (a : Addr) (v : Val)
    (ha : g.cells[l]? = some (some a)) (hv : s.heap[a]? = some (some v)) :
    AddrFree flatDepth v := by
  obtain ⟨hB, -, -, bd, blk, c0, i0, _, _, _, _, h1, h2, -, h4, -, -, -, -, -, -, -, hinv⟩ := h
  have hfr := (frag_unique hP g.body bd hB h1).1
  have hlt : g.block < bd.blocks.size := lt_of_getElem? h2
  have e : bd.blocks[g.block] = blk := by
    rw [Array.getElem?_eq_getElem hlt] at h2; exact Option.some.inj h2
  have hsz := ((e ▸ hfr.init.2.2 g.block hlt) i0 h4).1
  exact hinv.addrFree hS hgS h1 (by rw [size_run, size_run]; exact hsz) l a v ha hv

end Weft.Safety
