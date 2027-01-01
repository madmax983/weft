import Weft.Safety.Copy

/-!
# The invariant of a copied frame (stage MM, MM-e3)

A `resume` of a `multi` continuation copies the frames of its template
(`copyFrames`). Each cell of a copied code frame is the copy of a cell of the template
frame, or the same cell. This file shows that the frame invariant of a frame of a flat
body (`FlatBody`) goes to its copy.
-/

namespace Weft.Safety
open Weft.Sem Weft.IR

/-- Each local of body `bd` has a flat shape that a copy keeps: it is not a reference, a
`Vec`, a receiver, an owning local, a function, a continuation, a scope or a task
(stage MM). -/
def FlatBody (tys : Tys) (bd : Body) : Prop :=
  ∀ l : LocalId, refKindOf tys bd l = none ∧ vecOf tys bd l = none ∧ vrefOf tys bd l = none ∧
    ownOf tys bd l = none ∧ fnOf tys bd l = false ∧ kontOf tys bd l = false ∧
    scpOf tys bd l = false ∧ tskOf tys bd l = false ∧ itrOf tys bd l = none ∧ srefOf tys bd l = none

/-- Each local of body `bd` has a shape that a copy of a template keeps (stage MM,
MM-g2b): it is not a reference, an owning local, a function, a continuation, a scope, a task or an
iterator over elements, and only a foreign local (an upvar local, whose cell the copy does not copy) can be a
`Vec`. A receiver local can be in the body, but it has no value where a frame of the
template waits. -/
def FlatShape (tys : Tys) (bd : Body) : Prop :=
  ∀ l : LocalId, refKindOf tys bd l = none ∧ (vecOf tys bd l = none ∨ bd.foreign l = true) ∧
    ownOf tys bd l = none ∧ fnOf tys bd l = false ∧ kontOf tys bd l = false ∧
    scpOf tys bd l = false ∧ tskOf tys bd l = false ∧ itrOf tys bd l = none ∧
    srefOf tys bd l = none

theorem FlatBody.shape {tys : Tys} {bd : Body} (h : FlatBody tys bd) : FlatShape tys bd :=
  fun l => ⟨(h l).1, .inl (h l).2.1, (h l).2.2.2.1, (h l).2.2.2.2.1, (h l).2.2.2.2.2.1,
    (h l).2.2.2.2.2.2.1, (h l).2.2.2.2.2.2.2⟩

/-- The parts of the frame invariant that a frame of a template keeps (stage MM,
MM-e4b, MM-g2b): the facts of its own cells (the cells of the locals that are not foreign).
The other parts read the stack or the global facts of the state, or the cells of the site
(`LentCell`), and a copy of the template gets them again. A lent local is an upvar local,
and a receiver local has no value. -/
structure FrameF (tys : Tys) (bd : Body) (s : State) (f : Frame) (c i : Cells) : Prop where
  noEnv : EnvOk bd f
  live : ∀ (l : LocalId) (a : Addr), bd.foreign l = false → f.cells[l]? = some (some a) →
    (s.kept.getD a false = false ∨ keptL bd l = true ∨ plainL tys bd l = true) ∧
      ∃ v, s.heap[a]? = some (some v) ∧ CellVal tys bd l v
  distinct : ∀ (l₁ l₂ : LocalId) (a : Addr), f.cells[l₁]? = some (some a) →
    f.cells[l₂]? = some (some a) → l₁ = l₂
  cell : ∀ l : LocalId, c.has l = true → ∃ a : Addr, f.cells[l]? = some (some a)
  init : ∀ l : LocalId, bd.foreign l = false → i.has l = true → refKindOf tys bd l = none →
    vecOf tys bd l = none → vrefOf tys bd l = none → ownOf tys bd l = none →
    fnOf tys bd l = false → kontOf tys bd l = false → scpOf tys bd l = false →
    tskOf tys bd l = false → itrOf tys bd l = none → srefOf tys bd l = none →
    ∃ (a : Addr) (v : Val) (k : VTy), f.cells[l]? = some (some a) ∧
    s.heap[a]? = some (some v) ∧ kindOf tys bd l = some k ∧ ValOk k v
  fsz : f.cells.size = i.size
  csz : c.size = i.size
  flatv : ∀ (l : LocalId) (a : Addr) (v : Val) (k : VTy), bd.foreign l = false →
    f.cells[l]? = some (some a) → s.heap[a]? = some (some v) → kindOf tys bd l = some k →
    k.flat → AddrFree flatDepth v
  lentU : ∀ l ∈ f.lent, upvarL bd l = true ∧ ∃ a : Addr, f.cells[l]? = some (some a)
  fcell : ∀ l : LocalId, bd.foreign l = true → i.has l = true → ∃ a : Addr, f.cells[l]? = some (some a)
  novref : ∀ r : LocalId, i.has r = true → vrefOf tys bd r = none
  /-- Only a continuation local holds a continuation value (U5g.3). -/
  kvl : ∀ (l : LocalId) (a : Addr) (k : Nat), bd.foreign l = false → f.cells[l]? = some (some a) →
    s.heap[a]? = some (some (.kont k)) → kontOf tys bd l = true

theorem FrameInv.toF {tys : Tys} {bd : Body} {s : State} {f : Frame} {c i : Cells}
    (h : FrameInv tys bd s f c i)
    (hfc : ∀ l : LocalId, bd.foreign l = true → i.has l = true → ∃ a : Addr, f.cells[l]? = some (some a))
    (hnv : ∀ r : LocalId, i.has r = true → vrefOf tys bd r = none) :
    FrameF tys bd s f c i :=
  ⟨h.noEnv, fun l a _ ha => h.live l a ha, h.distinct, h.cell, fun l _ => h.init l, h.fsz, h.csz,
    fun l a v k _ => h.flatv l a v k, fun l hl => ⟨(h.lent l hl).1,
      by obtain ⟨-, a, ha, -⟩ := h.lent l hl; exact ⟨a, ha⟩⟩, hfc, hnv,
    fun l a k _ ha hv => (h.kmall l a k ha hv).1⟩

/-- `FrameF` holds in a new state where the own cells of the frame keep their values or
their shapes, and their `kept` marks. -/
theorem FrameF.keep {tys : Tys} {bd : Body} {s s' : State} {f : Frame} {c i : Cells}
    (h : FrameF tys bd s f c i)
    (hh : ∀ (l : LocalId) (a : Addr), bd.foreign l = false → f.cells[l]? = some (some a) →
      Keeps s s' a ∧ s'.kept.getD a false = s.kept.getD a false) :
    FrameF tys bd s' f c i := by
  refine ⟨h.noEnv, fun l a hfo ha => ?_, h.distinct, h.cell,
    fun l hfo hl hn hvn hvr ho hf hkt hsct htkt hitr hsr => ?_, h.fsz, h.csz,
    fun l a v k hfo ha hv hk hf => ?_, h.lentU, h.fcell, h.novref, fun l a k hfo ha hv => ?_⟩
  · obtain ⟨hk, v, hv, hf⟩ := h.live l a hfo ha
    exact ⟨by rw [(hh l a hfo ha).2]; exact hk, keeps_cellVal (hh l a hfo ha).1 hv hf⟩
  · obtain ⟨a, v, k, ha, hv, hk, hvk⟩ := h.init l hfo hl hn hvn hvr ho hf hkt hsct htkt hitr hsr
    obtain ⟨v', hv', hvk'⟩ := keeps_valOk (hh l a hfo ha).1 hv hvk
    exact ⟨a, v', k, ha, hv', hk, hvk'⟩
  · rcases (hh l a hfo ha).1 with e | ⟨k', w, w', ⟨-, hf'⟩, -, h2, -, hv'⟩
    · exact h.flatv l a v k hfo ha (e ▸ hv) hk hf
    · rw [h2] at hv; cases hv; exact addrFree_of_flat hf' hv'
  · rcases (hh l a hfo ha).1 with e | ⟨k', w, w', ⟨-, hf'⟩, -, h2, -, hv'⟩
    · exact h.kvl l a k hfo ha (e ▸ hv)
    · rw [h2] at hv; cases hv; exact absurd rfl (noKont_of_valOk hv' hf' k)

/-- An upvar local is a foreign local. -/
theorem foreign_of_upvarL {bd : Body} {l : LocalId} (h : upvarL bd l = true) :
    bd.foreign l = true := by
  cases e : bd.foreign l with
  | true => rfl
  | false => rw [upvarL_of_foreign e] at h; cases h

/-- A local that is not foreign is not lent: the frame owns its cell. -/
theorem FrameF.notLent {tys : Tys} {bd : Body} {s : State} {f : Frame} {c i : Cells}
    (h : FrameF tys bd s f c i) {l : LocalId} (hf : bd.foreign l = false) : l ∉ f.lent :=
  fun hl => by rw [foreign_of_upvarL (h.lentU l hl).1] at hf; cases hf

/-- The facts of the cell `a` of a foreign local `l` of body `bd` that a copy of a frame of
a template needs (stage MM, MM-g2b): the facts of `FrameInv` for a local with a value. A
copy shares the cell with the site, so these facts come from the state, not from the
template. -/
structure LentCell (tys : Tys) (bd : Body) (s : State) (l : LocalId) (a : Addr) : Prop where
  live : (s.kept.getD a false = false ∨ keptL bd l = true ∨ plainL tys bd l = true) ∧
    ∃ v, s.heap[a]? = some (some v) ∧ CellVal tys bd l v
  init : refKindOf tys bd l = none → vecOf tys bd l = none → vrefOf tys bd l = none →
    ownOf tys bd l = none → fnOf tys bd l = false → kontOf tys bd l = false →
    scpOf tys bd l = false → tskOf tys bd l = false → itrOf tys bd l = none →
    srefOf tys bd l = none →
    ∃ (v : Val) (k : VTy), s.heap[a]? = some (some v) ∧ kindOf tys bd l = some k ∧ ValOk k v
  vecs : (vecOf tys bd l).isSome = true → ∃ b : Addr, s.heap[a]? = some (some (.vec b (vecOf tys bd l)))
  flatv : ∀ (v : Val) (k : VTy), s.heap[a]? = some (some v) → kindOf tys bd l = some k →
    k.flat → AddrFree flatDepth v
  /-- Only a continuation local holds a continuation value (U5g.3). -/
  kvl : ∀ k : Nat, s.heap[a]? = some (some (.kont k)) → kontOf tys bd l = true

/-- `LentCell` holds in a new state where the cell keeps its value or its shape, and its
`kept` mark. -/
theorem LentCell.keep {tys : Tys} {bd : Body} {s s' : State} {l : LocalId} {a : Addr}
    (h : LentCell tys bd s l a) (hk : Keeps s s' a)
    (hkt : s'.kept.getD a false = s.kept.getD a false) : LentCell tys bd s' l a := by
  refine ⟨⟨by rw [hkt]; exact h.live.1, ?_⟩, fun hn hvn hvr ho hf hkt' hsct htkt hitr hsr => ?_,
    fun hv0 => ?_, fun v k hv hkd hf => ?_, fun k hv => ?_⟩
  · obtain ⟨v, hv, hf⟩ := h.live.2
    exact keeps_cellVal hk hv hf
  · obtain ⟨v, k, hv, hkd, hvk⟩ := h.init hn hvn hvr ho hf hkt' hsct htkt hitr hsr
    obtain ⟨v', hv', hvk'⟩ := keeps_valOk hk hv hvk
    exact ⟨v', k, hv', hkd, hvk'⟩
  · obtain ⟨b, hb⟩ := h.vecs hv0
    exact ⟨b, keeps_vec hk hb⟩
  · rcases hk with e | ⟨k', w, w', ⟨-, hf'⟩, -, h2, -, hv'⟩
    · exact h.flatv v k (e ▸ hv) hkd hf
    · rw [h2] at hv; cases hv; exact addrFree_of_flat hf' hv'
  · rcases hk with e | ⟨k', w, w', ⟨-, hf'⟩, -, h2, -, hv'⟩
    · exact h.kvl k (e ▸ hv)
    · rw [h2] at hv; cases hv; exact absurd rfl (noKont_of_valOk hv' hf' k)

/-- A copy keeps the shape of a value: a value with no linear id gives a copy with none. -/
theorem cellVal_cpV {tys : Tys} {bd : Body} {l : LocalId} {v : Val} (m : List (Addr × Addr))
    (h : CellVal tys bd l v) : CellVal tys bd l (cpV m v) := by
  cases v with
  | ref p => exact cellVal_ref _
  | _ => exact h

/-- The frame invariant of a frame of a template goes to a copy of the frame (stage MM,
MM-g2b). Each own cell of the copy holds the copy of the value of the cell that it
copies (`cpV`), and has a `kept` mark only if that cell has one. Two cells of the copy are
different if the cells that they copy are different. A cell of a foreign local is the same
cell in the copy, and it has the facts `LentCell` and is a cell of a frame below. The old
frame needs only the facts of its own cells (`FrameF`). -/
theorem FrameF.copy {tys : Tys} {bd : Body} {s s2 : State} {g g' : Frame} {c i : Cells}
    (h : FrameF tys bd s g c i) (hfl : FlatShape tys bd) (m : List (Addr × Addr))
    (hcl : g'.cells = g.cells.map (·.map (cpA m))) (hvw : g'.views = g.views)
    (hce : g'.copyEnvs = g.copyEnvs) (hln : g'.lent = g.lent) (hv0 : g.views = [])
    (hcp : ∀ (l : LocalId) (x : Addr), bd.foreign l = false → g.cells[l]? = some (some x) →
      s2.heap[cpA m x]? = (s.heap[x]?).map (Option.map (cpV m)) ∧
        (s2.kept.getD (cpA m x) false = true → s.kept.getD x false = true))
    (hlc : ∀ (l : LocalId) (x : Addr), bd.foreign l = true → g.cells[l]? = some (some x) →
      cpA m x = x ∧ LentCell tys bd s2 l x ∧ ∃ w ∈ s2.frames.tail, ∃ l', w.cellOf l' = some x)
    (hinj : ∀ (l₁ l₂ : LocalId) (x y : Addr), g.cells[l₁]? = some (some x) →
      g.cells[l₂]? = some (some y) → cpA m x = cpA m y → x = y)
    (htop : TopIs s2 g') (hown : OwnInv s2) (hks : s2.kept.size ≤ s2.heap.size) :
    FrameInv tys bd s2 g' c i := by
  have hc' : ∀ (l : LocalId) (a : Addr), g'.cells[l]? = some (some a) →
      ∃ x, g.cells[l]? = some (some x) ∧ a = cpA m x := by
    intro l a ha
    rw [hcl, Array.getElem?_map] at ha
    cases e : g.cells[l]? with
    | none => rw [e] at ha; cases ha
    | some o =>
      rw [e] at ha
      cases o with
      | none => cases ha
      | some x => simp only [Option.map_some, Option.some.injEq] at ha; exact ⟨x, rfl, ha.symm⟩
  have hc'' : ∀ (l : LocalId) (x : Addr), g.cells[l]? = some (some x) →
      g'.cells[l]? = some (some (cpA m x)) := by
    intro l x hx
    rw [hcl, Array.getElem?_map, hx]; rfl
  -- A value of a flat kind has no address, so its copy is the same value.
  have hsame : ∀ (l : LocalId) (x : Addr) (v : Val), bd.foreign l = false →
      g.cells[l]? = some (some x) → s.heap[x]? = some (some v) → AddrFree flatDepth v →
      s2.heap[cpA m x]? = some (some v) := by
    intro l x v hfo hx hv hfr
    rw [(hcp l x hfo hx).1, hv]; simp [cpV_free hfr]
  have hvi : ∀ l, i.has l = true → (refKindOf tys bd l).isSome = true → False := fun l _ h => by
    rw [(hfl l).1] at h; cases h
  refine ⟨htop, ⟨by rw [hce]; exact h.noEnv.1, (fun l hl => by rw [hvw, hv0] at hl; simp at hl),
      fun l a hu ha => by
        obtain ⟨x, hx, -⟩ := hc' l a ha
        rw [hln]; exact h.noEnv.2.2 l x hu hx⟩,
    fun l a ha => ?_, fun l₁ l₂ a h1 h2 => ?_, fun l hl => ?_, fun l hl hr hvn hvr ho hf hk hs ht hit hsr => ?_,
    (fun l hl hr => (hvi l hl hr).elim), hks, by rw [hcl, Array.size_map]; exact h.fsz, h.csz,
    hown, (fun l hl hv => ?_),
    (fun l hl hv => by rw [h.novref l hl] at hv; cases hv),
    (fun l k _ ho => by rw [(hfl l).2.2.1] at ho; cases ho),
    (fun l _ hf => by rw [(hfl l).2.2.2.1] at hf; cases hf),
    (fun l _ hk => by rw [(hfl l).2.2.2.2.1] at hk; cases hk),
    (fun l _ hs => by rw [(hfl l).2.2.2.2.2.1] at hs; cases hs),
    ⟨(fun l _ ht => by rw [(hfl l).2.2.2.2.2.2.1] at ht; cases ht),
      (fun l _ _ ht => by rw [(hfl l).2.2.2.2.2.2.1] at ht; cases ht),
      (fun l _ _ ht => by rw [(hfl l).2.2.2.2.2.2.1] at ht; cases ht),
      (fun l _ _ ht => by rw [(hfl l).2.2.2.2.2.2.1] at ht; cases ht)⟩,
    (fun l hl => ?_), (fun l a v k ha hv hk hf => ?_),
    (fun l _ hv => by rw [(hfl l).2.2.2.2.2.2.2.1] at hv; cases hv),
    (fun l _ _ hv => by rw [(hfl l).2.2.2.2.2.2.2.2] at hv; cases hv), fun l a k ha hv => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := hc' l a ha
    cases hfo : bd.foreign l with
    | true =>
      obtain ⟨e, hL, -⟩ := hlc l x hfo hx
      rw [e]; exact hL.live
    | false =>
      obtain ⟨hk0, v, hv, hcv⟩ := h.live l x hfo hx
      obtain ⟨e1, e2⟩ := hcp l x hfo hx
      refine ⟨?_, cpV m v, by rw [e1, hv]; rfl, cellVal_cpV m hcv⟩
      cases hk2 : s2.kept.getD (cpA m x) false with
      | false => exact .inl rfl
      | true =>
        rcases hk0 with hk0 | hk0
        · rw [e2 hk2] at hk0; cases hk0
        · exact .inr hk0
  · obtain ⟨x, hx, rfl⟩ := hc' l₁ a h1
    obtain ⟨y, hy, e⟩ := hc' l₂ _ h2
    exact h.distinct l₁ l₂ x hx (by rw [hinj l₁ l₂ x y hx hy e]; exact hy)
  · obtain ⟨x, hx⟩ := h.cell l hl
    exact ⟨_, hc'' l x hx⟩
  · cases hfo : bd.foreign l with
    | true =>
      obtain ⟨x, hx⟩ := h.fcell l hfo hl
      obtain ⟨e, hL, -⟩ := hlc l x hfo hx
      obtain ⟨v, k, hv, hkd, hvk⟩ := hL.init hr hvn hvr ho hf hk hs ht hit hsr
      exact ⟨_, v, k, hc'' l x hx, by rw [e]; exact hv, hkd, hvk⟩
    | false =>
      obtain ⟨x, v, k, hx, hv, hkd, hvk⟩ := h.init l hfo hl hr hvn hvr ho hf hk hs ht hit hsr
      exact ⟨_, v, k, hc'' l x hx, hsame l x v hfo hx hv (h.flatv l x v k hfo hx hv hkd
        (kindOf_depth hkd)), hkd, hvk⟩
  · rcases (hfl l).2.1 with e | hfo
    · rw [e] at hv; cases hv
    · obtain ⟨x, hx⟩ := h.fcell l hfo hl
      obtain ⟨e, hL, -⟩ := hlc l x hfo hx
      obtain ⟨b, hb⟩ := hL.vecs hv
      exact ⟨_, b, hc'' l x hx, by rw [e]; exact hb⟩
  · rw [hln] at hl
    obtain ⟨hu, x, hx⟩ := h.lentU l hl
    obtain ⟨e, -, w, hw, l', hl'⟩ := hlc l x (foreign_of_upvarL hu) hx
    exact ⟨hu, x, by rw [← e]; exact hc'' l x hx, w, hw, l', hl'⟩
  · obtain ⟨x, hx, rfl⟩ := hc' l a ha
    cases hfo : bd.foreign l with
    | true =>
      obtain ⟨e, hL, -⟩ := hlc l x hfo hx
      rw [e] at hv; exact hL.flatv v k hv hk hf
    | false =>
      rw [(hcp l x hfo hx).1] at hv
      cases e : s.heap[x]? with
      | none => rw [e] at hv; cases hv
      | some o =>
        cases o with
        | none => rw [e] at hv; cases hv
        | some v0 =>
          rw [e] at hv
          have h0 := h.flatv l x v0 k hfo hx e hk hf
          simp only [Option.map_some, Option.some.injEq, cpV_free h0] at hv
          exact hv ▸ h0
  · exfalso
    obtain ⟨x, hx, rfl⟩ := hc' l a ha
    have hko : kontOf tys bd l = false := (hfl l).2.2.2.2.1
    cases hfo : bd.foreign l with
    | true =>
      obtain ⟨e, hL, -⟩ := hlc l x hfo hx
      rw [e] at hv; rw [hL.kvl k hv] at hko; cases hko
    | false =>
      rw [(hcp l x hfo hx).1] at hv
      cases e : s.heap[x]? with
      | none => rw [e] at hv; cases hv
      | some o =>
        cases o with
        | none => rw [e] at hv; cases hv
        | some v0 =>
          rw [e] at hv
          cases v0 <;> simp [cpV] at hv
          subst hv
          rw [h.kvl l x _ hfo hx e] at hko; cases hko


/-- `FrameF.copy` from the whole frame invariant, where each foreign local has a cell and no
receiver local has a value. -/
theorem FrameInv.copy {tys : Tys} {bd : Body} {s s2 : State} {g g' : Frame} {c i : Cells}
    (h : FrameInv tys bd s g c i)
    (hfc : ∀ l : LocalId, bd.foreign l = true → i.has l = true → ∃ a : Addr, g.cells[l]? = some (some a))
    (hnv : ∀ r : LocalId, i.has r = true → vrefOf tys bd r = none)
    (hfl : FlatShape tys bd) (m : List (Addr × Addr))
    (hcl : g'.cells = g.cells.map (·.map (cpA m))) (hvw : g'.views = g.views)
    (hce : g'.copyEnvs = g.copyEnvs) (hln : g'.lent = g.lent) (hv0 : g.views = [])
    (hcp : ∀ (l : LocalId) (x : Addr), bd.foreign l = false → g.cells[l]? = some (some x) →
      s2.heap[cpA m x]? = (s.heap[x]?).map (Option.map (cpV m)) ∧
        (s2.kept.getD (cpA m x) false = true → s.kept.getD x false = true))
    (hlc : ∀ (l : LocalId) (x : Addr), bd.foreign l = true → g.cells[l]? = some (some x) →
      cpA m x = x ∧ LentCell tys bd s2 l x ∧ ∃ w ∈ s2.frames.tail, ∃ l', w.cellOf l' = some x)
    (hinj : ∀ (l₁ l₂ : LocalId) (x y : Addr), g.cells[l₁]? = some (some x) →
      g.cells[l₂]? = some (some y) → cpA m x = cpA m y → x = y)
    (htop : TopIs s2 g') (hown : OwnInv s2) (hks : s2.kept.size ≤ s2.heap.size) :
    FrameInv tys bd s2 g' c i :=
  (h.toF hfc hnv).copy hfl m hcl hvw hce hln hv0 hcp hlc hinj htop hown hks

/-- The pair of an element of a list with no duplicate gives its new address. -/
theorem lookup_pairsFrom : ∀ {H : Nat} {xs : List Addr}, xs.Nodup → ∀ (j : Nat) (hj : j < xs.length),
    (pairsFrom H xs).lookup xs[j] = some (H + j)
  | _, [], _, _, hj => by cases hj
  | H, x :: xs, hnd, j, hj => by
    have hx := (List.nodup_cons.mp hnd).1
    cases j with
    | zero => simp [pairsFrom]
    | succ j =>
      have hj' : j < xs.length := by simp at hj; omega
      have hne : xs[j] ≠ x := fun e => hx (e ▸ List.getElem_mem hj')
      simp only [pairsFrom, List.lookup, List.getElem_cons_succ]
      have : (xs[j] == x) = false := by simp [hne]
      rw [this]
      rw [lookup_pairsFrom (H := H + 1) (List.nodup_cons.mp hnd).2 j hj',
        show H + 1 + j = H + (j + 1) from by rw [Nat.add_assoc, Nat.add_comm 1 j]]

/-- An address out of the list has no pair. -/
theorem lookup_pairsFrom_none : ∀ {H : Nat} {xs : List Addr} {x : Addr}, x ∉ xs →
    (pairsFrom H xs).lookup x = none
  | _, [], _, _ => rfl
  | H, y :: xs, x, h => by
    have hne : x ≠ y := fun e => h (e ▸ List.mem_cons_self ..)
    simp only [pairsFrom, List.lookup]
    have : (x == y) = false := by simp [hne]
    rw [this]
    exact lookup_pairsFrom_none fun hm => h (List.mem_cons_of_mem _ hm)

/-- After a copy, the copy of an old cell holds its value, and has a `kept` or a
`capture` mark only if the old cell has it. -/
theorem cp_cell {s s' : State} {xs : List Addr} (hco : CopyOut s s' xs) (hnd : xs.Nodup)
    {x : Addr} (hx : x < s.heap.size)
    (hfix : ∀ v, s.heap[x]? = some (some v) → cpV (pairsFrom s.heap.size xs) v = v) :
    s'.heap[cpA (pairsFrom s.heap.size xs) x]? = s.heap[x]? ∧
      (s'.kept.getD (cpA (pairsFrom s.heap.size xs) x) false = true →
        s.kept.getD x false = true) ∧
      (s'.capture.getD (cpA (pairsFrom s.heap.size xs) x) false = true →
        s.capture.getD x false = true) := by
  by_cases hm : x ∈ xs
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm
    unfold cpA; rw [lookup_pairsFrom hnd j hj]
    refine ⟨?_, hco.keptNew j hj, hco.capNew j hj⟩
    rw [Option.getD_some, hco.new j hj]
    cases e : s.heap[xs[j]]? with
    | none => rfl
    | some o =>
      cases o with
      | none => rfl
      | some v => simp only [Option.map_some, hfix v e]
  · unfold cpA; rw [lookup_pairsFrom_none hm]
    simp only [Option.getD_none]
    exact ⟨hco.old x hx, fun h => by rw [← hco.keptOld x hx]; exact h,
      fun h => by rw [← hco.capOld x hx]; exact h⟩

/-- After a copy, the copy of a cell that the copy copies holds the old value with its
references moved to the copies (`cpV`). -/
theorem cp_cellM {s s' : State} {xs : List Addr} (hco : CopyOut s s' xs) (hnd : xs.Nodup)
    {x : Addr} (hm : x ∈ xs) :
    s'.heap[cpA (pairsFrom s.heap.size xs) x]? =
        (s.heap[x]?).map (Option.map (cpV (pairsFrom s.heap.size xs))) ∧
      (s'.kept.getD (cpA (pairsFrom s.heap.size xs) x) false = true →
        s.kept.getD x false = true) := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm
  unfold cpA; rw [lookup_pairsFrom hnd j hj]
  exact ⟨by rw [Option.getD_some, hco.new j hj], hco.keptNew j hj⟩

/-- The copy map does not move a cell that the copy does not copy. -/
theorem cpA_not {H : Nat} {xs : List Addr} {x : Addr} (hm : x ∉ xs) :
    cpA (pairsFrom H xs) x = x := by
  unfold cpA; rw [lookup_pairsFrom_none hm]; rfl

/-- The copy map is one to one on the old cells. -/
theorem cp_inj {H : Nat} {xs : List Addr} (hnd : xs.Nodup) {x y : Addr} (hx : x < H) (hy : y < H)
    (e : cpA (pairsFrom H xs) x = cpA (pairsFrom H xs) y) : x = y := by
  have key : ∀ z, z < H → (∃ (j : Nat) (hj : j < xs.length), z = xs[j] ∧
      cpA (pairsFrom H xs) z = H + j) ∨ cpA (pairsFrom H xs) z = z := by
    intro z _
    by_cases hm : z ∈ xs
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm
      exact .inl ⟨j, hj, rfl, by unfold cpA; rw [lookup_pairsFrom hnd j hj]; rfl⟩
    · exact .inr (by unfold cpA; rw [lookup_pairsFrom_none hm]; rfl)
  rcases key x hx with ⟨j, hj, rfl, ex⟩ | ex <;> rcases key y hy with ⟨j', hj', rfl, ey⟩ | ey
  · rw [ex, ey] at e
    have e' : (H + j : Nat) = H + j' := e
    have : j = j' := Nat.add_left_cancel e'
    subst this; rfl
  · rw [ex, ey] at e
    have e' : (H + j : Nat) = y := e
    exact absurd hy (Nat.not_lt.mpr (e' ▸ Nat.le_add_right H j))
  · rw [ex, ey] at e
    have e' : (x : Nat) = H + j' := e
    exact absurd hx (Nat.not_lt.mpr (e' ▸ Nat.le_add_right H j'))
  · rw [ex, ey] at e; exact e

/-- Body `bb` is not the handled body or a clause body of a handler (stage MM). -/
def NotHB (env : Env) (bb : BodyId) : Prop :=
  ∀ (hid : HandlerId) (hd : HandlerDecl), env.prog.handlers[hid]? = some hd →
    hd.handled ≠ bb ∧ ∀ op, (op, bb) ∉ hd.clauses.toList

/-- A terminator of a body of the flat set `S` (stage MM): no `handle`, `scope` or
`resume`, and a call is a direct call of a function with a body in `S`. That body is
not the body of a handler. -/
def FlatTerm (env : Env) (S : List BodyId) : TermKind → Prop
  | .Handle .. => False
  | .Scope .. => False
  | .Resume .. => False
  | .Call (.Fn fn _) .. =>
    ∃ d, env.prog.fns[fn]? = some d ∧
      ((∃ bb, d.body = some bb ∧ bb ∈ S ∧ NotHB env bb) ∨
        (d.body = none ∧ d.intrinsic = none ∧ d.name ≠ "sleep" ∧ d.name ≠ "sim.clock.advance"))
  | .Call (.Value _) .. => False
  | _ => True

/-- Body `b` is the handled body of a handler of the program (stage MM). -/
def IsHandled (env : Env) (b : BodyId) : Prop :=
  ∃ (hid : HandlerId) (hd : HandlerDecl), env.prog.handlers[hid]? = some hd ∧ hd.handled = b

/-- The init state `i` where a frame of a template waits (stage MM, MM-g2b): each foreign
local has a value, and no receiver local has one. -/
def WaitI (tys : Tys) (bd : Body) (i : Cells) : Prop :=
  ∀ l : LocalId, (bd.foreign l = true → i.has l = true) ∧ (i.has l = true → vrefOf tys bd l = none)

/-- Each block of body `b` that ends with a `perform` or a call has the init state
`WaitI` where a frame waits at it (stage MM, MM-g2b): the init state of `ParkedF` and
of `WaitsF`. -/
def WaitsAt (tys : Tys) (ann : BodyId → CellAnn × CellAnn) (b : BodyId) (bd : Body) : Prop :=
  ∀ (k : BlockId) (blk : Block) (i0 : Cells), bd.blocks[k]? = some blk →
    (ann b).2[k]? = some (some i0) → blk.cleanup = false →
    (∀ cap op args pl n u, blk.term.kind = .Perform cap op args pl n u →
      WaitI tys bd ((i0.run (stmtsInit blk blk.stmts.size)).run (blk.term.kind.initOps bd.ret))) ∧
    (∀ callee args dest caps n u, blk.term.kind = .Call callee args dest caps n u →
      WaitI tys bd ((i0.run (stmtsInit blk blk.stmts.size)).run (args.toList.flatMap Operand.initOps)))

/-- Body `b` is in the flat set `S` (stage MM, MM-g2b): its locals have a shape that a copy
keeps (`FlatShape`); a local that the copy copies has a flat kind or is a receiver; a
foreign local is an upvar local of a handled body; no local is an environment local; the
terminators are flat; and where a frame waits, the foreign locals have values and the
receivers have none (`WaitsAt`). -/
def FlatOk (env : Env) (tys : Tys) (ann : BodyId → CellAnn × CellAnn) (S : List BodyId)
    (b : BodyId) : Prop :=
  ∃ bd, env.prog.bodies[b]? = some bd ∧ FlatShape tys bd ∧
    (∀ l, l < bd.locals.size → bd.foreign l = false →
      (kindOf tys bd l).isSome ∨ (vrefOf tys bd l).isSome) ∧
    (∀ l, isEnvL bd l = false ∧ (bd.foreign l = true → upvarL bd l = true ∧ IsHandled env b) ∧
      ∀ k, kindOf tys bd l = some k → k.flat) ∧
    (∀ blk ∈ bd.blocks.toList, FlatTerm env S blk.term.kind) ∧ bd.kont = none ∧
    WaitsAt tys ann b bd

/-- Each body of `S` is flat in `S` (stage MM). -/
def FlatClosed (env : Env) (tys : Tys) (ann : BodyId → CellAnn × CellAnn) (S : List BodyId) :
    Prop := ∀ b ∈ S, FlatOk env tys ann S b

end Weft.Safety
