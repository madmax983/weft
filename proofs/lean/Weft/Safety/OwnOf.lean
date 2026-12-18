/-
Owning shapes (Track M, stage M6 part 6, `docs/plan/lean-soundness.md` 4.4f).

`ownOf l = some k`: the type of local `l` gives a tuple or a struct `k` with a `Vec`
part, of depth at most `flatDepth`, where each `Vec` part has a flat element shape and
no enum has a `Vec` part (`VTy.ownOk`). Such a local is not a flat local (`kindOf`),
not a `Vec` local (`vecOf`), and not a reference local (`refKindOf`, `vrefOf`).
-/
import Weft.Safety.Targets

namespace Weft.Safety

open Weft.Sem Weft.IR

/-- A tuple or a struct shape. -/
def VTy.isAgg : VTy → Bool
  | .tuple _ | .strct _ _ | .lin _ _ => true
  | _ => false

mutual
/-- Each `Vec` part has a flat element shape, and no enum has a `Vec` part. -/
def VTy.ownOk : VTy → Bool
  | .tuple ks | .strct _ ks | .lin _ ks => ownOks ks
  | .enm _ kss => noVecss kss
  | .vec e => decide e.flat
  | _ => true
def ownOks : List VTy → Bool
  | [] => true
  | k :: ks => k.ownOk && ownOks ks
end

/-- The owning shape of local `l` (M6 part 6). -/
def ownOf (tys : Tys) (bd : Body) (l : LocalId) : Option VTy :=
  match bd.locals[l]? with
  | some d =>
    match vtyOf tys 16 (.mk d.ty []) with
    | some k =>
      if k.isAgg = true ∧ k.noVec = false ∧ k.depth ≤ flatDepth ∧ k.ownOk = true then some k
      else none
    | none => none
  | none => none

theorem ownOf_spec {tys : Tys} {bd : Body} {l : LocalId} {k : VTy}
    (h : ownOf tys bd l = some k) :
    k.isAgg = true ∧ k.noVec = false ∧ k.depth ≤ flatDepth ∧ k.ownOk = true := by
  unfold ownOf at h
  split at h
  · split at h
    · split at h
      · cases h; assumption
      · cases h
    · cases h
  · cases h

/-- A local with a flat shape has no owning shape. -/
theorem ownOf_of_kind {tys : Tys} {bd : Body} {l : LocalId} {k : VTy}
    (h : kindOf tys bd l = some k) : ownOf tys bd l = none := by
  unfold kindOf at h
  unfold ownOf
  cases hd : bd.locals[l]? with
  | none => rfl
  | some d =>
    simp only [hd] at h ⊢
    cases hv : vtyOf tys 16 (.mk d.ty []) with
    | none => rfl
    | some k0 =>
      simp only [hv] at h ⊢
      split at h
      · rename_i hf
        have : k0.noVec = true := hf.2
        simp [this]
      · cases h

/-- A `Vec` local has no owning shape. -/
theorem ownOf_of_vec {tys : Tys} {bd : Body} {l : LocalId} {k : VTy}
    (h : vecOf tys bd l = some k) : ownOf tys bd l = none := by
  unfold vecOf at h
  unfold ownOf
  cases hd : bd.locals[l]? with
  | none => rfl
  | some d =>
    simp only [hd] at h ⊢
    cases hv : vtyOf tys 16 (.mk d.ty []) with
    | none => rfl
    | some k0 =>
      simp only [hv] at h ⊢
      cases k0 with
      | vec e => simp [VTy.isAgg]
      | _ => cases h

/-- A reference local has no owning shape. -/
theorem ownOf_of_ref {tys : Tys} {bd : Body} {l : LocalId} {k : VTy}
    (h : refKindOf tys bd l = some k) : ownOf tys bd l = none := by
  unfold refKindOf at h
  unfold ownOf
  split at h
  · rename_i d hd
    rw [hd]
    split at h
    · rename_i t env hu
      simp only [vtyOf, hu]
    · cases h
  · cases h

/-- A receiver local has no owning shape. -/
theorem ownOf_of_vref {tys : Tys} {bd : Body} {l : LocalId} {k : VTy}
    (h : vrefOf tys bd l = some k) : ownOf tys bd l = none := by
  unfold vrefOf at h
  unfold ownOf
  split at h
  · rename_i d hd
    rw [hd]
    split at h
    · rename_i t env hu
      simp only [vtyOf, hu]
    · cases h
  · cases h

theorem kindOf_of_own {tys : Tys} {bd : Body} {l : LocalId} {k : VTy}
    (h : ownOf tys bd l = some k) : kindOf tys bd l = none := by
  cases hk : kindOf tys bd l with
  | none => rfl
  | some _ => rw [ownOf_of_kind hk] at h; cases h

theorem vecOf_of_own {tys : Tys} {bd : Body} {l : LocalId} {k : VTy}
    (h : ownOf tys bd l = some k) : vecOf tys bd l = none := by
  cases hk : vecOf tys bd l with
  | none => rfl
  | some _ => rw [ownOf_of_vec hk] at h; cases h

theorem refKindOf_of_own {tys : Tys} {bd : Body} {l : LocalId} {k : VTy}
    (h : ownOf tys bd l = some k) : refKindOf tys bd l = none := by
  cases hk : refKindOf tys bd l with
  | none => rfl
  | some _ => rw [ownOf_of_ref hk] at h; cases h

theorem vrefOf_of_own {tys : Tys} {bd : Body} {l : LocalId} {k : VTy}
    (h : ownOf tys bd l = some k) : vrefOf tys bd l = none := by
  cases hk : vrefOf tys bd l with
  | none => rfl
  | some _ => rw [ownOf_of_vref hk] at h; cases h

/-- The linear struct shape of local `l`: an owning local whose shape is a linear struct
with no `Vec` part (M8). -/
def linOf (tys : Tys) (bd : Body) (l : LocalId) : Option VTy :=
  match ownOf tys bd l with
  | some (.lin a ks) => if noVecs ks then some (.lin a ks) else none
  | _ => none

theorem linOf_own {tys : Tys} {bd : Body} {l : LocalId} {k : VTy}
    (h : linOf tys bd l = some k) :
    ownOf tys bd l = some k ∧ ∃ a ks, k = .lin a ks ∧ noVecs ks = true := by
  unfold linOf at h
  split at h
  · rename_i a ks ho
    split at h
    · rename_i hn
      cases h
      exact ⟨ho, a, ks, rfl, hn⟩
    · cases h
  · cases h

/-- A value of a linear struct shape with no `Vec` part and a bounded depth is data. -/
theorem flat_of_lin {a : AdtId} {ks : List VTy} {v : Val} (h : ValOk (.lin a ks) v)
    (hd : (VTy.lin a ks).depth ≤ flatDepth) (hn : noVecs ks = true) : Flat v := by
  cases v <;> try exact h.elim
  rename_i a' vs l
  obtain ⟨-, -, hvs⟩ := h
  have hD : Data (VTy.lin a ks).depth (.strct a' vs l) := by
    simp only [VTy.depth, Data]
    exact fun x hx => data_of_valOks ks vs hn hvs x hx
  exact data_mono _ _ _ hD hd

/-- The value of a linear local of shape `k` is data. -/
theorem flat_of_linOf {tys : Tys} {bd : Body} {l : LocalId} {k : VTy} {v : Val}
    (h : linOf tys bd l = some k) (hv : ValOk k v) : Flat v := by
  obtain ⟨ho, a, ks, rfl, hn⟩ := linOf_own h
  exact flat_of_lin hv (ownOf_spec ho).2.2.1 hn

theorem kontOf_of_own {tys : Tys} {bd : Body} {l : LocalId} {k : VTy}
    (h : ownOf tys bd l = some k) : kontOf tys bd l = false := by
  refine kontOf_false fun d hd hv => ?_
  unfold ownOf at h
  rw [hd] at h
  simp only [hv] at h
  split at h
  · rename_i hf; simp [VTy.isAgg] at hf
  · cases h

theorem kontOf_of_ref {tys : Tys} {bd : Body} {l : LocalId} {k : VTy}
    (h : refKindOf tys bd l = some k) : kontOf tys bd l = false := by
  refine kontOf_false fun d hd hv => ?_
  unfold refKindOf at h
  rw [hd] at h
  simp only at h
  split at h
  · rename_i t env hu
    simp only [vtyOf, hu] at hv
    cases hv
  · cases h

theorem kontOf_of_vref {tys : Tys} {bd : Body} {l : LocalId} {k : VTy}
    (h : vrefOf tys bd l = some k) : kontOf tys bd l = false := by
  refine kontOf_false fun d hd hv => ?_
  unfold vrefOf at h
  rw [hd] at h
  simp only at h
  split at h
  · rename_i t env hu
    simp only [vtyOf, hu] at hv
    cases hv
  · cases h

theorem tskOf_of_own {tys : Tys} {bd : Body} {l : LocalId} {k : VTy}
    (h : ownOf tys bd l = some k) : tskOf tys bd l = false := by
  refine tskOf_false fun d _ hd hv => ?_
  unfold ownOf at h
  rw [hd] at h
  simp only [hv] at h
  split at h
  · rename_i hf; simp [VTy.isAgg] at hf
  · cases h

theorem tskOf_of_ref {tys : Tys} {bd : Body} {l : LocalId} {k : VTy}
    (h : refKindOf tys bd l = some k) : tskOf tys bd l = false := by
  refine tskOf_false fun d _ hd hv => ?_
  unfold refKindOf at h
  rw [hd] at h
  simp only at h
  split at h
  · rename_i t env hu
    simp only [vtyOf, hu] at hv
    cases hv
  · cases h

theorem tskOf_of_vref {tys : Tys} {bd : Body} {l : LocalId} {k : VTy}
    (h : vrefOf tys bd l = some k) : tskOf tys bd l = false := by
  refine tskOf_false fun d _ hd hv => ?_
  unfold vrefOf at h
  rw [hd] at h
  simp only at h
  split at h
  · rename_i t env hu
    simp only [vtyOf, hu] at hv
    cases hv
  · cases h

theorem scpOf_of_own {tys : Tys} {bd : Body} {l : LocalId} {k : VTy}
    (h : ownOf tys bd l = some k) : scpOf tys bd l = false := by
  refine scpOf_false fun d hd hv => ?_
  unfold ownOf at h
  rw [hd] at h
  simp only [hv] at h
  split at h
  · rename_i hf; simp [VTy.isAgg] at hf
  · cases h

theorem scpOf_of_ref {tys : Tys} {bd : Body} {l : LocalId} {k : VTy}
    (h : refKindOf tys bd l = some k) : scpOf tys bd l = false := by
  refine scpOf_false fun d hd hv => ?_
  unfold refKindOf at h
  rw [hd] at h
  simp only at h
  split at h
  · rename_i t env hu
    simp only [vtyOf, hu] at hv
    cases hv
  · cases h

theorem scpOf_of_vref {tys : Tys} {bd : Body} {l : LocalId} {k : VTy}
    (h : vrefOf tys bd l = some k) : scpOf tys bd l = false := by
  refine scpOf_false fun d hd hv => ?_
  unfold vrefOf at h
  rw [hd] at h
  simp only at h
  split at h
  · rename_i t env hu
    simp only [vtyOf, hu] at hv
    cases hv
  · cases h

end Weft.Safety
