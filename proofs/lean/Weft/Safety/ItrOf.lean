/-
The iterator locals over the elements of a `Vec` (Track M, stage E2): `itrOf` (in
`Targets.lean`) gives the shape of the elements. Such a local has no other shape: it is no
value local, reference, receiver, `Vec`, owning, function, continuation, scope or task
handle local.
-/
import Weft.Safety.FnOf

namespace Weft.Safety

open Weft.Sem Weft.IR

variable {tys : Tys} {bd : Body} {l : LocalId} {k : VTy}

/-- The type of an iterator local over elements. -/
theorem itrOf_ty (h : (itrOf tys bd l).isSome = true) : iterElems bd l = true ∧
    ∃ d t env, bd.locals[l]? = some d ∧ STy.unfold tys 64 (.mk d.ty []) = some (.Iter t, env) := by
  unfold itrOf at h
  split at h
  · rename_i d hd
    split at h
    · rename_i t env hu
      split at h
      · rename_i hi; exact ⟨hi, d, t, env, hd, hu⟩
      · cases h
    · cases h
  · cases h

/-- The value shape of the type of an iterator local is none, or the iterator of a range. -/
theorem vtyOf_of_itr (h : (itrOf tys bd l).isSome = true) :
    ∀ d, bd.locals[l]? = some d → vtyOf tys 16 (.mk d.ty []) = none ∨
      vtyOf tys 16 (.mk d.ty []) = some .rng := by
  intro d hd
  obtain ⟨-, d', t, env, hd', hu⟩ := itrOf_ty h
  rw [hd] at hd'; cases hd'
  simp only [vtyOf, hu]
  split
  · exact .inr rfl
  · exact .inl rfl

theorem kindOf_of_itr (h : (itrOf tys bd l).isSome = true) : kindOf tys bd l = none := by
  unfold kindOf
  cases hd : bd.locals[l]? with
  | none => rfl
  | some d =>
    rcases vtyOf_of_itr h d hd with hv | hv <;> simp only [hv]
    simp [(itrOf_ty h).1]

theorem vecOf_of_itr (h : (itrOf tys bd l).isSome = true) : vecOf tys bd l = none := by
  unfold vecOf
  cases hd : bd.locals[l]? with
  | none => rfl
  | some d => rcases vtyOf_of_itr h d hd with hv | hv <;> simp only [hv]

theorem ownOf_of_itr (h : (itrOf tys bd l).isSome = true) : ownOf tys bd l = none := by
  unfold ownOf
  cases hd : bd.locals[l]? with
  | none => rfl
  | some d => rcases vtyOf_of_itr h d hd with hv | hv <;> simp [hv, VTy.isAgg]

theorem kontOf_of_itr (h : (itrOf tys bd l).isSome = true) : kontOf tys bd l = false :=
  kontOf_false fun d hd => by rcases vtyOf_of_itr h d hd with hv | hv <;> simp [hv]

theorem scpOf_of_itr (h : (itrOf tys bd l).isSome = true) : scpOf tys bd l = false :=
  scpOf_false fun d hd => by rcases vtyOf_of_itr h d hd with hv | hv <;> simp [hv]

theorem tskOf_of_itr (h : (itrOf tys bd l).isSome = true) : tskOf tys bd l = false :=
  tskOf_false fun d _ hd => by rcases vtyOf_of_itr h d hd with hv | hv <;> simp [hv]

theorem refKindOf_of_itr (h : (itrOf tys bd l).isSome = true) : refKindOf tys bd l = none := by
  obtain ⟨-, d, t, env, hd, hu⟩ := itrOf_ty h
  simp only [refKindOf, hd, hu]

theorem vrefOf_of_itr (h : (itrOf tys bd l).isSome = true) : vrefOf tys bd l = none := by
  obtain ⟨-, d, t, env, hd, hu⟩ := itrOf_ty h
  simp only [vrefOf, hd, hu]

theorem fnOf_of_itr (h : (itrOf tys bd l).isSome = true) : fnOf tys bd l = false := by
  obtain ⟨-, d, t, env, hd, hu⟩ := itrOf_ty h
  simp only [fnOf, hd, hu]

/-- A local that has no iterator shape by contradiction. -/
theorem itrOf_none (h : (itrOf tys bd l).isSome = true → False) : itrOf tys bd l = none := by
  cases e : itrOf tys bd l with
  | none => rfl
  | some _ => exact (h (by simp [e])).elim

theorem itrOf_of_kind (h : kindOf tys bd l = some k) : itrOf tys bd l = none :=
  itrOf_none fun e => by rw [kindOf_of_itr e] at h; cases h

theorem itrOf_of_vec (h : vecOf tys bd l = some k) : itrOf tys bd l = none :=
  itrOf_none fun e => by rw [vecOf_of_itr e] at h; cases h

theorem itrOf_of_own (h : ownOf tys bd l = some k) : itrOf tys bd l = none :=
  itrOf_none fun e => by rw [ownOf_of_itr e] at h; cases h

theorem itrOf_of_ref (h : refKindOf tys bd l = some k) : itrOf tys bd l = none :=
  itrOf_none fun e => by rw [refKindOf_of_itr e] at h; cases h

theorem itrOf_of_vref (h : vrefOf tys bd l = some k) : itrOf tys bd l = none :=
  itrOf_none fun e => by rw [vrefOf_of_itr e] at h; cases h

theorem itrOf_of_fn (h : fnOf tys bd l = true) : itrOf tys bd l = none :=
  itrOf_none fun e => by rw [fnOf_of_itr e] at h; cases h

theorem itrOf_of_kont (h : kontOf tys bd l = true) : itrOf tys bd l = none :=
  itrOf_none fun e => by rw [kontOf_of_itr e] at h; cases h

theorem itrOf_of_scp (h : scpOf tys bd l = true) : itrOf tys bd l = none :=
  itrOf_none fun e => by rw [scpOf_of_itr e] at h; cases h

theorem itrOf_of_tsk (h : tskOf tys bd l = true) : itrOf tys bd l = none :=
  itrOf_none fun e => by rw [tskOf_of_itr e] at h; cases h

/-! ## Slice reference locals (stage C2) -/

/-- The type of a slice reference local. -/
theorem srefOf_ty (h : (srefOf tys bd l).isSome = true) :
    ∃ d t env u env', bd.locals[l]? = some d ∧ STy.unfold tys 64 (.mk d.ty []) = some (.Ref t, env) ∧
      STy.unfold tys 64 (.mk t env) = some (.Slice u, env') := by
  unfold srefOf at h
  split at h
  · rename_i d hd
    split at h
    · rename_i t env hu
      split at h
      · rename_i u env' hu'
        exact ⟨d, t, env, u, env', hd, hu, hu'⟩
      · cases h
    · cases h
  · cases h

theorem vtyOf_of_unfold_ref {s : STy} {t : TyId} {env : List STy} (n : Nat)
    (h : STy.unfold tys 64 s = some (.Ref t, env)) : vtyOf tys n s = none := by
  cases n with
  | zero => rfl
  | succ n => simp only [vtyOf, h]

theorem vtyOf_of_unfold_slice {s : STy} {t : TyId} {env : List STy} (n : Nat)
    (h : STy.unfold tys 64 s = some (.Slice t, env)) : vtyOf tys n s = none := by
  cases n with
  | zero => rfl
  | succ n => simp only [vtyOf, h]

theorem vtyOf_of_sref (h : (srefOf tys bd l).isSome = true) :
    ∀ d, bd.locals[l]? = some d → vtyOf tys 16 (.mk d.ty []) = none := by
  intro d hd
  obtain ⟨d', t, env, u, env', hd', hu, -⟩ := srefOf_ty h
  rw [hd] at hd'; cases hd'
  exact vtyOf_of_unfold_ref 16 hu

theorem kindOf_of_sref (h : (srefOf tys bd l).isSome = true) : kindOf tys bd l = none := by
  unfold kindOf
  cases hd : bd.locals[l]? with
  | none => rfl
  | some d => simp only [vtyOf_of_sref h d hd]

theorem vecOf_of_sref (h : (srefOf tys bd l).isSome = true) : vecOf tys bd l = none := by
  unfold vecOf
  cases hd : bd.locals[l]? with
  | none => rfl
  | some d => simp only [vtyOf_of_sref h d hd]

theorem ownOf_of_sref (h : (srefOf tys bd l).isSome = true) : ownOf tys bd l = none := by
  unfold ownOf
  cases hd : bd.locals[l]? with
  | none => rfl
  | some d => simp only [vtyOf_of_sref h d hd]

theorem kontOf_of_sref (h : (srefOf tys bd l).isSome = true) : kontOf tys bd l = false :=
  kontOf_false fun d hd => by simp [vtyOf_of_sref h d hd]

theorem scpOf_of_sref (h : (srefOf tys bd l).isSome = true) : scpOf tys bd l = false :=
  scpOf_false fun d hd => by simp [vtyOf_of_sref h d hd]

theorem tskOf_of_sref (h : (srefOf tys bd l).isSome = true) : tskOf tys bd l = false :=
  tskOf_false fun d _ hd => by simp [vtyOf_of_sref h d hd]

theorem refKindOf_of_sref (h : (srefOf tys bd l).isSome = true) : refKindOf tys bd l = none := by
  obtain ⟨d, t, env, u, env', hd, hu, hu'⟩ := srefOf_ty h
  simp only [refKindOf, hd, hu, vtyOf_of_unfold_slice 16 hu']

theorem vrefOf_of_sref (h : (srefOf tys bd l).isSome = true) : vrefOf tys bd l = none := by
  obtain ⟨d, t, env, u, env', hd, hu, hu'⟩ := srefOf_ty h
  simp only [vrefOf, hd, hu, vtyOf_of_unfold_slice 16 hu']

theorem fnOf_of_sref (h : (srefOf tys bd l).isSome = true) : fnOf tys bd l = false := by
  obtain ⟨d, t, env, u, env', hd, hu, -⟩ := srefOf_ty h
  simp only [fnOf, hd, hu]

theorem itrOf_of_sref (h : (srefOf tys bd l).isSome = true) : itrOf tys bd l = none := by
  obtain ⟨d, t, env, u, env', hd, hu, -⟩ := srefOf_ty h
  simp only [itrOf, hd, hu]

/-- A local that has no slice reference shape by contradiction. -/
theorem srefOf_none (h : (srefOf tys bd l).isSome = true → False) : srefOf tys bd l = none := by
  cases e : srefOf tys bd l with
  | none => rfl
  | some _ => exact (h (by simp [e])).elim

theorem srefOf_of_kind (h : kindOf tys bd l = some k) : srefOf tys bd l = none :=
  srefOf_none fun e => by rw [kindOf_of_sref e] at h; cases h

theorem srefOf_of_kont (h : kontOf tys bd l = true) : srefOf tys bd l = none :=
  srefOf_none fun e => by rw [kontOf_of_sref e] at h; cases h

theorem srefOf_of_scp (h : scpOf tys bd l = true) : srefOf tys bd l = none :=
  srefOf_none fun e => by rw [scpOf_of_sref e] at h; cases h

theorem srefOf_of_ref (h : refKindOf tys bd l = some k) : srefOf tys bd l = none :=
  srefOf_none fun e => by rw [refKindOf_of_sref e] at h; cases h

theorem srefOf_of_vref (h : vrefOf tys bd l = some k) : srefOf tys bd l = none :=
  srefOf_none fun e => by rw [vrefOf_of_sref e] at h; cases h

theorem srefOf_of_vec (h : vecOf tys bd l = some k) : srefOf tys bd l = none :=
  srefOf_none fun e => by rw [vecOf_of_sref e] at h; cases h

theorem srefOf_of_itr (h : (itrOf tys bd l).isSome = true) : srefOf tys bd l = none :=
  srefOf_none fun e => by rw [itrOf_of_sref e] at h; cases h

theorem srefOf_of_fn (h : fnOf tys bd l = true) : srefOf tys bd l = none :=
  srefOf_none fun e => by rw [fnOf_of_sref e] at h; cases h

theorem srefOf_of_own (h : ownOf tys bd l = some k) : srefOf tys bd l = none :=
  srefOf_none fun e => by rw [ownOf_of_sref e] at h; cases h

theorem srefOf_of_tsk (h : tskOf tys bd l = true) : srefOf tys bd l = none :=
  srefOf_none fun e => by rw [tskOf_of_sref e] at h; cases h

end Weft.Safety
