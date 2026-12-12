/-
The text of a value (Track M, stage M5): `showVal` of a value of a shape whose
definitions are in the type table has no UB and keeps the state. `print` and string
interpolation (`Concat`) use it.
-/
import Weft.Safety.VTy

namespace Weft.Safety

open Weft.Sem Weft.IR

mutual
/-- Each struct and enum of shape `k` is a definition of table `tys`. -/
def VTy.adtsIn (tys : Tys) : VTy → Bool
  | .tuple ks => adtsInL tys ks
  | .strct a ks => (tys.adts[a]?).isSome && adtsInL tys ks
  | .enm a kss => (tys.adts[a]?).isSome && adtsInLL tys kss
  -- The text of a `Vec` reads its buffer: not in the fragment.
  | .vec _ => false
  -- A linear struct is not shown (its shape is not flat).
  | .lin _ _ => false
  | _ => true
def adtsInL (tys : Tys) : List VTy → Bool
  | [] => true
  | k :: ks => k.adtsIn tys && adtsInL tys ks
def adtsInLL (tys : Tys) : List (List VTy) → Bool
  | [] => true
  | ks :: kss => adtsInL tys ks && adtsInLL tys kss
end

/-- A loop that keeps the state and goes on at each element keeps the state. -/
theorem safe_forIn_keep {α β} (xs : List α) (b : β) (F : α → β → M (ForInStep β))
    (s : State) (hF : ∀ x ∈ xs, ∀ b, Safe (F x b) s fun r s' => s' = s ∧ ∃ b', r = .yield b') :
    Safe (forIn xs b F) s fun _ s' => s' = s := by
  induction xs generalizing b with
  | nil => exact safe_pure _ _ _ rfl
  | cons x xs ih =>
    rw [List.forIn_cons]
    refine safe_bind _ _ s _ _ (hF x (List.mem_cons_self ..) b) ?_
    rintro r s1 ⟨rfl, b', rfl⟩
    exact ih b' fun y hy => hF y (List.mem_cons_of_mem _ hy)

/-- A map that keeps the state at each element keeps the state. -/
theorem safe_mapM_keep {α β} (xs : List α) (g : α → M β) (s : State)
    (hg : ∀ x ∈ xs, Safe (g x) s fun _ s' => s' = s) :
    Safe (xs.mapM g) s fun _ s' => s' = s := by
  induction xs with
  | nil => exact safe_pure _ _ _ rfl
  | cons x xs ih =>
    rw [List.mapM_cons]
    refine safe_bind _ _ s _ _ (hg x (List.mem_cons_self ..)) ?_
    rintro y s1 rfl
    refine safe_bind _ _ s1 _ _ (ih fun z hz => hg z (List.mem_cons_of_mem _ hz)) ?_
    rintro ys s2 rfl
    exact safe_pure _ _ _ rfl

theorem valOks_mem {tys : Tys} : ∀ {ks : List VTy} {vs : List Val}, ValOks ks vs → adtsInL tys ks = true →
    ∀ x ∈ vs, ∃ k, ValOk k x ∧ k.adtsIn tys = true
  | [], [], _, _, x, hx => by cases hx
  | k :: ks, v :: vs, h, ha, x, hx => by
    simp only [adtsInL, Bool.and_eq_true] at ha
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨k, h.1, ha.1⟩
    · exact valOks_mem h.2 ha.2 x hx
  | [], _ :: _, h, _, _, _ => h.elim
  | _ :: _, [], h, _, _, _ => h.elim

theorem variantOk_mem {tys : Tys} : ∀ {kss : List (List VTy)} {j : Nat} {vs : List Val},
    VariantOk kss j vs → adtsInLL tys kss = true →
    ∀ x ∈ vs, ∃ k, ValOk k x ∧ k.adtsIn tys = true
  | [], _, _, h, _ => h.elim
  | ks :: kss, 0, vs, h, ha => by
    simp only [adtsInLL, Bool.and_eq_true] at ha
    exact valOks_mem h ha.1
  | ks :: kss, j + 1, vs, h, ha => by
    simp only [adtsInLL, Bool.and_eq_true] at ha
    exact variantOk_mem (kss := kss) (j := j) h ha.2

/-- The text of a value of a shape whose definitions are in the table: no UB, and
the state stays. -/
theorem showVal_safe (env : Env) : ∀ (fuel : Nat) (k : VTy) (v : Val) (top : Bool) (d : Nat)
    (s : State), ValOk k v → k.adtsIn env.tys = true →
    Safe (showVal.go fuel env v top d) s fun _ s' => s' = s := by
  intro fuel
  induction fuel with
  | zero => intro k v top d s _ _; exact trivial
  | succ n ih =>
    intro k v top d s hv ha
    unfold showVal.go
    split
    · exact safe_pure _ _ _ rfl
    · have hmap : ∀ (vs : List Val), (∀ x ∈ vs, ∃ k, ValOk k x ∧ k.adtsIn env.tys = true) →
          ∀ (top : Bool) (d : Nat),
          Safe (vs.mapM fun x => showVal.go n env x top d) s fun _ s' => s' = s := by
        intro vs hvs top d
        refine safe_mapM_keep _ _ s fun x hx => ?_
        obtain ⟨k', hk', ha'⟩ := hvs x hx
        exact ih k' x top d s hk' ha'
      cases k <;> cases v <;> (try exact hv.elim) <;> (try exact safe_pure _ _ _ rfl)
      · -- tuple
        rename_i ks vs
        refine safe_bind _ _ s _ _ (hmap vs (valOks_mem hv ha) false (d + 1)) ?_
        rintro _ s1 rfl
        exact safe_pure _ _ _ rfl
      · -- struct
        rename_i a ks a' vs l
        obtain ⟨rfl, rfl, hvs⟩ := hv
        simp only [VTy.adtsIn, Bool.and_eq_true, Option.isSome_iff_exists] at ha
        obtain ⟨⟨dd, hd⟩, hks⟩ := ha
        simp only [hd]
        split
        · exact safe_pure _ _ _ rfl
        · refine safe_bind _ _ s _ _ (safe_forIn_keep _ _ _ s ?_) ?_
          · rintro ⟨x, i⟩ hx b
            have hx' : x ∈ vs := (List.mem_zipIdx hx).2.2 ▸ List.getElem_mem _
            obtain ⟨k', hk', ha'⟩ := valOks_mem hvs hks x hx'
            refine safe_bind _ _ s _ _ (ih k' x false (d + 1) s hk' ha') ?_
            rintro _ s1 rfl
            exact safe_pure _ _ _ ⟨rfl, _, rfl⟩
          · rintro _ s1 rfl
            exact safe_pure _ _ _ rfl
      · -- enum
        rename_i a kss a' j vs
        obtain ⟨rfl, hvs⟩ := hv
        simp only [VTy.adtsIn, Bool.and_eq_true, Option.isSome_iff_exists] at ha
        obtain ⟨⟨dd, hd⟩, hks⟩ := ha
        simp only [hd]
        split
        · exact safe_pure _ _ _ rfl
        · refine safe_bind _ _ s _ _ (hmap vs (variantOk_mem hvs hks) false (d + 1)) ?_
          rintro _ s1 rfl
          exact safe_pure _ _ _ rfl
      · -- vec: not in the fragment
        simp [VTy.adtsIn] at ha
      · -- linear struct: not shown
        simp [VTy.adtsIn] at ha

end Weft.Safety
