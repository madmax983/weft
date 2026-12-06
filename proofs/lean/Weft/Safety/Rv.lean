/-
The rvalues of the scalar fragment (Track M, stage M5).

`rvKind` gives the kind of an rvalue whose operands are copies of whole scalar
locals with a value, or integer and bool constants. `rvKind_safe` shows that such an
rvalue has no UB, keeps the state and gives a value of its kind.
-/
import Weft.Safety.Inv

namespace Weft.Safety

open Weft.Sem Weft.IR

/-- An arithmetic operator: it gives an integer. The other operators give a bool. -/
def _root_.Weft.IR.BinOp.arith : BinOp → Bool
  | .Add | .Sub | .Mul | .Div | .Rem => true
  | _ => false

/-- The kind of an operand of the fragment in init state `i`. -/
def opKind (tys : Tys) (bd : Body) (i : Cells) : Operand → Option VTy
  | .Copy p => if p.proj.isEmpty && i.has p.local then kindOf tys bd p.local else none
  | .Const (.Int _ _) => some .int
  | .Const (.Bool _) => some .bool
  | .Const .Unit => some .unit
  | _ => none

/-- The kind of the value of operator `op` on two values of kind `kx`: an
arithmetic operator on integers gives an integer, a comparison of two integers or
two bools gives a bool. -/
def binKind (op : BinOp) (kx : VTy) : Option VTy :=
  if op.arith then (if kx = .int then some .int else none)
  else (if kx = .int ∨ kx = .bool then some .bool else none)

/-- The kind of an rvalue of the fragment in init state `i`. -/
def rvKind (tys : Tys) (bd : Body) (i : Cells) : Rvalue → Option VTy
  | .Use o => opKind tys bd i o
  | .Unary .Neg _ o => if opKind tys bd i o = some .int then some .int else none
  | .Unary .Not _ o => if opKind tys bd i o = some .bool then some .bool else none
  | .Binary op _ x y =>
    match opKind tys bd i x, opKind tys bd i y with
    | some kx, some ky => if kx = ky then binKind op kx else none
    | _, _ => none
  | _ => none

theorem opKind_safe {tys : Tys} {bd : Body} {s : State} {f : Frame} {c i : Cells}
    (hinv : FrameInv tys bd s f c i) (o : Operand) (k : VTy)
    (h : opKind tys bd i o = some k) :
    Safe (readOperand o) s fun v s' => s' = s ∧ ValOk k v := by
  match o, h with
  | .Copy ⟨l, proj⟩, h =>
    simp only [opKind] at h
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true] at hc
      obtain ⟨hp, hi⟩ := hc
      have hp' : proj = #[] := by simpa using hp
      subst hp'
      obtain ⟨a, v, k', ha, hv, hk', hvk⟩ := hinv.init l hi
      rw [h] at hk'
      cases hk'
      unfold Safe
      rw [run_readOperand_copy s f l a v hinv.top (plain_of_inv hinv ha) hv]
      exact ⟨rfl, hvk⟩
    · cases h
  | .Const (.Int _ _), h => cases h; exact ⟨rfl, trivial⟩
  | .Const (.Bool _), h => cases h; exact ⟨rfl, trivial⟩
  | .Move _, h => cases h
  | .Const .Unit, h => cases h; exact ⟨rfl, trivial⟩
  | .Const (.Str _), h => cases h
  | .Const (.Duration _), h => cases h
  | .Const (.Fn _ _), h => cases h

/-- An operator on two values of kind `k`: no UB, and a value of the kind that
`rvKind` gives. -/
theorem binary_kind (op : BinOp) (t : Option IntTy) (kx : VTy) (a b : Val) (s : State)
    (ha : ValOk kx a) (hb : ValOk kx b) (k : VTy)
    (hk : binKind op kx = some k) :
    Safe (binary op t a b) s fun v s' => s' = s ∧ ValOk k v := by
  unfold binKind at hk
  have ck : ∀ i, Safe (checkInt t i) s fun v s' => s' = s ∧ ValOk .int v := fun i =>
    safe_mono _ s _ _ (checkInt_safe t i s) fun _ _ ⟨h1, h2⟩ => ⟨h1, by rw [h2]; trivial⟩
  by_cases hkb : kx = .bool
  · subst hkb
    obtain ⟨x, rfl⟩ := valOk_bool.mp ha
    obtain ⟨y, rfl⟩ := valOk_bool.mp hb
    cases op <;> simp [BinOp.arith] at hk <;> subst hk
    all_goals first
      | exact (safe_congr _ (pure _) s _ rfl).mpr (safe_pure _ s _ ⟨rfl, trivial⟩)
      | exact trivial
  by_cases hki : kx = .int
  · subst hki
    obtain ⟨x, rfl⟩ := valOk_int.mp ha
    obtain ⟨y, rfl⟩ := valOk_int.mp hb
    cases op <;> simp [BinOp.arith] at hk <;> subst hk
    all_goals first
      | exact (safe_congr _ (checkInt t _) s _ rfl).mpr (ck _)
      | exact (safe_congr _ (pure _) s _ rfl).mpr (safe_pure _ s _ ⟨rfl, trivial⟩)
      | skip
    · refine (safe_congr _ (if y == 0 then fault "division by zero" else checkInt t (x.tdiv y))
        s _ rfl).mpr ?_
      split
      · exact safe_fault _ _ _
      · exact ck _
    · refine (safe_congr _ (if y == 0 then fault "division by zero" else checkInt t (x.tmod y))
        s _ rfl).mpr ?_
      split
      · exact safe_fault _ _ _
      · exact ck _
  · split at hk <;> simp_all

/-- An rvalue of the fragment has no UB, keeps the state and gives a value of its
kind. -/
theorem rvKind_safe (env : Env) {tys : Tys} {bd : Body} {s : State} {f : Frame}
    {c i : Cells} (hinv : FrameInv tys bd s f c i) (rv : Rvalue) (k : VTy)
    (h : rvKind tys bd i rv = some k) :
    Safe (evalRvalue env rv) s fun v s' => s' = s ∧ ValOk k v := by
  match rv, h with
  | .Use o, h => exact opKind_safe hinv o k h
  | .Binary op t x y, h =>
    simp only [rvKind] at h
    split at h
    · rename_i kx ky hx hy
      split at h
      · rename_i he
        have he' : kx = ky := by simpa using he
        subst he'
        refine (safe_congr _ (readOperand x >>= fun a => readOperand y >>= fun b =>
          binary op t a b) s _ rfl).mpr ?_
        refine safe_bind _ _ s _ _ (opKind_safe hinv x kx hx) ?_
        rintro a s1 ⟨hs1, ha⟩
        rw [hs1]
        refine safe_bind _ _ s _ _ (opKind_safe hinv y kx hy) ?_
        rintro b s2 ⟨hs2, hb⟩
        rw [hs2]
        exact binary_kind op t kx a b s ha hb k h
      · cases h
    · cases h
  | .Unary .Neg t o, h =>
    simp only [rvKind] at h
    split at h
    · rename_i ho
      cases h
      have ho' : opKind tys bd i o = some .int := ho
      refine (safe_congr _ (readOperand o >>= fun a => derefVal a >>= fun w =>
        match w with
        | .int x => checkInt t (-x)
        | _ => ub "a negation of a value that is not an integer") s _ rfl).mpr ?_
      refine safe_bind _ _ s _ _ (opKind_safe hinv o .int ho') ?_
      rintro a s1 ⟨hs1, ha⟩
      rw [hs1]
      obtain ⟨x, rfl⟩ := valOk_int.mp ha
      refine (safe_congr _ (checkInt t (-x)) s _ rfl).mpr ?_
      exact safe_mono _ s _ _ (checkInt_safe t (-x) s) fun _ _ ⟨h1, h2⟩ =>
        ⟨h1, by rw [h2]; trivial⟩
    · cases h
  | .Unary .Not t o, h =>
    simp only [rvKind] at h
    split at h
    · rename_i ho
      cases h
      have ho' : opKind tys bd i o = some .bool := ho
      refine (safe_congr _ (readOperand o >>= fun a => derefVal a >>= fun w =>
        match w with
        | .bool b => (pure (.bool !b) : M Val)
        | _ => ub "a `not` of a value that is not a bool") s _ rfl).mpr ?_
      refine safe_bind _ _ s _ _ (opKind_safe hinv o .bool ho') ?_
      rintro a s1 ⟨hs1, ha⟩
      rw [hs1]
      obtain ⟨x, rfl⟩ := valOk_bool.mp ha
      exact ⟨rfl, trivial⟩
    · cases h
  | .Ref _, h => cases h
  | .Aggregate _ _, h => cases h
  | .Iter _, h => cases h
  | .Len _, h => cases h
  | .Discriminant _, h => cases h
  | .ClosureIs _ _, h => cases h
  | .Concat _, h => cases h

end Weft.Safety
