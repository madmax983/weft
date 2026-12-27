/-
The shapes of values (Track M, stages M5 and E1).

`VTy` is the shape of a value of the fragment, and `vtyOf` is the shape of a type. The
machine keeps the shape of the elements of a `Vec` as a ghost tag (stage E1): `Vec.new`
writes it, and no step reads it. So the proof knows the shape of the elements of a buffer,
also of an empty one. The names are in `Weft.Safety`, because the proof has their theory.
-/
import Weft.IR.Typed

namespace Weft.Safety

open Weft.IR

/-- The shape of a value of the fragment. -/
inductive VTy where
  | int
  | bool
  | unit
  /-- A `String`. -/
  | str
  /-- A `Duration`. -/
  | dur
  | tuple (ks : List VTy)
  | strct (a : AdtId) (ks : List VTy)
  | enm (a : AdtId) (vs : List (List VTy))
  /-- A `Vec` with elements of shape `k` (M6 part 4). The value is the address of a
  heap buffer and a tag. `ValOk` compares the tag and does not read the heap (see `bufs`). -/
  | vec (k : VTy)
  /-- A struct of a linear type with fields of shapes `ks` (M8). The value has a linear
  id, or no id: the argument of an `on abort` function is the struct with no id (U5f).
  A copy of it is not in the fragment (the shape is not flat). -/
  | lin (a : AdtId) (ks : List VTy)
  /-- A capability of effect `e` (M9): the value `.cap e id` names a handler instance.
  It is data. -/
  | cap (e : EffectId)
  /-- A continuation (M9): the value `.kont k` names continuation record `k`. It is
  not data (`noVec` is false): only the `Kont` local of a clause holds it, and no
  statement reads or writes it. -/
  | kont
  /-- A scope (M10 part 2, part 3): the value `.scope sid` names scope record `sid`. It
  is data: a drop of it does nothing. -/
  | scp
  /-- A task handle with a result of shape `k` (M10 part 2, part 3): the value `.task t`
  names task `t`. It is not data (`noVec` is false): a drop of it adds `t` to
  `droppedTasks`, and only `spawn` writes it and `join` moves it. -/
  | tsk (k : VTy)
  /-- The iterator of a range `a..b` of integers (stage O6): the value `.iter (.range a b)`.
  It is data. An iterator over the elements of a `Vec` does not have this shape. -/
  | rng
  deriving Repr, Inhabited

mutual
def VTy.eqb : VTy → VTy → Bool
  | .int, .int | .bool, .bool | .unit, .unit | .str, .str | .dur, .dur => true
  | .tuple ks, .tuple ks' => eqbs ks ks'
  | .strct a ks, .strct a' ks' => a == a' && eqbs ks ks'
  | .enm a kss, .enm a' kss' => a == a' && eqbss kss kss'
  | .vec k, .vec k' => k.eqb k'
  | .lin a ks, .lin a' ks' => a == a' && eqbs ks ks'
  | .cap e, .cap e' => e == e'
  | .kont, .kont => true
  | .scp, .scp => true
  | .tsk k, .tsk k' => k.eqb k'
  | .rng, .rng => true
  | _, _ => false
def eqbs : List VTy → List VTy → Bool
  | [], [] => true
  | k :: ks, k' :: ks' => k.eqb k' && eqbs ks ks'
  | _, _ => false
def eqbss : List (List VTy) → List (List VTy) → Bool
  | [], [] => true
  | ks :: kss, ks' :: kss' => eqbs ks ks' && eqbss kss kss'
  | _, _ => false
end

theorem VTy.eqb_eq : ∀ a b : VTy, a.eqb b = true → a = b := by
  intro a b h
  induction a, b using VTy.eqb.induct (motive_3 := fun ks ks' => eqbs ks ks' = true → ks = ks')
    (motive_2 := fun ks ks' => eqbss ks ks' = true → ks = ks') <;>
    simp_all [VTy.eqb, eqbs, eqbss]

mutual
theorem VTy.eqb_refl : ∀ a : VTy, a.eqb a = true
  | .int | .bool | .unit | .str | .dur => rfl
  | .tuple ks => by simp only [VTy.eqb]; exact eqbs_refl ks
  | .strct a ks => by simp only [VTy.eqb, beq_self_eq_true, Bool.true_and]; exact eqbs_refl ks
  | .enm a kss => by simp only [VTy.eqb, beq_self_eq_true, Bool.true_and]; exact eqbss_refl kss
  | .vec k => by simp only [VTy.eqb]; exact VTy.eqb_refl k
  | .lin a ks => by simp only [VTy.eqb, beq_self_eq_true, Bool.true_and]; exact eqbs_refl ks
  | .cap e => by simp [VTy.eqb]
  | .kont => rfl
  | .scp => rfl
  | .rng => rfl
  | .tsk k => by simp only [VTy.eqb]; exact VTy.eqb_refl k
theorem eqbs_refl : ∀ ks : List VTy, eqbs ks ks = true
  | [] => rfl
  | k :: ks => by simp only [eqbs, VTy.eqb_refl k, eqbs_refl ks, Bool.and_self]
theorem eqbss_refl : ∀ kss : List (List VTy), eqbss kss kss = true
  | [] => rfl
  | ks :: kss => by simp only [eqbss, eqbs_refl ks, eqbss_refl kss, Bool.and_self]
end

instance : DecidableEq VTy := fun a b =>
  if h : a.eqb b then isTrue (VTy.eqb_eq a b h) else isFalse (by
    intro e; subst e; exact h (VTy.eqb_refl a))

section
variable (tys : Tys)

/-- The shape of the values of type `s` (`fuel` bounds the depth). A struct with a
linear record or a place field, a generic parameter and the other types have no
shape. -/
def vtyOf : Nat → STy → Option VTy
  | 0, _ => none
  | n + 1, s =>
    match STy.unfold tys 64 s with
    | some (.Int _, _) => some .int
    | some (.Bool, _) => some .bool
    | some (.Cap e, _) => some (.cap e)
    | some (.Cont _ _, _) => some .kont
    | some (.Scope, _) => some .scp
    | some (.Unit, _) => some .unit
    -- The iterator of a range of integers (stage O6).
    | some (.Iter t, env) =>
      match vtyOf n (.mk t env) with
      | some .int => some .rng
      | _ => none
    | some (.Tuple ts, env) => (ts.toList.mapM fun t => vtyOf n (.mk t env)).map .tuple
    | some (.Adt a args, env) =>
      match tys.adts[a]? with
      | some d =>
        let argEnv := args.toList.map fun x => STy.mk x env
        match d.kind with
        | .Struct fs =>
          if fs.any (·.place) then none
          else (fs.toList.mapM fun fd => vtyOf n (.mk fd.ty argEnv)).map
            (if d.linear then .lin a else .strct a)
        | .Enum vs =>
          if d.linear then none else
          (vs.toList.mapM fun (vd : VariantDecl) => vd.fields.toList.mapM fun t => vtyOf n (.mk t argEnv)).map
            (.enm a)
        | .Extern .. =>
          -- A task handle is linear (it must be joined or detached), but its shape is
          -- `tsk` (M10 part 3, step 3d.4).
          if d.lang == some .Task then
            match argEnv with
            | [e] => (vtyOf n e).map .tsk
            | _ => none
          else if d.linear then none else
          if d.lang == some .String then some .str
          else if d.lang == some .Duration then some .dur
          else if d.lang == some .Vec then
            match argEnv with
            | [e] => (vtyOf n e).map .vec
            | _ => none
          else none
      | none => none
    | _ => none
end

/-- The ghost tag of a new `Vec` for local `l` (stage E1): the shape of the elements, if the
type of `l` is a `Vec` with a shape. -/
def tagOf (tys : Tys) (bd : Body) (l : LocalId) : Option VTy :=
  match bd.locals[l]? with
  | some d =>
    match vtyOf tys 16 (.mk d.ty []) with
    | some (.vec k) => some k
    | _ => none
  | none => none

/-- The shape of the result local of body `bd` (stage SR): the ghost shape of a task that
runs `bd`. -/
def retShape (tys : Tys) (bd : Body) : Option VTy :=
  match bd.locals[bd.ret]? with
  | some d => vtyOf tys 16 (.mk d.ty [])
  | none => none

end Weft.Safety
