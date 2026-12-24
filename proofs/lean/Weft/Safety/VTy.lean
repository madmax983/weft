/-
The value types of the fragment (Track M, stage M5).

`VTy` is the shape of a value that the fragment holds in a cell: an integer, a bool,
the unit, a tuple, a struct, a linear struct (M8) or an enum, with the shapes of
their parts. `vtyOf` gives the shape of a type of the table (with the types of its
parameters), and `ValOk k v` says that value `v` has shape `k`. A value with a
shape is data (`Data`): `dropVal` frees nothing and keeps the state.
-/
import Weft.Safety.Term
import Weft.IR.Typed

namespace Weft.Safety

open Weft.Sem Weft.IR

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
  heap buffer; `ValOk` does not read the heap (see `bufs`). -/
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

/-- The linear id of a value: the id of a struct with a linear record (M8). -/
def linIdOf : Val → Option Nat
  | .strct _ _ l => l
  | _ => none

mutual
def ValOk : VTy → Val → Prop
  | .int, .int _ => True
  | .bool, .bool _ => True
  | .unit, .unit => True
  | .str, .str _ => True
  | .dur, .dur _ => True
  | .tuple ks, .tuple vs => ValOks ks vs
  | .strct a ks, .strct a' vs l => l = none ∧ a' = a ∧ ValOks ks vs
  | .enm a kss, .enm a' j vs => a' = a ∧ VariantOk kss j vs
  | .vec _, .vec _ => True
  | .lin a ks, .strct a' vs _ => a' = a ∧ ValOks ks vs
  | .cap e, .cap e' _ => e' = e
  | .kont, .kont _ => True
  | .scp, .scope _ => True
  | .tsk _, .task _ => True
  | .rng, .iter (.range _ _) => True
  | _, _ => False
def ValOks : List VTy → List Val → Prop
  | [], [] => True
  | k :: ks, v :: vs => ValOk k v ∧ ValOks ks vs
  | _, _ => False
def VariantOk : List (List VTy) → Nat → List Val → Prop
  | [], _, _ => False
  | ks :: _, 0, vs => ValOks ks vs
  | _ :: kss, j + 1, vs => VariantOk kss j vs
end

/-- The values of the shape of a range iterator (stage O6). -/
theorem valOk_rng {v : Val} : ValOk .rng v ↔ ∃ a b, v = .iter (.range a b) := by
  constructor
  · intro h
    cases v with
    | iter s => cases s with
      | range a b => exact ⟨a, b, rfl⟩
      | elems _ _ _ => exact h.elim
    | _ => exact h.elim
  · rintro ⟨a, b, rfl⟩; trivial

mutual
def VTy.depth : VTy → Nat
  | .tuple ks | .strct _ ks | .lin _ ks => depths ks + 1
  | .enm _ kss => depthss kss + 1
  | .vec k | .tsk k => k.depth + 1
  | _ => 0
def depths : List VTy → Nat
  | [] => 0
  | k :: ks => max k.depth (depths ks)
def depthss : List (List VTy) → Nat
  | [] => 0
  | ks :: kss => max (depths ks) (depthss kss)
end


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

/-- Data: a scalar, a reference, no value, a function value that owns no cell (M7), a
continuation (M9: its frames are in the table of continuations, not in the heap), or a
tuple, a struct (with a linear id or not, M8) or an enum of data, to depth `n`.
`dropVal` of a linear struct frees nothing: the linear table is not the heap. -/
def Data : Nat → Val → Prop
  | _, .int _ | _, .bool _ | _, .unit | _, .str _ | _, .dur _ | _, .moved | _, .ref _
  | _, .fnItem _ | _, .closure _ _ [] _ | _, .cap _ _ | _, .kont _ | _, .scope _
  | _, .iter (.range _ _) => True
  | n + 1, .tuple vs | n + 1, .strct _ vs _ | n + 1, .enm _ _ vs => ∀ x ∈ vs, Data n x
  | _, _ => False

@[simp] theorem data_iter (n : Nat) (x : IterSt) :
    Data n (.iter x) ↔ ∃ a b, x = .range a b := by
  cases n <;> cases x <;> simp [Data]

/-- A closure value is data when it owns no cell (its kept cells stay, M7 part 2). -/
@[simp] theorem data_closure (n : Nat) (c : ClosureId) (cs os : List Addr) (h : HEnv) :
    Data n (.closure c cs os h) ↔ os = [] := by
  cases n <;> cases os <;> simp [Data]

theorem run_forIn_noop {α β} (s : State) (xs : List α) (acc : β)
    (F : α → β → M (ForInStep β))
    (hF : ∀ x ∈ xs, ∀ b, StateT.run (ExceptT.run (F x b)) s = (.ok (.yield b), s)) :
    StateT.run (ExceptT.run (forIn xs acc F)) s = (.ok acc, s) := by
  induction xs generalizing acc with
  | nil => rfl
  | cons l xs ih =>
    simp only [List.forIn_cons, run_bind, hF l (List.mem_cons_self ..)]
    exact ih _ (fun l hl => hF l (List.mem_cons_of_mem _ hl))

theorem run_dropVal_data : ∀ (n fuel : Nat) (v : Val) (s : State), Data n v → n < fuel →
    StateT.run (ExceptT.run (dropVal.go fuel v)) s = (.ok (), s) := by
  intro n
  induction n with
  | zero =>
    intro fuel v s hv hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    cases v <;> simp_all [Data] <;> rfl
  | succ n ih =>
    intro fuel v s hv hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have go : ∀ vs : List Val, (∀ x ∈ vs, Data n x) →
        StateT.run (ExceptT.run (forIn vs () fun x _ => do
          dropVal.go f x; pure (ForInStep.yield ()) : M Unit)) s = (.ok (), s) := by
      intro vs h
      refine run_forIn_noop s vs () _ ?_
      intro x hx b
      simp only [run_bind, ih f x s (h x hx) (by omega)]
      rfl
    cases v with
    | tuple vs => simp only [dropVal.go, run_bind, go vs hv]; rfl
    | strct a vs l => simp only [dropVal.go, run_bind, go vs hv]; rfl
    | enm a k vs => simp only [dropVal.go, run_bind, go vs hv]; rfl
    | _ => first | rfl | simp [Data] at hv

theorem data_mono : ∀ (n m : Nat) (v : Val), Data n v → n ≤ m → Data m v := by
  intro n
  induction n with
  | zero => intro m v h _; cases v <;> simp_all [Data]
  | succ n ih =>
    intro m v h hm
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    cases v with
    | tuple vs => exact fun x hx => ih m x (h x hx) (by omega)
    | strct a vs l => exact fun x hx => ih m x (h x hx) (by omega)
    | enm a k vs => exact fun x hx => ih m x (h x hx) (by omega)
    | _ => simp_all [Data]

mutual
/-- A shape with no `Vec` in it: its values are data (`Data`). -/
def VTy.noVec : VTy → Bool
  | .tuple ks | .strct _ ks => noVecs ks
  | .enm _ kss => noVecss kss
  | .vec _ | .lin _ _ | .kont | .tsk _ | .scp => false
  | _ => true
def noVecs : List VTy → Bool
  | [] => true
  | k :: ks => k.noVec && noVecs ks
def noVecss : List (List VTy) → Bool
  | [] => true
  | ks :: kss => noVecs ks && noVecss kss
end

mutual
theorem data_of_valOk : ∀ (k : VTy) (v : Val), k.noVec = true → ValOk k v → Data k.depth v
  | .int, v, _, h | .bool, v, _, h | .unit, v, _, h | .str, v, _, h | .dur, v, _, h
  | .cap _, v, _, h => by
    cases v <;> first | exact h.elim | simp [Data]
  | .rng, v, _, h => by obtain ⟨_, _, rfl⟩ := valOk_rng.mp h; simp
  | .kont, _, hn, _ | .tsk _, _, hn, _ | .scp, _, hn, _ => by simp [VTy.noVec] at hn
  | .tuple ks, v, hn, h => by
    cases v <;> try exact h.elim
    rename_i vs
    exact fun x hx => data_of_valOks ks vs hn h x hx
  | .strct a ks, v, hn, h => by
    cases v <;> try exact h.elim
    rename_i a' vs l
    obtain ⟨rfl, -, h⟩ := h
    exact fun x hx => data_of_valOks ks vs hn h x hx
  | .enm a kss, v, hn, h => by
    cases v <;> try exact h.elim
    rename_i a' j vs
    exact fun x hx => data_of_variantOk kss j vs hn h.2 x hx
  | .vec _, _, hn, _ | .lin _ _, _, hn, _ => by simp [VTy.noVec] at hn
theorem data_of_valOks : ∀ (ks : List VTy) (vs : List Val), noVecs ks = true → ValOks ks vs →
    ∀ x ∈ vs, Data (depths ks) x
  | [], [], _, _, x, hx => by cases hx
  | k :: ks, v :: vs, hn, h, x, hx => by
    simp only [noVecs, Bool.and_eq_true] at hn
    rcases List.mem_cons.mp hx with rfl | hx
    · exact data_mono _ _ _ (data_of_valOk k x hn.1 h.1)
        (by simp only [depths]; exact Nat.le_max_left _ _)
    · exact data_mono _ _ _ (data_of_valOks ks vs hn.2 h.2 x hx)
        (by simp only [depths]; exact Nat.le_max_right _ _)
  | [], _ :: _, _, h, _, _ | _ :: _, [], _, h, _, _ => h.elim
theorem data_of_variantOk : ∀ (kss : List (List VTy)) (j : Nat) (vs : List Val),
    noVecss kss = true → VariantOk kss j vs → ∀ x ∈ vs, Data (depthss kss) x
  | [], _, _, _, h, _, _ => h.elim
  | ks :: kss, 0, vs, hn, h, x, hx => by
    simp only [noVecss, Bool.and_eq_true] at hn
    exact data_mono _ _ _ (data_of_valOks ks vs hn.1 h x hx)
      (by simp only [depthss]; exact Nat.le_max_left _ _)
  | ks :: kss, j + 1, vs, hn, h, x, hx => by
    simp only [noVecss, Bool.and_eq_true] at hn
    exact data_mono _ _ _ (data_of_variantOk kss j vs hn.2 h x hx)
      (by simp only [depthss]; exact Nat.le_max_right _ _)
end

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

/-- The depth of the values in the cells of a frame of the fragment. -/
def flatDepth : Nat := 32

/-- A shape of depth at most `flatDepth` with no `Vec`: its values are data that
`dropVal` keeps. -/
def VTy.flat (k : VTy) : Prop := k.depth ≤ flatDepth ∧ k.noVec = true

instance (k : VTy) : Decidable k.flat := inferInstanceAs (Decidable (_ ∧ _))

/-- The shape of local `l`, if its type has a flat one (`VTy.flat`). -/
def kindOf (tys : Tys) (bd : Body) (l : LocalId) : Option VTy :=
  match bd.locals[l]? with
  | some d =>
    match vtyOf tys 16 (.mk d.ty []) with
    | some k => if k.flat then some k else none
    | none => none
  | none => none

theorem kindOf_depth {tys : Tys} {bd : Body} {l : LocalId} {k : VTy}
    (h : kindOf tys bd l = some k) : k.flat := by
  unfold kindOf at h
  split at h
  · split at h
    · split at h
      · cases h; assumption
      · cases h
    · cases h
  · cases h

/-- The shape of the elements of local `l`, if `l` is a `Vec` with elements of a
flat shape (M6 part 4). -/
def vecOf (tys : Tys) (bd : Body) (l : LocalId) : Option VTy :=
  match bd.locals[l]? with
  | some d =>
    match vtyOf tys 16 (.mk d.ty []) with
    | some (.vec k) => if k.flat then some k else none
    | _ => none
  | none => none

theorem vecOf_flat {tys : Tys} {bd : Body} {l : LocalId} {k : VTy}
    (h : vecOf tys bd l = some k) : k.flat := by
  unfold vecOf at h
  split at h
  · split at h
    · split at h
      · cases h; assumption
      · cases h
    · cases h
  · cases h

/-- A local with a flat shape is not a `Vec`. -/
theorem vecOf_of_kind {tys : Tys} {bd : Body} {l : LocalId} {k : VTy}
    (h : kindOf tys bd l = some k) : vecOf tys bd l = none := by
  unfold kindOf at h
  unfold vecOf
  cases hd : bd.locals[l]? with
  | none => rfl
  | some d =>
    simp only [hd] at h ⊢
    cases hv : vtyOf tys 16 (.mk d.ty []) with
    | none => rfl
    | some k0 =>
      simp only [hv] at h ⊢
      cases k0 with
      | vec e => simp [VTy.flat, VTy.noVec] at h
      | _ => rfl

/-- Local `l` holds a continuation (M9): its type is a continuation type. Only the
`Kont` local of a clause has this type. -/
def kontOf (tys : Tys) (bd : Body) (l : LocalId) : Bool :=
  match bd.locals[l]? with
  | some d =>
    match vtyOf tys 16 (.mk d.ty []) with
    | some .kont => true
    | _ => false
  | none => false

/-- The shape of a continuation local is `kont`. -/
theorem kontOf_eq {tys : Tys} {bd : Body} {l : LocalId} (h : kontOf tys bd l = true) :
    ∃ d, bd.locals[l]? = some d ∧ vtyOf tys 16 (.mk d.ty []) = some .kont := by
  unfold kontOf at h
  cases hd : bd.locals[l]? with
  | none => rw [hd] at h; cases h
  | some d =>
    simp only [hd] at h
    refine ⟨d, rfl, ?_⟩
    cases hv : vtyOf tys 16 (.mk d.ty []) with
    | none => rw [hv] at h; cases h
    | some k => rw [hv] at h; cases k <;> first | rfl | cases h

/-- A local whose type has a shape other than `kont` (or no shape) is not a
continuation local. -/
theorem kontOf_false {tys : Tys} {bd : Body} {l : LocalId}
    (h : ∀ d, bd.locals[l]? = some d → vtyOf tys 16 (.mk d.ty []) ≠ some .kont) :
    kontOf tys bd l = false := by
  cases hk : kontOf tys bd l with
  | false => rfl
  | true =>
    obtain ⟨d, hd, hv⟩ := kontOf_eq hk
    exact absurd hv (h d hd)

theorem kontOf_of_kind {tys : Tys} {bd : Body} {l : LocalId} {k : VTy}
    (h : kindOf tys bd l = some k) : kontOf tys bd l = false := by
  refine kontOf_false fun d hd hv => ?_
  unfold kindOf at h
  rw [hd] at h
  simp only [hv] at h
  split at h
  · rename_i hf; simp [VTy.flat, VTy.noVec] at hf
  · cases h

theorem kontOf_of_vec {tys : Tys} {bd : Body} {l : LocalId} {k : VTy}
    (h : vecOf tys bd l = some k) : kontOf tys bd l = false := by
  refine kontOf_false fun d hd hv => ?_
  unfold vecOf at h
  rw [hd] at h
  simp only [hv] at h
  cases h

/-- Local `l` holds a scope (M10 part 3): its type is `Scope`. Only the `ScopeCap` local
of a scope body has this type in the first cut. -/
def scpOf (tys : Tys) (bd : Body) (l : LocalId) : Bool :=
  match bd.locals[l]? with
  | some d =>
    match vtyOf tys 16 (.mk d.ty []) with
    | some .scp => true
    | _ => false
  | none => false

/-- The shape of a scope capability local is `scp`. -/
theorem scpOf_eq {tys : Tys} {bd : Body} {l : LocalId} (h : scpOf tys bd l = true) :
    ∃ d, bd.locals[l]? = some d ∧ vtyOf tys 16 (.mk d.ty []) = some .scp := by
  unfold scpOf at h
  cases hd : bd.locals[l]? with
  | none => rw [hd] at h; cases h
  | some d =>
    simp only [hd] at h
    refine ⟨d, rfl, ?_⟩
    cases hv : vtyOf tys 16 (.mk d.ty []) with
    | none => rw [hv] at h; cases h
    | some k => rw [hv] at h; cases k <;> first | rfl | cases h

/-- A local whose type has a shape other than `scp` (or no shape) is not a
scope capability local. -/
theorem scpOf_false {tys : Tys} {bd : Body} {l : LocalId}
    (h : ∀ d, bd.locals[l]? = some d → vtyOf tys 16 (.mk d.ty []) ≠ some .scp) :
    scpOf tys bd l = false := by
  cases hk : scpOf tys bd l with
  | false => rfl
  | true =>
    obtain ⟨d, hd, hv⟩ := scpOf_eq hk
    exact absurd hv (h d hd)

theorem scpOf_of_kind {tys : Tys} {bd : Body} {l : LocalId} {k : VTy}
    (h : kindOf tys bd l = some k) : scpOf tys bd l = false := by
  refine scpOf_false fun d hd hv => ?_
  unfold kindOf at h
  rw [hd] at h
  simp only [hv] at h
  split at h
  · rename_i hf; simp [VTy.flat, VTy.noVec] at hf
  · cases h

theorem scpOf_of_vec {tys : Tys} {bd : Body} {l : LocalId} {k : VTy}
    (h : vecOf tys bd l = some k) : scpOf tys bd l = false := by
  refine scpOf_false fun d hd hv => ?_
  unfold vecOf at h
  rw [hd] at h
  simp only [hv] at h
  cases h

/-- Local `l` holds a task handle (M10 part 3): its type is `Task<T>`. -/
def tskOf (tys : Tys) (bd : Body) (l : LocalId) : Bool :=
  match bd.locals[l]? with
  | some d =>
    match vtyOf tys 16 (.mk d.ty []) with
    | some (.tsk _) => true
    | _ => false
  | none => false

/-- The shape `k` of a task handle local `l` (type `tsk k`), M10 part 3, step 3f. -/
def tskShape (tys : Tys) (bd : Body) (l : LocalId) : Option VTy :=
  match bd.locals[l]? with
  | some d =>
    match vtyOf tys 16 (.mk d.ty []) with
    | some (.tsk k) => some k
    | _ => none
  | none => none

/-- The shape of a task handle local is `tsk k`. -/
theorem tskOf_eq {tys : Tys} {bd : Body} {l : LocalId} (h : tskOf tys bd l = true) :
    ∃ d k, bd.locals[l]? = some d ∧ vtyOf tys 16 (.mk d.ty []) = some (.tsk k) := by
  unfold tskOf at h
  cases hd : bd.locals[l]? with
  | none => rw [hd] at h; cases h
  | some d =>
    simp only [hd] at h
    cases hv : vtyOf tys 16 (.mk d.ty []) with
    | none => rw [hv] at h; cases h
    | some k =>
      rw [hv] at h
      cases k <;> first | exact ⟨d, _, rfl, hv⟩ | cases h

/-- A local whose type has a shape other than `tsk` (or no shape) is not a task
handle local. -/
theorem tskOf_false {tys : Tys} {bd : Body} {l : LocalId}
    (h : ∀ d k, bd.locals[l]? = some d → vtyOf tys 16 (.mk d.ty []) ≠ some (.tsk k)) :
    tskOf tys bd l = false := by
  cases hk : tskOf tys bd l with
  | false => rfl
  | true =>
    obtain ⟨d, k, hd, hv⟩ := tskOf_eq hk
    exact absurd hv (h d k hd)

theorem tskOf_of_kind {tys : Tys} {bd : Body} {l : LocalId} {k : VTy}
    (h : kindOf tys bd l = some k) : tskOf tys bd l = false := by
  refine tskOf_false fun d k' hd hv => ?_
  unfold kindOf at h
  rw [hd] at h
  simp only [hv] at h
  split at h
  · rename_i hf; simp [VTy.flat, VTy.noVec] at hf
  · cases h

theorem tskOf_of_vec {tys : Tys} {bd : Body} {l : LocalId} {k : VTy}
    (h : vecOf tys bd l = some k) : tskOf tys bd l = false := by
  refine tskOf_false fun d k' hd hv => ?_
  unfold vecOf at h
  rw [hd] at h
  simp only [hv] at h
  cases h

theorem tskOf_of_scp {tys : Tys} {bd : Body} {l : LocalId} (h : scpOf tys bd l = true) :
    tskOf tys bd l = false := by
  obtain ⟨d, hd, hv⟩ := scpOf_eq h
  exact tskOf_false fun d' k hd' hv' => by rw [hd] at hd'; cases hd'; rw [hv] at hv'; cases hv'

theorem tskOf_of_kont {tys : Tys} {bd : Body} {l : LocalId} (h : kontOf tys bd l = true) :
    tskOf tys bd l = false := by
  obtain ⟨d, hd, hv⟩ := kontOf_eq h
  exact tskOf_false fun d' k hd' hv' => by rw [hd] at hd'; cases hd'; rw [hv] at hv'; cases hv'

/-- Data to depth `flatDepth` (or no value): `dropVal` frees nothing. -/
def Flat (v : Val) : Prop := Data flatDepth v

theorem run_dropVal_flat (v : Val) (s : State) (hv : Flat v) :
    StateT.run (ExceptT.run (dropVal v)) s = (.ok (), s) :=
  run_dropVal_data flatDepth deepFuel v s hv (by decide)

theorem flat_moved : Flat .moved := by simp [Flat, Data]

theorem flat_of_valOk {k : VTy} {v : Val} (h : ValOk k v) (hd : k.flat) :
    Flat v :=
  data_mono _ _ _ (data_of_valOk k v hd.2 h) hd.1

/-- A value with no linear part to depth `n` (M9 step D): data whose structs have no
linear id. `extractLinear` takes nothing out of it. -/
def NoLinD : Nat → Val → Prop
  | _, .int _ | _, .bool _ | _, .unit | _, .str _ | _, .dur _ | _, .moved | _, .ref _
  | _, .fnItem _ | _, .closure _ _ [] _ | _, .cap _ _ | _, .kont _ | _, .scope _
  | _, .iter (.range _ _) => True
  | n + 1, .tuple vs | n + 1, .enm _ _ vs => ∀ x ∈ vs, NoLinD n x
  | n + 1, .strct _ vs l => l = none ∧ ∀ x ∈ vs, NoLinD n x
  | _, _ => False

@[simp] theorem noLinD_iter (n : Nat) (x : IterSt) :
    NoLinD n (.iter x) ↔ ∃ a b, x = .range a b := by
  cases n <;> cases x <;> simp [NoLinD]

@[simp] theorem noLinD_closure (n : Nat) (c : ClosureId) (cs os : List Addr) (h : HEnv) :
    NoLinD n (.closure c cs os h) ↔ os = [] := by
  cases n <;> cases os <;> simp [NoLinD]

theorem run_extract_many (f : Nat) (vs : List Val) (s : State)
    (h : ∀ x ∈ vs, StateT.run (ExceptT.run (extractLinear.go f x)) s = (.ok (x, []), s)) :
    ∀ (acc : Array Val × List Val),
    StateT.run (ExceptT.run (forIn (m := M) vs acc fun x __s => do
        let __x ← extractLinear.go f x
        pure (ForInStep.yield (__s.fst.push __x.fst, __s.snd ++ __x.snd)))) s =
      (.ok (acc.1 ++ vs.toArray, acc.2), s) := by
  induction vs with
  | nil => intro acc; simp; rfl
  | cons x xs ih =>
    intro acc
    simp only [List.forIn_cons, run_bind, h x (List.mem_cons_self ..), run_pure]
    rw [ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]
    simp

theorem run_extractLinear_noLin : ∀ (n fuel : Nat) (v : Val) (s : State), NoLinD n v → n < fuel →
    StateT.run (ExceptT.run (extractLinear.go fuel v)) s = (.ok (v, []), s) := by
  intro n
  induction n with
  | zero =>
    intro fuel v s hv hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    cases v <;> simp_all [NoLinD] <;> first | rfl | (subst hv; rfl) | (rename_i os _ ; subst hv; rfl)
  | succ n ih =>
    intro fuel v s hv hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have hm : ∀ vs : List Val, (∀ x ∈ vs, NoLinD n x) →
        ∀ x ∈ vs, StateT.run (ExceptT.run (extractLinear.go f x)) s = (.ok (x, []), s) :=
      fun vs h x hx => ih f x s (h x hx) (by omega)
    cases v with
    | tuple vs =>
      simp only [extractLinear.go, run_bind, run_extract_many f vs s (hm vs hv), run_pure]
      simp
    | enm a k vs =>
      simp only [extractLinear.go, run_bind, run_extract_many f vs s (hm vs hv), run_pure]
      simp
    | strct a vs l =>
      obtain ⟨rfl, hv⟩ := hv
      simp only [extractLinear.go, run_bind, run_extract_many f vs s (hm vs hv), run_pure]
      simp
    | _ => simp_all [NoLinD] <;> first | rfl | (subst hv; rfl) | (rename_i os _ ; subst hv; rfl)

theorem noLin_mono : ∀ (n m : Nat) (v : Val), NoLinD n v → n ≤ m → NoLinD m v := by
  intro n
  induction n with
  | zero => intro m v h _; cases v <;> simp_all [NoLinD]
  | succ n ih =>
    intro m v h hm
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    cases v with
    | tuple vs => exact fun x hx => ih m x (h x hx) (by omega)
    | strct a vs l => exact ⟨h.1, fun x hx => ih m x (h.2 x hx) (by omega)⟩
    | enm a k vs => exact fun x hx => ih m x (h x hx) (by omega)
    | _ => simp_all [NoLinD]

mutual
theorem noLin_of_valOk : ∀ (k : VTy) (v : Val), k.noVec = true → ValOk k v → NoLinD k.depth v
  | .int, v, _, h | .bool, v, _, h | .unit, v, _, h | .str, v, _, h | .dur, v, _, h
  | .cap _, v, _, h => by
    cases v <;> first | exact h.elim | simp [NoLinD]
  | .rng, v, _, h => by obtain ⟨_, _, rfl⟩ := valOk_rng.mp h; simp
  | .kont, _, hn, _ | .tsk _, _, hn, _ | .scp, _, hn, _ => by simp [VTy.noVec] at hn
  | .tuple ks, v, hn, h => by
    cases v <;> try exact h.elim
    rename_i vs
    exact fun x hx => noLin_of_valOks ks vs hn h x hx
  | .strct a ks, v, hn, h => by
    cases v <;> try exact h.elim
    rename_i a' vs l
    obtain ⟨rfl, -, h⟩ := h
    exact ⟨rfl, fun x hx => noLin_of_valOks ks vs hn h x hx⟩
  | .enm a kss, v, hn, h => by
    cases v <;> try exact h.elim
    rename_i a' j vs
    exact fun x hx => noLin_of_variantOk kss j vs hn h.2 x hx
  | .vec _, _, hn, _ | .lin _ _, _, hn, _ => by simp [VTy.noVec] at hn
theorem noLin_of_valOks : ∀ (ks : List VTy) (vs : List Val), noVecs ks = true → ValOks ks vs →
    ∀ x ∈ vs, NoLinD (depths ks) x
  | [], [], _, _, x, hx => by cases hx
  | k :: ks, v :: vs, hn, h, x, hx => by
    simp only [noVecs, Bool.and_eq_true] at hn
    rcases List.mem_cons.mp hx with rfl | hx
    · exact noLin_mono _ _ _ (noLin_of_valOk k x hn.1 h.1)
        (by simp only [depths]; exact Nat.le_max_left _ _)
    · exact noLin_mono _ _ _ (noLin_of_valOks ks vs hn.2 h.2 x hx)
        (by simp only [depths]; exact Nat.le_max_right _ _)
  | [], _ :: _, _, h, _, _ | _ :: _, [], _, h, _, _ => h.elim
theorem noLin_of_variantOk : ∀ (kss : List (List VTy)) (j : Nat) (vs : List Val),
    noVecss kss = true → VariantOk kss j vs → ∀ x ∈ vs, NoLinD (depthss kss) x
  | [], _, _, _, h, _, _ => h.elim
  | ks :: kss, 0, vs, hn, h, x, hx => by
    simp only [noVecss, Bool.and_eq_true] at hn
    exact noLin_mono _ _ _ (noLin_of_valOks ks vs hn.1 h x hx)
      (by simp only [depthss]; exact Nat.le_max_left _ _)
  | ks :: kss, j + 1, vs, hn, h, x, hx => by
    simp only [noVecss, Bool.and_eq_true] at hn
    exact noLin_mono _ _ _ (noLin_of_variantOk kss j vs hn.2 h x hx)
      (by simp only [depthss]; exact Nat.le_max_right _ _)
end

/-- `extractLinear` of a value of a flat shape takes nothing out and keeps the state. -/
theorem run_extractLinear_flat {k : VTy} {v : Val} (s : State) (hk : k.flat) (hv : ValOk k v) :
    StateT.run (ExceptT.run (extractLinear v)) s = (.ok (v, []), s) :=
  run_extractLinear_noLin k.depth deepFuel v s (noLin_of_valOk k v hk.2 hv)
    (Nat.lt_of_le_of_lt hk.1 (by decide))




/-- No linear id in the value, to depth `flatDepth` (M9 step D): the value of a cell of a
local that does not own a linear value (`CellVal`). -/
def NoLin (v : Val) : Prop := NoLinD flatDepth v

/-- A flat value is not a task handle. -/
theorem Flat.notTask {v : Val} (h : Flat v) : ∀ t, v ≠ .task t := by
  intro t e; subst e; simp [Flat, Data] at h

/-- A value with no linear part is not a task handle. -/
theorem NoLin.notTask {v : Val} (h : NoLin v) : ∀ t, v ≠ .task t := by
  intro t e; subst e; simp [NoLin, NoLinD] at h

theorem noLinD_data : ∀ (n : Nat) (v : Val), NoLinD n v → Data n v := by
  intro n
  induction n with
  | zero => intro v h; cases v <;> simp_all [NoLinD, Data]
  | succ n ih =>
    intro v h
    cases v with
    | tuple vs => exact fun x hx => ih x (h x hx)
    | strct a vs l => exact fun x hx => ih x (h.2 x hx)
    | enm a k vs => exact fun x hx => ih x (h x hx)
    | _ => simp_all [NoLinD, Data]

theorem NoLin.flat {v : Val} (h : NoLin v) : Flat v := noLinD_data _ _ h

theorem noLin_moved : NoLin .moved := by simp [NoLin, NoLinD]

theorem noLin_ref (p : Ptr) : NoLin (.ref p) := by simp [NoLin, NoLinD]

theorem noLin_kont (k : Nat) : NoLin (.kont k) := by simp [NoLin, NoLinD]

theorem noLin_of_valOk' {k : VTy} {v : Val} (h : ValOk k v) (hd : k.flat) : NoLin v :=
  noLin_mono _ _ _ (noLin_of_valOk k v hd.2 h) hd.1

theorem valOk_int {v : Val} : ValOk .int v ↔ ∃ i, v = .int i := by
  cases v <;> first
    | exact ⟨fun _ => ⟨_, rfl⟩, fun _ => trivial⟩
    | exact ⟨fun h => h.elim, fun ⟨_, h⟩ => by cases h⟩

theorem valOk_bool {v : Val} : ValOk .bool v ↔ ∃ b, v = .bool b := by
  cases v <;> first
    | exact ⟨fun _ => ⟨_, rfl⟩, fun _ => trivial⟩
    | exact ⟨fun h => h.elim, fun ⟨_, h⟩ => by cases h⟩

theorem valOk_unit {v : Val} : ValOk .unit v ↔ v = .unit := by
  cases v <;> first
    | exact ⟨fun _ => rfl, fun _ => trivial⟩
    | exact ⟨fun h => h.elim, fun h => by cases h⟩

theorem valOk_str {v : Val} : ValOk .str v ↔ ∃ x, v = .str x := by
  cases v <;> first
    | exact ⟨fun _ => ⟨_, rfl⟩, fun _ => trivial⟩
    | exact ⟨fun h => h.elim, fun ⟨_, h⟩ => by cases h⟩

theorem valOk_dur {v : Val} : ValOk .dur v ↔ ∃ x, v = .dur x := by
  cases v <;> first
    | exact ⟨fun _ => ⟨_, rfl⟩, fun _ => trivial⟩
    | exact ⟨fun h => h.elim, fun ⟨_, h⟩ => by cases h⟩

/-- A value of shape `int` or `bool` is a scalar. -/
theorem scalar_of_valOk {k : VTy} {v : Val} (h : ValOk k v)
    (hk : k = .int ∨ k = .bool ∨ k = .unit) : Scalar v := by
  rcases hk with rfl | rfl | rfl
  · obtain ⟨_, rfl⟩ := valOk_int.mp h; trivial
  · obtain ⟨_, rfl⟩ := valOk_bool.mp h; trivial
  · rw [valOk_unit.mp h]; trivial

/-- A value with no address and no continuation, to depth `n` (stage MM): a copy of
the value is the same value. -/
def AddrFree : Nat → Val → Prop
  | _, .int _ | _, .bool _ | _, .unit | _, .str _ | _, .dur _ | _, .moved
  | _, .fnItem _ | _, .cap _ _ | _, .iter (.range _ _) => True
  | n + 1, .tuple vs | n + 1, .strct _ vs _ | n + 1, .enm _ _ vs | n + 1, .list vs =>
    ∀ x ∈ vs, AddrFree n x
  | _, _ => False

/-- A value with no address at depth `n` has no address at a greater depth. -/
theorem addrFree_mono : ∀ (n m : Nat) (v : Val), AddrFree n v → n ≤ m → AddrFree m v := by
  intro n
  induction n with
  | zero =>
    intro m v h _
    cases v with
    | iter it => cases it <;> simp_all [AddrFree]
    | _ => simp_all [AddrFree]
  | succ n ih =>
    intro m v h hm
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    cases v with
    | tuple vs => exact fun x hx => ih m x (h x hx) (by omega)
    | strct a vs l => exact fun x hx => ih m x (h x hx) (by omega)
    | enm a k vs => exact fun x hx => ih m x (h x hx) (by omega)
    | list vs => exact fun x hx => ih m x (h x hx) (by omega)
    | iter it => cases it <;> simp_all [AddrFree]
    | _ => simp_all [AddrFree]

mutual
/-- A value of a shape with no `Vec` has no address (stage MM). -/
theorem addrFree_of_valOk : ∀ (k : VTy) (v : Val), k.noVec = true → ValOk k v →
    AddrFree k.depth v
  | .int, v, _, h | .bool, v, _, h | .unit, v, _, h | .str, v, _, h | .dur, v, _, h
  | .cap _, v, _, h => by
    cases v <;> first | exact h.elim | simp [AddrFree]
  | .rng, v, _, h => by obtain ⟨_, _, rfl⟩ := valOk_rng.mp h; simp [AddrFree]
  | .kont, _, hn, _ | .tsk _, _, hn, _ | .scp, _, hn, _ => by simp [VTy.noVec] at hn
  | .tuple ks, v, hn, h => by
    cases v <;> try exact h.elim
    rename_i vs
    exact fun x hx => addrFree_of_valOks ks vs hn h x hx
  | .strct a ks, v, hn, h => by
    cases v <;> try exact h.elim
    rename_i a' vs l
    obtain ⟨rfl, -, h⟩ := h
    exact fun x hx => addrFree_of_valOks ks vs hn h x hx
  | .enm a kss, v, hn, h => by
    cases v <;> try exact h.elim
    rename_i a' j vs
    exact fun x hx => addrFree_of_variantOk kss j vs hn h.2 x hx
  | .vec _, _, hn, _ | .lin _ _, _, hn, _ => by simp [VTy.noVec] at hn
theorem addrFree_of_valOks : ∀ (ks : List VTy) (vs : List Val), noVecs ks = true →
    ValOks ks vs → ∀ x ∈ vs, AddrFree (depths ks) x
  | [], [], _, _, x, hx => by cases hx
  | k :: ks, v :: vs, hn, h, x, hx => by
    simp only [noVecs, Bool.and_eq_true] at hn
    rcases List.mem_cons.mp hx with rfl | hx
    · exact addrFree_mono _ _ _ (addrFree_of_valOk k x hn.1 h.1)
        (by simp only [depths]; exact Nat.le_max_left _ _)
    · exact addrFree_mono _ _ _ (addrFree_of_valOks ks vs hn.2 h.2 x hx)
        (by simp only [depths]; exact Nat.le_max_right _ _)
  | [], _ :: _, _, h, _, _ | _ :: _, [], _, h, _, _ => h.elim
theorem addrFree_of_variantOk : ∀ (kss : List (List VTy)) (j : Nat) (vs : List Val),
    noVecss kss = true → VariantOk kss j vs → ∀ x ∈ vs, AddrFree (depthss kss) x
  | [], _, _, _, h, _, _ => h.elim
  | ks :: kss, 0, vs, hn, h, x, hx => by
    simp only [noVecss, Bool.and_eq_true] at hn
    exact addrFree_mono _ _ _ (addrFree_of_valOks ks vs hn.1 h x hx)
      (by simp only [depthss]; exact Nat.le_max_left _ _)
  | ks :: kss, j + 1, vs, hn, h, x, hx => by
    simp only [noVecss, Bool.and_eq_true] at hn
    exact addrFree_mono _ _ _ (addrFree_of_variantOk kss j vs hn.2 h x hx)
      (by simp only [depthss]; exact Nat.le_max_right _ _)
end

/-- A value of a flat shape has no address at depth `flatDepth` (stage MM). -/
theorem addrFree_of_flat {k : VTy} {v : Val} (hk : k.flat) (h : ValOk k v) :
    AddrFree flatDepth v :=
  addrFree_mono _ _ _ (addrFree_of_valOk k v hk.2 h) hk.1

end Weft.Safety
