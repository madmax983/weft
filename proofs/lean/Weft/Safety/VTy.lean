/-
The value types of the fragment (Track M, stage M5).

`VTy` is the shape of a value that the fragment holds in a cell: an integer, a bool,
the unit, a tuple, a struct, a linear struct (M8) or an enum, with the shapes of
their parts. `Weft/Sem/Shape.lean` has `VTy`, and `vtyOf`, the shape of a type of the table (with the
types of its parameters). `ValOk k v` says that value `v` has shape `k`. A value with a
shape is data (`Data`): `dropVal` frees nothing and keeps the state.
-/
import Weft.Safety.Term
import Weft.IR.Typed

namespace Weft.Safety

open Weft.Sem Weft.IR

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
  | .vec k, .vec _ t => t = some k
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


/-- Data: a scalar, a reference, no value, a function value that owns no cell (M7), a
continuation (M9: its frames are in the table of continuations, not in the heap), or a
tuple, a struct (with a linear id or not, M8) or an enum of data, to depth `n`.
`dropVal` of a linear struct frees nothing: the linear table is not the heap. -/
def Data : Nat → Val → Prop
  | _, .int _ | _, .bool _ | _, .unit | _, .str _ | _, .dur _ | _, .moved | _, .ref _
  | _, .fnItem _ | _, .closure _ _ [] _ | _, .cap _ _ | _, .kont _ | _, .scope _
  | _, .iter _ => True
  | n + 1, .tuple vs | n + 1, .strct _ vs _ | n + 1, .enm _ _ vs => ∀ x ∈ vs, Data n x
  | _, _ => False

@[simp] theorem data_iter (n : Nat) (x : IterSt) :
    Data n (.iter x) := by
  cases n <;> simp [Data]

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

/-- The depth of the values in the cells of a frame of the fragment. -/
def flatDepth : Nat := 32

/-- A shape of depth at most `flatDepth` with no `Vec`: its values are data that
`dropVal` keeps. -/
def VTy.flat (k : VTy) : Prop := k.depth ≤ flatDepth ∧ k.noVec = true

instance (k : VTy) : Decidable k.flat := inferInstanceAs (Decidable (_ ∧ _))

mutual
/-- A shape with no linear part, no task, scope or continuation, whose `Vec` parts have
flat element shapes (stage NB). A value of such a shape owns its `Vec` buffers, and these
buffers hold flat elements. -/
def VTy.plainOwn : VTy → Bool
  | .tuple ks | .strct _ ks => plainOwns ks
  | .enm _ kss => noVecss kss
  | .vec e => decide e.flat
  | .lin _ _ | .kont | .tsk _ | .scp => false
  | _ => true
def plainOwns : List VTy → Bool
  | [] => true
  | k :: ks => k.plainOwn && plainOwns ks
end

/-- The shape of a heavy element of a buffer (stage NB): a shape that is not flat, with no
linear part, whose `Vec` parts have flat elements. An example is the element of a
`Vec<Vec<int>>`, or of a `Vec<P>` where `P` is a struct with a `Vec<int>` field. -/
def VTy.elemH (k : VTy) : Prop := k.depth ≤ flatDepth ∧ k.plainOwn = true ∧ k.noVec = false

instance (k : VTy) : Decidable k.elemH := inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- Local `l` gets an iterator over the elements of a `Vec` in some assignment of the body
(stage E2). The type of an iterator does not show its source: an iterator over the elements
of a `Vec<int>` and the iterator of a range have the same type. -/
def iterElems (bd : Body) (l : LocalId) : Bool :=
  bd.blocks.any fun blk => blk.stmts.any fun st => match st.kind with
    | .Assign p (.Iter (.Elems _)) => p.local == l
    | _ => false

/-- The shape of local `l`, if its type has a flat one (`VTy.flat`). An iterator over the
elements of a `Vec` has no shape: its value holds the address of a buffer (`itrOf`). -/
def kindOf (tys : Tys) (bd : Body) (l : LocalId) : Option VTy :=
  match bd.locals[l]? with
  | some d =>
    match vtyOf tys 16 (.mk d.ty []) with
    | some k => if k.flat ∧ iterElems bd l = false then some k else none
    | none => none
  | none => none

/-- A result local of a data kind has that kind as its result shape (`retShape`, stage
SR). -/
theorem retShape_of_kindOf {tys : Tys} {bd : Body} {k : VTy}
    (h : kindOf tys bd bd.ret = some k) : retShape tys bd = some k := by
  unfold kindOf at h
  unfold retShape
  cases hd : bd.locals[bd.ret]? with
  | none => rw [hd] at h; cases h
  | some d =>
    rw [hd] at h
    simp only at h ⊢
    cases hk' : vtyOf tys 16 (.mk d.ty []) with
    | none => rw [hk'] at h; cases h
    | some k' =>
      rw [hk'] at h
      simp only at h
      split at h
      · exact h
      · cases h

theorem kindOf_depth {tys : Tys} {bd : Body} {l : LocalId} {k : VTy}
    (h : kindOf tys bd l = some k) : k.flat := by
  unfold kindOf at h
  split at h
  · split at h
    · split at h
      · rename_i hc; cases h; exact hc.1
      · cases h
    · cases h
  · cases h

/-- The shape of the elements of local `l`, if `l` is a `Vec` with elements of a
flat shape (M6 part 4). -/
def vecOf (tys : Tys) (bd : Body) (l : LocalId) : Option VTy :=
  match bd.locals[l]? with
  | some d =>
    match vtyOf tys 16 (.mk d.ty []) with
    | some (.vec k) => if k.flat ∨ k.elemH then some k else none
    | _ => none
  | none => none

/-- The element shape of a `Vec` local is flat, or a heavy element shape (stage NB). -/
theorem vecOf_spec {tys : Tys} {bd : Body} {l : LocalId} {k : VTy}
    (h : vecOf tys bd l = some k) : k.flat ∨ k.elemH := by
  unfold vecOf at h
  split at h
  · split at h
    · split at h
      · cases h; assumption
      · cases h
    · cases h
  · cases h

/-- The tag of the `Vec` of a local is a shape with no `Vec` part, or no tag (stage NB). -/
theorem vecOf_tagFlat (tys : Tys) (bd : Body) (l : LocalId)
    (hf : ∀ e, vecOf tys bd l = some e → e.flat) :
    (vecOf tys bd l).all VTy.noVec = true := by
  cases he : vecOf tys bd l with
  | none => rfl
  | some e => simpa using (hf e he).2

/-- A `Vec` local of flat elements (stage NB): the checker asks it where a proof needs flat
elements. -/
def vecFlatL (tys : Tys) (bd : Body) (l : LocalId) : Bool :=
  match vecOf tys bd l with
  | some e => decide e.flat
  | none => true

theorem vecFlatL_spec {tys : Tys} {bd : Body} {l : LocalId} (h : vecFlatL tys bd l = true) :
    ∀ e, vecOf tys bd l = some e → e.flat := by
  intro e he; simp only [vecFlatL, he, decide_eq_true_eq] at h; exact h

/-- The ghost tag of a new `Vec` for a `Vec` local is the shape of its elements (stage E1). -/
theorem tagOf_of_vec {tys : Tys} {bd : Body} {l : LocalId} {k : VTy}
    (h : vecOf tys bd l = some k) : tagOf tys bd l = some k := by
  unfold vecOf at h
  unfold tagOf
  split at h
  · rename_i d hd
    simp only [hd]
    split at h
    · rename_i k' hv
      split at h
      · cases h; simp only [hv]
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
  | _, .iter _ => True
  | n + 1, .tuple vs | n + 1, .enm _ _ vs => ∀ x ∈ vs, NoLinD n x
  | n + 1, .strct _ vs l => l = none ∧ ∀ x ∈ vs, NoLinD n x
  | _, _ => False

@[simp] theorem noLinD_iter (n : Nat) (x : IterSt) :
    NoLinD n (.iter x) := by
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


/-- An element `v` of a buffer with the ghost tag `t` (stage E1): it has no linear id, and it
has the shape of the tag, if the buffer has one. Or the tag is a heavy element shape
(`VTy.elemH`, stage NB) and `v` has that shape: then `v` can own buffers. -/
def ElemOk (t : Option VTy) (v : Val) : Prop :=
  (NoLin v ∧ ∀ k, t = some k → ValOk k v) ∨ (∃ k, t = some k ∧ k.elemH ∧ ValOk k v)

/-- A flat element `v` of a buffer with the ghost tag `t`: it has no linear id, and it has
the shape of the tag, if the buffer has one (the first case of `ElemOk`). -/
def ElemF (t : Option VTy) (v : Val) : Prop := NoLin v ∧ ∀ k, t = some k → ValOk k v

theorem ElemF.ok {t : Option VTy} {v : Val} (h : ElemF t v) : ElemOk t v := .inl h

/-- An element of a buffer with a tag of a shape with no `Vec` part, or with no tag, is flat. -/
theorem ElemOk.elemF {t : Option VTy} {v : Val} (h : ElemOk t v)
    (ht : ∀ k, t = some k → k.noVec = true) : ElemF t v := by
  rcases h with h | ⟨k, rfl, hk, -⟩
  · exact h
  · have := ht k rfl; rw [hk.2.2] at this; cases this

/-- An element of a buffer with a tag of a flat shape, or with no tag, has no linear id. -/
theorem ElemOk.noLin {t : Option VTy} {v : Val} (h : ElemOk t v)
    (ht : ∀ k, t = some k → k.noVec = true) : NoLin v := by
  rcases h with h | ⟨k, rfl, hk, -⟩
  · exact h.1
  · have := ht k rfl; rw [hk.2.2] at this; cases this

/-- An element of a buffer has the shape of the tag of the buffer. -/
theorem ElemOk.valOk {t : Option VTy} {v : Val} (h : ElemOk t v) {k : VTy} (ht : t = some k) :
    ValOk k v := by
  rcases h with h | ⟨k', rfl, -, hv⟩
  · exact h.2 k ht
  · cases ht; exact hv

/-- An element with no linear id and the shape of the tag is an element. -/
theorem ElemOk.of_noLin {t : Option VTy} {v : Val} (h1 : NoLin v) (h2 : ∀ k, t = some k → ValOk k v) :
    ElemOk t v := .inl ⟨h1, h2⟩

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
  | n + 1, .tuple vs | n + 1, .strct _ vs _ | n + 1, .enm _ _ vs | n + 1, .list _ vs =>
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
