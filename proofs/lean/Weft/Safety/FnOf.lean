/-
Function locals (Track M, stage M7 part 1, `docs/plan/lean-soundness.md` 4.4g).

`fnOf l`: the type of local `l` is a function type. Such a local has no value shape:
it is not a flat local (`kindOf`), not a `Vec` local (`vecOf`), not a reference local
(`refKindOf`, `vrefOf`) and has no owning shape (`ownOf`).

`fnSrcs`: for each function local, the function items and the closures that its value
can be. It is a flow-insensitive fixpoint over the assignments of the body
(`l = const f`, `l = closure c()` with no operand, `l = copy l'`, `l = move l'`), as
`targets`. The checks do not trust the fixpoint: an assignment of the fragment must
find its source in the sources of its local (`fnRvOk`).

`FnVal S v`: `v` is a function item or a closure with no capture of the sources `S`.
-/
import Weft.Safety.OwnOf

namespace Weft.Safety

open Weft.Sem Weft.IR

/-- Local `l` has a function type. -/
def fnOf (tys : Tys) (bd : Body) (l : LocalId) : Bool :=
  match bd.locals[l]? with
  | some d =>
    match STy.unfold tys 64 (.mk d.ty []) with
    | some (.Fn _, _) => true
    | _ => false
  | none => false

/-- The value shape of a function local: none. -/
theorem vtyOf_of_fn {tys : Tys} {bd : Body} {l : LocalId} (h : fnOf tys bd l = true) :
    ∀ d, bd.locals[l]? = some d → vtyOf tys 16 (.mk d.ty []) = none := by
  intro d hd
  unfold fnOf at h
  rw [hd] at h
  simp only at h
  split at h
  · rename_i ft env hu
    simp only [vtyOf, hu]
  · cases h

theorem kindOf_of_fn {tys : Tys} {bd : Body} {l : LocalId} (h : fnOf tys bd l = true) :
    kindOf tys bd l = none := by
  unfold kindOf
  cases hd : bd.locals[l]? with
  | none => rfl
  | some d => simp only [vtyOf_of_fn h d hd]

theorem vecOf_of_fn {tys : Tys} {bd : Body} {l : LocalId} (h : fnOf tys bd l = true) :
    vecOf tys bd l = none := by
  unfold vecOf
  cases hd : bd.locals[l]? with
  | none => rfl
  | some d => simp only [vtyOf_of_fn h d hd]

theorem ownOf_of_fn {tys : Tys} {bd : Body} {l : LocalId} (h : fnOf tys bd l = true) :
    ownOf tys bd l = none := by
  unfold ownOf
  cases hd : bd.locals[l]? with
  | none => rfl
  | some d => simp only [vtyOf_of_fn h d hd]

theorem refKindOf_of_fn {tys : Tys} {bd : Body} {l : LocalId} (h : fnOf tys bd l = true) :
    refKindOf tys bd l = none := by
  unfold fnOf at h
  unfold refKindOf
  cases hd : bd.locals[l]? with
  | none => rfl
  | some d =>
    rw [hd] at h
    simp only at h ⊢
    split at h
    · rename_i ft env hu
      simp only [hu]
    · cases h

theorem vrefOf_of_fn {tys : Tys} {bd : Body} {l : LocalId} (h : fnOf tys bd l = true) :
    vrefOf tys bd l = none := by
  unfold fnOf at h
  unfold vrefOf
  cases hd : bd.locals[l]? with
  | none => rfl
  | some d =>
    rw [hd] at h
    simp only at h ⊢
    split at h
    · rename_i ft env hu
      simp only [hu]
    · cases h

theorem fnOf_of_kind {tys : Tys} {bd : Body} {l : LocalId} {k : VTy}
    (h : kindOf tys bd l = some k) : fnOf tys bd l = false := by
  cases hf : fnOf tys bd l with
  | false => rfl
  | true => rw [kindOf_of_fn hf] at h; cases h

theorem fnOf_of_vec {tys : Tys} {bd : Body} {l : LocalId} {k : VTy}
    (h : vecOf tys bd l = some k) : fnOf tys bd l = false := by
  cases hf : fnOf tys bd l with
  | false => rfl
  | true => rw [vecOf_of_fn hf] at h; cases h

theorem fnOf_of_own {tys : Tys} {bd : Body} {l : LocalId} {k : VTy}
    (h : ownOf tys bd l = some k) : fnOf tys bd l = false := by
  cases hf : fnOf tys bd l with
  | false => rfl
  | true => rw [ownOf_of_fn hf] at h; cases h

theorem fnOf_of_ref {tys : Tys} {bd : Body} {l : LocalId} {k : VTy}
    (h : refKindOf tys bd l = some k) : fnOf tys bd l = false := by
  cases hf : fnOf tys bd l with
  | false => rfl
  | true => rw [refKindOf_of_fn hf] at h; cases h

theorem fnOf_of_vref {tys : Tys} {bd : Body} {l : LocalId} {k : VTy}
    (h : vrefOf tys bd l = some k) : fnOf tys bd l = false := by
  cases hf : fnOf tys bd l with
  | false => rfl
  | true => rw [vrefOf_of_fn hf] at h; cases h

/-- A source of the value of a function local: a function item or a closure. -/
inductive FnSrc where
  | item (f : FnId)
  | clo (c : ClosureId)
  deriving DecidableEq, Repr

/-- An edge of the sources: a source, or a copy of the sources of another local. -/
inductive FnEdge where
  | src (x : FnSrc)
  | copy (l : LocalId)

/-- The edges of the sources of the function locals of a body: each assignment of a
whole function local from a constant function, from a closure aggregate with no
operand, or from a copy or a move of a whole function local. -/
def fnEdges (tys : Tys) (bd : Body) : List (LocalId × FnEdge) :=
  bd.blocks.toList.flatMap fun blk => blk.stmts.toList.filterMap fun st =>
    match st.kind with
    | .Assign ⟨l, proj⟩ rv =>
      if proj.isEmpty && fnOf tys bd l then
        match rv with
        | .Use (.Const (.Fn f _)) => some (l, .src (.item f))
        | .Aggregate (.Closure c) ops => if ops.isEmpty then some (l, .src (.clo c)) else none
        | .Use (.Copy ⟨l', p'⟩) | .Use (.Move ⟨l', p'⟩) =>
          if p'.isEmpty then some (l, .copy l') else none
        | _ => none
      else none
    | _ => none

/-- One round of the sources: each edge adds its sources to its local. -/
def fnRound (es : List (LocalId × FnEdge)) (t : Array (List FnSrc)) : Array (List FnSrc) :=
  es.foldl (fun t (l, e) =>
    let add := match e with
      | .src x => [x]
      | .copy l' => t.getD l' []
    t.modify l fun xs => (xs ++ add.filter (fun x => !xs.contains x))) t

/-- The sources of each function local of a body (a fixpoint by rounds). -/
def fnSrcs (tys : Tys) (bd : Body) : Array (List FnSrc) :=
  let es := fnEdges tys bd
  let n := bd.locals.size
  let rec go : Nat → Array (List FnSrc) → Array (List FnSrc)
    | 0, t => t
    | k + 1, t => go k (fnRound es t)
  go (n + 1) (Array.replicate n [])

/-- A function value of the sources `S`: an item of `S`, or a closure of `S` with no
capture. -/
def FnVal (S : List FnSrc) (v : Val) : Prop :=
  (∃ f, v = .fnItem f ∧ FnSrc.item f ∈ S) ∨ (∃ c h, v = .closure c [] [] h ∧ FnSrc.clo c ∈ S)

theorem FnVal.mono {S S' : List FnSrc} {v : Val} (h : FnVal S v) (hs : ∀ x ∈ S, x ∈ S') :
    FnVal S' v := by
  rcases h with ⟨f, rfl, hf⟩ | ⟨c, e, rfl, hc⟩
  · exact .inl ⟨f, rfl, hs _ hf⟩
  · exact .inr ⟨c, e, rfl, hs _ hc⟩

/-- A function value is data. -/
theorem FnVal.flat {S : List FnSrc} {v : Val} (h : FnVal S v) : Flat v := by
  rcases h with ⟨f, rfl, -⟩ | ⟨c, e, rfl, -⟩ <;> simp [Flat, Data]

/-- A function value has no value shape. -/
theorem FnVal.not_valOk {S : List FnSrc} {v : Val} (h : FnVal S v) (k : VTy) : ¬ ValOk k v := by
  rcases h with ⟨f, rfl, -⟩ | ⟨c, e, rfl, -⟩ <;> cases k <;> simp [ValOk]

end Weft.Safety
