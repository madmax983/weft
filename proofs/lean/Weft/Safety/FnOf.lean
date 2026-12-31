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

theorem kontOf_of_fn {tys : Tys} {bd : Body} {l : LocalId} (h : fnOf tys bd l = true) :
    kontOf tys bd l = false :=
  kontOf_false fun d hd hv => by rw [vtyOf_of_fn h d hd] at hv; cases hv

theorem scpOf_of_fn {tys : Tys} {bd : Body} {l : LocalId} (h : fnOf tys bd l = true) :
    scpOf tys bd l = false :=
  scpOf_false fun d hd hv => by rw [vtyOf_of_fn h d hd] at hv; cases hv

theorem tskOf_of_fn {tys : Tys} {bd : Body} {l : LocalId} (h : fnOf tys bd l = true) :
    tskOf tys bd l = false :=
  tskOf_false fun d _ hd hv => by rw [vtyOf_of_fn h d hd] at hv; cases hv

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

/-- An edge of the sources: a source, or a copy of the sources of another local. -/
inductive FnEdge where
  | src (x : FnSrc)
  | copy (l : LocalId)

/-- The sources of the parameters of function type `t` (`Tys.pars`, M7 part 4). -/
def parSrcs (tys : Tys) (t : TyId) : List FnSrc :=
  match tys.pars with
  | some ps => (ps.toList.lookup t).getD []
  | none => []

/-- The edges of the sources of the function parameters of a body: a `Param` local of
function type `t` gets the sources of the parameters of `t`. -/
def parEdges (tys : Tys) (bd : Body) : List (LocalId × FnEdge) :=
  (List.range bd.locals.size).flatMap fun l =>
    match bd.locals[l]? with
    | some d =>
      if (d.kind matches LocalKind.Param _) && fnOf tys bd l then
        (parSrcs tys d.ty).map fun x => (l, .src x)
      else []
    | none => []

/-- The edges of the sources of the function locals of a body: each assignment of a
whole function local from a constant function, from a closure aggregate, or from a copy or a move of a whole function local. -/
def fnEdges (tys : Tys) (bd : Body) : List (LocalId × FnEdge) :=
  parEdges tys bd ++ bd.blocks.toList.flatMap fun blk => blk.stmts.toList.filterMap fun st =>
    match st.kind with
    | .Assign ⟨l, proj⟩ rv =>
      if proj.isEmpty && fnOf tys bd l then
        match rv with
        | .Use (.Const (.Fn f _)) => some (l, .src (.item f))
        | .Aggregate (.Closure c) _ => some (l, .src (.clo c))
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

/-- A function value of the sources `S`: an item of `S`, or a closure of `S`. The
closure can own cells (M7 part 5); `KeptOk` says when. -/
def FnVal (S : List FnSrc) (v : Val) : Prop :=
  (∃ f, v = .fnItem f ∧ FnSrc.item f ∈ S) ∨
    (∃ c cs os h, v = .closure c cs os h ∧ FnSrc.clo c ∈ S)

/-- Some closure aggregate of body `bd` for closure `c` has the operand `copy x`: a kept
capture of `x` (M7 part 2). -/
def capL (bd : Body) (c : ClosureId) (x : LocalId) : Bool :=
  bd.blocks.any fun blk => blk.stmts.any fun st =>
    match st.kind with
    | .Assign _ (.Aggregate (.Closure c') ops) =>
      c' == c && ops.any fun o => match o with
        | .Copy p => p.local == x
        | _ => false
    | _ => false

/-- The number of fields of the environment of closure `c` (`tys.envs`, M7 part 2). -/
def envSize (tys : Tys) (c : ClosureId) : Nat := ((tys.envs[c]?).map (·.size)).getD 0

/-- The kind of field `j` of the environment of closure `c`: a flat kind, as `kindOf`
(M7 part 2). -/
def envKind (tys : Tys) (c : ClosureId) (j : Nat) : Option VTy :=
  match (tys.envs[c]?).bind (·[j]?) with
  | some (some t) =>
    match vtyOf tys 16 (.mk t []) with
    | some k => if k.flat then some k else none
    | none => none
  | _ => none

/-- The kind of the target of field `j` of the environment of closure `c`, if the field
is a reference `&T` to a value of a flat kind, as `refKindOf` (M7 part 3). -/
def envRefKind (tys : Tys) (c : ClosureId) (j : Nat) : Option VTy :=
  match (tys.envs[c]?).bind (·[j]?) with
  | some (some t) =>
    match STy.unfold tys 64 (.mk t []) with
    | some (.Ref t', env) =>
      match vtyOf tys 16 (.mk t' env) with
      | some k => if k.flat then some k else none
      | none => none
    | _ => none
  | _ => none

/-- The target shape of field `j` of the environment of closure `c`, if the field is a
reference `&T` to a heavy shape, as `vrefOf` (M7 part 3, stage O4). -/
def envVRefKind (tys : Tys) (c : ClosureId) (j : Nat) : Option VTy :=
  match (tys.envs[c]?).bind (·[j]?) with
  | some (some t) =>
    match STy.unfold tys 64 (.mk t []) with
    | some (.Ref t', env) =>
      match vtyOf tys 16 (.mk t' env) with
      | some k => if k.heavy then some k else none
      | none => none
    | _ => none
  | _ => none

/-- The element kind of field `j` of the environment of closure `c`, if the field is a
`Vec<T>` with flat elements, as `vecOf` (M7 part 5: a `ByMove` capture of a `Vec`). -/
def envVecKind (tys : Tys) (c : ClosureId) (j : Nat) : Option VTy :=
  match (tys.envs[c]?).bind (·[j]?) with
  | some (some t) =>
    match vtyOf tys 16 (.mk t []) with
    | some (.vec k) => if k.flat then some k else none
    | _ => none
  | _ => none

/-- The element kind of field `j` of the environment of closure `c`, if the field is a
reference `&Slice(T)` to a slice with flat elements, as `srefOf` (stage C2: the item slice of
a parallel chain). -/
def envSRefKind (tys : Tys) (c : ClosureId) (j : Nat) : Option VTy :=
  match (tys.envs[c]?).bind (·[j]?) with
  | some (some t) =>
    match STy.unfold tys 64 (.mk t []) with
    | some (.Ref t', env) =>
      match STy.unfold tys 64 (.mk t' env) with
      | some (.Slice u, env') =>
        match vtyOf tys 16 (.mk u env') with
        | some k => if k.flat then some k else none
        | none => none
      | _ => none
    | _ => none
  | _ => none

/-- The shape of a field of an environment (M7): a value of a flat kind, a reference
to a value of a flat kind, a reference to a value of a heavy shape `k` (`VTy.heavy`), or a
`Vec` with flat elements that the closure owns (part 5), or a reference to a slice with
flat elements (stage C2). -/
inductive EnvF where
  | val (k : VTy)
  | ref (k : VTy)
  | vref (k : VTy)
  | vec (e : VTy)
  | sref (e : VTy)
  deriving DecidableEq, Repr

/-- A field that holds a `Vec` that the closure owns (M7 part 5). -/
def EnvF.isVec : EnvF → Bool
  | .vec _ => true
  | _ => false

/-- A field that holds a reference to a slice (stage C2). -/
def EnvF.isSref : EnvF → Bool
  | .sref _ => true
  | _ => false

/-- A field that holds a reference. -/
def EnvF.isRef : EnvF → Bool
  | .val _ | .vec _ | .sref _ => false
  | _ => true

/-- The shape of field `j` of the environment of closure `c`. -/
def envField (tys : Tys) (c : ClosureId) (j : Nat) : Option EnvF :=
  match envKind tys c j with
  | some k => some (.val k)
  | none =>
    match envRefKind tys c j with
    | some k => some (.ref k)
    | none =>
      match envVRefKind tys c j with
      | some e => some (.vref e)
      | none =>
        match envVecKind tys c j with
        | some e => some (.vec e)
        | none => (envSRefKind tys c j).map .sref

/-- Local `x` of body `bd` has the shape `e` of a field that a kept capture of `x` can
fill: the kind of a value local, or the target kind of a reference local. No kept
capture fills a `Vec` field (a `ByMove` capture does, part 5). -/
def LocalFits (tys : Tys) (bd : Body) (x : LocalId) : EnvF → Prop
  | .val k => kindOf tys bd x = some k
  | .ref k => refKindOf tys bd x = some k
  | .vref e => vrefOf tys bd x = some e
  | .vec _ => False
  | .sref _ => False

/-- A field that holds a capability (a `Cap` capture, step K3). -/
def fieldCap : Option EnvF → Bool
  | some (.val (.cap _)) => true
  | _ => false

theorem fieldCap_iff (o : Option EnvF) : fieldCap o = true ↔ ∃ e, o = some (.val (.cap e)) := by
  rcases o with _ | (k | k | k | k) <;> (try cases k) <;> simp [fieldCap]

/-- The `Cap` capture mode (step K3). -/
def capCap : CaptureMode → Bool
  | .Cap => true
  | _ => false

theorem capCap_iff (m : CaptureMode) : capCap m = true ↔ m = .Cap := by
  cases m <;> simp [capCap]

/-- Closure `c` has a `Vec` field in its environment (a `ByMove` capture, M7 part 5). -/
def vecEnv (tys : Tys) (c : ClosureId) : Bool :=
  (List.range (envSize tys c)).any fun j => match envField tys c j with
    | some (.vec _) => true
    | _ => false

theorem vecEnv_of {tys : Tys} {c : ClosureId} {j : Nat} {e : VTy}
    (h : envField tys c j = some (.vec e)) (hj : j < envSize tys c) : vecEnv tys c = true := by
  simp only [vecEnv, List.any_eq_true, List.mem_range]
  exact ⟨j, hj, by rw [h]⟩

/-- Each field of the environment of closure `c` is a capability (a `Cap` capture, stage
SK). A closure with no field has this property too. -/
def capEnv (tys : Tys) (c : ClosureId) : Bool :=
  (List.range (envSize tys c)).all fun j => fieldCap (envField tys c j)

theorem capEnv_at {tys : Tys} {c : ClosureId} {j : Nat} (h : capEnv tys c = true)
    (hj : j < envSize tys c) : ∃ e, envField tys c j = some (.val (.cap e)) :=
  (fieldCap_iff _).mp (List.all_eq_true.mp h j (List.mem_range.mpr hj))

/-- No closure of the sources `S` has a `Vec` field: a closure value of `S` owns no cell. -/
def noVecSrcs (tys : Tys) (S : List FnSrc) : Bool :=
  S.all fun src => match src with
    | .clo c => !vecEnv tys c
    | .item _ => true

theorem noVecSrcs_clo {tys : Tys} {S : List FnSrc} {c : ClosureId} (h : noVecSrcs tys S = true)
    (hc : FnSrc.clo c ∈ S) : vecEnv tys c = false := by
  have := List.all_eq_true.mp h _ hc
  simpa using this

/-- Proves that two frames have the same handler list. -/
macro "henv_eq" : tactic => `(tactic| first | rfl | assumption | (simp_all; done))

/-- Proves that a frame keeps its lent locals (`Frame.lent`). -/
macro "lent_eq" : tactic => `(tactic| first | rfl | assumption | (simp_all; done))

/-- The cells of a closure value in frame `f` with init state `i` (M7 parts 2 and 3): one
cell for each field of the environment. Cell `j` is the cell of a local `x` with a value
that a closure aggregate of the body captures, and `x` has the shape of field `j` (a kept
capture), and field `j` is not a capability (a copy of a capability gets a capture cell,
stage SK); or cell `j` satisfies `C c j` (a `ByRef` capture cell, `CapOk`). The handler
list of the closure is the handler list of `f` (M9). -/
def KeptOk (tys : Tys) (bd : Body) (f : Frame) (i : Cells) (C : ClosureId → Nat → Addr → Prop) :
    Val → Prop
  | .closure c cs os h => cs.length = envSize tys c ∧ (∀ (j : Nat) (hj : j < cs.length),
      (∃ (x : LocalId) (e : EnvF), capL bd c x = true ∧ f.cells[x]? = some (some cs[j]) ∧
        i.has x = true ∧ LocalFits tys bd x e ∧ envField tys c j = some e ∧
        fieldCap (envField tys c j) = false) ∨ C c j cs[j]) ∧
      (vecEnv tys c = false → os = []) ∧ h = f.henv
  | _ => True

/-- `KeptOk` holds in a new frame and init state that keep the cells and the values of
the captured locals, and for a weaker `C`. -/
theorem KeptOk.mono {tys : Tys} {bd : Body} {f f' : Frame} {i i' : Cells}
    {C C' : ClosureId → Nat → Addr → Prop} {v : Val}
    (h : KeptOk tys bd f i C v)
    (hk : ∀ (c : ClosureId) (x : LocalId) (a : Addr), (∃ cs os e, v = .closure c cs os e) →
      capL bd c x = true → (∃ e, LocalFits tys bd x e) → i.has x = true →
      f.cells[x]? = some (some a) → f'.cells[x]? = some (some a) ∧ i'.has x = true)
    (hC : ∀ c j a, C c j a → C' c j a) (hh : f'.henv = f.henv := by henv_eq) :
    KeptOk tys bd f' i' C' v := by
  cases v with
  | closure c cs os e =>
    obtain ⟨hl, hj, ho, he⟩ := h
    refine ⟨hl, fun j hjl => ?_, ho, he.trans hh.symm⟩
    rcases hj j hjl with ⟨x, k, hc, ha, hi, hx, he, hnc⟩ | hc
    · obtain ⟨ha', hi'⟩ := hk c x _ ⟨cs, os, e, rfl⟩ hc ⟨k, hx⟩ hi ha
      exact .inl ⟨x, k, hc, ha', hi', hx, he, hnc⟩
    · exact .inr (hC _ _ _ hc)
  | _ => trivial

/-- A closure with `KeptOk` in frame `f` has the handler list of `f` (M9). -/
theorem KeptOk.henv {tys : Tys} {bd : Body} {f : Frame} {i : Cells}
    {C : ClosureId → Nat → Addr → Prop} {v : Val} (h : KeptOk tys bd f i C v)
    {c : ClosureId} {cs os : List Addr} {e : HEnv} (hv : v = .closure c cs os e) : e = f.henv := by
  subst hv; exact h.2.2.2

/-- A local with a field shape is not a function local. -/
theorem fnOf_of_fits {tys : Tys} {bd : Body} {x : LocalId} {e : EnvF}
    (h : LocalFits tys bd x e) : fnOf tys bd x = false := by
  cases e with
  | val k => exact fnOf_of_kind h
  | ref k => exact fnOf_of_ref h
  | vref e => exact fnOf_of_vref h
  | vec e => exact h.elim
  | sref e => exact h.elim

/-- A local with a field shape is not a `Vec` local. -/
theorem vecOf_of_fits {tys : Tys} {bd : Body} {x : LocalId} {e : EnvF}
    (h : LocalFits tys bd x e) : vecOf tys bd x = none := by
  cases e with
  | val k => exact vecOf_of_kind h
  | ref k => exact vecOf_of_ref h
  | vref e => exact vecOf_of_vref h
  | vec e => exact h.elim
  | sref e => exact h.elim

theorem FnVal.mono {S S' : List FnSrc} {v : Val} (h : FnVal S v) (hs : ∀ x ∈ S, x ∈ S') :
    FnVal S' v := by
  rcases h with ⟨f, rfl, hf⟩ | ⟨c, cs, os, e, rfl, hc⟩
  · exact .inl ⟨f, rfl, hs _ hf⟩
  · exact .inr ⟨c, cs, os, e, rfl, hs _ hc⟩

/-- A function value of sources with no `Vec` field owns no cell. -/
theorem FnVal.own_nil {tys : Tys} {bd : Body} {f : Frame} {i : Cells}
    {C : ClosureId → Nat → Addr → Prop} {S : List FnSrc} {v : Val} (h : FnVal S v)
    (hk : KeptOk tys bd f i C v) (hn : noVecSrcs tys S = true) :
    (∃ fn, v = .fnItem fn) ∨ ∃ c cs e, v = .closure c cs [] e := by
  rcases h with ⟨fn, rfl, -⟩ | ⟨c, cs, os, e, rfl, hc⟩
  · exact .inl ⟨fn, rfl⟩
  · exact .inr ⟨c, cs, e, by rw [hk.2.2.1 (noVecSrcs_clo hn hc)]⟩

/-- A function value of sources with no `Vec` field is data. -/
theorem FnVal.flat {tys : Tys} {bd : Body} {f : Frame} {i : Cells}
    {C : ClosureId → Nat → Addr → Prop} {S : List FnSrc} {v : Val} (h : FnVal S v)
    (hk : KeptOk tys bd f i C v) (hn : noVecSrcs tys S = true) : Flat v := by
  rcases h.own_nil hk hn with ⟨fn, rfl⟩ | ⟨c, cs, e, rfl⟩ <;> simp [Flat, Data]

/-- A function value has no linear id. -/
theorem FnVal.linId {S : List FnSrc} {v : Val} (h : FnVal S v) : linIdOf v = none := by
  rcases h with ⟨f, rfl, -⟩ | ⟨c, cs, os, e, rfl, -⟩ <;> rfl

/-- A function value has no value shape. -/
theorem FnVal.not_valOk {S : List FnSrc} {v : Val} (h : FnVal S v) (k : VTy) : ¬ ValOk k v := by
  rcases h with ⟨f, rfl, -⟩ | ⟨c, cs, os, e, rfl, -⟩ <;> cases k <;> simp [ValOk]

end Weft.Safety
