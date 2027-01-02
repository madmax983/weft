/-
The check of the program fragment (Track M, stage M5): `progFragB` decides that a
set of bodies is closed under the calls of the fragment, with the annotations of
the two analyses. `progFragB_sound` gives `ProgFrag`, so `stack_step` holds for the
stacks of these bodies.
-/
import Weft.Safety.Stack
import Weft.Safety.MultiChain

namespace Weft.Safety

open Weft.Sem Weft.IR

/-- The cell analysis of body `bd`, with no environment local (M7 part 1). -/
def cellA (bd : Body) : CellAnn := (cellFix bd).map (Option.map (envClear bd))

/-- The init analysis of body `bd`, with no environment local (M7 part 1). -/
def initA (bd : Body) : CellAnn := (initFix bd).map (Option.map (envClear bd))

theorem map_envClear_noEnv {bd : Body} {a : CellAnn} {k : Nat} {t : Cells}
    (h : (a.map (Option.map (envClear bd)))[k]? = some (some t)) (l : LocalId)
    (hl : t.has l = true) : isEnvL bd l = false := by
  rw [Array.getElem?_map] at h
  cases ha : a[k]? with
  | none => rw [ha] at h; cases h
  | some o =>
    rw [ha] at h
    cases o with
    | none => cases h
    | some t' =>
      simp only [Option.map_some, Option.some.injEq] at h
      subst h
      exact envClear_noEnv hl

/-- The annotations of body `b`: the cell analysis and the init analysis. -/
def anno (env : Env) (b : BodyId) : CellAnn × CellAnn :=
  match env.prog.bodies[b]? with
  | some bd => (cellA bd, initA bd)
  | none => (#[], #[])

/-- `NoRegion` as a check. -/
def noRegionB (env : Env) (b : BodyId) : Bool := env.prog.regions.toList.all (·.body != b)

theorem noRegionB_sound (env : Env) (b : BodyId) (h : noRegionB env b = true) : NoRegion env b := by
  intro r hr
  have := List.all_eq_true.mp h r hr
  simpa using this

/-- `EntryOk` as a check, for the body `cb` of `b`. -/
def entryOkB (env : Env) (b : BodyId) (cb : Body) : Bool :=
  cb.params.toList.all (fun l => (match cb.locals[l]?.map (·.kind) with
    | some (LocalKind.Param _) => true
    | _ => false) || isEnvL cb l) &&
  cb.caps.isEmpty && cb.kont.isNone &&
  (List.range cb.locals.size).all (fun l =>
    (plainKind (cb.locals[l]?.map (·.kind)) || isEnvL cb l) && (!cb.foreign l || isEnvL cb l)) &&
  decide (cb.ret < cb.locals.size) && !isEnvL cb cb.ret && noRegionB env b &&
  (match cb.blocks[cb.entry]? with
    | some blk => !blk.cleanup
    | none => true)

theorem entryOkB_sound (env : Env) (b : BodyId) (cb : Body) (hb : env.prog.bodies[b]? = some cb)
    (h : entryOkB env b cb = true) : EntryOk env b cb := by
  simp only [entryOkB, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq,
    Bool.or_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hp, hc⟩, hk⟩, hl⟩, hr⟩, hre⟩, hreg⟩, hen⟩ := h
  refine ⟨hb, ?_, ?_, ?_, ?_, hre, ?_, hr, noRegionB_sound env b hreg, ?_⟩
  · intro l hl'
    rcases hp l hl' with hp | hp
    · left
      revert hp
      generalize cb.locals[l]?.map (·.kind) = ok
      rcases ok with _ | k
      · simp
      · cases k <;> simp
    · exact .inr hp
  · simpa using hc
  · simpa using hk
  · intro l hl'
    exact (hl l hl').1
  · intro l hf
    by_cases hlt : l < cb.locals.size
    · rcases (hl l hlt).2 with h | h
      · rw [hf] at h; cases h
      · exact h
    · simp only [Body.foreign, Body.localKind?] at hf
      rw [Array.getElem?_eq_none (Nat.le_of_not_lt hlt)] at hf
      cases hf
  · intro blk hblk
    rw [hblk] at hen
    simpa using hen

/-- A copy or a move of a whole reference local `r` with a value, not in `prot`, for a
reference parameter `l` of the same target shape: the local `r`. -/
def refArgOf (tys : Tys) (bd cb : Body) (i : Cells) (prot : List LocalId) (o : Operand)
    (l : LocalId) : Option LocalId :=
  match o with
  | .Copy ⟨r, p⟩ =>
    if p.isEmpty && i.has r && !prot.contains r && (refKindOf tys bd r).isSome &&
        refKindOf tys bd r == refKindOf tys cb l then some r else none
  | .Move ⟨r, p⟩ =>
    if keptL bd r || upvarL bd r then none else
    if p.isEmpty && i.has r && !prot.contains r && (refKindOf tys bd r).isSome &&
        refKindOf tys bd r == refKindOf tys cb l then some r else none
  | _ => none

theorem refArgOf_sound {tys : Tys} {bd cb : Body} {i : Cells} {prot : List LocalId}
    {o : Operand} {l r : LocalId} (h : refArgOf tys bd cb i prot o l = some r) :
    ∃ k : VTy, (o = .Copy ⟨r, #[]⟩ ∨ (o = .Move ⟨r, #[]⟩ ∧ keptL bd r = false ∧ upvarL bd r = false)) ∧
      i.has r = true ∧ r ∉ prot ∧ refKindOf tys bd r = some k ∧ refKindOf tys cb l = some k := by
  have key : ∀ (r' : LocalId) (p : Array Proj),
      (if p.isEmpty && i.has r' && !prot.contains r' && (refKindOf tys bd r').isSome &&
        refKindOf tys bd r' == refKindOf tys cb l then some r' else none) = some r →
      r' = r ∧ p = #[] ∧ ∃ k : VTy, i.has r = true ∧ r ∉ prot ∧
        refKindOf tys bd r = some k ∧ refKindOf tys cb l = some k := by
    intro r' p hc
    split at hc
    · rename_i hc'
      cases hc
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hc'
      obtain ⟨⟨⟨⟨hp, hr⟩, hnp⟩, hs⟩, he⟩ := hc'
      obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hs
      refine ⟨rfl, by simpa using hp, k, hr, ?_, hk, by rw [← he, hk]⟩
      simpa using hnp
    · cases hc
  cases o with
  | Copy p =>
    obtain ⟨r', p⟩ := p
    obtain ⟨rfl, rfl, k, h1, h2, h3, h4⟩ := key r' p h
    exact ⟨k, Or.inl rfl, h1, h2, h3, h4⟩
  | Move p =>
    obtain ⟨r', p⟩ := p
    simp only [refArgOf] at h
    cases hkl : keptL bd r' with
    | true => simp [hkl] at h
    | false =>
    cases hul : upvarL bd r' with
    | true => simp [hkl, hul] at h
    | false =>
      simp only [hkl, hul, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨rfl, rfl, k, h1, h2, h3, h4⟩ := key r' p h
      exact ⟨k, Or.inr ⟨rfl, hkl, hul⟩, h1, h2, h3, h4⟩
  | Const _ => simp [refArgOf] at h

/-- A function argument as a check (M7 part 4): a copy or a move of a whole function
local whose sources are sources of the parameter. The targets of the local and of each
kept receiver have values, and the local is not one that a capture cell reads. -/
def fnArgB (tys : Tys) (bd cb : Body) (i : Cells) (prot : List LocalId) (o : Operand)
    (l : LocalId) : Bool :=
  match o with
  | .Copy ⟨x, px⟩ | .Move ⟨x, px⟩ =>
    px.isEmpty && (o matches .Copy _ || (freeOf (targets tys bd) i x && !upvarL bd x)) && i.has x &&
      !(prot ++ fnProt tys bd i x).contains x && fnOf tys bd x && fnOf tys cb l &&
      ((fnSrcs tys bd).getD x []).all (fun y => ((fnSrcs tys cb).getD l []).contains y) &&
      ((targets tys bd).getD x []).all i.has &&
      (List.range i.size).all (fun y => !(keptL bd y && (vrefOf tys bd y).isSome) ||
        ((targets tys bd).getD y []).all i.has) &&
      noVecSrcs tys ((fnSrcs tys bd).getD x [])
  | _ => false

/-- The locals that a function argument protects (`fnProt`). -/
def fnArgProt (tys : Tys) (bd : Body) (i : Cells) : Operand → List LocalId
  | .Copy ⟨x, _⟩ | .Move ⟨x, _⟩ => fnProt tys bd i x
  | _ => []

theorem fnArgB_sound {tys : Tys} {bd cb : Body} {i : Cells} {prot : List LocalId}
    {o : Operand} {l : LocalId} (h : fnArgB tys bd cb i prot o l = true) :
    ∃ x : LocalId, (o = .Copy ⟨x, #[]⟩ ∨ (o = .Move ⟨x, #[]⟩ ∧ freeOf (targets tys bd) i x = true ∧
        upvarL bd x = false)) ∧
      i.has x = true ∧ x ∉ prot ++ fnProt tys bd i x ∧ fnOf tys bd x = true ∧
      fnOf tys cb l = true ∧ (∀ y ∈ (fnSrcs tys bd).getD x [], y ∈ (fnSrcs tys cb).getD l []) ∧
      (∀ z ∈ (targets tys bd).getD x [], i.has z = true) ∧
      (∀ y : LocalId, keptL bd y = true → (vrefOf tys bd y).isSome = true → y < i.size →
        ∀ z ∈ (targets tys bd).getD y [], i.has z = true) ∧
      noVecSrcs tys ((fnSrcs tys bd).getD x []) = true ∧
      fnArgProt tys bd i o = fnProt tys bd i x := by
  have tail : ∀ x, ((fnSrcs tys bd).getD x []).all (fun y => ((fnSrcs tys cb).getD l []).contains y) = true →
      ((targets tys bd).getD x []).all i.has = true →
      (List.range i.size).all (fun y => !(keptL bd y && (vrefOf tys bd y).isSome) ||
        ((targets tys bd).getD y []).all i.has) = true →
      (∀ y ∈ (fnSrcs tys bd).getD x [], y ∈ (fnSrcs tys cb).getD l []) ∧
      (∀ z ∈ (targets tys bd).getD x [], i.has z = true) ∧
      (∀ y : LocalId, keptL bd y = true → (vrefOf tys bd y).isSome = true → y < i.size →
        ∀ z ∈ (targets tys bd).getD y [], i.has z = true) := by
    intro x h1 h2 h3
    refine ⟨fun y hy => by simpa using List.all_eq_true.mp h1 y hy,
      fun z hz => List.all_eq_true.mp h2 z hz, fun y hk hv hy z hz => ?_⟩
    have := List.all_eq_true.mp h3 y (List.mem_range.mpr hy)
    simp only [hk, hv, Bool.and_self, Bool.not_true, Bool.false_or] at this
    exact List.all_eq_true.mp this z hz
  cases o with
  | Copy p =>
    obtain ⟨x, px⟩ := p
    simp only [fnArgB, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hp, -⟩, hi⟩, hxp⟩, hfx⟩, hfl⟩, h1⟩, h2⟩, h3⟩, hnv⟩ := h
    have hp' : px = #[] := by simpa using hp
    subst hp'
    exact ⟨x, .inl rfl, hi, by simpa using hxp, hfx, hfl, (tail x h1 h2 h3).1, (tail x h1 h2 h3).2.1,
      (tail x h1 h2 h3).2.2, hnv, rfl⟩
  | Move p =>
    obtain ⟨x, px⟩ := p
    simp only [fnArgB, Bool.and_eq_true, Bool.not_eq_true', Bool.false_or] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hp, hfree, hux⟩, hi⟩, hxp⟩, hfx⟩, hfl⟩, h1⟩, h2⟩, h3⟩, hnv⟩ := h
    have hp' : px = #[] := by simpa using hp
    subst hp'
    exact ⟨x, .inr ⟨rfl, hfree, hux⟩, hi, by simpa using hxp, hfx, hfl, (tail x h1 h2 h3).1,
      (tail x h1 h2 h3).2.1, (tail x h1 h2 h3).2.2, hnv, rfl⟩
  | Const _ => simp [fnArgB] at h

/-- A copy or a move of a whole receiver local `r` with a value, not in `prot`, whose
targets have a value, for a parameter `l` of the same heavy target shape (stage O4): the
local `r`. -/
def vrefArgOf (tys : Tys) (bd cb : Body) (i : Cells) (prot : List LocalId) (o : Operand)
    (l : LocalId) : Option LocalId :=
  let ok (r : LocalId) (p : Array Proj) : Bool :=
    p.isEmpty && i.has r && !prot.contains r && (vrefOf tys bd r).isSome &&
      vrefOf tys bd r == vrefOf tys cb l && ((targets tys bd).getD r []).all i.has
  match o with
  | .Copy ⟨r, p⟩ => if ok r p then some r else none
  | .Move ⟨r, p⟩ =>
    if ok r p && freeOf (targets tys bd) i r && !keptL bd r && !upvarL bd r then some r else none
  | _ => none

theorem vrefArgOf_sound {tys : Tys} {bd cb : Body} {i : Cells} {prot : List LocalId}
    {o : Operand} {l r : LocalId} (h : vrefArgOf tys bd cb i prot o l = some r) :
    ∃ k : VTy, (o = .Copy ⟨r, #[]⟩ ∨ (o = .Move ⟨r, #[]⟩ ∧
        freeOf (targets tys bd) i r = true ∧ keptL bd r = false ∧ upvarL bd r = false)) ∧
      i.has r = true ∧ r ∉ prot ∧ vrefOf tys bd r = some k ∧ vrefOf tys cb l = some k ∧
      ∀ x ∈ (targets tys bd).getD r [], i.has x = true := by
  cases o with
  | Copy p =>
    obtain ⟨r', p⟩ := p
    simp only [vrefArgOf] at h
    split at h
    · rename_i hc; cases h
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hc
      obtain ⟨⟨⟨⟨⟨hp, hr⟩, hnp⟩, hs⟩, he⟩, ht⟩ := hc
      obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hs
      have hp' : p = #[] := by simpa using hp
      subst hp'
      exact ⟨k, .inl rfl, hr, by simpa using hnp, hk, by rw [← he, hk], List.all_eq_true.mp ht⟩
    · cases h
  | Move p =>
    obtain ⟨r', p⟩ := p
    simp only [vrefArgOf] at h
    split at h
    · rename_i hc; cases h
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hc
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨hp, hr⟩, hnp⟩, hs⟩, he⟩, ht⟩, hfr⟩, hkl⟩, hu⟩ := hc
      obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hs
      have hp' : p = #[] := by simpa using hp
      subst hp'
      exact ⟨k, .inr ⟨rfl, hfr, hkl, hu⟩, hr, by simpa using hnp, hk, by rw [← he, hk],
        List.all_eq_true.mp ht⟩
    · cases h
  | Const _ => simp [vrefArgOf] at h

/-- A copy of a flat field of the environment as an argument of the kind of the
parameter (M7 part 7). -/
def envArgB (tys : Tys) (bd cb : Body) (o : Operand) (l : LocalId) : Bool :=
  match o with
  | .Copy ⟨x, px⟩ => isEnvL bd x && match px.toList with
    | [.Field j] => match envKindB tys bd j with
      | some k => kindOf tys cb l == some k
      | none => false
    | _ => false
  | _ => false

theorem envArgB_sound {tys : Tys} {bd cb : Body} {o : Operand} {l : LocalId}
    (h : envArgB tys bd cb o l = true) :
    ∃ (x : LocalId) (j : Nat) (k : VTy), o = .Copy ⟨x, #[.Field j]⟩ ∧ isEnvL bd x = true ∧
      envKindB tys bd j = some k ∧ kindOf tys cb l = some k := by
  unfold envArgB at h
  split at h
  · rename_i x px
    simp only [Bool.and_eq_true] at h
    obtain ⟨hx, h⟩ := h
    rcases px with ⟨pl⟩
    simp only at h
    split at h
    · rename_i j
      split at h
      · rename_i k hk
        exact ⟨x, j, k, rfl, hx, hk, by simpa using h⟩
      · cases h
    · cases h
  · cases h

/-- `ArgsTyped` as a check. -/
def argsTypedB (tys : Tys) (bd cb : Body) :
    List LocalId → Cells → List Operand → List LocalId → Bool
  | _, _, [], [] => true
  | prot, i, o :: os, l :: ls =>
    ((match opKindM tys bd i o, kindOf tys cb l with
      | some k, some k' => k == k'
      | _, _ => false) && o.moved.all (fun y => !prot.contains y) &&
        argsTypedB tys bd cb prot (i.run o.initOps) os ls) ||
    (match refArgOf tys bd cb i prot o l with
     | some r => !erefL bd r && !irefL tys bd r &&
       argsTypedB tys bd cb (prot ++ (targets tys bd).getD r []) (i.run o.initOps) os ls
     | none => false) ||
    (match o with
     | .Move ⟨x, px⟩ =>
       px.isEmpty && i.has x && !prot.contains x && freeOf (targets tys bd) i x &&
         !upvarL bd x &&
         (match vecOf tys bd x with
          | some e => vecOf tys cb l == some e && decide e.flat
          | none => false) &&
         argsTypedB tys bd cb prot (i.run o.initOps) os ls
     | _ => false) ||
    (fnArgB tys bd cb i prot o l &&
      argsTypedB tys bd cb (prot ++ fnArgProt tys bd i o) (i.run o.initOps) os ls) ||
    (match o with
     | .Move ⟨x, px⟩ =>
       px.isEmpty && i.has x && !prot.contains x && freeOf (targets tys bd) i x &&
         !upvarL bd x &&
         (match ownOf tys bd x with
          | some k => ownOf tys cb l == some k
          | none => false) &&
         argsTypedB tys bd cb prot (i.run o.initOps) os ls
     | _ => false) ||
    (match vrefArgOf tys bd cb i prot o l with
     | some r => argsTypedB tys bd cb (prot ++ (targets tys bd).getD r []) (i.run o.initOps) os ls
     | none => false) ||
    (envArgB tys bd cb o l && argsTypedB tys bd cb prot (i.run o.initOps) os ls) ||
    -- A copy of a local that can hold an item reference, for a parameter that can hold
    -- one (stage C2).
    (match o with
     | .Copy ⟨r, pr⟩ =>
       pr.isEmpty && i.has r && irefL tys bd r && irefL tys cb l && (refKindOf tys bd r).isSome &&
         refKindOf tys bd r == refKindOf tys cb l &&
         argsTypedB tys bd cb (prot ++ [r]) (i.run o.initOps) os ls
     | _ => false)
  | _, _, _, _ => false

theorem argsTypedB_sound (tys : Tys) (bd cb : Body) :
    ∀ (os : List Operand) (ls prot : List LocalId) (i : Cells),
    argsTypedB tys bd cb prot i os ls = true → ArgsTyped tys bd cb prot i os ls
  | [], [], _, _, _ => trivial
  | [], _ :: _, _, _, h => by simp [argsTypedB] at h
  | _ :: _, [], _, _, h => by simp [argsTypedB] at h
  | o :: os, l :: ls, prot, i, h => by
    simp only [argsTypedB, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with ((((((⟨⟨h1, hm⟩, h2⟩ | h) | h) | ⟨hf, ht⟩) | h) | h) | ⟨he, ht⟩) | h
    rotate_right
    · split at h
      · rename_i r pr
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨⟨⟨⟨⟨⟨hp, hr⟩, hir⟩, hil⟩, hs⟩, he⟩, ht⟩ := h
        have hp' : pr = #[] := by simpa using hp
        subst hp'
        obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hs
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨r, k, rfl, hr, hir, hk,
          by rw [← he, hk], hil, argsTypedB_sound tys bd cb os ls _ _ ht⟩))))))
      · cases h
    rotate_right
    · obtain ⟨x, j, k, ho, hx, hk, hl⟩ := envArgB_sound he
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨x, j, k, ho, hx, hk, hl,
        argsTypedB_sound tys bd cb os ls _ _ ht⟩))))))
    rotate_right
    · split at h
      · rename_i r hr
        obtain ⟨k, ho, hi, hp, hk, hl, ht⟩ := vrefArgOf_sound hr
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨r, k, ho, hi, hp, hk, hl, ht,
          argsTypedB_sound tys bd cb os ls _ _ h⟩)))))
      · cases h
    rotate_right
    · split at h
      · rename_i x px
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
        obtain ⟨⟨⟨⟨⟨⟨hp, hx⟩, hxp⟩, hfree⟩, hux⟩, hv⟩, ht⟩ := h
        have hp' : px = #[] := by simpa using hp
        subst hp'
        split at hv
        · rename_i k hk
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨x, k, rfl, hx, by simpa using hxp, hk,
            by simpa using hv, hfree, hux, argsTypedB_sound tys bd cb os ls _ _ ht⟩))))
        · cases hv
      · cases h
    rotate_right
    · obtain ⟨x, ho, hx, hxp, hfx, hfl, hsub, htx, hkv, hnv, hpr⟩ := fnArgB_sound hf
      rw [hpr] at ht
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨x, ho, hx, hxp, hfx, hfl, hsub, htx, hkv, hnv,
        argsTypedB_sound tys bd cb os ls _ _ ht⟩)))
    · refine Or.inl ⟨?_, ?_, argsTypedB_sound tys bd cb os ls prot _ h2⟩
      · revert h1
        generalize opKindM tys bd i o = a
        generalize kindOf tys cb l = b
        rcases a with _ | a <;> rcases b with _ | b <;> simp
        first | exact fun e => e.symm | exact fun e => ⟨a, rfl, e ▸ rfl⟩
      · intro y hy
        have := List.all_eq_true.mp hm y hy
        simpa using this
    · split at h
      · rename_i r hr
        obtain ⟨k, ho, hi, hp, hk, hl⟩ := refArgOf_sound hr
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
        exact Or.inr (Or.inl ⟨r, k, ho, hi, hp, ⟨h.1.1, h.1.2⟩, hk, hl,
          argsTypedB_sound tys bd cb os ls _ _ h.2⟩)
      · cases h
    · split at h
      · rename_i x px
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
        obtain ⟨⟨⟨⟨⟨⟨hp, hx⟩, hxp⟩, hfree⟩, hux⟩, hv⟩, ht⟩ := h
        have hp' : px = #[] := by simpa using hp
        subst hp'
        split at hv
        · rename_i e he
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hv
          exact Or.inr (Or.inr (Or.inl ⟨x, e, rfl, hx, by simpa using hxp, he, hv.1, hv.2, hfree, hux,
            argsTypedB_sound tys bd cb os ls _ _ ht⟩))
        · cases hv
      · cases h

/-- The check of the arguments of an entry call that moves a `Vec` field of the
environment first (`EntryArgs`, M7 part 5). -/
def entryArgsB (tys : Tys) (bd cb : Body) (i : Cells) : List Operand → List LocalId → Bool
  | .Move ⟨x, px⟩ :: rest, l0 :: ls =>
    isEnvL bd x && !i.has x &&
      (match px.toList with
       | [.Field j] =>
         (match envFieldB tys bd j with
          | some (.vec e) => vecOf tys cb l0 == some e &&
              argsTypedB tys bd cb [] (i.run (Operand.Move ⟨x, #[.Field j]⟩).initOps) rest ls
          | _ => false)
       | _ => false)
  | _, _ => false

theorem entryArgsB_sound {tys : Tys} {bd cb : Body} {i : Cells} {args : List Operand}
    {pars : List LocalId} (h : entryArgsB tys bd cb i args pars = true) :
    EntryArgs tys bd cb i args pars := by
  match args, pars, h with
  | .Move ⟨x, px⟩ :: rest, l0 :: ls, h =>
    simp only [entryArgsB, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨⟨hx, hi⟩, h⟩ := h
    split at h
    · rename_i j hpx
      have hpx' : px = #[.Field j] := by
        have := congrArg List.toArray hpx
        simpa using this
      subst hpx'
      split at h
      · rename_i e he
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        exact ⟨x, j, e, rest, l0, ls, rfl, rfl, hx, hi, he, h.1,
          argsTypedB_sound tys bd cb _ _ _ _ h.2⟩
      · cases h
    · cases h

/-- The check of a call of the native function `Vec.new` (M6 part 4): no arguments,
and the result goes to a whole `Vec` local. -/
def newB (env : Env) (tys : Tys) (bd : Body) (fn : FnId) (d : FnDecl) (args : Array Operand)
    (dest : Place) (n : Option BlockId) : Bool :=
  n.isSome && decide (dest.proj = #[]) && args.isEmpty && d.intrinsic.isNone &&
    (env.externs.find? (·.f == fn)).isNone && d.name == "Vec.new" &&
    (vecOf tys bd dest.local).isSome

theorem newB_sound {env : Env} {tys : Tys} {bd : Body} {fn : FnId} {d : FnDecl}
    {args : Array Operand} {dest : Place} {n : Option BlockId}
    (h : newB env tys bd fn d args dest n = true) (hd : env.prog.fns[fn]? = some d)
    (hdb : d.body = none) : NewCall env tys bd fn args dest n := by
  simp only [newB, Bool.and_eq_true, decide_eq_true_eq, Option.isSome_iff_exists,
    Option.isNone_iff_eq_none, beq_iff_eq, Array.isEmpty_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨nn, hn⟩, hp⟩, ha⟩, hi⟩, hx⟩, hnm⟩, ⟨e, he⟩⟩ := h
  exact ⟨d, nn, e, hn, hp, ha, hd, hdb, hi, hx, hnm, he⟩

/-- The check of a call of `Vec.push(move r, o)` in init state `i`. -/
def pushB (env : Env) (tys : Tys) (bd : Body) (i : Cells) (fn : FnId) (d : FnDecl)
    (args : Array Operand) (dest : Place) (n : Option BlockId) : Bool :=
  n.isSome && decide (dest.proj = #[]) && d.intrinsic.isNone &&
    (env.externs.find? (·.f == fn)).isNone && d.name == "Vec.push" &&
    kindOf tys bd dest.local == some .unit &&
    match args.toList with
    | [.Move ⟨r, pr⟩, o] =>
      pr.isEmpty && i.has r && freeOf (targets tys bd) i r &&
        ((targets tys bd).getD r []).all i.has && !keptL bd r && !upvarL bd r &&
        erefFree tys bd i &&
        (match vrefOf tys bd r with
         | some (.vec e) => decide e.flat && opKindM tys bd (i.run [.kill r]) o == some e
         | _ => false)
    | _ => false

theorem pushB_sound {env : Env} {tys : Tys} {bd : Body} {i : Cells} {fn : FnId} {d : FnDecl}
    {args : Array Operand} {dest : Place} {n : Option BlockId}
    (h : pushB env tys bd i fn d args dest n = true) (hd : env.prog.fns[fn]? = some d)
    (hdb : d.body = none) : PushCall env tys bd i fn args dest n := by
  simp only [pushB, Bool.and_eq_true, decide_eq_true_eq, Option.isSome_iff_exists,
    Option.isNone_iff_eq_none, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨nn, hn⟩, hp⟩, hi⟩, hx⟩, hnm⟩, hkl⟩, ha⟩ := h
  refine ⟨d, nn, hn, hp, hd, hdb, hi, hx, hnm, ?_⟩
  split at ha
  · rename_i r pr o hargs
    simp only [Bool.and_eq_true] at ha
    obtain ⟨⟨⟨⟨⟨⟨⟨hpr, hir⟩, hfree⟩, htg⟩, hkr⟩, hur⟩, hef⟩, hm⟩ := ha
    split at hm
    · rename_i e he
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hm
      have hpr' : pr = #[] := by simpa using hpr
      subst hpr'
      exact ⟨r, o, e, by rw [← Array.toList_inj]; simpa using hargs, hir, he, hm.1, hfree, hm.2, hkl,
        List.all_eq_true.mp htg, by simpa using hkr, by simpa using hur, hef⟩
    · cases hm
  · cases ha

/-- The check of a call of `Vec.len(move r)` in init state `i`. -/
def lenB (env : Env) (tys : Tys) (bd : Body) (i : Cells) (fn : FnId) (d : FnDecl)
    (args : Array Operand) (dest : Place) (n : Option BlockId) : Bool :=
  n.isSome && decide (dest.proj = #[]) && d.intrinsic.isNone &&
    (env.externs.find? (·.f == fn)).isNone && d.name == "Vec.len" &&
    kindOf tys bd dest.local == some .int &&
    match args.toList with
    | [.Move ⟨r, pr⟩] =>
      pr.isEmpty && i.has r && freeOf (targets tys bd) i r &&
        (match vrefOf tys bd r with
         | some (.vec _) => true
         | _ => false) &&
        ((targets tys bd).getD r []).all i.has && !keptL bd r && !upvarL bd r
    | _ => false

theorem lenB_sound {env : Env} {tys : Tys} {bd : Body} {i : Cells} {fn : FnId} {d : FnDecl}
    {args : Array Operand} {dest : Place} {n : Option BlockId}
    (h : lenB env tys bd i fn d args dest n = true) (hd : env.prog.fns[fn]? = some d)
    (hdb : d.body = none) : LenCall env tys bd i fn args dest n := by
  simp only [lenB, Bool.and_eq_true, decide_eq_true_eq, Option.isSome_iff_exists,
    Option.isNone_iff_eq_none, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨nn, hn⟩, hp⟩, hi⟩, hx⟩, hnm⟩, hkl⟩, ha⟩ := h
  refine ⟨d, nn, hn, hp, hd, hdb, hi, hx, hnm, ?_⟩
  split at ha
  · rename_i r pr hargs
    simp only [Bool.and_eq_true] at ha
    obtain ⟨⟨⟨⟨⟨⟨hpr, hir⟩, hfree⟩, he⟩, htg⟩, hkr⟩, hur⟩ := ha
    obtain ⟨e, he⟩ : ∃ e, vrefOf tys bd r = some (.vec e) := by
      split at he
      · rename_i e he'; exact ⟨e, he'⟩
      · cases he
    have hpr' : pr = #[] := by simpa using hpr
    subst hpr'
    exact ⟨r, e, by rw [← Array.toList_inj]; simpa using hargs, hir, he, hfree, hkl,
      List.all_eq_true.mp htg, by simpa using hkr, by simpa using hur⟩
  · cases ha

/-- The check of a call of `Vec.clear(move r)` in init state `i` (stage E3). -/
def clearB (env : Env) (tys : Tys) (bd : Body) (i : Cells) (fn : FnId) (d : FnDecl)
    (args : Array Operand) (dest : Place) (n : Option BlockId) : Bool :=
  n.isSome && decide (dest.proj = #[]) && d.intrinsic.isNone &&
    (env.externs.find? (·.f == fn)).isNone && d.name == "Vec.clear" &&
    kindOf tys bd dest.local == some .unit &&
    match args.toList with
    | [.Move ⟨r, pr⟩] =>
      pr.isEmpty && i.has r && freeOf (targets tys bd) i r &&
        (match vrefOf tys bd r with
         | some (.vec e) => decide e.flat
         | _ => false) &&
        ((targets tys bd).getD r []).all i.has && !keptL bd r && !upvarL bd r && erefFree tys bd i
    | _ => false

theorem clearB_sound {env : Env} {tys : Tys} {bd : Body} {i : Cells} {fn : FnId} {d : FnDecl}
    {args : Array Operand} {dest : Place} {n : Option BlockId}
    (h : clearB env tys bd i fn d args dest n = true) (hd : env.prog.fns[fn]? = some d)
    (hdb : d.body = none) : ClearCall env tys bd i fn args dest n := by
  simp only [clearB, Bool.and_eq_true, decide_eq_true_eq, Option.isSome_iff_exists,
    Option.isNone_iff_eq_none, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨nn, hn⟩, hp⟩, hi⟩, hx⟩, hnm⟩, hkl⟩, ha⟩ := h
  refine ⟨d, nn, hn, hp, hd, hdb, hi, hx, hnm, ?_⟩
  split at ha
  · rename_i r pr hargs
    simp only [Bool.and_eq_true] at ha
    obtain ⟨⟨⟨⟨⟨⟨⟨hpr, hir⟩, hfree⟩, he⟩, htg⟩, hkr⟩, hur⟩, hef⟩ := ha
    obtain ⟨e, he, hf⟩ : ∃ e, vrefOf tys bd r = some (.vec e) ∧ e.flat := by
      split at he
      · rename_i e he'; exact ⟨e, he', by simpa using he⟩
      · cases he
    have hpr' : pr = #[] := by simpa using hpr
    subst hpr'
    exact ⟨r, e, by rw [← Array.toList_inj]; simpa using hargs, hir, he, hf, hfree, hkl,
      List.all_eq_true.mp htg, by simpa using hkr, by simpa using hur, hef⟩
  · cases ha

/-- The check of a call of `Vec.par_any(move r)` in init state `i` (stage PA). -/
def anyB (env : Env) (tys : Tys) (bd : Body) (i : Cells) (fn : FnId) (d : FnDecl)
    (args : Array Operand) (dest : Place) (n : Option BlockId) : Bool :=
  n.isSome && decide (dest.proj = #[]) && d.intrinsic.isNone &&
    (env.externs.find? (·.f == fn)).isNone && d.name == "Vec.par_any" &&
    match args.toList with
    | [.Move ⟨r, pr⟩] =>
      pr.isEmpty && i.has r && freeOf (targets tys bd) i r &&
        (match vrefOf tys bd r with
         | some (.vec e) => kindOf tys bd dest.local == some e
         | _ => false) &&
        ((targets tys bd).getD r []).all i.has && !keptL bd r && !upvarL bd r && erefFree tys bd i
    | _ => false

theorem anyB_sound {env : Env} {tys : Tys} {bd : Body} {i : Cells} {fn : FnId} {d : FnDecl}
    {args : Array Operand} {dest : Place} {n : Option BlockId}
    (h : anyB env tys bd i fn d args dest n = true) (hd : env.prog.fns[fn]? = some d)
    (hdb : d.body = none) : AnyCall env tys bd i fn args dest n := by
  simp only [anyB, Bool.and_eq_true, decide_eq_true_eq, Option.isSome_iff_exists,
    Option.isNone_iff_eq_none, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨nn, hn⟩, hp⟩, hi⟩, hx⟩, hnm⟩, ha⟩ := h
  refine ⟨d, nn, hn, hp, hd, hdb, hi, hx, hnm, ?_⟩
  split at ha
  · rename_i r pr hargs
    simp only [Bool.and_eq_true] at ha
    obtain ⟨⟨⟨⟨⟨⟨⟨hpr, hir⟩, hfree⟩, he⟩, htg⟩, hkr⟩, hur⟩, hef⟩ := ha
    obtain ⟨e, he, hkl⟩ : ∃ e, vrefOf tys bd r = some (.vec e) ∧ kindOf tys bd dest.local = some e := by
      split at he
      · rename_i e he'; exact ⟨e, he', by simpa using he⟩
      · cases he
    have hpr' : pr = #[] := by simpa using hpr
    subst hpr'
    exact ⟨r, e, by rw [← Array.toList_inj]; simpa using hargs, hir, he, hfree, hkl,
      List.all_eq_true.mp htg, by simpa using hkr, by simpa using hur, hef⟩
  · cases ha

/-- The check of a call of `Slice.par_item(move t)` in init state `i` (stage C2). -/
def itemB (env : Env) (tys : Tys) (bd : Body) (i : Cells) (fn : FnId) (d : FnDecl)
    (args : Array Operand) (dest : Place) (n : Option BlockId) : Bool :=
  n.isSome && decide (dest.proj = #[]) && d.intrinsic.isNone &&
    (env.externs.find? (·.f == fn)).isNone && d.name == "Slice.par_item" &&
    match args.toList with
    | [.Move ⟨t, pt⟩] =>
      pt.isEmpty && i.has t && freeOf (targets tys bd) i t && !keptL bd t && !upvarL bd t &&
        (match srefOf tys bd t with
         | some e => refKindOf tys bd dest.local == some e
         | none => false) && irefL tys bd dest.local
    | _ => false

theorem itemB_sound {env : Env} {tys : Tys} {bd : Body} {i : Cells} {fn : FnId} {d : FnDecl}
    {args : Array Operand} {dest : Place} {n : Option BlockId}
    (h : itemB env tys bd i fn d args dest n = true) (hd : env.prog.fns[fn]? = some d)
    (hdb : d.body = none) : ItemCall env tys bd i fn args dest n := by
  simp only [itemB, Bool.and_eq_true, decide_eq_true_eq, Option.isSome_iff_exists,
    Option.isNone_iff_eq_none, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨nn, hn⟩, hp⟩, hi⟩, hx⟩, hnm⟩, ha⟩ := h
  refine ⟨d, nn, hn, hp, hd, hdb, hi, hx, hnm, ?_⟩
  split at ha
  · rename_i t pt hargs
    simp only [Bool.and_eq_true] at ha
    obtain ⟨⟨⟨⟨⟨⟨hpt, hit⟩, hfree⟩, hkt⟩, hut⟩, he⟩, hil⟩ := ha
    obtain ⟨e, he, hkl⟩ : ∃ e, srefOf tys bd t = some e ∧ refKindOf tys bd dest.local = some e := by
      split at he
      · rename_i e he'; exact ⟨e, he', by simpa using he⟩
      · cases he
    have hpt' : pt = #[] := by simpa using hpt
    subst hpt'
    exact ⟨t, e, by rw [← Array.toList_inj]; simpa using hargs, hit, he, hfree,
      by simpa using hkt, by simpa using hut, hkl, hil⟩
  · cases ha

/-- The check of a call of `Vec.append(move r, move x)` in init state `i` (stage AP). -/
def appendB (env : Env) (tys : Tys) (bd : Body) (i : Cells) (fn : FnId) (d : FnDecl)
    (args : Array Operand) (dest : Place) (n : Option BlockId) : Bool :=
  n.isSome && decide (dest.proj = #[]) && d.intrinsic.isNone &&
    (env.externs.find? (·.f == fn)).isNone && d.name == "Vec.append" &&
    kindOf tys bd dest.local == some .unit &&
    match args.toList with
    | [.Move ⟨r, pr⟩, .Move ⟨x, px⟩] =>
      pr.isEmpty && px.isEmpty && i.has r && freeOf (targets tys bd) i r &&
        ((targets tys bd).getD r []).all i.has &&
        !keptL bd r && !upvarL bd r &&
        i.has x && freeOf (targets tys bd) i x && freeOf (targets tys bd) (i.run [.kill r]) x &&
        !upvarL bd x && erefFree tys bd i &&
        (match vrefOf tys bd r with
         | some (.vec e) => decide e.flat && vecOf tys bd x == some e
         | _ => false)
    | _ => false

theorem appendB_sound {env : Env} {tys : Tys} {bd : Body} {i : Cells} {fn : FnId} {d : FnDecl}
    {args : Array Operand} {dest : Place} {n : Option BlockId}
    (h : appendB env tys bd i fn d args dest n = true) (hd : env.prog.fns[fn]? = some d)
    (hdb : d.body = none) : AppendCall env tys bd i fn args dest n := by
  simp only [appendB, Bool.and_eq_true, decide_eq_true_eq, Option.isSome_iff_exists,
    Option.isNone_iff_eq_none, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨nn, hn⟩, hp⟩, hi⟩, hx⟩, hnm⟩, hkl⟩, ha⟩ := h
  refine ⟨d, nn, hn, hp, hd, hdb, hi, hx, hnm, ?_⟩
  split at ha
  · rename_i r pr x px hargs
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at ha
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hpr, hpx⟩, hir⟩, hfr⟩, htg⟩, hkr⟩, hur⟩, hix⟩, hfx⟩, hfx1⟩, hux⟩, hef⟩, hv⟩ := ha
    obtain ⟨e, he, hf, hxe⟩ : ∃ e, vrefOf tys bd r = some (.vec e) ∧ e.flat ∧ vecOf tys bd x = some e := by
      split at hv
      · rename_i e he
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hv
        exact ⟨e, he, hv.1, hv.2⟩
      · cases hv
    have hpr' : pr = #[] := by simpa using hpr
    have hpx' : px = #[] := by simpa using hpx
    subst hpr' hpx'
    exact ⟨r, x, e, by rw [← Array.toList_inj]; simpa using hargs, hir, he, hf, hfr,
      List.all_eq_true.mp htg, hkr, hur, hix, hxe, hfx, hfx1, hux, hkl, hef⟩
  · cases ha

/-- The check of a call of `sim.clock.advance` with one constant `Duration` (stage V). -/
def advanceB (env : Env) (tys : Tys) (bd : Body) (fn : FnId) (d : FnDecl)
    (args : Array Operand) (dest : Place) (n : Option BlockId) : Bool :=
  n.isSome && decide (dest.proj = #[]) && d.intrinsic.isNone &&
    (env.externs.find? (·.f == fn)).isNone && d.name == "advance" &&
    kindOf tys bd dest.local == some .unit &&
    match args.toList with
    | [.Const (.Duration _)] => true
    | _ => false

theorem advanceB_sound {env : Env} {tys : Tys} {bd : Body} {fn : FnId} {d : FnDecl}
    {args : Array Operand} {dest : Place} {n : Option BlockId}
    (h : advanceB env tys bd fn d args dest n = true) (hd : env.prog.fns[fn]? = some d)
    (hdb : d.body = none) :
    AdvanceCall env fn args dest n ∧ kindOf tys bd dest.local = some .unit := by
  simp only [advanceB, Bool.and_eq_true, decide_eq_true_eq, Option.isSome_iff_exists,
    Option.isNone_iff_eq_none, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨nn, hn⟩, hp⟩, hi⟩, hx⟩, hnm⟩, hkl⟩, ha⟩ := h
  split at ha
  · rename_i ms hargs
    exact ⟨⟨d, nn, ms, hn, hp, hd, hdb, hi, hx, hnm, by rw [← Array.toList_inj]; simpa using hargs⟩, hkl⟩
  · cases ha

/-- The check of `SleepEnv`. -/
def sleepEnvB (env : Env) : Bool :=
  match (List.range env.tys.effects.size).find? (fun e =>
      (env.tys.effects[e]?.map (·.identity)) == some "Clock") with
  | none => true
  | some e => match env.tys.effects[e]? with
    | some d => isStd env e && d.name == "Clock" &&
        (d.ops.toList.findIdx? (·.name == "sleep")).isSome &&
        env.prog.handlers.toList.all (fun hd => hd.effect != e)
    | none => false

theorem sleepEnvB_sound {env : Env} (h : sleepEnvB env = true) : SleepEnv env := by
  intro e he
  unfold sleepEnvB at h
  rw [he] at h
  dsimp only at h
  cases hd : env.tys.effects[e]? with
  | none => rw [hd] at h; cases h
  | some d =>
    rw [hd] at h
    simp only [Bool.and_eq_true, beq_iff_eq, Option.isSome_iff_exists, List.all_eq_true,
      bne_iff_ne, ne_eq] at h
    obtain ⟨⟨⟨hstd, hn⟩, j, hj⟩, hh⟩ := h
    exact ⟨d, j, rfl, hstd, hn, hj, fun hid hd' hg =>
      hh hd' (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hg))⟩

/-- The check of a call of `sleep(o)` in init state `i` (M10 part 1). -/
def sleepB (env : Env) (tys : Tys) (bd : Body) (i : Cells) (d : FnDecl)
    (args : Array Operand) (dest : Place) (n : Option BlockId) : Bool :=
  n.isSome && decide (dest.proj = #[]) && d.intrinsic.isNone && d.name == "sleep" &&
    args.size == 1 && kindOf tys bd dest.local == some .unit && sleepEnvB env &&
    match opsKindM tys bd i args.toList with
    | some [.dur] | some [.int] => true
    | _ => false

theorem sleepB_sound {env : Env} {tys : Tys} {bd : Body} {i : Cells} {fn : FnId} {d : FnDecl}
    {args : Array Operand} {dest : Place} {n : Option BlockId}
    (h : sleepB env tys bd i d args dest n = true) (hd : env.prog.fns[fn]? = some d)
    (hdb : d.body = none) : SleepCall env tys bd i fn args dest n := by
  simp only [sleepB, Bool.and_eq_true, decide_eq_true_eq, Option.isSome_iff_exists,
    Option.isNone_iff_eq_none, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨nn, hn⟩, hp⟩, hi⟩, hnm⟩, hsz⟩, hkl⟩, hse⟩, ha⟩ := h
  split at ha
  · rename_i hk
    exact ⟨d, nn, .dur, hn, hp, hd, hdb, hi, hnm, hsz, hk, .inl rfl, hkl, sleepEnvB_sound hse⟩
  · rename_i hk
    exact ⟨d, nn, .int, hn, hp, hd, hdb, hi, hnm, hsz, hk, .inr rfl, hkl, sleepEnvB_sound hse⟩
  · cases ha

/-- The check of `RetOk`. -/
def retB (tys : Tys) (cb bd : Body) (l : LocalId) : Bool :=
  (match kindOf tys cb cb.ret with
    | some k => kindOf tys bd l == some k
    | none => false) ||
  (match vecOf tys cb cb.ret with
    | some e => vecOf tys bd l == some e
    | none => false) ||
  (match linOf tys cb cb.ret with
    | some k => linOf tys bd l == some k
    | none => false) ||
  (tskOf tys cb cb.ret && tskOf tys bd l && decide (tskShape tys cb cb.ret = tskShape tys bd l)) ||
  (match ownOf tys cb cb.ret with
    | some k => ownOf tys bd l == some k && k.notLin
    | none => false)

theorem retB_sound {tys : Tys} {cb bd : Body} {l : LocalId} (h : retB tys cb bd l = true) :
    RetOk tys cb bd l := by
  simp only [retB, Bool.or_eq_true] at h
  rcases h with (((h | h) | h) | h) | h
  · split at h
    · rename_i k hk; exact Or.inl ⟨k, hk, by simpa using h⟩
    · cases h
  · split at h
    · rename_i e he; exact Or.inr (Or.inl ⟨e, he, by simpa using h⟩)
    · cases h
  · split at h
    · rename_i k hk; exact Or.inr (Or.inr (Or.inl ⟨k, hk, by simpa using h⟩))
    · cases h
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h.1.1, h.1.2, h.2⟩)))
  · split at h
    · rename_i k hk
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨k, hk, h.1, h.2⟩)))
    · cases h

/-- The body that a source of function values calls (`SrcBody`). -/
def srcBodyB (env : Env) : FnSrc → Option BodyId
  | .item fn => (env.prog.fns[fn]?).bind (·.body)
  | .clo c => (env.prog.closures[c]?).map (·.body)

theorem srcBodyB_sound {env : Env} {src : FnSrc} {b : BodyId} (h : srcBodyB env src = some b) :
    SrcBody env src b := by
  cases src with
  | item fn =>
    simp only [srcBodyB, Option.bind_eq_some_iff] at h
    exact h
  | clo c =>
    simp only [srcBodyB, Option.map_eq_some_iff] at h
    exact h

/-- The check of a call of a source of a function local: an item or a closure whose
body is in `bs`, with arguments of the parameter kinds and a result of the kind of the
destination (M7 part 1). -/
def itemCallB (env : Env) (tys : Tys) (bs : List BodyId) (bd : Body) (i : Cells)
    (args : Array Operand) (dest : Place) (src : FnSrc) : Bool :=
  match srcBodyB env src with
  | some cb_id => match env.prog.bodies[cb_id]? with
    | some cb =>
      bs.contains cb_id && entryOkB env cb_id cb &&
        argsTypedB tys bd cb [] i args.toList (parsOf cb) && retB tys cb bd dest.local &&
        (match src with
         | .clo c => (match cb.kind with
           | .Closure c' => c' == c
           | _ => false) && !vecEnv tys c
         | .item _ => envSizeB tys cb == 0)
    | none => false
  | none => false

theorem itemCallB_sound {env : Env} {tys : Tys} {bs : List BodyId} {bd : Body} {i : Cells}
    {args : Array Operand} {dest : Place} {src : FnSrc}
    (h : itemCallB env tys bs bd i args dest src = true) :
    ∃ cb_id cb, SrcBody env src cb_id ∧ cb_id ∈ bs ∧ EntryOk env cb_id cb ∧
      ArgsTyped tys bd cb [] i args.toList (parsOf cb) ∧ RetOk tys cb bd dest.local ∧
      CalleeEnv tys src cb := by
  simp only [itemCallB] at h
  split at h
  · rename_i cb_id hsb
    split at h
    · rename_i cb hcb
      simp only [Bool.and_eq_true, List.contains_iff_mem] at h
      obtain ⟨⟨⟨⟨hm, he⟩, ha⟩, hr⟩, hz⟩ := h
      refine ⟨cb_id, cb, srcBodyB_sound hsb, hm, entryOkB_sound env cb_id cb hcb he,
        argsTypedB_sound tys bd cb _ _ _ _ ha, retB_sound hr, fun c hc => ?_, fun fn hc => ?_,
        fun c hc => ?_⟩
      · subst hc
        revert hz
        cases cb.kind <;> simp <;> exact fun h _ => h
      · subst hc; simpa using hz
      · subst hc
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hz
        exact hz.2
    · cases h
  · cases h

/-- The check of `HandledOk` (M9 part 1) for the handled body `cb` of handler `hd` with
the capability local `capL`. -/
def handledB (env : Env) (tys : Tys) (hd : HandlerDecl) (cb : Body) (capL : LocalId) : Bool :=
  cb.params.isEmpty && cb.kont.isNone &&
  (List.range cb.locals.size).all (fun l =>
    (plainKind (cb.locals[l]?.map (·.kind)) || upvarL cb l) && (!cb.foreign l || upvarL cb l)) &&
  decide (cb.ret < cb.locals.size) && !upvarL cb cb.ret && decide (capL < cb.locals.size) &&
  !upvarL cb capL &&
  (match kindOf tys cb capL with
    | some (.cap e) => decide (e = hd.effect)
    | _ => false) &&
  noRegionB env hd.handled &&
  (match cb.blocks[cb.entry]? with
    | some blk => !blk.cleanup
    | none => true) &&
  envSizeB tys cb == 0

theorem handledB_sound {env : Env} {tys : Tys} {hd : HandlerDecl} {cb : Body} {capL : LocalId}
    {e0 : EffectId} (hb : env.prog.bodies[hd.handled]? = some cb) (hc : cb.caps = #[(e0, capL)])
    (h : handledB env tys hd cb capL = true) : HandledOk env tys hd cb capL := by
  simp only [handledB, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq,
    Bool.not_eq_true', beq_iff_eq, Bool.or_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp, hk⟩, hl⟩, hr⟩, hru⟩, hcl⟩, hcu⟩, hkd⟩, hreg⟩, hen⟩, hz⟩ := h
  refine ⟨hb, by simpa using hp, ⟨e0, hc⟩, by simpa using hk, fun l hl' => (hl l hl').1, ?_, hr,
    hru, hcl, hcu, ?_, noRegionB_sound env _ hreg, ?_, hz⟩
  · intro l hf
    by_cases hlt : l < cb.locals.size
    · rcases (hl l hlt).2 with e | e
      · rw [hf] at e; cases e
      · exact e
    · simp only [Body.foreign, Body.localKind?] at hf
      rw [Array.getElem?_eq_none (Nat.le_of_not_lt hlt)] at hf
      cases hf
  · revert hkd
    cases kindOf tys cb capL with
    | none => simp
    | some k => cases k <;> simp_all
  · intro blk hblk
    rw [hblk] at hen
    simpa using hen

/-- The check of `ScopeBodyOk` (M10 part 3) for the scope body `cb` of scope `sd` with
the scope capability local `scL`. -/
def scopeBodyB (env : Env) (tys : Tys) (sd : ScopeDecl) (cb : Body) (scL : LocalId) : Bool :=
  decide (cb.params = #[scL]) && cb.caps.isEmpty && cb.kont.isNone &&
  (match cb.locals[scL]?.map (·.kind) with
    | some LocalKind.ScopeCap => true
    | _ => false) &&
  (List.range cb.locals.size).all (fun l =>
    (l == scL || plainKind (cb.locals[l]?.map (·.kind)) || upvarL cb l) &&
      (!cb.foreign l || upvarL cb l)) &&
  decide (cb.ret < cb.locals.size) && decide (cb.ret ≠ scL) && !upvarL cb cb.ret &&
  decide (scL < cb.locals.size) &&
  scpOf tys cb scL && noRegionB env sd.body &&
  (match cb.blocks[cb.entry]? with
    | some blk => !blk.cleanup
    | none => true) &&
  envSizeB tys cb == 0

theorem scopeBodyB_sound {env : Env} {tys : Tys} {sd : ScopeDecl} {cb : Body} {scL : LocalId}
    (hb : env.prog.bodies[sd.body]? = some cb) (h : scopeBodyB env tys sd cb scL = true) :
    ScopeBodyOk env tys sd cb scL := by
  simp only [scopeBodyB, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq,
    Bool.not_eq_true', beq_iff_eq, Bool.or_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp, hc⟩, hk⟩, hsk⟩, hl⟩, hr⟩, hrn⟩, hru⟩, hsl⟩, hsc⟩, hreg⟩, hen⟩, hz⟩ := h
  refine ⟨hb, hp, (by simpa using hc), (by simpa using hk), ?_, (fun l hl' hne => ?_), ?_, hr, hrn,
    hru, hsl, hsc, noRegionB_sound env _ hreg, ?_, hz⟩
  · revert hsk
    generalize cb.locals[scL]?.map (·.kind) = ok
    rcases ok with _ | k
    · simp
    · cases k <;> simp
  · rcases (hl l hl').1 with (e | e) | e
    · exact absurd e hne
    · exact .inl e
    · exact .inr e
  · intro l hf
    by_cases hlt : l < cb.locals.size
    · rcases (hl l hlt).2 with e | e
      · rw [hf] at e; cases e
      · exact e
    · simp only [Body.foreign, Body.localKind?] at hf
      rw [Array.getElem?_eq_none (Nat.le_of_not_lt hlt)] at hf
      cases hf
  · intro blk hblk
    rw [hblk] at hen
    simpa using hen

/-- The check of `UpSite` (step R2): the upvar locals of the scope body `cb` at a `Scope`
of body `bd` with the values `i`. -/
def upSiteB (tys : Tys) (bd cb : Body) (i : Cells) : Bool :=
  (List.range cb.locals.size).all fun l => match upOf cb l with
    | some x => i.has x && (kindOf tys bd x).isSome && kindOf tys bd x == kindOf tys cb l &&
        !isEnvL bd x &&
        (List.range cb.locals.size).all fun l₂ => l₂ == l || upOf cb l₂ != some x
    | none => true

theorem upSiteB_sound {tys : Tys} {bd cb : Body} {i : Cells} (h : upSiteB tys bd cb i = true) :
    UpSite tys bd cb i := by
  have H : ∀ l x, upOf cb l = some x → i.has x = true ∧ (∃ k, kindOf tys bd x = some k ∧
      kindOf tys cb l = some k) ∧ isEnvL bd x = false ∧
      ∀ l₂, upOf cb l₂ = some x → l₂ = l := by
    intro l x hx
    have := List.all_eq_true.mp h l (List.mem_range.mpr (upOf_lt hx))
    simp only [hx, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, List.all_eq_true,
      List.mem_range, Bool.or_eq_true, bne_iff_ne, ne_eq] at this
    obtain ⟨⟨⟨⟨hi, hs⟩, he⟩, hv⟩, hu⟩ := this
    refine ⟨hi, ?_, hv, fun l₂ h₂ => ?_⟩
    · obtain ⟨k, hk'⟩ := Option.isSome_iff_exists.mp hs
      exact ⟨k, hk', by rw [← he, hk']⟩
    · rcases hu l₂ (upOf_lt h₂) with e | e
      · exact e
      · exact absurd h₂ e
  exact ⟨fun l x hx => (H l x hx).1, fun l x hx => (H l x hx).2.1, fun l x hx => (H l x hx).2.2.1,
    fun l₁ l₂ x h₁ h₂ => ((H l₁ x h₁).2.2.2 l₂ h₂).symm⟩

/-- The check of a `Scope` terminator of body `bd` with the values `i` (M10 part 3): the
scope body is a body of `bs` of `ScopeBodyOk`, whose result fits the destination, and its
upvar locals pass `upSiteB`. -/
def scopeB (env : Env) (tys : Tys) (bs : List BodyId) (bd : Body) (i : Cells) (sc : ScopeId)
    (dest : Place) : Bool :=
  match env.prog.scopes[sc]? with
  | some sd => decide (dest.proj = #[]) && bs.contains sd.body &&
    (match env.prog.bodies[sd.body]? with
      | some cb => match cb.params.toList with
        | [scL] => scopeBodyB env tys sd cb scL && retB tys cb bd dest.local && upSiteB tys bd cb i
        | _ => false
      | none => false)
  | none => false

theorem scopeB_sound {env : Env} {tys : Tys} {bs : List BodyId} {bd : Body} {i : Cells}
    {sc : ScopeId} {dest : Place} (h : scopeB env tys bs bd i sc dest = true) :
    ∃ sd cb scL, env.prog.scopes[sc]? = some sd ∧ dest.proj = #[] ∧ sd.body ∈ bs ∧
      ScopeBodyOk env tys sd cb scL ∧ RetOk tys cb bd dest.local ∧ UpSite tys bd cb i := by
  unfold scopeB at h
  split at h
  · rename_i sd hsd
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at h
    obtain ⟨⟨hp, hm⟩, hb⟩ := h
    split at hb
    · rename_i cb hcb
      split at hb
      · rename_i scL _
        simp only [Bool.and_eq_true] at hb
        exact ⟨sd, cb, scL, hsd, hp, hm, scopeBodyB_sound hcb hb.1.1, retB_sound hb.1.2,
          upSiteB_sound hb.2⟩
      · cases hb
    · cases hb
  · cases h

/-- The check of the upvar locals of each clause body of handler `hd` at a `handle` of body
`bd` with the values `i` (`UpSite`). -/
def clausesB (env : Env) (tys : Tys) (hd : HandlerDecl) (bd : Body) (i : Cells) : Bool :=
  hd.clauses.toList.all fun p => match env.prog.bodies[p.2]? with
    | some cbb => upSiteB tys bd cbb i
    | none => false

theorem clausesB_sound {env : Env} {tys : Tys} {hd : HandlerDecl} {bd : Body} {i : Cells}
    (h : clausesB env tys hd bd i = true) :
    ∀ p ∈ hd.clauses.toList, ∃ cbb, env.prog.bodies[p.2]? = some cbb ∧
      UpSite tys bd cbb i := by
  intro p hp
  have := List.all_eq_true.mp h p hp
  revert this
  cases env.prog.bodies[p.2]? with
  | none => simp
  | some cbb =>
    intro this
    exact ⟨cbb, rfl, upSiteB_sound this⟩

/-- The check that the result of each clause body of handler `hd` fits local `l` of body
`bd` (M9 step B.2). -/
def clauseRetsB (env : Env) (tys : Tys) (hd : HandlerDecl) (bd : Body) (l : LocalId) : Bool :=
  hd.clauses.toList.all fun q => match env.prog.bodies[q.2]? with
    | some cq => retB tys cq bd l
    | none => false

theorem clauseRetsB_sound {env : Env} {tys : Tys} {hd : HandlerDecl} {bd : Body} {l : LocalId}
    (h : clauseRetsB env tys hd bd l = true) :
    ∀ q ∈ hd.clauses.toList, ∀ cq, env.prog.bodies[q.2]? = some cq → RetOk tys cq bd l := by
  intro q hq cq hcq
  have h1 := List.all_eq_true.mp h q hq
  rw [hcq] at h1
  exact retB_sound h1

/-- The check of the `resume` terminators of the clause bodies of handler `hd` (M9 step
B.2): each gives its result to a whole local that fits the result of the handled body
`cb` and the result of each clause body. -/
def resumesB (env : Env) (tys : Tys) (hd : HandlerDecl) (cb : Body) : Bool :=
  hd.clauses.toList.all fun p => match env.prog.bodies[p.2]? with
    | some cbb => cbb.blocks.toList.all fun blk => match blk.term.kind with
      | .Resume _ _ dest _ _ => decide (dest.proj = #[]) && retB tys cb cbb dest.local &&
        clauseRetsB env tys hd cbb dest.local
      | _ => true
    | none => false

theorem resumesB_sound {env : Env} {tys : Tys} {hd : HandlerDecl} {cb : Body}
    (h : resumesB env tys hd cb = true) :
    ∀ p ∈ hd.clauses.toList, ∀ cbb, env.prog.bodies[p.2]? = some cbb →
      ∀ (k : BlockId) (blk : Block), cbb.blocks[k]? = some blk →
      ∀ kont arg dest n u, blk.term.kind = .Resume kont arg dest n u →
      dest.proj = #[] ∧ RetOk tys cb cbb dest.local ∧
      ∀ q ∈ hd.clauses.toList, ∀ cq, env.prog.bodies[q.2]? = some cq →
        RetOk tys cq cbb dest.local := by
  intro p hp cbb hcb k blk hblk kont arg dest n u hk
  have h1 := List.all_eq_true.mp h p hp
  rw [hcb] at h1
  have h2 := List.all_eq_true.mp h1 blk (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hblk))
  rw [hk] at h2
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
  exact ⟨h2.1.1, retB_sound h2.1.2, clauseRetsB_sound h2.2⟩

/-- The check of `ProgFrag.handle` for a `handle` terminator (M9 part 1) of body `bd` with the
values `i`. -/
def handleB (env : Env) (tys : Tys) (bs : List BodyId) (bd : Body) (i : Cells) (h : HandlerId)
    (dest : Place) : Bool :=
  match env.prog.handlers[h]? with
  | some hd => decide (dest.proj = #[]) && bs.contains hd.handled && clausesB env tys hd bd i &&
    (match env.prog.bodies[hd.handled]? with
      | some cb => match cb.caps.toList with
        | [(_, capL)] => handledB env tys hd cb capL && retB tys cb bd dest.local &&
          upSiteB tys bd cb i &&
          resumesB env tys hd cb && clauseRetsB env tys hd bd dest.local
        | _ => false
      | none => false)
  | none => false

theorem handleB_sound {env : Env} {tys : Tys} {bs : List BodyId} {bd : Body} {i : Cells}
    {h : HandlerId} {dest : Place} (hh : handleB env tys bs bd i h dest = true) :
    ∃ hd cb capL, env.prog.handlers[h]? = some hd ∧ dest.proj = #[] ∧ hd.handled ∈ bs ∧
      HandledOk env tys hd cb capL ∧ RetOk tys cb bd dest.local ∧ UpSite tys bd cb i ∧
      (∀ p ∈ hd.clauses.toList, ∃ cbb, env.prog.bodies[p.2]? = some cbb ∧
        UpSite tys bd cbb i) ∧
      (∀ p ∈ hd.clauses.toList, ∀ cbb, env.prog.bodies[p.2]? = some cbb →
        ∀ (k : BlockId) (blk : Block), cbb.blocks[k]? = some blk →
        ∀ kont arg dest n u, blk.term.kind = .Resume kont arg dest n u →
        dest.proj = #[] ∧ RetOk tys cb cbb dest.local ∧
        ∀ q ∈ hd.clauses.toList, ∀ cq, env.prog.bodies[q.2]? = some cq →
          RetOk tys cq cbb dest.local) ∧
      ∀ q ∈ hd.clauses.toList, ∀ cq, env.prog.bodies[q.2]? = some cq →
        RetOk tys cq bd dest.local := by
  unfold handleB at hh
  split at hh
  · rename_i hd hhd
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at hh
    obtain ⟨⟨⟨hp, hm⟩, hcl⟩, hb⟩ := hh
    split at hb
    · rename_i cb hcb
      split at hb
      · rename_i e0 capL hcs
        simp only [Bool.and_eq_true] at hb
        have hc : cb.caps = #[(e0, capL)] := by
          rcases hcaps : cb.caps with ⟨xs⟩
          rw [hcaps] at hcs
          simp only at hcs
          rw [hcs]
        exact ⟨hd, cb, capL, hhd, hp, hm, handledB_sound hcb hc hb.1.1.1.1, retB_sound hb.1.1.1.2,
          upSiteB_sound hb.1.1.2, clausesB_sound hcl, resumesB_sound hb.1.2, clauseRetsB_sound hb.2⟩
      · cases hb
    · cases hb
  · cases hh

/-- The check of `ClauseOk` (M9 step B.2) for clause body `cb` (body `b`) with the
continuation local `kl`. -/
def clauseOkB (env : Env) (tys : Tys) (b : BodyId) (cb : Body) (kl : LocalId) : Bool :=
  cb.params.toList.all (fun l => match cb.locals[l]?.map (·.kind) with
    | some (LocalKind.Param _) => true
    | _ => false) &&
  cb.caps.isEmpty &&
  (match cb.kont with
    | some (kl', _) => decide (kl' = kl)
    | none => false) &&
  (List.range cb.locals.size).all (fun l =>
    (plainKind (cb.locals[l]?.map (·.kind)) || upvarL cb l) && (!cb.foreign l || upvarL cb l)) &&
  decide (cb.ret < cb.locals.size) && !upvarL cb cb.ret && decide (kl < cb.locals.size) &&
  !upvarL cb kl && kontOf tys cb kl &&
  noRegionB env b &&
  (match cb.blocks[cb.entry]? with
    | some blk => !blk.cleanup
    | none => true) &&
  envSizeB tys cb == 0 && decide (kl ≠ cb.ret) && !cb.params.toList.contains kl &&
  freeOf (targets tys (noKont cb)) (entryI (noKont cb)) kl &&
  capFree tys (noKont cb) (entryI (noKont cb)) kl

theorem clauseOkB_sound {env : Env} {tys : Tys} {b : BodyId} {cb : Body} {kl : LocalId}
    (hb : env.prog.bodies[b]? = some cb) (h : clauseOkB env tys b cb kl = true) :
    ClauseOk env tys b cb kl := by
  simp only [clauseOkB, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq,
    Bool.not_eq_true', beq_iff_eq, Bool.or_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp, hc⟩, hk⟩, hl⟩, hr⟩, hru⟩, hkl⟩, hklu⟩, hkd⟩, hreg⟩, hen⟩, hz⟩, hkr⟩, hkp⟩, hfr⟩,
    hcf⟩ := h
  refine ⟨hb, fun l hl' => ?_, by simpa using hc, ?_, fun l hl' => (hl l hl').1, fun l hf => ?_, hr,
    hru, hklu, hkl, hkd, noRegionB_sound env _ hreg, fun blk hblk => ?_, hz, hkr, ?_, hfr, hcf⟩
  · have := hp l hl'
    revert this
    cases cb.locals[l]?.map (·.kind) with
    | none => simp
    | some k => cases k <;> simp
  · revert hk
    cases cb.kont with
    | none => simp
    | some p =>
      obtain ⟨kl', t⟩ := p
      simp only [decide_eq_true_eq]
      rintro rfl
      exact ⟨t, rfl⟩
  · by_cases hlt : l < cb.locals.size
    · rcases (hl l hlt).2 with e | e
      · rw [hf] at e; cases e
      · exact e
    · simp only [Body.foreign, Body.localKind?] at hf
      rw [Array.getElem?_eq_none (Nat.le_of_not_lt hlt)] at hf
      cases hf
  · rw [hblk] at hen; simpa using hen
  · simpa using hkp

/-- The check of `ResumeIn` (M9 step B.2, U5g.7). -/
def resumeInB (tys : Tys) (cb : Body) (ia : CellAnn) (vk : VTy) (b : BlockId) : Bool :=
  match cb.blocks[b]?, ia[b]? with
  | some blk, some (some i0) => match blk.term.kind with
    | .Resume ⟨_, pk⟩ arg ⟨_, pd⟩ _ _ => pk.isEmpty && pd.isEmpty &&
      decide (opKindM tys cb (i0.run (stmtsInit blk blk.stmts.size)) arg = some vk)
    | _ => false
  | _, _ => false

theorem resumeInB_sound {tys : Tys} {cb : Body} {ia : CellAnn} {vk : VTy} {b : BlockId}
    (h : resumeInB tys cb ia vk b = true) : ResumeIn tys cb ia vk b := by
  unfold resumeInB at h
  split at h
  · rename_i blk i0 hb hi
    split at h
    · rename_i kl pk arg l pd n u hk
      simp only [Bool.and_eq_true, Array.isEmpty_iff, decide_eq_true_eq] at h
      obtain ⟨⟨rfl, rfl⟩, hv⟩ := h
      exact ⟨blk, i0, kl, arg, l, n, u, hb, hi, hk, hv⟩
    · cases h
  · cases h

theorem plainL_none {tys : Tys} {bd : Body} {l : LocalId} (h : bd.locals[l]? = none) :
    plainL tys bd l = true := by
  simp [plainL, vecOf, ownOf, fnOf, tskOf, h]

/-- The terminator is not a `Scope` (M10 part 2). -/
def notScopeB : TermKind → Bool
  | .Scope .. => false
  | _ => true

/-- The check of `NoScopeTerm`. -/
def noScopeB (bd : Body) : Bool := bd.blocks.all fun blk => notScopeB blk.term.kind

theorem noScopeB_sound {bd : Body} (h : noScopeB bd = true) : NoScopeTerm bd := by
  intro b blk sc d n u hblk e
  have hlt : b < bd.blocks.size := lt_of_getElem? hblk
  rw [Array.getElem?_eq_getElem hlt] at hblk; cases hblk
  have := (Array.all_eq_true.mp h) b hlt
  rw [e] at this; cases this

def notSpawnB : TermKind → Bool
  | .Spawn .. => false
  | .Fork .. => false
  | _ => true

/-- The check of `NoSpawnTerm`. -/
def noSpawnB (bd : Body) : Bool := bd.blocks.all fun blk => notSpawnB blk.term.kind

theorem noSpawnB_sound {bd : Body} (h : noSpawnB bd = true) : NoSpawnTerm bd := by
  refine ⟨fun b blk st sc t d n hblk e => ?_, fun b blk sites brs d n u hblk e => ?_⟩
  all_goals
    have hlt : b < bd.blocks.size := lt_of_getElem? hblk
    rw [Array.getElem?_eq_getElem hlt] at hblk; cases hblk
    have := (Array.all_eq_true.mp h) b hlt
    rw [e] at this; cases this

/-- The Bool check of `LeafT`. -/
def leafTB : TermKind → Bool
  | .Return | .UnwindExit | .Unreachable | .Goto _ | .Switch .. => true
  | _ => false

theorem leafTB_of {k : TermKind} (h : LeafT k) : leafTB k = true := by
  rcases h with rfl | rfl | rfl | ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩ <;> rfl

theorem leafTB_sound {k : TermKind} (h : leafTB k = true) : LeafT k := by
  unfold LeafT
  cases k <;> simp only [leafTB, Bool.false_eq_true] at h
  · exact .inr (.inr (.inr (.inl ⟨_, rfl⟩)))
  · exact .inr (.inr (.inr (.inr ⟨_, _, _, rfl⟩)))
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · exact .inr (.inr (.inl rfl))

/-- The Bool check of `RootT` (U5f.6a). -/
def rootTB (env : Env) (bd : Body) : TermKind → Bool
  | .Perform cap _ _ _ _ _ => match capE env.tys bd cap with
    | some e => match env.tys.effects[e]? with
      | some d => isStd env e && d.name != "Fail" &&
          env.prog.handlers.toList.all (fun hd => hd.effect != e)
      | none => false
    | none => false
  | _ => false

theorem rootTB_sound {env : Env} {bd : Body} {k : TermKind} (h : rootTB env bd k = true) :
    RootT env bd k := by
  unfold rootTB at h
  split at h
  · rename_i cap op args dest n u
    split at h
    · rename_i e he
      split at h
      · rename_i d hd
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true] at h
        exact ⟨cap, op, args, dest, n, u, e, d, rfl, he, hd, h.1.1, h.1.2, fun hid hdl hh =>
          h.2 hdl (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hh))⟩
      · cases h
    · cases h
  · cases h

theorem rootTB_of {env : Env} {bd : Body} {k : TermKind} (h : RootT env bd k) :
    rootTB env bd k = true := by
  obtain ⟨cap, op, args, dest, n, u, e, d, rfl, he, hd, hs, hn, hh⟩ := h
  simp only [rootTB, he, hd, hs, Bool.true_and, bne_iff_ne, ne_eq, Bool.and_eq_true,
    List.all_eq_true]
  refine ⟨hn, fun hdl hm => ?_⟩
  obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hm)
  exact hh i _ (Array.getElem?_eq_getElem hi)

/-- The check of `NoSpawnE`: no body of the program spawns. -/
def noSpawnEB (env : Env) : Bool := env.prog.bodies.all noSpawnB

theorem noSpawnEB_sound {env : Env} (h : noSpawnEB env = true) : NoSpawnE env := by
  intro b bd hb
  have hlt : b < env.prog.bodies.size := lt_of_getElem? hb
  rw [Array.getElem?_eq_getElem hlt] at hb; cases hb
  exact noSpawnB_sound ((Array.all_eq_true.mp h) b hlt)

/-- The check of `NoKidsE`: no body of the program spawns or makes a scope. -/
def noKidsEB (env : Env) : Bool :=
  noSpawnEB env && env.prog.bodies.all fun bd =>
    noScopeB bd && (List.range bd.locals.size).all fun l => !upvarL bd l

/-- The check of `NoUpE`: no body of the program has an upvar local. -/
def noUpEB (env : Env) : Bool :=
  env.prog.bodies.all fun bd => (List.range bd.locals.size).all fun l => !upvarL bd l

theorem noUpEB_sound {env : Env} (h : noUpEB env = true) : NoUpE env := by
  intro b bd hb l
  have hlt : b < env.prog.bodies.size := lt_of_getElem? hb
  rw [Array.getElem?_eq_getElem hlt] at hb; cases hb
  have h2 := (Array.all_eq_true.mp h) b hlt
  by_cases hl : l < env.prog.bodies[b].locals.size
  · simpa using List.all_eq_true.mp h2 l (List.mem_range.mpr hl)
  · unfold upvarL; rw [Array.getElem?_eq_none (Nat.le_of_not_lt hl)]; rfl

theorem noKidsEB_sound {env : Env} (h : noKidsEB env = true) : NoKidsE env := by
  simp only [noKidsEB, Bool.and_eq_true] at h
  refine ⟨noSpawnEB_sound h.1, fun b bd hb => ?_⟩
  have hlt : b < env.prog.bodies.size := lt_of_getElem? hb
  rw [Array.getElem?_eq_getElem hlt] at hb; cases hb
  have h2 := (Array.all_eq_true.mp h.2) b hlt
  simp only [Bool.and_eq_true] at h2
  refine ⟨noScopeB_sound h2.1, fun l => ?_⟩
  by_cases hl : l < env.prog.bodies[b].locals.size
  · simpa using List.all_eq_true.mp h2.2 l (List.mem_range.mpr hl)
  · unfold upvarL; rw [Array.getElem?_eq_none (Nat.le_of_not_lt hl)]; rfl

/-- Each local of body `bd` is a local that the unwinder drops. -/
def allUnwLB (tys : Tys) (bd : Body) : Bool :=
  (List.range bd.locals.size).all fun l => unwL tys bd l

theorem allUnwLB_sound {tys : Tys} {bd : Body} (h : allUnwLB tys bd = true) :
    ∀ l, unwL tys bd l = true := by
  intro l
  simp only [allUnwLB, List.all_eq_true, List.mem_range] at h
  by_cases hl : l < bd.locals.size
  · exact h l hl
  · exact unwL_of_plainL (plainL_none (Array.getElem?_eq_none (Nat.le_of_not_lt hl)))

/-- The statements of block `blk` are `Live` statements of locals that are not the
continuation local. -/
def liveOnlyB (cb : Body) (blk : Block) : Bool :=
  blk.stmts.all fun st => match st.kind with
    | .Live l => match cb.kont with
      | some (kl, _) => kl != l
      | none => true
    | _ => false

theorem liveOnlyB_sound {cb : Body} {blk : Block} (h : liveOnlyB cb blk = true) :
    ∀ (j : Nat) (hj : j < blk.stmts.size), ∃ l, blk.stmts[j].kind = .Live l ∧
      ∀ t, cb.kont ≠ some (l, t) := by
  intro j hj
  unfold liveOnlyB at h
  rw [Array.all_eq_true] at h
  have h1 := h j hj
  split at h1
  · rename_i l hl
    refine ⟨l, hl, fun t e => ?_⟩
    rw [e] at h1
    simp at h1
  · cases h1

/-- The arguments are constants. -/
def constArgsB (args : Array Operand) : Bool :=
  args.toList.all fun o => match o with
    | .Const _ => true
    | _ => false

theorem constArgsB_sound {args : Array Operand} (h : constArgsB args = true) :
    ∀ o ∈ args.toList, ∃ c, o = .Const c := by
  intro o ho
  unfold constArgsB at h
  rw [List.all_eq_true] at h
  have h1 := h o ho
  split at h1
  · exact ⟨_, rfl⟩
  · cases h1

/-- The pad of block `blk` starts with `UnwindKont` of the continuation local. -/
def padKB (cb : Body) (blk : Block) : Bool :=
  match blk.term.kind.unwindSucc with
  | some p => match cb.blocks[p]? with
    | some pblk => match pblk.stmts[0]? with
      | some st => match st.kind, cb.kont with
        | .UnwindKont kl, some (kl', _) => kl == kl'
        | _, _ => false
      | none => false
    | none => false
  | none => false

theorem padKB_sound {cb : Body} {blk : Block} (h : padKB cb blk = true) :
    ∃ (p : BlockId) (pblk : Block) (st : Stmt) (kl : LocalId) (t : Bool),
      blk.term.kind.unwindSucc = some p ∧ cb.blocks[p]? = some pblk ∧ pblk.stmts[0]? = some st ∧
      st.kind = .UnwindKont kl ∧ cb.kont = some (kl, t) := by
  unfold padKB at h
  split at h
  · rename_i p hp
    split at h
    · rename_i pblk hpb
      split at h
      · rename_i st hst
        split at h
        · rename_i kl kl' t hk hkt
          simp only [beq_iff_eq] at h
          subst h
          exact ⟨p, pblk, st, kl, t, hp, hpb, hst, hk, hkt⟩
        · cases h
      · cases h
    · cases h
  · cases h

/-- The check of `SleepPad` (U5g.7 part 3). -/
def sleepPadB (cb : Body) (b : BlockId) (blk : Block) (args : Array Operand) : Bool :=
  decide (b = cb.entry) && decide (cb.entry = 0) && liveOnlyB cb blk && constArgsB args &&
    padKB cb blk

theorem sleepPadB_sound {cb : Body} {b : BlockId} {blk : Block} {args : Array Operand}
    (h : sleepPadB cb b blk args = true) : SleepPad cb b blk args := by
  simp only [sleepPadB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  exact ⟨h1, h2, liveOnlyB_sound h3, constArgsB_sound h4, padKB_sound h5⟩

/-- The check of `SleepPre` without the next block (U5g.7 parts 2 and 3): block `b` calls
`sleep`, it has no pad and each local is `unwL`, or it has the pad of `SleepPad`. -/
def sleepPreB (env : Env) (tys : Tys) (cb : Body) (ia : CellAnn) (b : BlockId) (blk : Block) :
    Bool :=
  match blk.term.kind with
  | .Call (.Fn fn _) args dest _ (some nn) _ =>
    (blk.term.kind.unwindSucc.isNone && allUnwLB tys cb || sleepPadB cb b blk args) &&
    (match ia[b]?, env.prog.fns[fn]? with
      | some (some i0), some d =>
        d.body.isNone && sleepB env tys cb (i0.run (stmtsInit blk blk.stmts.size)) d args dest (some nn)
      | _, _ => false)
  | _ => false

theorem sleepPreB_sound {env : Env} {tys : Tys} {cb : Body} {ia : CellAnn} {P : BlockId → Prop}
    {b : BlockId} {blk : Block} {fn : FnId} {ty : Array TyId} {args : Array Operand}
    {dest : Place} {caps : CapArgs} {nn : BlockId} {u : Option BlockId}
    (hk : blk.term.kind = .Call (.Fn fn ty) args dest caps (some nn) u)
    (h : sleepPreB env tys cb ia b blk = true) (hlt : b < nn) (hP : P nn) :
    SleepPre env tys cb ia P b blk := by
  unfold sleepPreB at h
  rw [hk] at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, Option.isNone_iff_eq_none] at h
  obtain ⟨hu, h⟩ := h
  have hpad : (blk.term.kind.unwindSucc = none ∧ ∀ l, unwL tys cb l = true) ∨
      SleepPad cb b blk args := by
    rcases hu with ⟨hu, hl⟩ | hu
    · exact .inl ⟨by rw [hk]; exact hu, allUnwLB_sound hl⟩
    · exact .inr (sleepPadB_sound hu)
  split at h
  · rename_i i0 d hi hd
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at h
    exact ⟨fn, ty, args, dest, caps, nn, u, i0, hk, hpad, hi,
      sleepB_sound h.2 hd h.1, hlt, hP⟩
  · cases h

/-- The check of `HasMulti`: an effect of the program has a `multi` operation. -/
def hasMultiB (env : Env) : Bool :=
  env.tys.effects.toList.any fun d => d.ops.toList.any (·.multi)

theorem hasMultiB_of {env : Env} (h : HasMulti env) : hasMultiB env = true := by
  obtain ⟨e, d, op, od, he, hop, hm⟩ := h
  unfold hasMultiB
  refine List.any_eq_true.mpr ⟨d, Array.mem_toList_iff.mpr (Array.mem_of_getElem? he),
    List.any_eq_true.mpr ⟨od, Array.mem_toList_iff.mpr (Array.mem_of_getElem? hop), hm⟩⟩

/-- The check of `KStrict` (stage MM). -/
def kstrictB (tys : Tys) (bd : Body) (blk : Block) : Bool :=
  blk.stmts.toList.all (fun st => regionStmtB tys bd st.kind) &&
  match blk.term.kind with
  | .Resume .. => true
  | .Call _ args d _ _ _ => args.toList.all (fun o => match o with
      | .Const _ => true
      | _ => false) && match bd.kont with
    | some (kl, _) => d.local != kl
    | none => true
  | _ => false

theorem kstrictB_sound {tys : Tys} {bd : Body} {blk : Block} (h : kstrictB tys bd blk = true) :
    KStrict tys bd blk := by
  unfold kstrictB at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨hs, ht⟩ := h
  refine ⟨fun j hj => regionStmtB_sound (hs _ (Array.mem_toList_iff.mpr (Array.getElem_mem hj))), ?_⟩
  revert ht
  cases blk.term.kind with
  | Resume ko arg dest n u => intro _; exact .inl ⟨ko, arg, dest, n, u, rfl⟩
  | Call cal args dest caps n u =>
    intro ht
    simp only [Bool.and_eq_true, List.all_eq_true] at ht
    obtain ⟨hc, ht⟩ := ht
    refine .inr ⟨cal, args, dest, caps, n, u, rfl, fun o ho => ?_, fun t e => ?_⟩
    · have := hc o ho
      revert this
      cases o with
      | Const c => intro _; exact ⟨c, rfl⟩
      | _ => simp
    · rw [e] at ht
      simp at ht
  | _ => simp

/-- The check of `NoSleepT` (stage N). -/
def noSleepTB (env : Env) (bd : Body) : Bool :=
  bd.blocks.all fun blk => match blk.term.kind with
    | .Call (.Fn fn _) .. => match env.prog.fns[fn]? with
      | some d => !(d.body.isNone && d.intrinsic.isNone && d.name == "sleep")
      | none => true
    | _ => true

theorem noSleepTB_sound {env : Env} {bd : Body} (h : noSleepTB env bd = true) :
    NoSleepT env bd := by
  intro b blk hb ⟨fn, ty, args, dest, caps, n, u, d, hk, hd, hdb, hin, hnm⟩
  have hlt : b < bd.blocks.size := lt_of_getElem? hb
  have := (Array.all_eq_true.mp h) b hlt
  rw [show bd.blocks[b] = blk from Option.some.inj ((Array.getElem?_eq_getElem hlt).symm.trans hb),
    hk] at this
  simp only [hd, hdb, hin, hnm, Option.isNone_none, beq_self_eq_true, Bool.and_self,
    Bool.not_true] at this
  cases this

/-- The check of `NestTerm`. -/
def nestTermB (env : Env) (bd : Body) : TermKind → Bool
  | .Goto _ => true
  | .Return => true
  | .Perform cap _ args dest _ _ => (match capE env.tys bd cap with
    | some e => !isStd env e
    | none => false) && (args.toList.all fun o => match o, bd.kont with
      | .Move p, some (kl, _) => p.local != kl
      | _, _ => true) && match bd.kont with
      | some (kl, _) => dest.local != kl
      | none => true
  | _ => false

theorem nestTermB_sound {env : Env} {bd : Body} {k : TermKind} (h : nestTermB env bd k = true) :
    NestTerm env bd k := by
  cases k with
  | Goto _ => trivial
  | Return => trivial
  | Perform cap _ args dest _ _ =>
    simp only [nestTermB, Bool.and_eq_true] at h
    obtain ⟨⟨h1, h2⟩, h4⟩ := h
    split at h1
    · rename_i e he
      refine ⟨e, he, by simpa using h1, fun o ho p hp kl t hk => ?_, fun kl t hk => ?_⟩
      · have h3 := List.all_eq_true.mp h2 o ho
        subst hp
        simp only [hk, bne_iff_ne, ne_eq] at h3
        exact h3
      · simp only [hk, bne_iff_ne, ne_eq] at h4
        exact h4
    · cases h1
  | _ => simp [nestTermB] at h

/-- The check of `NestOp` (stage N). -/
def nestOpB (env : Env) (tys : Tys) (e : EffectId) (op : OpIdx) : Bool :=
  !isStd env e && (match env.tys.effects[e]? with
    | some d => match d.ops[op]? with
      | some od => !od.multi
      | none => false
    | none => false) &&
  env.prog.handlers.toList.all fun hd => hd.effect != e ||
    hd.clauses.toList.all fun p => p.1 != op || match env.prog.bodies[p.2]? with
      | some cbb => cbb.blocks.any (fun blk => !blk.cleanup && match blk.term.kind with
            | .Resume .. => true
            | _ => false) && noSleepTB env cbb && (preRegion cbb).contains cbb.entry &&
          (preRegion cbb).all fun b => match cbb.blocks[b]? with
            | some blk => blk.stmts.toList.all (fun st => regionStmtB tys cbb st.kind) &&
                match blk.term.kind with
                | .Resume .. => true
                | k => k.normalSuccs.all (preRegion cbb).contains && nestTermB env cbb k
            | none => true
      | none => false

theorem nestOpB_sound {env : Env} {tys : Tys} {e : EffectId} {op : OpIdx}
    (h : nestOpB env tys e op = true) : NestOp env tys e op := by
  simp only [nestOpB, Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨hs, hd⟩, hh⟩ := h
  refine ⟨hs, ?_, fun hid hd' hhd he p hp hop => ?_⟩
  · split at hd
    · rename_i d hed
      split at hd
      · rename_i od hod
        simp only [Bool.not_eq_true'] at hd
        exact ⟨d, od, hed, hod, hd⟩
      · cases hd
    · cases hd
  · have h1 := List.all_eq_true.mp hh hd' (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hhd))
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, he, not_true_eq_false, false_or] at h1
    have h2 := List.all_eq_true.mp h1 p hp
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, hop, not_true_eq_false, false_or] at h2
    split at h2
    · rename_i cbb hcb
      simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at h2
      obtain ⟨⟨⟨hr, hns⟩, hen⟩, hreg⟩ := h2
      unfold NestBody
      refine ⟨cbb, hcb, ?_, noSleepTB_sound hns, hen, fun b blk hb hblk => ?_⟩
      · obtain ⟨j, hj, e1⟩ := Array.any_eq_true.mp hr
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at e1
        obtain ⟨hcl, hres⟩ := e1
        split at hres
        · rename_i ko arg dest n u hk
          exact ⟨j, _, ko, arg, dest, n, u, Array.getElem?_eq_getElem hj, hcl, hk⟩
        · cases hres
      · have h3 := hreg b hb
        rw [hblk] at h3
        simp only [Bool.and_eq_true] at h3
        obtain ⟨h3, h4⟩ := h3
        refine ⟨fun j hj => regionStmtB_sound (List.all_eq_true.mp h3 _
          (Array.mem_toList_iff.mpr (Array.getElem_mem hj))), fun hnr => ?_⟩
        split at h4
        · rename_i ko arg dest n u e
          exact absurd e (hnr ko arg dest n u)
        · rename_i e
          simp only [Bool.and_eq_true] at h4
          exact ⟨fun m hm => List.contains_iff_mem.mp (List.all_eq_true.mp h4.1 m hm),
            nestTermB_sound h4.2⟩
    · cases h2

/-- The check of `NoTmFn` (stage N). -/
def noTmFnB (env : Env) : Bool :=
  env.prog.fns.toList.all fun d => !(d.body.isNone && match d.intrinsic with
    | some .WithTimeout => true
    | _ => false)

theorem noTmFnB_sound {env : Env} (h : noTmFnB env = true) : NoTmFn env := by
  intro fn d hd ⟨hb, hi⟩
  have h1 := List.all_eq_true.mp h d (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hd))
  simp [hb, hi] at h1

/-- The check of the `perform` of `NestFwd`, without the next block (stage N). -/
def nestFwdB (env : Env) (tys : Tys) (cb : Body) : TermKind → Bool
  | .Perform cap op _ _ _ _ => !hasMultiB env && noTmFnB env && match capE env.tys cb cap with
    | some e => nestOpB env tys e op
    | none => false
  | _ => false

theorem nestFwdB_sound {env : Env} {tys : Tys} {cb : Body} {P : BlockId → Prop} {b : BlockId}
    {k : TermKind} (h : nestFwdB env tys cb k = true)
    (hn : ∀ cap op args dest n u, k = .Perform cap op args dest n u → b < n ∧ P n) :
    NestFwd env tys cb P b k := by
  cases k with
  | Perform cap op args dest n u =>
    simp only [nestFwdB, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨⟨hnm, htm⟩, h⟩ := h
    split at h
    · rename_i e he
      obtain ⟨h1, h2⟩ := hn cap op args dest n u rfl
      refine ⟨cap, op, args, dest, n, u, rfl, h1, h2, fun e' he' => ?_,
        (fun hm => by rw [hasMultiB_of hm] at hnm; cases hnm), noTmFnB_sound htm⟩
      rw [he] at he'; cases he'
      exact nestOpB_sound h
    · cases h
  | _ => simp [nestFwdB] at h

/-- The check of `PlainB` (U5g.2). -/
def plainBB (env : Env) (b : BodyId) : Bool :=
  match env.prog.bodies[b]? with
  | some bd => (List.range bd.blocks.size).all fun j => match bd.blocks[j]? with
    | some blk => blk.cleanup || match blk.term.kind with
      | .Goto n => decide (j < n)
      | .Switch _ arms d => decide (j < d) && arms.toList.all (fun q => decide (j < q.2))
      | .Return => true
      | .Unreachable => true
      | _ => false
    | none => true
  | none => true

theorem plainBB_sound {env : Env} {b : BodyId} (h : plainBB env b = true) : PlainB env b := by
  intro bd hb j blk hblk hcl
  unfold plainBB at h
  rw [hb] at h
  simp only [List.all_eq_true, List.mem_range] at h
  have h1 := h j (lt_of_getElem? hblk)
  simp only [hblk, hcl, Bool.false_or] at h1
  split at h1
  · rename_i n hk
    exact .inl ⟨n, hk, of_decide_eq_true h1⟩
  · rename_i o arms d hk
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h1
    exact .inr (.inl ⟨o, arms, d, hk, h1.1, h1.2⟩)
  · rename_i hk
    exact .inr (.inr (.inl hk))
  · rename_i hk
    exact .inr (.inr (.inr hk))
  · cases h1

/-- The check of `CallFwd` without the next block (U5g.2): a call of an item with a plain
body, to a destination that is no task handle, in a program with no `multi` operation. -/
def callFwdB (env : Env) (tys : Tys) (cb : Body) : TermKind → Bool
  | .Call (.Fn fn _) _ dest _ (some _) _ => match env.prog.fns[fn]? with
    | some d => match d.body with
      | some cbi => plainBB env cbi && !tskOf tys cb dest.local && !hasMultiB env
      | none => false
    | none => false
  | _ => false

theorem callFwdB_sound {env : Env} {tys : Tys} {cb : Body} {P : BlockId → Prop} {b : BlockId}
    {k : TermKind} {fn : FnId} {ty : Array TyId} {args : Array Operand} {dest : Place}
    {caps : CapArgs} {nn : BlockId} {u : Option BlockId}
    (hk : k = .Call (.Fn fn ty) args dest caps (some nn) u)
    (h : callFwdB env tys cb k = true) (hlt : b < nn) (hP : P nn) :
    CallFwd env tys cb P b k := by
  subst hk
  cases hd : env.prog.fns[fn]? with
  | none => simp [callFwdB, hd] at h
  | some d =>
    cases hdb : d.body with
    | none => simp [callFwdB, hd, hdb] at h
    | some cbi =>
      simp only [callFwdB, hd, hdb, Bool.and_eq_true, Bool.not_eq_true'] at h
      obtain ⟨⟨hpl, htd⟩, hnm⟩ := h
      exact ⟨fn, ty, args, dest, caps, nn, u, d, cbi, rfl, hd, hdb, plainBB_sound hpl, hlt, hP,
        htd, fun hm => by rw [hasMultiB_of hm] at hnm; cases hnm⟩

/-- The check of one block `b` of `PreRes` for the set `R`. -/
def preBlockB (env : Env) (tys : Tys) (cb : Body) (ia : CellAnn) (vk : VTy) (R : List BlockId)
    (b : BlockId) : Bool :=
  match cb.blocks[b]? with
  | some blk => resumeInB tys cb ia vk b || (!blk.cleanup && match blk.term.kind with
    | .Goto n => decide (b < n) && R.contains n
    | .Switch _ arms o => decide (b < o) && R.contains o &&
        arms.toList.all (fun q => decide (b < q.2) && R.contains q.2)
    | .Perform _ _ _ _ n _ => (rootTB env cb blk.term.kind || nestFwdB env tys cb blk.term.kind) &&
        decide (b < n) && R.contains n
    | .Call (.Fn _ _) _ _ _ (some nn) _ =>
      (sleepPreB env tys cb ia b blk || callFwdB env tys cb blk.term.kind) && decide (b < nn) &&
        R.contains nn
    | _ => false)
  | none => true

/-- The check of `ResumeR` (U5g.7). -/
def resumeRB (env : Env) (tys : Tys) (cb : Body) (ia : CellAnn) (vk : VTy) : Bool :=
  (preRegion cb).contains cb.entry && (preRegion cb).all (preBlockB env tys cb ia vk (preRegion cb)) &&
    (!hasMultiB env || (preRegion cb).all fun b => match cb.blocks[b]? with
      | some blk => kstrictB tys cb blk
      | none => true)

theorem resumeRB_sound {env : Env} {tys : Tys} {cb : Body} {ia : CellAnn} {vk : VTy}
    (h : resumeRB env tys cb ia vk = true) : ResumeR env tys cb ia vk := by
  simp only [resumeRB, Bool.and_eq_true, List.contains_iff_mem, List.all_eq_true] at h
  obtain ⟨⟨he, hall⟩, hst⟩ := h
  refine ⟨(· ∈ preRegion cb), he, fun b blk hb hblk => ?_, fun hm b blk hb hblk => ?_⟩
  rotate_left
  · simp only [hasMultiB_of hm, Bool.not_true, Bool.false_or, List.all_eq_true] at hst
    have h1 := hst b hb
    simp only [hblk] at h1
    exact kstrictB_sound h1
  have h1 := hall b hb
  simp only [preBlockB, hblk, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h1
  rcases h1 with h1 | ⟨hcl, h1⟩
  · exact .inl (resumeInB_sound h1)
  refine .inr ⟨hcl, ?_⟩
  split at h1
  · rename_i n hk
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at h1
    exact .inl ⟨n, hk, h1.1, h1.2⟩
  · rename_i on arms o hk
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem, List.all_eq_true] at h1
    exact .inr (.inl ⟨on, arms, o, hk, h1.1.1, h1.1.2, fun q hq => h1.2 q hq⟩)
  · rename_i cap op args dest n u hk
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.contains_iff_mem] at h1
    obtain ⟨⟨hrn, hlt⟩, hin⟩ := h1
    rcases hrn with hrB | hnB
    · refine .inr (.inr (.inl ⟨⟨rootTB_sound (hk ▸ hrB), fun cap' op' args' dest' n' u' hk' => ?_⟩,
        fun cap' op' args' dest' n' u' hk' => ?_⟩))
      · rw [hk] at hk'; cases hk'; exact hlt
      · rw [hk] at hk'; cases hk'; exact hin
    · refine .inr (.inr (.inr (.inr (.inl (nestFwdB_sound hnB fun cap' op' args' dest' n' u' hk' => ?_)))))
      rw [hk] at hk'; cases hk'; exact ⟨hlt, hin⟩
  · rename_i fn ty args dest caps nn u hk
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.contains_iff_mem] at h1
    obtain ⟨⟨hsl | hcf, hlt⟩, hin⟩ := h1
    · exact .inr (.inr (.inr (.inl (sleepPreB_sound hk hsl hlt hin))))
    · exact .inr (.inr (.inr (.inr (.inr (callFwdB_sound hk hcf hlt hin)))))
  · cases h1

/-- The Bool check of `SleepT` (U5f.6a). -/
def sleepTB (env : Env) : TermKind → Bool
  | .Call (.Fn fn _) _ _ _ _ _ => match env.prog.fns[fn]? with
    | some d => d.body.isNone && d.intrinsic.isNone && d.name == "sleep"
    | none => false
  | _ => false

theorem sleepTB_sound {env : Env} {k : TermKind} (h : sleepTB env k = true) : SleepT env k := by
  unfold sleepTB at h
  split at h
  · rename_i fn ty args dest caps n u
    split at h
    · rename_i d hd
      simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, beq_iff_eq] at h
      exact ⟨fn, ty, args, dest, caps, n, u, d, rfl, hd, h.1.1, h.1.2, h.2⟩
    · cases h
  · cases h

theorem sleepTB_of {env : Env} {k : TermKind} (h : SleepT env k) : sleepTB env k = true := by
  obtain ⟨fn, ty, args, dest, caps, n, u, d, rfl, hd, hb, hi, hn⟩ := h
  simp [sleepTB, hd, hb, hi, hn]

/-- The Bool check of `OnAbT` (U5f.6a). -/
def onAbTB (env : Env) (bd : Body) (k : TermKind) : Bool :=
  leafTB k || rootTB env bd k || sleepTB env k

theorem onAbTB_sound {env : Env} {bd : Body} {k : TermKind} (h : onAbTB env bd k = true) :
    OnAbT env bd k := by
  simp only [onAbTB, Bool.or_eq_true] at h
  rcases h with (h | h) | h
  · exact .inl (leafTB_sound h)
  · exact .inr (.inl (rootTB_sound h))
  · exact .inr (.inr (sleepTB_sound h))

theorem onAbTB_of {env : Env} {bd : Body} {k : TermKind} (h : OnAbT env bd k) :
    onAbTB env bd k = true := by
  simp only [onAbTB, Bool.or_eq_true]
  rcases h with h | h | h
  · exact .inl (.inl (leafTB_of h))
  · exact .inl (.inr (rootTB_of h))
  · exact .inr (sleepTB_of h)

/-- The check of `OnAbGood` (U5f.4d). -/
def onAbGoodB (env : Env) (a : AdtId) (ks : List VTy) : Bool :=
  match onAbFnOf env a with
  | some ob => match env.prog.bodies[ob]? with
    | some cb => entryOkB env ob cb && (kindOf env.tys cb cb.ret).isSome &&
        cb.blocks.all (fun blk => onAbTB env cb blk.term.kind) &&
        (match parsOf cb with
          | [p] => decide (linOf env.tys cb p = some (.lin a ks))
          | _ => false) && envSizeB env.tys cb == 0
    | none => false
  | none => false

theorem onAbGoodB_sound {env : Env} {a : AdtId} {ks : List VTy} (h : onAbGoodB env a ks = true) :
    OnAbGood env a ks := by
  unfold onAbGoodB at h
  split at h
  · rename_i ob hob
    split at h
    · rename_i cb hcb
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨⟨⟨he, hk⟩, hl⟩, hp⟩, hz⟩ := h
      split at hp
      · rename_i p hps
        refine ⟨ob, cb, p, hob, entryOkB_sound env ob cb hcb he, fun bd hbd => ?_, hps,
          of_decide_eq_true hp, hz⟩
        rw [hcb] at hbd; cases hbd
        refine ⟨hk, fun j blk hj => onAbTB_sound ?_⟩
        have hlt : j < cb.blocks.size := lt_of_getElem? hj
        rw [Array.getElem?_eq_getElem hlt] at hj; cases hj
        exact Array.all_eq_true.mp hl j hlt
      · cases hp
    · cases h
  · cases h

/-- The check of `LinAbL` (U5f.4d). -/
def linAbB (env : Env) (tys : Tys) (bd : Body) (l : LocalId) : Bool :=
  match ownOf tys bd l with
  | some (.lin a ks) => !tskOf tys bd l && decide (VTy.strct a ks).flat && onAbGoodB env a ks
  | _ => false

theorem linAbB_sound {env : Env} {tys : Tys} {bd : Body} {l : LocalId}
    (h : linAbB env tys bd l = true) : LinAbL env tys bd l := by
  unfold linAbB at h
  split at h
  · rename_i a ks hk
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
    exact ⟨a, ks, hk, h.1.1, h.1.2, onAbGoodB_sound h.2⟩
  · cases h

/-- The check of `Abortable` for body `b`. -/
def abortB (env : Env) (tys : Tys) (b : BodyId) : Bool :=
  match env.prog.bodies[b]? with
  | some bd => lightBodyB bd &&
      (List.range bd.locals.size).all (fun l => unwL tys bd l ||
        !upvarL bd l && (linAbB env tys bd l || tskOf tys bd l))
  | none => false

theorem abortB_sound {env : Env} {tys : Tys} {b : BodyId} {bd : Body}
    (h : abortB env tys b = true) (hb : env.prog.bodies[b]? = some bd) : Abortable env tys bd := by
  simp only [abortB, hb, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true] at h
  refine ⟨lightBodyB_sound h.1, fun l => ?_⟩
  by_cases hl : l < bd.locals.size
  · rcases h.2 l hl with h1 | h1
    · exact .inl h1
    · simp only [Bool.not_eq_true'] at h1
      exact .inr ⟨h1.1, h1.2.imp linAbB_sound id⟩
  · exact .inl (unwL_of_plainL (plainL_none (Array.getElem?_eq_none (Nat.le_of_not_lt hl))))

/-- The check of the terminator of block `b` for `RetT` (U5g): `Return`, or a `perform`
that the root handler takes, with a next block after `b`. -/
def retTermB (env : Env) (cb : Body) (b : BlockId) (k : TermKind) : Bool :=
  match k with
  | .Return => true
  | .Perform _ _ _ _ n _ => rootTB env cb k && decide (b < n)
  | _ => false

/-- The check of `RetT` (U5g). -/
def retTB (env : Env) (cb : Body) : Bool :=
  (List.range cb.blocks.size).all (fun b => match cb.blocks[b]? with
    | some blk => blk.cleanup || retTermB env cb b blk.term.kind
    | none => true) &&
  match cb.blocks[cb.entry]? with
  | some blk => !blk.stmts.isEmpty || blk.term.kind.unwindSucc.isNone
  | none => true

theorem retTB_sound {env : Env} {cb : Body} (h : retTB env cb = true) : RetT env cb := by
  simp only [retTB, Bool.and_eq_true] at h
  obtain ⟨h, he⟩ := h
  refine ⟨fun b blk hb hcl => ?_, fun blk hb hz => ?_⟩
  rotate_left
  · rw [hb] at he
    simp only [Bool.or_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none] at he
    rcases he with he | he
    · exact absurd (Array.isEmpty_iff_size_eq_zero.mpr hz) (by simp_all)
    · exact he
  simp only [List.all_eq_true, List.mem_range] at h
  have h1 := h b (lt_of_getElem? hb)
  rw [hb] at h1
  simp only [hcl, Bool.false_or] at h1
  unfold retTermB at h1
  split at h1
  · exact .inl ‹_›
  · rename_i cap op args dest n u hk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    refine .inr ⟨rootTB_sound h1.1, fun cap' op' args' dest' n' u' e => ?_⟩
    rw [hk] at e; cases e; exact h1.2
  · cases h1

/-- The check of a block of `RetTS` (U5g.3 part B1): a block of `RetT`, or a call of
`sleep` of `SleepPre` whose next block comes after the block, in a program with no
`multi` operation. -/
def retTermSB (env : Env) (tys : Tys) (cb : Body) (ia : CellAnn) (b : BlockId) (blk : Block) :
    Bool :=
  retTermB env cb b blk.term.kind || match blk.term.kind with
    | .Call (.Fn _ _) _ _ _ (some nn) _ =>
      !hasMultiB env && decide (b < nn) && sleepPreB env tys cb ia b blk
    | _ => false

/-- The check of `RetTS` (U5g.3 part B1). -/
def retTSB (env : Env) (tys : Tys) (cb : Body) (ia : CellAnn) : Bool :=
  (List.range cb.blocks.size).all (fun b => match cb.blocks[b]? with
    | some blk => blk.cleanup || retTermSB env tys cb ia b blk
    | none => true) &&
  match cb.blocks[cb.entry]? with
  | some blk => !blk.stmts.isEmpty || blk.term.kind.unwindSucc.isNone
  | none => true

theorem retTSB_sound {env : Env} {tys : Tys} {cb : Body} {ia : CellAnn}
    (h : retTSB env tys cb ia = true) : RetTS env tys cb ia := by
  simp only [retTSB, Bool.and_eq_true] at h
  obtain ⟨h, he⟩ := h
  refine ⟨fun b blk hb hcl => ?_, fun blk hb hz => ?_⟩
  rotate_left
  · rw [hb] at he
    simp only [Bool.or_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none] at he
    rcases he with he | he
    · exact absurd (Array.isEmpty_iff_size_eq_zero.mpr hz) (by simp_all)
    · exact he
  simp only [List.all_eq_true, List.mem_range] at h
  have h1 := h b (lt_of_getElem? hb)
  rw [hb] at h1
  simp only [hcl, Bool.false_or, retTermSB, Bool.or_eq_true] at h1
  rcases h1 with h1 | h1
  · unfold retTermB at h1
    split at h1
    · exact .inl ‹_›
    · rename_i cap op args dest n u hk
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
      refine .inr (.inl ⟨rootTB_sound h1.1, fun cap' op' args' dest' n' u' e => ?_⟩)
      rw [hk] at e; cases e; exact h1.2
    · cases h1
  · split at h1
    · rename_i fn ty args dest caps nn u hk
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h1
      obtain ⟨⟨hm, hlt⟩, hs⟩ := h1
      exact .inr (.inr ⟨fun hm' => (by rw [hasMultiB_of hm'] at hm; cases hm),
        sleepPreB_sound hk hs hlt trivial⟩)
    · cases h1

theorem srcBodyB_of {env : Env} {src : FnSrc} {b : BodyId} (h : SrcBody env src b) :
    srcBodyB env src = some b := by
  cases src with
  | item fn => obtain ⟨d, hd, hb⟩ := h; simp only [srcBodyB, hd, Option.bind_some, hb]
  | clo c => obtain ⟨d, hd, hb⟩ := h; simp only [srcBodyB, hd, Option.map_some, hb]

/-- The bodies of the function values that the arguments `args` move (stage X5): `srcs` is
the table `fnSrcs` of the body. -/
def argBodies (env : Env) (srcs : Array (List FnSrc)) (args : List Operand) : List BodyId :=
  args.flatMap fun
    | .Move ⟨x, _⟩ => (srcs.getD x []).filterMap (srcBodyB env)
    | _ => []

theorem argBodies_mem {env : Env} {srcs : Array (List FnSrc)} {args : List Operand} {x : LocalId}
    {src : FnSrc} {b : BodyId} (hx : .Move ⟨x, #[]⟩ ∈ args) (hs : src ∈ srcs.getD x [])
    (hb : SrcBody env src b) : b ∈ argBodies env srcs args :=
  List.mem_flatMap.mpr ⟨_, hx, List.mem_filterMap.mpr ⟨src, hs, srcBodyB_of hb⟩⟩

/-- The handled body and the clause bodies of a handler. -/
def handlerBodies (hd : HandlerDecl) : List BodyId := hd.handled :: hd.clauses.toList.map (·.2)

theorem handlerBodies_mem {hd : HandlerDecl} {b : BodyId} (h : hd.handled = b ∨ ClauseOf hd b) :
    b ∈ handlerBodies hd := by
  rcases h with rfl | ⟨op, h⟩
  · exact List.mem_cons_self ..
  · exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_, h, rfl⟩)

/-- The bodies of `TermEdge` for a terminator of the body `gb` (stage X5). -/
def edgesB (env : Env) (srcs : Array (List FnSrc)) (gb : BodyId) : TermKind → List BodyId
  | .Call (.Fn fn _) args _ _ _ _ => match env.prog.fns[fn]? with
    | some d => match d.body with
      | some b => [b]
      | none => argBodies env srcs args.toList
    | none => []
  | .Call (.Value (.Copy ⟨x, _⟩)) _ _ _ _ _ => (srcs.getD x []).filterMap (srcBodyB env)
  | .Handle h _ _ _ => match env.prog.handlers[h]? with
    | some hd => handlerBodies hd
    | none => []
  | .Resume .. => (env.prog.handlers.toList.filter fun hd =>
      (hd.clauses.toList.map (·.2)).contains gb).flatMap handlerBodies
  | .Scope sc _ _ _ => (env.prog.scopes[sc]?.map (·.body)).toList
  | _ => []

theorem edgesB_mem {env : Env} {tys : Tys} {bd : Body} {gb b : BodyId} {k : TermKind}
    (h : TermEdge env tys bd gb k b) : b ∈ edgesB env (fnSrcs tys bd) gb k := by
  rcases h with ⟨fn, ty, args, dest, caps, n, u, d, rfl, hd, h⟩ | ⟨x, args, dest, caps, n, u, src, rfl, hs, hb⟩ |
    ⟨h, hd, dest, n, u, rfl, hh, hb⟩ | ⟨kont, arg, dest, n, u, h, hd, rfl, hh, hb, op, hc⟩ |
    ⟨sc, sd, dest, n, u, rfl, hs, rfl⟩
  · simp only [edgesB, hd]
    rcases h with h | ⟨h, x, src, hx, hs, hb⟩
    · simp only [h]; exact List.mem_singleton.mpr rfl
    · simp only [h]; exact argBodies_mem hx hs hb
  · exact List.mem_filterMap.mpr ⟨src, hs, srcBodyB_of hb⟩
  · simp only [edgesB, hh]; exact handlerBodies_mem hb
  · refine List.mem_flatMap.mpr ⟨hd, List.mem_filter.mpr
      ⟨Array.mem_toList_iff.mpr (Array.mem_of_getElem? hh), ?_⟩, handlerBodies_mem hb⟩
    exact List.contains_iff_mem.mpr (List.mem_map.mpr ⟨_, hc, rfl⟩)
  · simp [edgesB, hs]

/-- The bodies of `RootTerm` for a terminator (stage X5). -/
def rootsB (env : Env) (srcs : Array (List FnSrc)) : TermKind → List BodyId
  | .Call (.Fn fn _) args _ _ _ _ => match env.prog.fns[fn]? with
    | some d => if d.intrinsic = some .WithTimeout then argBodies env srcs args.toList else []
    | none => []
  | .Spawn _ _ (.Move ⟨x, _⟩) _ _ => (srcs.getD x []).filterMap (srcBodyB env)
  | .Scope sc _ _ _ => (env.prog.scopes[sc]?.map (·.body)).toList
  | .Fork _ branches _ _ _ => branches.toList.flatMap fun o => match o with
    | .Move ⟨x, _⟩ => (srcs.getD x []).filterMap (srcBodyB env)
    | _ => []
  | _ => []

theorem rootsB_mem {env : Env} {tys : Tys} {bd : Body} {b : BodyId} {k : TermKind}
    (h : RootTerm env tys bd k b) : b ∈ rootsB env (fnSrcs tys bd) k := by
  rcases h with ⟨sc, sd, dest, n, u, rfl, hs, rfl⟩ |
    ⟨fn, ty, args, dest, caps, n, u, d, x, src, rfl, hd, -, hi, hx, hs, hb⟩ |
    ⟨site, y, x, dest, n, src, rfl, hs, hb⟩ | ⟨sites, branches, dest, n, u, x, src, rfl, hx, hs, hb⟩
  · simp [rootsB, hs]
  · simp only [rootsB, hd, hi, ↓reduceIte]; exact argBodies_mem hx hs hb
  · exact List.mem_filterMap.mpr ⟨src, hs, srcBodyB_of hb⟩
  · exact List.mem_flatMap.mpr ⟨_, hx, List.mem_filterMap.mpr ⟨src, hs, srcBodyB_of hb⟩⟩

/-- The bodies of `f` for the blocks of the body `b`. -/
def bodyTermsB (env : Env) (tys : Tys) (f : Array (List FnSrc) → TermKind → List BodyId)
    (b : BodyId) : List BodyId :=
  match env.prog.bodies[b]? with
  | some bd =>
    let srcs := fnSrcs tys bd
    bd.blocks.toList.flatMap fun blk => f srcs blk.term.kind
  | none => []

theorem bodyTermsB_mem {env : Env} {tys : Tys} {f : Array (List FnSrc) → TermKind → List BodyId}
    {b b' : BodyId} {bd : Body} {j : BlockId} {blk : Block} (hb : env.prog.bodies[b]? = some bd)
    (hj : bd.blocks[j]? = some blk) (h : b' ∈ f (fnSrcs tys bd) blk.term.kind) :
    b' ∈ bodyTermsB env tys f b := by
  simp only [bodyTermsB, hb]
  exact List.mem_flatMap.mpr ⟨blk, Array.mem_toList_iff.mpr (Array.mem_of_getElem? hj), h⟩

/-- A list with the bodies of `Inner` (stage X5): the roots of `bs` and the edges from the
bodies of the list. The proof does not use how the list is made: `innerOkB` checks that it
is closed. -/
def innerSet (env : Env) (tys : Tys) (bs : List BodyId) : List BodyId := Id.run do
  let mut done : List BodyId := []
  let mut todo := (bs.flatMap (bodyTermsB env tys (rootsB env))).eraseDups
  for _ in [0:env.prog.bodies.size + 1] do
    if todo.isEmpty then break
    let next := (todo.flatMap fun b => bodyTermsB env tys (fun srcs => edgesB env srcs b) b).eraseDups
    done := done ++ todo
    todo := next.filter fun b => !done.contains b
  return done

/-- The list `I` has each body of `Inner`. -/
def innerClosedB (env : Env) (tys : Tys) (bs I : List BodyId) : Bool :=
  (bs.all fun b => (bodyTermsB env tys (rootsB env) b).all I.contains) &&
  I.all fun b => (bodyTermsB env tys (fun srcs => edgesB env srcs b) b).all I.contains

theorem innerClosedB_sound {env : Env} {tys : Tys} {bs I : List BodyId}
    (h : innerClosedB env tys bs I = true) {b : BodyId} (hi : Inner env tys (· ∈ bs) b) : b ∈ I := by
  simp only [innerClosedB, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at h
  induction hi with
  | root hB hb hj hr => exact h.1 _ hB _ (bodyTermsB_mem hb hj (rootsB_mem hr))
  | step _ hb hj he ih =>
    exact h.2 _ ih _ (bodyTermsB_mem (f := fun srcs => edgesB env srcs _) hb hj (edgesB_mem he))

theorem noUp_of_all {cb : Body} (h : ∀ l < cb.locals.size, upvarL cb l = false) (l : LocalId) :
    upOf cb l = none := by
  cases e : upOf cb l with
  | none => rfl
  | some x => rw [upOf_none (h l (upOf_lt e))] at e; cases e

/-- The check of a clause of `FailH` (stage X5): as `tmClauseB`, with no check of the other
bodies. -/
def failClauseB (env : Env) (tys : Tys) (bs : List BodyId) (b : BodyId) : Bool :=
  bs.contains b && match env.prog.bodies[b]? with
    | some cbb => match cbb.kont with
      | some (kl, _) => clauseOkB env tys b cbb kl &&
        decide ((parsOf cbb).map (kindOf tys cbb) = [some VTy.str]) &&
        ((List.range cbb.locals.size).all fun l => !upvarL cbb l) && retTB env cbb &&
        plainL tys cbb cbb.ret
      | none => false
    | none => false

theorem failClauseB_sound {env : Env} {tys : Tys} {bs : List BodyId} {b : BodyId}
    (h : failClauseB env tys bs b = true) :
    ∃ cbb kl, b ∈ bs ∧ ClauseOk env tys b cbb kl ∧
      (parsOf cbb).map (kindOf tys cbb) = [some VTy.str] ∧ (∀ l, upOf cbb l = none) ∧
      RetT env cbb ∧ plainL tys cbb cbb.ret = true := by
  simp only [failClauseB, Bool.and_eq_true, List.contains_iff_mem] at h
  obtain ⟨hm, h⟩ := h
  split at h
  · rename_i cbb hcb
    split at h
    · rename_i kl t _
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
        Bool.not_eq_true'] at h
      exact ⟨cbb, kl, hm, clauseOkB_sound hcb h.1.1.1.1, h.1.1.1.2, noUp_of_all h.1.1.2,
        retTB_sound h.1.2, h.2⟩
    · cases h
  · cases h

/-- The check of `FailH`, and of the rule of `InnerOk` for the list `I` (stage X5): no clause
body of a handler of `Fail` is in `I`. -/
def failHB (env : Env) (tys : Tys) (bs I : List BodyId) : Bool :=
  match failEff env with
  | some e => match env.tys.effects[e]? with
    | some d => isStd env e && d.name == "Fail" &&
      env.prog.handlers.toList.all fun hd => hd.effect != e ||
        (hd.clauses.toList.all (fun p => !I.contains p.2) && match d.ops[failOp env e]? with
          | some od => !od.multi &&
            hd.clauses.toList.all fun p => p.1 != failOp env e || failClauseB env tys bs p.2
          | none => false)
    | none => false
  | none => true

theorem failHB_sound {env : Env} {tys : Tys} {bs I : List BodyId}
    (h : failHB env tys bs I = true) :
    (∀ (hid : HandlerId) (hd : HandlerDecl) (e : EffectId) (b : BodyId),
      env.prog.handlers[hid]? = some hd → failEff env = some e → hd.effect = e → ClauseOf hd b →
      b ∉ I) ∧ FailH env tys (· ∈ bs) := by
  unfold failHB at h
  split at h
  · rename_i e0 he0
    split at h
    · rename_i d hd
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq] at h
      obtain ⟨⟨hstd, hn⟩, hall⟩ := h
      have hone : ∀ (hid : HandlerId) (hd : HandlerDecl), env.prog.handlers[hid]? = some hd →
          hd.effect = e0 → _ := fun hid hdl hg hde =>
        (hall hdl (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hg))).resolve_left
          (fun hc => hc hde)
      refine ⟨fun hid hdl e b hg he hde hcb hbI => ?_, fun e he => ?_, fun e he hid hdl hg hde => ?_⟩
      · rw [he0] at he; cases he
        obtain ⟨op, hop⟩ := hcb
        have := (hone hid hdl hg hde).1 _ hop
        simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at this
        exact this hbI
      · rw [he0] at he; cases he
        exact ⟨d, hd, hstd, hn⟩
      · rw [he0] at he; cases he
        have h2 := (hone hid hdl hg hde).2
        split at h2
        · rename_i od hod
          simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, Bool.or_eq_true,
            bne_iff_ne, ne_eq] at h2
          exact ⟨d, od, hd, hod, h2.1, fun p hp hop =>
            failClauseB_sound ((h2.2 p hp).resolve_left fun hc => hc hop)⟩
        · cases h2
    · cases h
  · rename_i hn
    have hno : ∀ e, failEff env ≠ some e := fun e he => by rw [hn] at he; cases he
    exact ⟨fun _ _ _ _ _ he => absurd he (hno _), fun _ he => absurd he (hno _),
      fun _ he => absurd he (hno _)⟩

/-- The check of `NoScopes`. -/
def noScopesB (env : Env) (bs : List BodyId) : Bool :=
  bs.all fun b => match env.prog.bodies[b]? with
    | some bd => noScopeB bd && noSpawnB bd
    | none => true

theorem noScopesB_sound {env : Env} {bs : List BodyId} (h : noScopesB env bs = true) :
    NoScopes env (· ∈ bs) := by
  intro b bd hB hb
  have := List.all_eq_true.mp h b hB
  simp only [hb, Bool.and_eq_true] at this
  exact ⟨noScopeB_sound this.1, noSpawnB_sound this.2⟩

/-- The check of `InnerOk` (stage X5). -/
def innerOkB (env : Env) (tys : Tys) (bs : List BodyId) : Bool :=
  noScopesB env bs ||
    let I := innerSet env tys bs
    innerClosedB env tys bs I && failHB env tys bs I

theorem innerOkB_sound {env : Env} {tys : Tys} {bs : List BodyId} (h : innerOkB env tys bs = true) :
    InnerOk env tys (· ∈ bs) := by
  simp only [innerOkB, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with h | ⟨h1, h2⟩
  · exact .inl (noScopesB_sound h)
  · obtain ⟨h3, h4⟩ := failHB_sound h2
    exact .inr ⟨fun hid hd e b hg he hde hcb hi =>
      h3 hid hd e b hg he hde hcb (innerClosedB_sound h1 hi), h4⟩

/-- The check of `AllAbort`. -/
def allAbortB (env : Env) (tys : Tys) (bs : List BodyId) : Bool :=
  bs.all (abortB env tys) && innerOkB env tys bs

theorem allAbortB_sound {env : Env} {tys : Tys} {bs : List BodyId}
    (h : allAbortB env tys bs = true) : AllAbort env tys (· ∈ bs) := by
  simp only [allAbortB, Bool.and_eq_true, List.all_eq_true] at h
  exact ⟨fun b _ hB hb => abortB_sound (h.1 b hB) hb, innerOkB_sound h.2⟩

/-- The check of `RetAbort` (M9 step D part 4, U5g). -/
def retAbortB (env : Env) (tys : Tys) (bs : List BodyId) (ia : CellAnn) (cb : Body) : Bool :=
  retTSB env tys cb ia && allAbortB env tys bs && plainL tys cb cb.ret

theorem retAbortB_sound {env : Env} {tys : Tys} {bs : List BodyId} {ia : CellAnn} {cb : Body}
    (h : retAbortB env tys bs ia cb = true) : RetAbort env tys (· ∈ bs) ia cb := by
  simp only [retAbortB, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  exact ⟨retTSB_sound h1, allAbortB_sound h2, h3⟩

/-- The check of a clause of a handler for a `perform` (M9 step B.2): a body of `bs` of
`ClauseOk` with parameters of the shapes `ks`, whose entry block ends with a `resume`
of an argument of the shape `vk`. -/
def performClauseB (env : Env) (tys : Tys) (bs : List BodyId) (ks : List VTy) (vk : VTy)
    (b : BodyId) : Bool :=
  bs.contains b && match env.prog.bodies[b]? with
    | some cbb => match cbb.kont with
      | some (kl, _) => clauseOkB env tys b cbb kl &&
        decide ((parsOf cbb).map (kindOf tys cbb) = ks.map some) &&
        (resumeRB env tys cbb (initA cbb) vk || retAbortB env tys bs (initA cbb) cbb)
      | none => false
    | none => false

theorem performClauseB_sound {env : Env} {tys : Tys} {bs : List BodyId} {ks : List VTy}
    {vk : VTy} {b : BodyId} (h : performClauseB env tys bs ks vk b = true) :
    ∃ cbb kl, b ∈ bs ∧ ClauseOk env tys b cbb kl ∧
      (parsOf cbb).map (kindOf tys cbb) = ks.map some ∧
      (ResumeR env tys cbb (anno env b).2 vk ∨ RetAbort env tys (· ∈ bs) (anno env b).2 cbb) := by
  simp only [performClauseB, Bool.and_eq_true, List.contains_iff_mem] at h
  obtain ⟨hm, h⟩ := h
  split at h
  · rename_i cbb hcb
    split at h
    · rename_i kl t _
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      refine ⟨cbb, kl, hm, clauseOkB_sound hcb h.1.1, h.1.2, ?_⟩
      simp only [anno, hcb]
      simp only [Bool.or_eq_true] at h
      rcases h.2 with h2 | h2
      · exact .inl (resumeRB_sound h2)
      · exact .inr (retAbortB_sound h2)
    · cases h
  · cases h

/-- The check of `FailRoot` (stage U3). -/
def failRootB (env : Env) (tys : Tys) (bs : List BodyId) (e : EffectId) (d : EffectDecl)
    (ks : List VTy) : Bool :=
  isStd env e && d.name == "Fail" && adtsInL tys ks && allAbortB env tys bs

theorem failRootB_sound {env : Env} {tys : Tys} {bs : List BodyId} {e : EffectId}
    {d : EffectDecl} {ks : List VTy} (h : failRootB env tys bs e d ks = true) :
    FailRoot env tys (· ∈ bs) e d ks := by
  simp only [failRootB, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨hstd, hn⟩, ha⟩, hab⟩ := h
  exact ⟨hstd, hn, ha, allAbortB_sound hab⟩

/-- The check of `RootKind`. -/
def rootKindB (d : EffectDecl) (op : OpIdx) : VTy → Bool
  | .unit => d.name == "Log"
  | .dur => d.name == "Clock" && (d.ops[op]?.map (·.name)) == some "now"
  | _ => false

theorem rootKindB_sound {d : EffectDecl} {op : OpIdx} {k : VTy} (h : rootKindB d op k = true) :
    RootKind d op k := by
  unfold RootKind
  cases k <;> simp_all [rootKindB]

/-- The check of `MultiClause`. -/
def multiClauseB (env : Env) (e : EffectId) (op : OpIdx) (b : BodyId) : Bool :=
  env.prog.handlers.toList.any fun hd => hd.effect == e && hd.clauses.toList.contains (op, b)

theorem multiClauseB_sound {env : Env} {e : EffectId} {op : OpIdx} {b : BodyId}
    (h : multiClauseB env e op b = true) : MultiClause env e op b := by
  simp only [multiClauseB, List.any_eq_true, Bool.and_eq_true, beq_iff_eq,
    List.contains_iff_mem] at h
  obtain ⟨hd, hm, he, hc⟩ := h
  obtain ⟨i, hi, e1⟩ := List.getElem_of_mem hm
  refine ⟨i, hd, ?_, he, hc⟩
  rw [Array.getElem?_eq_some_iff]
  exact ⟨by simpa using hi, by simpa using e1⟩

/-- The check that a body has no upvar local. -/
def noUpB (env : Env) (b : BodyId) : Bool :=
  match env.prog.bodies[b]? with
  | some cbb => (List.range cbb.locals.size).all fun l => (upOf cbb l).isNone
  | none => true

theorem noUpB_sound {env : Env} {b : BodyId} (h : noUpB env b = true) {cbb : Body}
    (hb : env.prog.bodies[b]? = some cbb) (l : LocalId) : upOf cbb l = none := by
  simp only [noUpB, hb, List.all_eq_true, List.mem_range] at h
  by_cases hl : l < cbb.locals.size
  · simpa using h l hl
  · unfold upOf
    rw [Array.getElem?_eq_none (Nat.le_of_not_lt hl)]
    rfl

/-- The check of `ResumeAll`. -/
def resumeAllB (env : Env) (tys : Tys) (b : BodyId) (vk : VTy) : Bool :=
  match env.prog.bodies[b]? with
  | some cbb => (List.range cbb.blocks.size).all fun kb =>
      match cbb.blocks[kb]?, (initA cbb)[kb]? with
      | some blk, some (some i0) => match blk.term.kind with
        | .Resume _ arg _ _ _ => decide (opKindM tys cbb (i0.run (stmtsInit blk blk.stmts.size)) arg = some vk)
        | _ => true
      | _, _ => true
  | none => true

theorem resumeAllB_sound {env : Env} {tys : Tys} {b : BodyId} {vk : VTy}
    (h : resumeAllB env tys b vk = true) : ResumeAll env tys (anno env b).2 b vk := by
  intro cbb kb blk i0 kont arg dest n u hb hblk hi hk
  simp only [resumeAllB, hb, List.all_eq_true, List.mem_range] at h
  simp only [anno, hb] at hi
  have h1 := h kb (Array.getElem?_eq_some_iff.mp hblk).1
  simp only [hblk, hi, hk, decide_eq_true_eq] at h1
  exact h1

/-- The check of `MultiOk` (stage MM): the flat set of the program (`flatSet`) is flat,
each handler with a clause body of the operation has a handled body of the set and clause
bodies with no upvar local, and each clause body of the operation resumes with values of
the kind `vk`. -/
def multiOkB (env : Env) (tys : Tys) (e : EffectId) (op : OpIdx) (vk : VTy) : Bool :=
  let S := flatSet env tys (anno env)
  flatClosedB env tys (anno env) S &&
    env.prog.handlers.toList.all (fun hd =>
      !(hd.clauses.toList.any fun p => p.1 == op && multiClauseB env e op p.2) ||
        (S.contains hd.handled && hd.clauses.toList.all fun p => noUpB env p.2)) &&
    (List.range env.prog.bodies.size).all fun b => !multiClauseB env e op b || resumeAllB env tys b vk

theorem multiOkB_sound {env : Env} {tys : Tys} {e : EffectId} {op : OpIdx} {vk : VTy}
    (h : multiOkB env tys e op vk = true) : MultiOk env tys (anno env) e op vk := by
  simp only [multiOkB, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    List.any_eq_false, List.mem_range] at h
  obtain ⟨⟨hfc, hhd⟩, hra⟩ := h
  refine ⟨flatSet env tys (anno env), flatClosedB_sound hfc, fun hid hd hh hex => ?_, fun b hb => ?_⟩
  · have hmem : hd ∈ env.prog.handlers.toList := Array.mem_toList_iff.mpr (Array.mem_of_getElem? hh)
    rcases hhd hd hmem with h1 | ⟨h1, h2⟩
    · exfalso
      obtain ⟨p, hp, hop, hmc⟩ := hex
      obtain ⟨hid2, hd2, hh2, he2, hc2⟩ := hmc
      have : multiClauseB env e op p.2 = true := by
        simp only [multiClauseB, List.any_eq_true, Bool.and_eq_true, beq_iff_eq,
          List.contains_iff_mem]
        exact ⟨hd2, Array.mem_toList_iff.mpr (Array.mem_of_getElem? hh2), he2, hc2⟩
      exact h1 p hp ⟨by simp [hop], this⟩
    · exact ⟨List.contains_iff_mem.mp h1, fun p hp cbb hcb => noUpB_sound (h2 p hp) hcb⟩
  · by_cases hlt : b < env.prog.bodies.size
    · rcases hra b hlt with h1 | h1
      · obtain ⟨hid2, hd2, hh2, he2, hc2⟩ := hb
        have : multiClauseB env e op b = true := by
          simp only [multiClauseB, List.any_eq_true, Bool.and_eq_true, beq_iff_eq,
            List.contains_iff_mem]
          exact ⟨hd2, Array.mem_toList_iff.mpr (Array.mem_of_getElem? hh2), he2, hc2⟩
        rw [this] at h1; cases h1
      · exact resumeAllB_sound h1
    · intro cbb _ _ _ _ _ _ _ _ hcb
      rw [Array.getElem?_eq_none (Nat.le_of_not_lt hlt)] at hcb; cases hcb

/-- The check of `ProgFrag.perform` for a `perform` of a `once` operation that the
handlers of the program can take (M9 step B.2): an effect that is not a standard effect,
`Fail` with abortable bodies, or a standard effect whose root handler gives a value of the
kind of the result (`RootKind`) if no handler on the stack takes it. -/
def performUserB (env : Env) (tys : Tys) (bs : List BodyId) (bd : Body) (op : OpIdx)
    (dest : Place) (e : EffectId) (ks : List VTy) (d : EffectDecl) : Bool :=
  match dest with
  | ⟨l, pd⟩ =>
    pd.isEmpty &&
    match kindOf tys bd l, d.ops[op]? with
    | some vk, some od =>
      ((!od.multi && (!isStd env e || failRootB env tys bs e d ks || (isStd env e && rootKindB d op vk))) ||
        (od.multi && !isStd env e && multiOkB env tys e op vk)) &&
      env.prog.handlers.toList.all fun hd => hd.effect != e ||
        hd.clauses.toList.all fun p => p.1 != op || performClauseB env tys bs ks vk p.2
    | _, _ => false

theorem performUserB_sound {env : Env} {tys : Tys} {bs : List BodyId} {bd : Body} {op : OpIdx}
    {dest : Place} {e : EffectId} {ks : List VTy} {d : EffectDecl}
    (h : performUserB env tys bs bd op dest e ks d = true) :
    ∃ l vk od, dest = ⟨l, #[]⟩ ∧ kindOf tys bd l = some vk ∧ d.ops[op]? = some od ∧
      ((od.multi = false ∧
        (isStd env e = false ∨ FailRoot env tys (· ∈ bs) e d ks ∨
          (isStd env e = true ∧ RootKind d op vk))) ∨
        (od.multi = true ∧ isStd env e = false ∧ MultiOk env tys (anno env) e op vk)) ∧
      ∀ (hid : HandlerId) (hd : HandlerDecl), env.prog.handlers[hid]? = some hd →
        hd.effect = e → ∀ p ∈ hd.clauses.toList, p.1 = op →
        ∃ cbb kl, p.2 ∈ bs ∧ ClauseOk env tys p.2 cbb kl ∧
          (parsOf cbb).map (kindOf tys cbb) = ks.map some ∧
          (ResumeR env tys cbb (anno env p.2).2 vk ∨ RetAbort env tys (· ∈ bs) (anno env p.2).2 cbb) := by
  unfold performUserB at h
  obtain ⟨l, pd⟩ := dest
  simp only [Bool.and_eq_true, Array.isEmpty_iff] at h
  obtain ⟨rfl, h⟩ := h
  split at h
  · rename_i vk od hkl hod
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, Bool.or_eq_true,
      bne_iff_ne, ne_eq] at h
    obtain ⟨hk, hall⟩ := h
    refine ⟨l, vk, od, rfl, hkl, hod, ?_, fun hid hdl hh he p hp hop => ?_⟩
    · rcases hk with ⟨hmul, hstd⟩ | ⟨⟨hmul, hstd⟩, hmo⟩
      · exact .inl ⟨hmul, hstd.elim (fun h => h.imp id fun h => .inl (failRootB_sound h))
          fun h => .inr (.inr ⟨h.1, rootKindB_sound h.2⟩)⟩
      · exact .inr ⟨hmul, hstd, multiOkB_sound hmo⟩
    have h1 := hall hdl (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hh))
    rcases h1 with h1 | h1
    · exact absurd he h1
    rcases h1 p hp with h2 | h2
    · exact absurd hop h2
    exact performClauseB_sound h2
  · cases h

/-- The check of `FailOk` (M9 step D part 3). -/
def failB (env : Env) (tys : Tys) (bs : List BodyId) (e : EffectId) (d : EffectDecl)
    (ks : List VTy) : Bool :=
  isStd env e && d.name == "Fail" && env.prog.handlers.toList.all (fun hd => hd.effect != e) &&
    adtsInL tys ks && allAbortB env tys bs

theorem failB_sound {env : Env} {tys : Tys} {bs : List BodyId} {e : EffectId} {d : EffectDecl}
    {ks : List VTy} (h : failB env tys bs e d ks = true) : FailOk env tys (· ∈ bs) e d ks := by
  simp only [failB, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨⟨hstd, hn⟩, hh⟩, ha⟩, hab⟩ := h
  exact ⟨hstd, hn, fun hid hd hg => hh hd (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hg)),
    ha, allAbortB_sound hab⟩

/-- The check of `RootOk`. -/
def rootB (env : Env) (tys : Tys) (bd : Body) (e : EffectId) (d : EffectDecl) (op : OpIdx)
    (dest : Place) : Bool :=
  match dest with
  | ⟨l, pd⟩ =>
    pd.isEmpty && isStd env e && env.prog.handlers.toList.all (fun hd => hd.effect != e) &&
      match kindOf tys bd l with
      | some k => rootKindB d op k
      | none => false

theorem rootB_sound {env : Env} {tys : Tys} {bd : Body} {e : EffectId} {d : EffectDecl}
    {op : OpIdx} {dest : Place} (h : rootB env tys bd e d op dest = true) :
    RootOk env tys bd e d op dest := by
  unfold rootB at h
  obtain ⟨l, pd⟩ := dest
  simp only [Bool.and_eq_true, Array.isEmpty_iff, List.all_eq_true, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨rfl, hstd⟩, hh⟩, h⟩ := h
  split at h
  · rename_i k hk
    exact ⟨hstd, fun hid hd hg => hh hd (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hg)),
      l, k, rfl, hk, rootKindB_sound h⟩
  · cases h

/-- The check of `ProgFrag.perform` for a `perform` terminator (M9 step B.2 and step D
part 3). -/
def performB (env : Env) (tys : Tys) (bs : List BodyId) (bd : Body) (i : Cells) (cap : CapOperand)
    (op : OpIdx) (args : Array Operand) (dest : Place) : Bool :=
  match capEff tys bd i cap, opsKindM tys bd (i.run (capOps cap)) args.toList with
  | some e, some ks =>
    match env.tys.effects[e]? with
    | some d => performUserB env tys bs bd op dest e ks d || failB env tys bs e d ks ||
      rootB env tys bd e d op dest
    | none => false
  | _, _ => false

theorem performB_sound {env : Env} {tys : Tys} {bs : List BodyId} {bd : Body} {i : Cells}
    {cap : CapOperand} {op : OpIdx} {args : Array Operand} {dest : Place}
    (h : performB env tys bs bd i cap op args dest = true) :
    ∃ e ks d, CapAt tys bd i cap e ∧
      opsKindM tys bd (i.run (capOps cap)) args.toList = some ks ∧ env.tys.effects[e]? = some d ∧
      ((∃ l vk od, dest = ⟨l, #[]⟩ ∧ kindOf tys bd l = some vk ∧ d.ops[op]? = some od ∧
        ((od.multi = false ∧
          (isStd env e = false ∨ FailRoot env tys (· ∈ bs) e d ks ∨
            (isStd env e = true ∧ RootKind d op vk))) ∨
          (od.multi = true ∧ isStd env e = false ∧ MultiOk env tys (anno env) e op vk)) ∧
        ∀ (hid : HandlerId) (hd : HandlerDecl), env.prog.handlers[hid]? = some hd →
          hd.effect = e → ∀ p ∈ hd.clauses.toList, p.1 = op →
          ∃ cbb kl, p.2 ∈ bs ∧ ClauseOk env tys p.2 cbb kl ∧
            (parsOf cbb).map (kindOf tys cbb) = ks.map some ∧
            (ResumeR env tys cbb (anno env p.2).2 vk ∨ RetAbort env tys (· ∈ bs) (anno env p.2).2 cbb)) ∨
        FailOk env tys (· ∈ bs) e d ks ∨ RootOk env tys bd e d op dest) := by
  unfold performB at h
  split at h
  · rename_i e ks hce hks
    split at h
    · rename_i d hd
      simp only [Bool.or_eq_true] at h
      refine ⟨e, ks, d, capEff_sound hce, hks, hd, ?_⟩
      rcases h with (h | h) | h
      · exact .inl (performUserB_sound h)
      · exact .inr (.inl (failB_sound h))
      · exact .inr (.inr (rootB_sound h))
    · cases h
  · cases h

/-- The shapes of the task handle locals of the bodies `bs` (M10 part 3, step 3f). -/
def shapesB (env : Env) (tys : Tys) (bs : List BodyId) : List VTy :=
  bs.flatMap fun b => match env.prog.bodies[b]? with
    | some bd => (List.range bd.locals.size).filterMap (tskShape tys bd)
    | none => []

theorem mem_shapesB {env : Env} {tys : Tys} {bs : List BodyId} {k : VTy}
    (h : HShape env tys (· ∈ bs) k) : k ∈ shapesB env tys bs := by
  obtain ⟨b, bd, l, hb, hbd, hl⟩ := h
  have hlt : l < bd.locals.size := by
    unfold tskShape at hl
    cases e : bd.locals[l]? with
    | none => rw [e] at hl; cases hl
    | some _ => exact lt_of_getElem? e
  simp only [shapesB, List.mem_flatMap]
  exact ⟨b, hb, by rw [hbd]; exact List.mem_filterMap.mpr ⟨l, List.mem_range.mpr hlt, hl⟩⟩

/-- The check of `RetAll`: the result local of `cb` is a data local. -/
def retAllB (_env : Env) (tys : Tys) (_bs : List BodyId) (cb : Body) : Bool :=
  (kindOf tys cb cb.ret).isSome

theorem retAllB_sound {env : Env} {tys : Tys} {bs : List BodyId} {cb : Body}
    (h : retAllB env tys bs cb = true) : RetAll env tys (· ∈ bs) cb :=
  Option.isSome_iff_exists.mp h

/-- The check that the destination of a `spawn` is a task handle local whose task shape
is the shape of the result of the body `cb` (stage SR). -/
def spawnDestB (tys : Tys) (bd cb : Body) : Option Place → Bool
  | some p => decide (tskShape tys bd p.local = kindOf tys cb cb.ret)
  | none => true

theorem spawnDestB_sound {tys : Tys} {bd cb : Body} {dest : Option Place}
    (h : spawnDestB tys bd cb dest = true) :
    ∀ l, dest = some ⟨l, #[]⟩ → tskShape tys bd l = kindOf tys cb cb.ret := by
  rintro l rfl
  simpa [spawnDestB] using h

/-- The check of a source of the function local of a `spawn` (M10 part 3): a closure whose
body is in `bs` and has no parameter, and whose captures are only copies of capabilities
(stage SK). -/
def spawnSrcB (env : Env) (tys : Tys) (bs : List BodyId) (bd : Body) (dest : Option Place) :
    FnSrc → Bool
  | .clo c => match env.prog.closures[c]? with
    | some d => match env.prog.bodies[d.body]? with
      | some cb =>
        bs.contains d.body && entryOkB env d.body cb && (parsOf cb).isEmpty &&
          (match cb.kind with
           | .Closure c' => c' == c
           | _ => false) && capEnv tys c && !vecEnv tys c && retAllB env tys bs cb &&
          spawnDestB tys bd cb dest
      | none => false
    | none => false
  | .item _ => false

theorem spawnSrcB_sound {env : Env} {tys : Tys} {bs : List BodyId} {bd : Body}
    {dest : Option Place} {src : FnSrc}
    (h : spawnSrcB env tys bs bd dest src = true) :
    ∃ c cb_id cb, src = .clo c ∧ SrcBody env src cb_id ∧ cb_id ∈ bs ∧
      EntryOk env cb_id cb ∧ parsOf cb = [] ∧ cb.kind = .Closure c ∧ capEnv tys c = true ∧
      vecEnv tys c = false ∧ RetAll env tys (· ∈ bs) cb ∧
      ∀ l, dest = some ⟨l, #[]⟩ → tskShape tys bd l = kindOf tys cb cb.ret := by
  cases src with
  | item _ => simp [spawnSrcB] at h
  | clo c =>
    simp only [spawnSrcB] at h
    split at h
    · rename_i d hd
      split at h
      · rename_i cb hcb
        simp only [Bool.and_eq_true, List.contains_iff_mem, List.isEmpty_iff,
          Bool.not_eq_true'] at h
        obtain ⟨⟨⟨⟨⟨⟨⟨hm, he⟩, hp⟩, hk⟩, hz⟩, hv⟩, hr⟩, hdst⟩ := h
        refine ⟨c, d.body, cb, rfl, ⟨d, hd, rfl⟩, hm, entryOkB_sound env _ cb hcb he, hp, ?_, hz,
          hv, retAllB_sound hr, spawnDestB_sound hdst⟩
        revert hk
        cases cb.kind <;> simp
      · cases h
    · cases h

/-- The check of a source of the function local of a branch of a `fork` (stage FK): as
`spawnSrcB`, and the result of the closure body has the shape `k` of the part of the
tuple. -/
def forkSrcB (env : Env) (tys : Tys) (bs : List BodyId) (k : VTy) : FnSrc → Bool
  | .clo c => match env.prog.closures[c]? with
    | some d => match env.prog.bodies[d.body]? with
      | some cb =>
        bs.contains d.body && entryOkB env d.body cb && (parsOf cb).isEmpty &&
          (match cb.kind with
           | .Closure c' => c' == c
           | _ => false) && capEnv tys c && !vecEnv tys c && retAllB env tys bs cb &&
          kindOf tys cb cb.ret == some k
      | none => false
    | none => false
  | .item _ => false

theorem forkSrcB_sound {env : Env} {tys : Tys} {bs : List BodyId} {k : VTy} {src : FnSrc}
    (h : forkSrcB env tys bs k src = true) :
    ∃ c cb_id cb, src = .clo c ∧ SrcBody env src cb_id ∧ cb_id ∈ bs ∧
      EntryOk env cb_id cb ∧ parsOf cb = [] ∧ cb.kind = .Closure c ∧ capEnv tys c = true ∧
      vecEnv tys c = false ∧ RetAll env tys (· ∈ bs) cb ∧ kindOf tys cb cb.ret = some k := by
  cases src with
  | item _ => simp [forkSrcB] at h
  | clo c =>
    simp only [forkSrcB] at h
    split at h
    · rename_i d hd
      split at h
      · rename_i cb hcb
        simp only [Bool.and_eq_true, List.contains_iff_mem, List.isEmpty_iff,
          Bool.not_eq_true', beq_iff_eq] at h
        obtain ⟨⟨⟨⟨⟨⟨⟨hm, he⟩, hp⟩, hk⟩, hz⟩, hv⟩, hr⟩, hdst⟩ := h
        refine ⟨c, d.body, cb, rfl, ⟨d, hd, rfl⟩, hm, entryOkB_sound env _ cb hcb he, hp, ?_, hz,
          hv, retAllB_sound hr, hdst⟩
        revert hk
        cases cb.kind <;> simp
      · cases h
    · cases h

/-- The check of branch `j` of a `fork` (stage FK): a move of a whole function local whose
sources pass `forkSrcB` with part `j` of the tuple shape `ks`, which no reference holds and
which is not an upvar local. -/
def forkBrB (env : Env) (tys : Tys) (bs : List BodyId) (bd : Body) (i : Cells) (ks : List VTy)
    (j : Nat) : Operand → Bool
  | .Move ⟨x, px⟩ => match ks[j]? with
    | some k => px.isEmpty && (srcsOf tys bd x).all (forkSrcB env tys bs k) &&
        freeOf (targets tys bd) i x && !upvarL bd x
    | none => false
  | _ => false

/-- The check of a `fork` (stage FK): no fan, and a destination of a tuple shape with one
part for each branch, and each branch passes `forkBrB`. -/
def forkB (env : Env) (tys : Tys) (bs : List BodyId) (bd : Body) (i : Cells)
    (sites : Array SpawnId) (branches : Array Operand) (dest : Place) : Bool :=
  ((sites.back?.bind fun i => env.prog.spawns[i]?).bind (·.fan)).isNone &&
  match kindOf tys bd dest.local with
  | some (.tuple ks) => ks.length == branches.size && ks.all (· == .unit) &&
      (List.range branches.size).all fun j => match branches.toList[j]? with
        | some o => forkBrB env tys bs bd i ks j o
        | none => false
  | _ => false

theorem forkB_sound {env : Env} {tys : Tys} {bs : List BodyId} {bd : Body} {i : Cells}
    {sites : Array SpawnId} {branches : Array Operand} {dest : Place}
    (h : forkB env tys bs bd i sites branches dest = true) :
    (sites.back?.bind fun i => env.prog.spawns[i]?).bind (·.fan) = none ∧
    ∃ ks : List VTy, kindOf tys bd dest.local = some (.tuple ks) ∧ ks.length = branches.size ∧
      (∀ k ∈ ks, k = .unit) ∧
      ∀ (j : Nat) (o : Operand), branches.toList[j]? = some o → ∃ x, o = .Move ⟨x, #[]⟩ ∧
        (∀ src ∈ srcsOf tys bd x, ∃ c cb_id cb, src = .clo c ∧ SrcBody env src cb_id ∧ cb_id ∈ bs ∧
          EntryOk env cb_id cb ∧ parsOf cb = [] ∧ cb.kind = .Closure c ∧ capEnv tys c = true ∧
          vecEnv tys c = false ∧ RetAll env tys (· ∈ bs) cb ∧ ks[j]? = kindOf tys cb cb.ret) ∧
        freeOf (targets tys bd) i x = true ∧ upvarL bd x = false := by
  simp only [forkB, Bool.and_eq_true, Option.isNone_iff_eq_none] at h
  obtain ⟨hfan, h⟩ := h
  refine ⟨hfan, ?_⟩
  split at h
  · rename_i ks hks
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at h
    obtain ⟨⟨hlen, hun⟩, hall⟩ := h
    refine ⟨ks, hks, hlen, hun, fun j o ho => ?_⟩
    have hj : j < branches.size := by
      have := (List.getElem?_eq_some_iff.mp ho).1; simpa using this
    have hb := hall j hj
    rw [ho] at hb
    simp only at hb
    cases o with
    | Move p =>
      obtain ⟨x, px⟩ := p
      simp only [forkBrB] at hb
      split at hb
      · rename_i k hk
        simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hb
        obtain ⟨⟨⟨hpx, hsrc⟩, hfree⟩, hux⟩ := hb
        have hpx' : px = #[] := by simpa using hpx
        subst hpx'
        refine ⟨x, rfl, fun src hs => ?_, hfree, hux⟩
        obtain ⟨c, cb_id, cb, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10⟩ := forkSrcB_sound (hsrc src hs)
        exact ⟨c, cb_id, cb, e1, e2, e3, e4, e5, e6, e7, e8, e9, by rw [hk, e10]⟩
      · cases hb
    | Copy _ => simp [forkBrB] at hb
    | Const _ => simp [forkBrB] at hb
  · cases h

/-- The check of a source of the body local of a `with_timeout` call (U5d): a closure
with no parameter whose body is in `bs` and whose result fits local `l`. -/
def tmoSrcB (env : Env) (tys : Tys) (bs : List BodyId) (bd : Body) (l : LocalId) : FnSrc → Bool
  | .clo c => match env.prog.closures[c]? with
    | some d => match env.prog.bodies[d.body]? with
      | some cb =>
        bs.contains d.body && entryOkB env d.body cb && (parsOf cb).isEmpty &&
          (match cb.kind with
           | .Closure c' => c' == c
           | _ => false) && retB tys cb bd l
      | none => false
    | none => false
  | .item _ => false

theorem tmoSrcB_sound {env : Env} {tys : Tys} {bs : List BodyId} {bd : Body} {l : LocalId}
    {src : FnSrc} (h : tmoSrcB env tys bs bd l src = true) :
    ∃ c cd cb, src = .clo c ∧ env.prog.closures[c]? = some cd ∧ cd.body ∈ bs ∧
      EntryOk env cd.body cb ∧ parsOf cb = [] ∧ RetOk tys cb bd l ∧ cb.kind = .Closure c := by
  cases src with
  | item _ => simp [tmoSrcB] at h
  | clo c =>
    simp only [tmoSrcB] at h
    split at h
    · rename_i d hd
      split at h
      · rename_i cb hcb
        simp only [Bool.and_eq_true, List.contains_iff_mem, List.isEmpty_iff] at h
        obtain ⟨⟨⟨⟨hm, he⟩, hp⟩, hk⟩, hr⟩ := h
        refine ⟨c, d, cb, rfl, hd, hm, entryOkB_sound env _ cb hcb he, hp, retB_sound hr, ?_⟩
        revert hk
        cases cb.kind <;> simp
      · cases h
    · cases h

/-- The check of a clause of `fail` that takes the `fail` of a timeout (U5e): a body of
`bs` of `ClauseOk` with one text parameter that can not `resume` (`RetAbort`). -/
def tmClauseB (env : Env) (tys : Tys) (bs : List BodyId) (b : BodyId) : Bool :=
  bs.contains b && match env.prog.bodies[b]? with
    | some cbb => match cbb.kont with
      | some (kl, _) => clauseOkB env tys b cbb kl &&
        decide ((parsOf cbb).map (kindOf tys cbb) = [some VTy.str]) &&
        ((List.range cbb.locals.size).all fun l => !upvarL cbb l) && retAbortB env tys bs #[] cbb
      | none => false
    | none => false

theorem tmClauseB_sound {env : Env} {tys : Tys} {bs : List BodyId} {b : BodyId}
    (h : tmClauseB env tys bs b = true) :
    ∃ cbb kl, b ∈ bs ∧ ClauseOk env tys b cbb kl ∧
      (parsOf cbb).map (kindOf tys cbb) = [some VTy.str] ∧ (∀ l, upOf cbb l = none) ∧
      RetAbort env tys (· ∈ bs) #[] cbb := by
  simp only [tmClauseB, Bool.and_eq_true, List.contains_iff_mem] at h
  obtain ⟨hm, h⟩ := h
  split at h
  · rename_i cbb hcb
    split at h
    · rename_i kl t _
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
        Bool.not_eq_true'] at h
      exact ⟨cbb, kl, hm, clauseOkB_sound hcb h.1.1.1, h.1.1.2, noUp_of_all h.1.2,
        retAbortB_sound h.2⟩
    · cases h
  · cases h

/-- The check of `TmOk` (U5d, U5e). -/
def tmOkB (env : Env) (tys : Tys) (bs : List BodyId) : Bool :=
  allAbortB env tys bs && match failEff env with
    | some e => match env.tys.effects[e]? with
      | some d => isStd env e && d.name == "Fail" && match d.ops[failOp env e]? with
        | some od => !od.multi && env.prog.handlers.toList.all fun hd => hd.effect != e ||
            hd.clauses.toList.all fun p => p.1 != failOp env e || tmClauseB env tys bs p.2
        | none => env.prog.handlers.toList.all fun hd => hd.effect != e
      | none => false
    | none => true

theorem tmOkB_sound {env : Env} {tys : Tys} {bs : List BodyId} (h : tmOkB env tys bs = true) :
    TmOk env tys (· ∈ bs) := by
  simp only [tmOkB, Bool.and_eq_true] at h
  obtain ⟨hab, hf⟩ := h
  refine ⟨allAbortB_sound hab, fun e he => ?_, fun e he hid hd hg hde => ?_⟩
  · rw [he] at hf
    simp only at hf
    split at hf
    · rename_i d hd
      simp only [Bool.and_eq_true, beq_iff_eq] at hf
      exact ⟨d, hd, hf.1.1, hf.1.2⟩
    · cases hf
  · rw [he] at hf
    simp only at hf
    split at hf
    · rename_i d hdd
      simp only [Bool.and_eq_true] at hf
      obtain ⟨-, hf⟩ := hf
      have hmem : hd ∈ env.prog.handlers.toList := Array.mem_toList_iff.mpr (Array.mem_of_getElem? hg)
      split at hf
      · rename_i od hod
        simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, Bool.or_eq_true,
          bne_iff_ne, ne_eq] at hf
        obtain ⟨hmul, hall⟩ := hf
        refine ⟨d, od, hdd, hod, hmul, fun p hp hop => ?_⟩
        rcases hall hd hmem with h1 | h1
        · exact absurd hde h1
        rcases h1 p hp with h2 | h2
        · exact absurd hop h2
        obtain ⟨cbb, kl, hm, hok, hpk, hra⟩ := tmClauseB_sound h2
        exact ⟨cbb, kl, hm, hok, hpk, hra⟩
      · simp only [List.all_eq_true, bne_iff_ne, ne_eq] at hf
        exact absurd hde (hf hd hmem)
    · cases hf

/-- The check of a call of `with_timeout` (U5d), with the declaration `d` of the callee. -/
def timeoutB (env : Env) (tys : Tys) (bs : List BodyId) (bd : Body) (i : Cells) (d : FnDecl)
    (args : Array Operand) (dest : Place) (n : Option BlockId) : Bool :=
  match args.toList with
  | [dv, .Move ⟨x, px⟩] =>
    px.isEmpty && n.isSome && decide (dest.proj = #[]) && decide (d.intrinsic = some .WithTimeout) &&
      (match opKindM tys bd i dv with
       | some .dur | some .int => true
       | _ => false) &&
      (i.run dv.initOps).has x && !(fnProt tys bd (i.run dv.initOps) x).contains x && fnOf tys bd x &&
      freeOf (targets tys bd) (i.run dv.initOps) x && !upvarL bd x &&
      ((targets tys bd).getD x []).all (i.run dv.initOps).has &&
      (List.range (i.run dv.initOps).size).all (fun y => !(keptL bd y && (vrefOf tys bd y).isSome) ||
        ((targets tys bd).getD y []).all (i.run dv.initOps).has) &&
      noVecSrcs tys ((fnSrcs tys bd).getD x []) &&
      ((fnSrcs tys bd).getD x []).all (tmoSrcB env tys bs bd dest.local) && tmOkB env tys bs
  | _ => false

theorem timeoutB_sound {env : Env} {tys : Tys} {bs : List BodyId} {bd : Body} {i : Cells}
    {fn : FnId} {d : FnDecl} {args : Array Operand} {dest : Place} {n : Option BlockId}
    (h : timeoutB env tys bs bd i d args dest n = true) (hd : env.prog.fns[fn]? = some d)
    (hdb : d.body = none) : TimeoutCall env tys (· ∈ bs) bd i fn args dest n := by
  unfold timeoutB at h
  split at h
  · rename_i dv x px hargs
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', Option.isSome_iff_exists,
      Array.isEmpty_iff, List.all_eq_true, List.mem_range] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hpx, nn, hn⟩, hpj⟩, hi⟩, hk⟩, hx⟩, hxp⟩, hfx⟩, hfree⟩, hux⟩, htx⟩, hkv⟩,
      hnv⟩, hsrc⟩, htm⟩ := h
    subst hpx
    have ha : args = #[dv, .Move ⟨x, #[]⟩] := by
      cases args; simp_all
    subst ha
    obtain ⟨l, pj⟩ := dest
    simp only at hpj
    subst hpj
    obtain ⟨k, hk', hkk⟩ : ∃ k, opKindM tys bd i dv = some k ∧ (k = .dur ∨ k = .int) := by
      revert hk
      cases opKindM tys bd i dv with
      | none => simp
      | some k => cases k <;> simp
    refine ⟨d, dv, x, l, nn, k, rfl, rfl, hn, hd, hdb, hi, hk', hkk, hx, ?_, hfx, hfree,
      by simpa using hux, htx, fun y hky hvy hy z hz => ?_, hnv, fun src hs => ?_, tmOkB_sound htm⟩
    · intro hm; simp [hm] at hxp
    · have := hkv y hy
      simp only [hky, hvy, Bool.and_self, Bool.not_true, Bool.false_or, List.all_eq_true] at this
      exact this z hz
    · obtain ⟨c, cd, cb, h1, h2, h3, h4, h5, h6, h7⟩ := tmoSrcB_sound (hsrc src hs)
      exact ⟨c, cd, cb, h1, h2, h3, h4, h5, h6, h7⟩
  · cases h

/-- The check of a call of `sim.run` (stage S), with the declaration `d` of the callee. -/
def simB (env : Env) (tys : Tys) (bs : List BodyId) (bd : Body) (i : Cells) (d : FnDecl)
    (args : Array Operand) (dest : Place) (n : Option BlockId) : Bool :=
  match args.toList with
  | [sv, wv, .Move ⟨x, px⟩] =>
    let j := (i.run sv.initOps).run wv.initOps
    px.isEmpty && n.isSome && decide (dest.proj = #[]) && decide (d.intrinsic = some .SimRun) &&
      decide (opKindM tys bd i sv = some .int) && decide (opKindM tys bd (i.run sv.initOps) wv = some .int) &&
      j.has x && !(fnProt tys bd j x).contains x && fnOf tys bd x &&
      freeOf (targets tys bd) j x && !upvarL bd x &&
      ((targets tys bd).getD x []).all j.has &&
      (List.range j.size).all (fun y => !(keptL bd y && (vrefOf tys bd y).isSome) ||
        ((targets tys bd).getD y []).all j.has) &&
      noVecSrcs tys ((fnSrcs tys bd).getD x []) &&
      ((fnSrcs tys bd).getD x []).all (tmoSrcB env tys bs bd dest.local)
  | _ => false

theorem simB_sound {env : Env} {tys : Tys} {bs : List BodyId} {bd : Body} {i : Cells}
    {fn : FnId} {d : FnDecl} {args : Array Operand} {dest : Place} {n : Option BlockId}
    (h : simB env tys bs bd i d args dest n = true) (hd : env.prog.fns[fn]? = some d)
    (hdb : d.body = none) : SimCall env tys (· ∈ bs) bd i fn args dest n := by
  unfold simB at h
  split at h
  · rename_i sv wv x px hargs
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', Option.isSome_iff_exists,
      Array.isEmpty_iff, List.all_eq_true, List.mem_range] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hpx, nn, hn⟩, hpj⟩, hi⟩, hks⟩, hkw⟩, hx⟩, hxp⟩, hfx⟩, hfree⟩, hux⟩, htx⟩,
      hkv⟩, hnv⟩, hsrc⟩ := h
    subst hpx
    have ha : args = #[sv, wv, .Move ⟨x, #[]⟩] := by
      cases args; simp_all
    subst ha
    obtain ⟨l, pj⟩ := dest
    simp only at hpj
    subst hpj
    refine ⟨d, sv, wv, x, l, nn, rfl, rfl, hn, hd, hdb, hi, hks, hkw, hx, ?_, hfx, hfree,
      by simpa using hux, htx, fun y hky hvy hy z hz => ?_, hnv, fun src hs => ?_⟩
    · intro hm; simp [hm] at hxp
    · have := hkv y hy
      simp only [hky, hvy, Bool.and_self, Bool.not_true, Bool.false_or, List.all_eq_true] at this
      exact this z hz
    · obtain ⟨c, cd, cb, h1, h2, h3, h4, h5, h6, h7⟩ := tmoSrcB_sound (hsrc src hs)
      exact ⟨c, cd, cb, h1, h2, h3, h4, h5, h6, h7⟩
  · cases h

/-- The check of a terminator of a body of the set `bs`: a call calls a body of `bs`
with arguments of the parameter kinds, and its result goes to a whole local of the
kind of the result. -/
def callB (env : Env) (tys : Tys) (bs : List BodyId) (bd : Body) (i : Cells) (ent : Bool) :
    TermKind → Bool
  | .Call (.Fn fn _) args dest _ n _ =>
    match env.prog.fns[fn]? with
    | some d => match d.body with
      | some cb_id => match env.prog.bodies[cb_id]? with
        | some cb =>
          n.isSome && decide (dest.proj = #[]) && bs.contains cb_id && entryOkB env cb_id cb &&
            (argsTypedB tys bd cb [] i args.toList (parsOf cb) ||
              ent && entryArgsB tys bd cb i args.toList (parsOf cb)) &&
            retB tys cb bd dest.local && envSizeB tys cb == 0
        | none => false
      | none => newB env tys bd fn d args dest n || pushB env tys bd i fn d args dest n ||
          lenB env tys bd i fn d args dest n || sleepB env tys bd i d args dest n ||
          clearB env tys bd i fn d args dest n || anyB env tys bd i fn d args dest n ||
          itemB env tys bd i fn d args dest n || appendB env tys bd i fn d args dest n || timeoutB env tys bs bd i d args dest n || simB env tys bs bd i d args dest n ||
          advanceB env tys bd fn d args dest n
    | none => false
  | .Call (.Value (.Copy ⟨x, px⟩)) args dest _ n _ =>
    n.isSome && px.isEmpty && decide (dest.proj = #[]) && fnOf tys bd x && i.has x &&
      (args.toList.flatMap Operand.moved).all (fun y => !keptL bd y) &&
      ((srcsOf tys bd x).all fun src => itemCallB env tys bs bd i args dest src) &&
      ((List.range i.size).all fun y => !(keptL bd y && (vrefOf tys bd y).isSome) ||
        ((targets tys bd).getD y []).all (i.run (args.toList.flatMap Operand.initOps)).has) &&
      ((targets tys bd).getD x []).all (i.run (args.toList.flatMap Operand.initOps)).has
  | .Handle h dest _ _ => handleB env tys bs bd i h dest
  | .Scope sc dest _ _ => scopeB env tys bs bd i sc dest
  | .Perform cap op args dest _ _ => performB env tys bs bd i cap op args dest
  | .Spawn _ (.Copy ⟨_, py⟩) (.Move ⟨x, px⟩) dest _ =>
    py.isEmpty && px.isEmpty && ((srcsOf tys bd x).all (spawnSrcB env tys bs bd dest)) &&
      freeOf (targets tys bd) i x && !upvarL bd x
  | .Fork sites branches dest _ _ => forkB env tys bs bd i sites branches dest
  | .Assert _ _ _ => allAbortB env tys bs
  | _ => true

theorem callB_sound (env : Env) (tys : Tys) (bs : List BodyId) (bd : Body) (i : Cells)
    (ent : Bool) (fn : FnId) (ty : Array TyId) (args : Array Operand) (dest : Place)
    (caps : CapArgs) (n u : Option BlockId)
    (h : callB env tys bs bd i ent (.Call (.Fn fn ty) args dest caps n u) = true) :
    (∃ d cb_id cb nn, n = some nn ∧ dest.proj = #[] ∧ env.prog.fns[fn]? = some d ∧
      d.body = some cb_id ∧ cb_id ∈ bs ∧ EntryOk env cb_id cb ∧
      (ArgsTyped tys bd cb [] i args.toList (parsOf cb) ∨
        (ent = true ∧ EntryArgs tys bd cb i args.toList (parsOf cb))) ∧
      RetOk tys cb bd dest.local ∧ envSizeB tys cb = 0) ∨
    NativeCall env tys bd i fn args dest n ∨ TimeoutCall env tys (· ∈ bs) bd i fn args dest n ∨
      SimCall env tys (· ∈ bs) bd i fn args dest n ∨
      (AdvanceCall env fn args dest n ∧ kindOf tys bd dest.local = some .unit) := by
  simp only [callB] at h
  split at h
  · rename_i d hd
    split at h
    · rename_i cb_id hdb
      split at h
      · rename_i cb hcb
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem,
          Option.isSome_iff_exists] at h
        obtain ⟨⟨⟨⟨⟨⟨⟨nn, hn⟩, hp⟩, hm⟩, he⟩, ha⟩, hd'⟩, hz⟩ := h
        refine Or.inl ⟨d, cb_id, cb, nn, hn, hp, hd, hdb, hm, entryOkB_sound env cb_id cb hcb he,
          ?_, retB_sound hd', by simpa using hz⟩
        simp only [Bool.or_eq_true, Bool.and_eq_true] at ha
        rcases ha with ha | ⟨he', ha⟩
        · exact .inl (argsTypedB_sound tys bd cb _ _ _ _ ha)
        · exact .inr ⟨he', entryArgsB_sound ha⟩
      · simp at h
    · rename_i hdb
      simp only [Bool.or_eq_true] at h
      rcases h with (((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h
      · exact Or.inr (.inl (.inl (newB_sound h hd hdb)))
      · exact Or.inr (.inl (.inr (.inl (pushB_sound h hd hdb))))
      · exact Or.inr (.inl (.inr (.inr (.inl (lenB_sound h hd hdb)))))
      · exact Or.inr (.inl (.inr (.inr (.inr (.inl (sleepB_sound h hd hdb))))))
      · exact Or.inr (.inl (.inr (.inr (.inr (.inr (.inl (clearB_sound h hd hdb)))))))
      · exact Or.inr (.inl (.inr (.inr (.inr (.inr (.inr (.inl (anyB_sound h hd hdb))))))))
      · exact Or.inr (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl (itemB_sound h hd hdb)))))))))
      · exact Or.inr (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (appendB_sound h hd hdb)))))))))
      · exact Or.inr (.inr (.inl (timeoutB_sound h hd hdb)))
      · exact Or.inr (.inr (.inr (.inl (simB_sound h hd hdb))))
      · exact Or.inr (.inr (.inr (.inr (advanceB_sound h hd hdb))))
  · simp at h

/-- A `ByMove` capture mode. -/
def capMove : CaptureMode → Bool
  | .ByMove => true
  | _ => false

theorem capMove_iff (m : CaptureMode) : capMove m = true ↔ m = .ByMove := by
  cases m <;> simp [capMove]

/-- A `Vec` field of an environment. -/
def fieldVec : Option EnvF → Bool
  | some (.vec _) => true
  | _ => false

theorem fieldVec_iff (o : Option EnvF) : fieldVec o = true ↔ ∃ e, o = some (.vec e) := by
  rcases o with _ | (k | k | k | k) <;> simp [fieldVec]

/-- The check of `CloOk` for each assignment of a body (M7 parts 1 to 5, step K3): a kept
or `Cap` capture of a copy of a whole local, or a `ByRef` or `ByMove` capture of a move of
a whole local. A capture is `ByMove` if and only if its field of the environment holds a
`Vec`, and `Cap` if and only if the field holds a capability. -/
def stmtCloB (env : Env) (tys : Tys) : StmtKind → Bool
  | .Assign _ (.Aggregate (.Closure c) ops) =>
    match env.prog.closures[c]? with
    | some d => d.captures.size == ops.size && (d.captures.toList.zip ops.toList).all (fun p =>
        match p.1.mode, p.2 with
        | .Kept, .Copy q => q.proj.isEmpty
        | .ByRef, .Move q => q.proj.isEmpty
        | .ByMove, .Move q => q.proj.isEmpty
        | .Cap, .Copy q => q.proj.isEmpty
        | _, _ => false) &&
      (List.range d.captures.size).all fun j => match d.captures[j]? with
        | some cap => capMove cap.mode == fieldVec (envField tys c j) &&
            capCap cap.mode == fieldCap (envField tys c j)
        | none => false
    | none => false
  | _ => true

theorem stmtCloB_sound (env : Env) (tys : Tys) (st : StmtKind) (h : stmtCloB env tys st = true) :
    StmtClo env tys st := by
  intro p rv hst c ops hrv
  subst hst; subst hrv
  simp only [stmtCloB] at h
  split at h
  · rename_i d hd
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
    refine ⟨d, hd, h.1.1, fun q hq => ?_, fun j hj => ?_⟩
    rotate_left
    · have hj' := h.2 j (List.mem_range.mpr hj)
      rw [Array.getElem?_eq_getElem hj] at hj'
      simp only [Bool.and_eq_true, beq_iff_eq] at hj'
      exact ⟨by rw [← capMove_iff, ← fieldVec_iff, hj'.1], by rw [← capCap_iff, ← fieldCap_iff, hj'.2]⟩
    have := h.1.2 q hq
    obtain ⟨cap, o⟩ := q
    simp only at this ⊢
    revert this
    cases cap.mode <;> cases o <;> simp only [imp_self, Bool.false_eq_true, false_imp_iff,
      reduceCtorEq, false_and, or_false, false_or, true_and, Operand.Copy.injEq,
      Operand.Move.injEq, Array.isEmpty_iff] <;> rename_i q <;> intro hq <;> exact ⟨q.local, by
        cases q; simp_all⟩
  · cases h

/-- The check of `CloOk` for each statement of a body. -/
def cloB (env : Env) (tys : Tys) (bd : Body) : Bool :=
  bd.blocks.toList.all fun blk => blk.stmts.toList.all fun st => stmtCloB env tys st.kind

theorem cloB_sound (env : Env) (tys : Tys) (bd : Body) (h : cloB env tys bd = true) (k : BlockId) (blk : Block)
    (hblk : bd.blocks[k]? = some blk) (j : Nat) (hj : j < blk.stmts.size) :
    StmtClo env tys blk.stmts[j].kind := by
  apply stmtCloB_sound
  have hb : blk ∈ bd.blocks.toList := by
    rw [Array.mem_toList_iff]; exact Array.mem_of_getElem? hblk
  have h1 := List.all_eq_true.mp h blk hb
  exact List.all_eq_true.mp h1 blk.stmts[j] (by rw [Array.mem_toList_iff]; exact Array.getElem_mem hj)

/-- The check of `ProgFrag.vecEntry` (M7 part 5): a body with a `Vec` field has an entry
block with no statement that calls an item with a body. -/
def vecEntryB (env : Env) (tys : Tys) (bd : Body) : Bool :=
  !((List.range (envSizeB tys bd)).any fun j => fieldVec (envFieldB tys bd j)) ||
  match bd.blocks[bd.entry]? with
  | some blk => blk.stmts.size == 0 &&
    (match blk.term.kind with
     | .Call (.Fn fn _) _ _ _ _ _ =>
       (match env.prog.fns[fn]? with
        | some d => d.body.isSome
        | none => false)
     | _ => false)
  | none => false

theorem vecEntryB_sound {env : Env} {tys : Tys} {bd : Body} (h : vecEntryB env tys bd = true)
    (j : Nat) (e : VTy) (hje : envFieldB tys bd j = some (.vec e)) :
    ∃ blk, bd.blocks[bd.entry]? = some blk ∧ blk.stmts.size = 0 ∧
      ∃ fn ty args dest caps n u d cb, blk.term.kind = .Call (.Fn fn ty) args dest caps n u ∧
        env.prog.fns[fn]? = some d ∧ d.body = some cb := by
  simp only [vecEntryB, Bool.or_eq_true, Bool.not_eq_true'] at h
  rcases h with h | h
  · have := List.any_eq_false.mp h j (List.mem_range.mpr (envFieldB_lt hje))
    rw [hje] at this
    simp [fieldVec] at this
  · revert h
    cases hb : bd.blocks[bd.entry]? with
    | none => simp
    | some blk =>
      intro h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨h0, h⟩ := h
      refine ⟨blk, rfl, h0, ?_⟩
      revert h
      cases hk : blk.term.kind with
      | Call callee args dest caps n u =>
        cases callee with
        | Fn fn ty =>
          intro h
          simp only at h
          split at h
          · rename_i d hd
            obtain ⟨cb, hcb⟩ := Option.isSome_iff_exists.mp h
            exact ⟨fn, ty, args, dest, caps, n, u, d, cb, rfl, hd, hcb⟩
          · cases h
        | Value o => simp
      | _ => simp

/-- The check of body `b` in the set of bodies `bs`. -/
def bodyProgB (env : Env) (tys : Tys) (bs : List BodyId) (b : BodyId) : Bool :=
  match env.prog.bodies[b]? with
    | none => false
    | some bd =>
      fragB tys bd (cellA bd) (initA bd) && noRegionB env b && cloB env tys bd &&
      vecEntryB env tys bd && kontRuleB tys bd &&
      ((List.range bd.blocks.size).all fun k =>
        match bd.blocks[k]?, (cellA bd)[k]?, (initA bd)[k]? with
        | some blk, some (some _), some (some i0) =>
          callB env tys bs bd (i0.run (stmtsInit blk blk.stmts.size)) (k == bd.entry)
            blk.term.kind
        | _, _, _ => true)

/-- The body `bd` could be the body of an `on abort` function that the unwinder runs: each
terminator is a leaf terminator, and it has one linear parameter of flat fields. -/
def onAbLikeB (env : Env) (bd : Body) : Bool :=
  bd.blocks.all (fun blk => onAbTB env bd blk.term.kind) &&
    match parsOf bd with
    | [p] => (linOf env.tys bd p).isSome
    | _ => false

/-- The `on abort` function of each type is in `bs`, or its body is not of `onAbLikeB`
(U5f.4c). -/
def onAbsB (env : Env) (bs : List BodyId) : Bool :=
  (List.range env.tys.adts.size).all fun a =>
    match onAbFnOf env a with
    | some ob => bs.contains ob || !(match env.prog.bodies[ob]? with
      | some bd => onAbLikeB env bd
      | none => false)
    | none => true

theorem onAbsB_sound {env : Env} {bs : List BodyId} (h : onAbsB env bs = true) (a : AdtId)
    (ks : List VTy) (ob : BodyId) (hg : OnAbGood env a ks) (hob : onAbFnOf env a = some ob) :
    ob ∈ bs := by
  obtain ⟨ob', cb, p, hob', he, hlf, hpar, hlin, -⟩ := hg
  rw [hob] at hob'; cases hob'
  have ha : a < env.tys.adts.size := by
    unfold onAbFnOf at hob
    cases e : env.tys.adts[a]? with
    | none => rw [e] at hob; simp at hob
    | some _ => exact lt_of_getElem? e
  have := List.all_eq_true.mp h a (List.mem_range.mpr ha)
  simp only [hob, he.body, Bool.or_eq_true, Bool.not_eq_true'] at this
  rcases this with h1 | h1
  · simpa using h1
  · have hall : onAbLikeB env cb = true := by
      unfold onAbLikeB
      rw [hpar]
      simp only [hlin, Option.isSome_some, Bool.and_true]
      refine Array.all_eq_true.mpr fun j hj => onAbTB_of ((hlf cb he.body).2 j _ ?_)
      exact Array.getElem?_eq_getElem hj
    rw [hall] at h1; cases h1

/-- The check of the program fragment for the set of bodies `bs`. -/
def progFragB (env : Env) (tys : Tys) (bs : List BodyId) : Bool :=
  bs.all (bodyProgB env tys bs) && onAbsB env bs

theorem progFragB_sound (env : Env) (tys : Tys) (bs : List BodyId)
    (h0 : progFragB env tys bs = true) (htys : env.tys = tys) : ProgFrag env tys (· ∈ bs) (anno env) := by
  have h : bs.all (bodyProgB env tys bs) = true := (Bool.and_eq_true _ _ ▸ h0).1
  have hon : onAbsB env bs = true := (Bool.and_eq_true _ _ ▸ h0).2
  have hb : ∀ b ∈ bs, ∃ bd, env.prog.bodies[b]? = some bd ∧
      fragB tys bd (cellA bd) (initA bd) = true ∧ noRegionB env b = true ∧
      cloB env tys bd = true ∧ vecEntryB env tys bd = true ∧ kontRuleB tys bd = true ∧
      (List.range bd.blocks.size).all (fun k =>
        match bd.blocks[k]?, (cellA bd)[k]?, (initA bd)[k]? with
        | some blk, some (some _), some (some i0) =>
          callB env tys bs bd (i0.run (stmtsInit blk blk.stmts.size)) (k == bd.entry)
            blk.term.kind
        | _, _, _ => true) = true := by
    intro b hb
    have := List.all_eq_true.mp h b hb
    unfold bodyProgB at this
    revert this
    cases hbd : env.prog.bodies[b]? with
    | none => simp
    | some bd =>
      intro this
      simp only [Bool.and_eq_true] at this
      exact ⟨bd, rfl, this.1.1.1.1.1, this.1.1.1.1.2, this.1.1.1.2, this.1.1.2, this.1.2,
        this.2⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, htys, ?_, ?_⟩
  · intro b hB
    obtain ⟨bd, hbd, hf, hr, -, -, -, -⟩ := hb b hB
    refine ⟨bd, hbd, ?_, noRegionB_sound env b hr⟩
    simp only [anno, hbd]
    exact fragB_sound tys bd _ _ hf
  · intro b bd hB hbd k blk c0 i0 hblk hc0 hi0 fn ty args dest caps n u hk
    obtain ⟨bd', hbd', -, -, -, -, -, hcall⟩ := hb b hB
    rw [hbd] at hbd'; cases hbd'
    simp only [anno, hbd] at hc0 hi0
    have hkl : k < bd.blocks.size := lt_of_getElem? hblk
    have := List.all_eq_true.mp hcall k (List.mem_range.mpr hkl)
    simp only [hblk, hc0, hi0, hk] at this
    rcases callB_sound env tys bs bd _ _ fn ty args dest caps n u this with
      ⟨d, cb_id, cb, nn, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ | h
    · exact .inl ⟨d, cb_id, cb, nn, h1, h2, h3, h4, h5, h6,
        h7.imp id fun ⟨he, ha⟩ => ⟨by simpa using he, ha⟩, h8, h9⟩
    · exact .inr h
  · intro b bd hB hbd j e hje
    obtain ⟨bd', hbd', -, -, -, hv, -, -⟩ := hb b hB
    rw [hbd] at hbd'; cases hbd'
    exact vecEntryB_sound hv j e hje
  · intro b bd hB hbd k blk c0 i0 hblk hc0 hi0 x args dest caps n u hk
    obtain ⟨bd', hbd', -, -, -, -, -, hcall⟩ := hb b hB
    rw [hbd] at hbd'; cases hbd'
    simp only [anno, hbd] at hc0 hi0
    have hkl : k < bd.blocks.size := lt_of_getElem? hblk
    have := List.all_eq_true.mp hcall k (List.mem_range.mpr hkl)
    simp only [hblk, hc0, hi0, hk, callB, Bool.and_eq_true, decide_eq_true_eq,
      Option.isSome_iff_exists, List.all_eq_true, Array.isEmpty_empty] at this
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨nn, hn⟩, -⟩, hp⟩, hfx⟩, hix⟩, hmv⟩, hall⟩, hkv⟩, htx⟩ := this
    refine ⟨nn, hn, hp, hfx, hix, fun y hy => by simpa using hmv y hy,
      fun src hs => itemCallB_sound (hall src hs), fun y hky hvy hy t ht => ?_, htx⟩
    have h1 := hkv y (List.mem_range.mpr hy)
    simp only [hky, hvy, Bool.and_self, Bool.not_true, Bool.false_or, List.all_eq_true] at h1
    exact h1 t ht
  · intro b bd hB hbd k blk c0 i0 hblk hc0 hi0 h dest n u hk
    obtain ⟨bd', hbd', -, -, -, -, -, hcall⟩ := hb b hB
    rw [hbd] at hbd'; cases hbd'
    simp only [anno, hbd] at hc0 hi0
    have hkl : k < bd.blocks.size := lt_of_getElem? hblk
    have := List.all_eq_true.mp hcall k (List.mem_range.mpr hkl)
    simp only [hblk, hc0, hi0, hk, callB] at this
    exact handleB_sound this
  · intro b bd hB hbd k blk c0 i0 hblk hc0 hi0 cap op args dest n u hk
    obtain ⟨bd', hbd', -, -, -, -, -, hcall⟩ := hb b hB
    rw [hbd] at hbd'; cases hbd'
    simp only [anno, hbd] at hc0 hi0
    have hkl : k < bd.blocks.size := lt_of_getElem? hblk
    have := List.all_eq_true.mp hcall k (List.mem_range.mpr hkl)
    simp only [hblk, hc0, hi0, hk, callB] at this
    exact performB_sound this
  · intro b bd hB hbd k blk c0 i0 hblk hc0 hi0 sc dest n u hk
    obtain ⟨bd', hbd', -, -, -, -, -, hcall⟩ := hb b hB
    rw [hbd] at hbd'; cases hbd'
    simp only [anno, hbd] at hc0 hi0
    have hkl : k < bd.blocks.size := lt_of_getElem? hblk
    have := List.all_eq_true.mp hcall k (List.mem_range.mpr hkl)
    simp only [hblk, hc0, hi0, hk, callB] at this
    exact scopeB_sound this
  · intro b bd hB hbd k blk c0 i0 hblk hc0 hi0 site y x dest n hk
    obtain ⟨bd', hbd', -, -, -, -, -, hcall⟩ := hb b hB
    rw [hbd] at hbd'; cases hbd'
    simp only [anno, hbd] at hc0 hi0
    have hkl : k < bd.blocks.size := lt_of_getElem? hblk
    have := List.all_eq_true.mp hcall k (List.mem_range.mpr hkl)
    simp only [hblk, hc0, hi0, hk, callB, Bool.and_eq_true, List.all_eq_true] at this
    obtain ⟨⟨⟨-, hall⟩, hfree⟩, hux⟩ := this
    exact ⟨fun src hs => spawnSrcB_sound (hall src hs), hfree, by simpa using hux⟩
  · intro b bd hB hbd k blk c0 i0 hblk hc0 hi0 sites branches dest n u hk
    obtain ⟨bd', hbd', -, -, -, -, -, hcall⟩ := hb b hB
    rw [hbd] at hbd'; cases hbd'
    simp only [anno, hbd] at hc0 hi0
    have hkl : k < bd.blocks.size := lt_of_getElem? hblk
    have := List.all_eq_true.mp hcall k (List.mem_range.mpr hkl)
    simp only [hblk, hc0, hi0, hk, callB] at this
    exact forkB_sound this
  · intro b bd hB hbd k t ht l hl
    simp only [anno, hbd] at ht
    rcases ht with ht | ht
    · exact map_envClear_noEnv ht l hl
    · exact map_envClear_noEnv ht l hl
  · intro b bd hB hbd k blk hblk j hj
    obtain ⟨bd', hbd', -, -, hc, -, -, -⟩ := hb b hB
    rw [hbd] at hbd'; cases hbd'
    exact cloB_sound env tys bd hc k blk hblk j hj
  · exact onAbsB_sound hon
  · intro b bd hB hbd
    obtain ⟨bd', hbd', -, -, -, -, hk, -⟩ := hb b hB
    rw [hbd] at hbd'; cases hbd'
    exact kontRuleB_sound hk
  · intro b bd hB hbd k blk c0 i0 hblk hc0 hi0 o n u hk
    obtain ⟨bd', hbd', -, -, -, -, -, hcall⟩ := hb b hB
    rw [hbd] at hbd'; cases hbd'
    simp only [anno, hbd] at hc0 hi0
    have hkl : k < bd.blocks.size := lt_of_getElem? hblk
    have := List.all_eq_true.mp hcall k (List.mem_range.mpr hkl)
    simp only [hblk, hc0, hi0, hk, callB] at this
    exact allAbortB_sound this

/-! ## The sources of the function parameters (M7 part 4)

`withPars` computes `Tys.pars`: for each function type, the sources of the function
values that a call of the program gives to a parameter of the type. The checks do not
trust it: a call checks that the sources of each function argument are sources of its
parameter (`ArgsTyped`). -/

/-- Add the sources `xs` to the sources of type `t`. -/
def addPar (acc : List (TyId × List FnSrc)) (t : TyId) (xs : List FnSrc) :
    List (TyId × List FnSrc) :=
  match acc.lookup t with
  | some ys => acc.map fun (u, zs) =>
      if u == t then (u, zs ++ xs.filter (fun x => !ys.contains x)) else (u, zs)
  | none => acc ++ [(t, xs)]

/-- The bodies that a call can enter: the body of an item, or a body of a source of the
called function local. -/
def calleeBodies (env : Env) (srcs : Array (List FnSrc)) : Callee → List BodyId
  | .Fn f _ => ((env.prog.fns[f]?).bind (·.body)).toList
  | .Value (.Copy ⟨x, _⟩) | .Value (.Move ⟨x, _⟩) => (srcs.getD x []).filterMap (srcBodyB env)
  | _ => []

/-- One round: each function argument of each call adds its sources to the type of its
parameter. -/
def parsRound (env : Env) (tys : Tys) (acc : List (TyId × List FnSrc)) :
    List (TyId × List FnSrc) :=
  let tys' := { tys with pars := some acc.toArray }
  env.prog.bodies.toList.foldl (fun acc bd =>
    let srcs := fnSrcs tys' bd
    bd.blocks.toList.foldl (fun acc blk =>
      match blk.term.kind with
      | .Call callee args _ _ _ _ =>
        (calleeBodies env srcs callee).foldl (fun acc cb_id =>
          match env.prog.bodies[cb_id]? with
          | some cb => ((parsOf cb).zip args.toList).foldl (fun acc (l, o) =>
              match o, cb.locals[l]? with
              | .Copy ⟨y, p⟩, some d | .Move ⟨y, p⟩, some d =>
                if p.isEmpty && fnOf tys' bd y then addPar acc d.ty (srcs.getD y []) else acc
              | _, _ => acc) acc
          | none => acc) acc
      | _ => acc) acc) acc

/-- `Tys.pars` by rounds (a fixed number: the checks do not trust the result). -/
def withPars (env : Env) (tys : Tys) : Tys :=
  let rec go : Nat → List (TyId × List FnSrc) → List (TyId × List FnSrc)
    | 0, acc => acc
    | k + 1, acc => go k (parsRound env tys acc)
  { tys with pars := some (go 8 []).toArray }

end Weft.Safety
