/-
Init ops that only read (Track M, stage M5): `UsesOnly`. The rvalues and operands of
the fragment with no move keep the init state. `print_safe`: a `print` of values of
the fragment changes only the output.
-/
import Weft.Safety.Rv

namespace Weft.Safety

open Weft.Sem Weft.IR

/-- Each op of the list is a use. A use changes no state. -/
def UsesOnly (ops : List CellOp) : Prop := ∀ op ∈ ops, ∃ l, op = .use l

theorem run_usesOnly (u : Cells) (ops : List CellOp) (h : UsesOnly ops) : u.run ops = u := by
  induction ops with
  | nil => rfl
  | cons op ops ih =>
    obtain ⟨l, rfl⟩ := h op (List.mem_cons_self ..)
    exact ih (fun o ho => h o (List.mem_cons_of_mem _ ho))

theorem usesOnly_append {a b : List CellOp} (ha : UsesOnly a) (hb : UsesOnly b) :
    UsesOnly (a ++ b) := by
  intro op h
  rcases List.mem_append.mp h with h | h
  · exact ha op h
  · exact hb op h

theorem usesOnly_place (p : Place) : UsesOnly p.useOps := by
  intro op h
  simp only [Place.useOps, List.mem_cons, List.mem_filterMap] at h
  rcases h with rfl | ⟨x, _, hx⟩
  · exact ⟨_, rfl⟩
  · cases x <;> simp at hx
    exact ⟨_, hx.symm⟩

theorem usesOnly_readOps (p : Place) : UsesOnly p.readOps := usesOnly_place p

theorem usesOnly_operand (o : Operand) : UsesOnly o.useOps := by
  cases o
  · exact usesOnly_place _
  · exact usesOnly_place _
  · intro _ h; cases h

theorem usesOnly_flatMap (os : List Operand) : UsesOnly (os.flatMap Operand.useOps) := by
  intro op h
  obtain ⟨o, _, ho⟩ := List.mem_flatMap.mp h
  exact usesOnly_operand o op ho

theorem usesOnly_rvalue (rv : Rvalue) : UsesOnly rv.useOps := by
  cases rv with
  | Use o => exact usesOnly_operand o
  | Unary _ _ o => exact usesOnly_operand o
  | Binary _ _ x y => exact usesOnly_append (usesOnly_operand x) (usesOnly_operand y)
  | Iter src =>
    cases src with
    | Range x y => exact usesOnly_append (usesOnly_operand x) (usesOnly_operand y)
    | Elems p => exact usesOnly_place p
  | Ref p => exact usesOnly_place p
  | Len p => exact usesOnly_place p
  | Discriminant p => exact usesOnly_place p
  | ClosureIs p _ => exact usesOnly_place p
  | Aggregate _ ops => exact usesOnly_flatMap _
  | Concat ops => exact usesOnly_flatMap _

theorem usesOnly_opInit {tys : Tys} {bd : Body} {i : Cells} (o : Operand) (k : VTy)
    (h : opKind tys bd i o = some k) : UsesOnly o.initOps := by
  cases o with
  | Copy p => exact usesOnly_readOps p
  | Move p => simp [opKind] at h
  | Const _ => intro _ h; cases h

theorem usesOnly_opsInit {tys : Tys} {bd : Body} {i : Cells} :
    ∀ (os : List Operand) (ks : List VTy), os.mapM (opKind tys bd i) = some ks →
      UsesOnly (os.flatMap Operand.initOps)
  | [], _, _ => fun _ h => by cases h
  | o :: os, ks, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.pure_def] at h
    cases hk : opKind tys bd i o with
    | none => rw [hk] at h; cases h
    | some k =>
      rw [hk] at h
      cases hks : os.mapM (opKind tys bd i) with
      | none => rw [hks] at h; cases h
      | some ks' =>
        rw [List.flatMap_cons]
        exact usesOnly_append (usesOnly_opInit o k hk) (usesOnly_opsInit os ks' hks)

theorem usesOnly_showInit {tys : Tys} {bd : Body} {i : Cells} (os : List Operand)
    (h : os.all (showOk tys bd i) = true) : UsesOnly (os.flatMap Operand.initOps) := by
  intro op hop
  obtain ⟨o, ho, hop⟩ := List.mem_flatMap.mp hop
  have hs := List.all_eq_true.mp h o ho
  simp only [showOk] at hs
  split at hs
  · rename_i k hk; exact usesOnly_opInit o k hk op hop
  · cases hs

theorem usesOnly_rvInit {tys : Tys} {bd : Body} {i : Cells} (rv : Rvalue) (k : VTy)
    (h : rvKind tys bd i rv = some k) : UsesOnly rv.initOps := by
  match rv, h with
  | .Use o, h => exact usesOnly_opInit o k h
  | .Unary .Neg _ o, h =>
    simp only [rvKind] at h
    split at h
    · rename_i ho; exact usesOnly_opInit o .int ho
    · cases h
  | .Unary .Not _ o, h =>
    simp only [rvKind] at h
    split at h
    · rename_i ho; exact usesOnly_opInit o .bool ho
    · cases h
  | .Binary _ _ x y, h =>
    simp only [rvKind] at h
    split at h
    · rename_i kx ky hx hy
      exact usesOnly_append (usesOnly_opInit x kx hx) (usesOnly_opInit y ky hy)
    · cases h
  | .Aggregate ak ops, h =>
    show UsesOnly (ops.toList.flatMap Operand.initOps)
    cases ak with
    | Tuple =>
      simp only [rvKind, Option.map_eq_some_iff] at h
      obtain ⟨ks, hks, -⟩ := h
      exact usesOnly_opsInit _ ks hks
    | Struct t =>
      simp only [rvKind] at h
      split at h
      · split at h
        · rename_i hks; exact usesOnly_opsInit _ _ hks
        · cases h
      · cases h
    | Variant t j =>
      simp only [rvKind] at h
      split at h
      · split at h
        · split at h
          · rename_i hks; exact usesOnly_opsInit _ _ hks
          · cases h
        · cases h
      · cases h
    | Array => simp [rvKind] at h
    | Vec => simp [rvKind] at h
    | Closure _ => simp [rvKind] at h
  | .Discriminant p, _ => exact usesOnly_readOps p
  | .Ref _, h => cases h
  | .Iter (.Range x y), h =>
    simp only [rvKind] at h
    split at h
    · rename_i hxy
      exact usesOnly_append (usesOnly_opInit x .int hxy.1) (usesOnly_opInit y .int hxy.2)
    · cases h
  | .Iter (.Elems _), h => cases h
  | .Len p, _ => exact usesOnly_readOps p
  | .ClosureIs _ _, h => cases h
  | .Concat ops, h =>
    show UsesOnly (ops.toList.flatMap Operand.initOps)
    simp only [rvKind] at h
    split at h
    · rename_i hall; exact usesOnly_showInit _ hall
    · cases h

/-- A change of the output keeps the frame invariant. -/
theorem inv_out {tys : Tys} {bd : Body} {s : State} {f : Frame} {c i : Cells}
    (hinv : FrameInv tys bd s f c i) (o : Array String) :
    FrameInv tys bd { s with out := o } { f with cells := f.cells } c i :=
  ⟨hinv.top, hinv.noEnv, hinv.live, hinv.distinct, hinv.cell, hinv.init, hinv.refs, hinv.ksz,
    hinv.fsz, hinv.csz, own_eq hinv.own rfl rfl rfl rfl, hinv.vecs, hinv.vrefs, hinv.owns, hinv.fns, hinv.konts, hinv.scps,
    hinv.tsks.cast rfl rfl, hinv.lent, hinv.flatv, hinv.itrs, hinv.srefs, hinv.kmall⟩

/-- The operands of a `print` read values whose text has no UB and that are data. -/
theorem opsShow_safe {tys : Tys} {bd : Body} {s : State} {f : Frame} {c i : Cells}
    (hinv : FrameInv tys bd s f c i) :
    ∀ (os : List Operand), os.all (showOk tys bd i) = true →
      Safe (os.mapM readOperand) s fun vs s' => s' = s ∧
        ∀ v ∈ vs, ∃ k, ValOk k v ∧ k.adtsIn tys = true ∧ k.flat
  | [], _ => safe_pure _ _ _ ⟨rfl, fun _ h => by cases h⟩
  | o :: os, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    obtain ⟨ho, hos⟩ := h
    simp only [showOk] at ho
    split at ho
    · rename_i k hk
      simp only [Bool.and_eq_true, decide_eq_true_eq] at ho
      rw [List.mapM_cons]
      refine safe_bind _ _ s _ _ (opKind_safe hinv o k hk) ?_
      rintro v s1 ⟨hs1, hv⟩
      subst hs1
      refine safe_bind _ _ s1 _ _ (opsShow_safe hinv os hos) ?_
      rintro vs s2 ⟨hs2, hvs⟩
      subst hs2
      refine safe_pure _ _ _ ⟨rfl, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨k, hv, ho.1, ho.2⟩
      · exact hvs x hx
    · cases ho

/-- A `print` of operands of the fragment has no UB; it changes only the output. -/
theorem print_safe (env : Env) {tys : Tys} {bd : Body} {s : State} {f : Frame} {c i : Cells}
    (htys : env.tys = tys) (hinv : FrameInv tys bd s f c i) (ops : Array Operand)
    (h : ops.toList.all (showOk tys bd i) = true) :
    Safe (execStmt env bd (.Print ops)) s fun _ s' => ∃ o, s' = { s with out := o } := by
  simp only [execStmt]
  refine safe_bind _ _ s _ _ (opsShow_safe hinv _ h) ?_
  rintro vs s1 ⟨hs1, hvs⟩
  subst hs1
  refine safe_bind _ _ s1 _ _ (safe_mapM_keep _ _ s1 fun v hv => ?_) ?_
  · obtain ⟨k, hk, ha, -⟩ := hvs v hv
    exact showVal_safe env _ k v true 0 s1 hk (htys ▸ ha)
  · rintro parts s2 hs2
    subst hs2
    refine safe_bind _ _ s2 _ (fun _ s' => ∃ o, s' = { s2 with out := o }) ?_ ?_
    · exact ⟨_, rfl⟩
    · rintro _ s3 ⟨o, rfl⟩
      refine safe_bind _ _ _ _ _ (safe_forIn_keep _ _ _ _ fun v hv _ => ?_) ?_
      rotate_left
      · rintro _ s4 rfl
        exact safe_pure _ _ _ ⟨o, rfl⟩
      obtain ⟨k, hk, -, hd⟩ := hvs v hv
      unfold Safe
      simp only [run_bind, run_dropVal_flat v _ (flat_of_valOk hk hd), run_pure]
      simp

end Weft.Safety
