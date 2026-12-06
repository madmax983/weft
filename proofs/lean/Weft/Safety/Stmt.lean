/-
The statements of the scalar fragment (Track M, stage M5).

`stmtFrag` accepts a statement of the fragment in a cell state and an init state:
an assignment of an rvalue of the fragment to a whole scalar local of the same kind,
`Live`, and `Dead` of a local that is not foreign. `stmt_inv` shows that such a
statement has no UB and keeps the frame invariant, with the cell state moved by the
cell ops of the statement and the init state moved by its init ops.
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
  | .Iter _, h => cases h
  | .Len _, h => cases h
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
  ⟨hinv.top, hinv.noEnv, hinv.live, hinv.distinct, hinv.cell, hinv.init, hinv.ksz, hinv.fsz,
    hinv.csz⟩

/-- The operands of a `print` read values whose text has no UB and that are data. -/
theorem opsShow_safe {tys : Tys} {bd : Body} {s : State} {f : Frame} {c i : Cells}
    (hinv : FrameInv tys bd s f c i) :
    ∀ (os : List Operand), os.all (showOk tys bd i) = true →
      Safe (os.mapM readOperand) s fun vs s' => s' = s ∧
        ∀ v ∈ vs, ∃ k, ValOk k v ∧ k.adtsIn tys = true ∧ k.depth ≤ flatDepth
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

/-- A statement of the scalar fragment in cell state `c` and init state `i`. -/
def stmtFrag (tys : Tys) (bd : Body) (c i : Cells) : StmtKind → Bool
  | .Assign p rv =>
    p.proj.isEmpty && c.has p.local && decide (p.local < i.size) &&
      (match rvKind tys bd i rv, kindOf tys bd p.local with
       | some k, some k' => k == k'
       | _, _ => false)
  | .Live l => decide (l < i.size)
  | .Dead l => !bd.foreign l && c.has l && decide (l < i.size)
  | .Print ops => ops.toList.all (showOk tys bd i)
  | _ => false

/-- A statement of the fragment has no UB and keeps the frame invariant. -/
theorem stmt_inv (env : Env) (tys : Tys) (bd : Body) (s : State) (f : Frame) (c i : Cells)
    (htys : env.tys = tys) (st : StmtKind) (hinv : FrameInv tys bd s f c i) (hst : stmtFrag tys bd c i st = true) :
    Safe (execStmt env bd st) s fun _ s' =>
      ∃ cs, FrameInv tys bd s' { f with cells := cs } (c.run (bd.stmtOps st))
        (i.run st.initOps) := by
  match st, hst with
  | .Assign ⟨l, proj⟩ rv, hst =>
    simp only [stmtFrag, Bool.and_eq_true, decide_eq_true_eq] at hst
    obtain ⟨⟨⟨hp, hcl⟩, hsz⟩, hm⟩ := hst
    have hp' : proj = #[] := by simpa using hp
    subst hp'
    split at hm
    · rename_i k k' hk hk'
      have hkk : k = k' := by simpa using hm
      subst hkk
      have hc : c.run (bd.stmtOps (.Assign ⟨l, #[]⟩ rv)) = c :=
        run_usesOnly c _ (usesOnly_append (usesOnly_rvalue rv) (usesOnly_place _))
      rw [hc]
      have hrvops : i.run rv.initOps = i := run_usesOnly i _ (usesOnly_rvInit rv k hk)
      exact safe_mono _ s _ _ (assign_inv env tys bd s f c i l rv k hinv hcl hk' hsz hrvops
        (rvKind_safe env htys hinv rv k hk)) (fun _ s' h => ⟨f.cells, h⟩)
    · cases hm
  | .Live l, hst =>
    simp only [stmtFrag, decide_eq_true_eq] at hst
    exact safe_mono _ s _ _ (live_inv env tys bd s f c i l hinv hst)
      (fun _ _ h => h)
  | .Dead l, hst =>
    simp only [stmtFrag, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hst
    obtain ⟨⟨hfor, hcl⟩, hsz⟩ := hst
    have hc : l < c.size := hinv.csz ▸ hsz
    have hops : c.run (bd.stmtOps (.Dead l)) = c.run [.kill l] := by
      simp only [Body.stmtOps, hfor, Bool.false_eq_true, ↓reduceIte]
      split <;> rfl
    rw [hops]
    exact safe_mono _ s _ _ (dead_inv env tys bd s f c i l hinv hcl hfor hc hsz)
      (fun _ _ h => h)
  | .Drop _, hst => cases hst
  | .Consume _, hst => cases hst
  | .Uninit _, hst => cases hst
  | .Bounds _ _, hst => cases hst
  | .Mention _, hst => cases hst
  | .Print ops, hst =>
    simp only [stmtFrag] at hst
    have hc : c.run (bd.stmtOps (.Print ops)) = c := run_usesOnly c _ (usesOnly_flatMap _)
    have hi : i.run (StmtKind.initOps (.Print ops)) = i :=
      run_usesOnly i _ (usesOnly_showInit _ hst)
    rw [hc, hi]
    exact safe_mono _ s _ _ (print_safe env htys hinv ops hst) fun _ s' ⟨o, hs'⟩ => by
      subst hs'; exact ⟨f.cells, inv_out hinv o⟩
  | .UnwindValue _ _, hst => cases hst
  | .UnwindKont _, hst => cases hst

end Weft.Safety
