/-
The statements of the scalar fragment (Track M, stage M5).

`stmtFrag` accepts a statement of the fragment in a cell state and an init state:
an assignment of an rvalue of the fragment to a whole scalar local of the same kind,
`Live`, and `Dead` of a local that is not foreign, and (M9 step D) `UnwindValue` of a
whole local of a flat shape with a value. `stmt_inv` shows that such a
statement has no UB and keeps the frame invariant, with the cell state moved by the
cell ops of the statement and the init state moved by its init ops.
-/
import Weft.Safety.ItrStmt
import Weft.Safety.SRefStmt
import Weft.Safety.EnvRead
import Weft.Safety.Linear
import Weft.Safety.OwnAgg
import Weft.Safety.VecLit

namespace Weft.Safety

open Weft.Sem Weft.IR

variable {O : Addr → Prop}

/-- An assignment of the fragment to a whole local `l`: an rvalue of the shape of `l`,
or (stage M6) a reference rvalue for a reference local (`refRvOk`), or (stage O2) a
literal or a move for an owning local (`ownAssignOk`), or (stage E2) an iterator over the
elements of a `Vec` for an iterator local (`itrAssignOk`), or (stage VL) a literal of
scalar elements for a `Vec` local (`vecLitOk`). -/
def assignOk (tys : Tys) (bd : Body) (i : Cells) (l : LocalId) (rv : Rvalue) : Bool :=
  (match rvKindM tys bd i rv, kindOf tys bd l with
   | some k, some k' => k == k'
   | _, _ => false) || refRvOk tys bd i l rv || vecRvOk tys bd i l rv ||
    vrefRvOk tys bd i l rv || fnRvOk tys bd i l rv || envRvOk tys bd i l rv ||
    envRefOk tys bd l rv || envVRefOk tys bd l rv || linAssignOk tys bd i l rv ||
    ownAssignOk tys bd i l rv || itrAssignOk tys bd i l rv || vecLitOk tys bd i l rv ||
    envSRefOk tys bd l rv

/-- A statement of the scalar fragment in cell state `c` and init state `i`. -/
def stmtFrag (tys : Tys) (bd : Body) (c i : Cells) : StmtKind → Bool
  | .Assign p rv =>
    (p.proj.isEmpty && c.has p.local && decide (p.local < i.size) && !upvarL bd p.local &&
      assignOk tys bd i p.local rv) || derefAssignOk tys bd c i p rv
  | .Live l => decide (l < i.size) && freeOf (targets tys bd) i l && !isEnvL bd l &&
    capFree tys bd i l && !upvarL bd l
  | .Dead l => !bd.foreign l && c.has l && decide (l < i.size) &&
    freeOfR (targets tys bd) (fun r => (vrefOf tys bd r).isSome) i l && capFree tys bd i l
  | .Print ops => ops.toList.all (showOkV tys bd i)
  | .Uninit _ => true
  | .Mention p => p.proj.isEmpty && c.has p.local
  | .Consume p => p.proj.isEmpty && i.has p.local && (linOf tys bd p.local).isSome && !upvarL bd p.local
  | .UnwindValue p _ => p.proj.isEmpty && i.has p.local && (kindOf tys bd p.local).isSome
  -- The bounds check of an index of a `Vec` in a value of a heavy shape (stage O6).
  | .Bounds p o => (match heavyPlace tys bd i (elemsPlace p) with
    | some (.vec _) => true
    | _ => false) && opKind tys bd i o == some .int
  | _ => false

/-- `Uninit` keeps the state: the init analysis ends the value, the machine does
nothing. -/
theorem run_uninit (env : Env) (bd : Body) (s : State) (p : Place) :
    StateT.run (ExceptT.run (execStmt env bd (.Uninit p))) s = (.ok (), s) := by
  simp only [execStmt, run_pure]

/-- A `Mention` of a whole local with a cell keeps the state. -/
theorem run_mention (env : Env) {tys : Tys} {bd : Body} {s : State} {f : Frame} {c i : Cells}
    (hinv : FrameInv tys bd s f c i) (l : LocalId) (hcl : c.has l = true) :
    StateT.run (ExceptT.run (execStmt env bd (.Mention ⟨l, #[]⟩))) s = (.ok (), s) := by
  obtain ⟨a, ha⟩ := hinv.cell l hcl
  simp only [execStmt, run_bind, evalPlace, deepFuel_succ,
    run_evalPlace_local s f l a 99999 hinv.top (plain_of_inv hinv ha), run_pure]

/-- The state after a statement of the fragment that keeps the state. -/
theorem run_noop (env : Env) {tys : Tys} {bd : Body} {s : State} {f : Frame} {c i : Cells}
    (hinv : FrameInv tys bd s f c i) (p : Place) (hm : p.proj.isEmpty = true)
    (hcl : c.has p.local = true) :
    StateT.run (ExceptT.run (execStmt env bd (.Mention p))) s = (.ok (), s) ∧
      c.run (bd.stmtOps (.Mention p)) = c ∧ i.run (StmtKind.initOps (.Mention p)) = i := by
  obtain ⟨l, proj⟩ := p
  have hp' : proj = #[] := by simpa using hm
  subst hp'
  exact ⟨run_mention env hinv l hcl, run_usesOnly c _ (usesOnly_place _),
    by simp [StmtKind.initOps]; rfl⟩

/-- A store of the value that the cell holds keeps the state. -/
theorem storeCell_same (s : State) (a : Addr) (v : Val) (hv : s.heap[a]? = some (some v)) :
    storeCell s a v = s := by
  unfold storeCell
  have : s.heap.set! a (some v) = s.heap := by
    rw [Array.set!_eq_setIfInBounds]
    apply Array.ext_getElem?
    intro j
    rw [Array.getElem?_setIfInBounds]
    split
    · subst_vars
      have hlt : j < s.heap.size := by
        rcases Nat.lt_or_ge j s.heap.size with h' | h'
        · exact h'
        · rw [Array.getElem?_eq_none h'] at hv; cases hv
      rw [Array.getElem?_eq_getElem hlt] at hv
      simp [hlt, Option.some.inj hv]
    · rfl
  rw [this]

/-- `UnwindValue` of a whole local of a flat shape with a value keeps the state: the value
has no linear part (M9 step D part 1). -/
theorem run_unwindValue (env : Env) {tys : Tys} {bd : Body} {s : State} {f : Frame} {c i : Cells}
    (hinv : FrameInv tys bd s f c i) (l : LocalId) (k : VTy) (act : UnwindAction)
    (hi : i.has l = true) (hk : kindOf tys bd l = some k) :
    StateT.run (ExceptT.run (execStmt env bd (.UnwindValue ⟨l, #[]⟩ act))) s = (.ok (), s) := by
  obtain ⟨a, v, k', ha, hv, hk', hvk⟩ := hinv.init l hi (refKindOf_of_kind hk)
    (vecOf_of_kind hk) (vrefOf_of_kind hk) (ownOf_of_kind hk) (fnOf_of_kind hk) (kontOf_of_kind hk) (scpOf_of_kind hk) (tskOf_of_kind hk) (itrOf_of_kind hk) (srefOf_of_kind hk)
  rw [hk] at hk'; cases hk'
  have hext := run_extractLinear_flat s (kindOf_depth hk) hvk
  simp only [execStmt, unwindPlace, run_bind, run_top s f hinv.top, ha, Option.join,
    Option.bind_some, id_eq]
  simp only [Array.forIn_toList.symm, List.forIn_nil, run_pure, run_get, hv, Option.bind_some, Val.get?, id_eq, run_bind, hext,
    run_store_cell s a v v hv, storeCell_same s a v hv]
  rfl

/-- A bounds check of the fragment has no UB and keeps the state (stage O6). An index that
is out of range is a fault. -/
theorem bounds_safe (env : Env) {tys : Tys} {bd : Body} {s : State} {f : Frame} {c i : Cells}
    (hinv : FrameInv tys bd s f c i) (p : Place) (o : Operand)
    (h : stmtFrag tys bd c i (.Bounds p o) = true) :
    Safe (execStmt env bd (.Bounds p o)) s fun _ s' => s' = s := by
  simp only [stmtFrag, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨hp, ho⟩ := h
  split at hp
  · rename_i e hpe
    refine (safe_congr _ ((evalPlace (elemsPlace p) >>= load >>= elemsOf) >>= fun r =>
      readOperand o >>= fun v => intOf v >>= fun j =>
        if j < 0 || r.2.1 + j.toNat ≥ r.2.2 then
          fault s!"index {j} is out of bounds (length {r.2.2 - r.2.1})"
        else pure ()) s _ (by simp only [execStmt, bind_assoc]; rfl)).mpr ?_
    refine safe_bind _ _ s _ _ (elems_safe hinv _ e hpe) ?_
    rintro r s1 ⟨hs1, -⟩
    rw [hs1]
    refine safe_bind _ _ s _ _ (opKind_safe hinv o .int ho) ?_
    rintro v s2 ⟨hs2, hv⟩
    rw [hs2]
    obtain ⟨m, rfl⟩ := valOk_int.mp hv
    refine safe_bind _ _ s _ (fun j s' => s' = s ∧ j = m) ⟨rfl, rfl⟩ ?_
    rintro _ s3 ⟨hs3, rfl⟩
    rw [hs3]
    split
    · exact safe_fault _ _ _
    · exact safe_pure _ _ _ rfl
  · cases hp

/-- The ops of a bounds check of the fragment only use locals. -/
theorem usesOnly_bounds {tys : Tys} {bd : Body} {c i : Cells} {p : Place} {o : Operand}
    (h : stmtFrag tys bd c i (.Bounds p o) = true) :
    UsesOnly (StmtKind.initOps (.Bounds p o)) := by
  simp only [stmtFrag, Bool.and_eq_true, beq_iff_eq] at h
  exact usesOnly_append (usesOnly_readOps p) (usesOnly_opInit o _ h.2)

/-- An assignment of an rvalue of the fragment (with moves) to a whole local of the
same kind: no UB, the frame invariant with the init ops of the statement, and a
footprint in the frame. -/
theorem assign_step (env : Env) {tys : Tys} {bd : Body} {s : State} {f : Frame} {c i : Cells}
    (htys : env.tys = tys) (hinv : FrameInv tys bd s f c i) (l : LocalId) (rv : Rvalue)
    (k : VTy) (hcl : c.has l = true) (hk : rvKindM tys bd i rv = some k)
    (hk' : kindOf tys bd l = some k) (hsz : l < i.size) (hu : upvarL bd l = false) :
    Safe (execStmt env bd (.Assign ⟨l, #[]⟩ rv)) s fun _ s' =>
      FrameInv tys bd s' f c (i.run (StmtKind.initOps (.Assign ⟨l, #[]⟩ rv))) ∧
        Foot f O s s' := by
  have hops : StmtKind.initOps (.Assign ⟨l, #[]⟩ rv) = rv.initOps ++ setOps l := by
    simp [StmtKind.initOps, Place.writeOps]
  have hrun : i.run (rv.initOps ++ setOps l) = (i.run rv.initOps).run (setOps l) := by
    simp only [Cells.run, List.foldl_append]
  rw [hops, hrun]
  exact assign_gen env tys bd s f c _ l rv k hcl hk' (by rw [size_run]; exact hsz) hu
    (rvKindM_step env htys hinv rv k hk)

/-- An assignment of the fragment to a whole local: no UB, the frame invariant with the
init ops of the statement, and a footprint in the frame. -/
theorem assign_any (env : Env) {tys : Tys} {bd : Body} {s : State} {f : Frame} {c i : Cells}
    (htys : env.tys = tys) (hinv : FrameInv tys bd s f c i) (hvw : ViewVals tys bd s f)
    (hvr : ViewRefs tys bd s f) (l : LocalId) (rv : Rvalue)
    (hcl : c.has l = true) (hsz : l < i.size) (hu : upvarL bd l = false)
    (h : assignOk tys bd i l rv = true) (hclo : CloOk env tys rv)
    (hO : ∀ (l : LocalId) (a : Addr), f.cells[l]? = some (some a) → ∀ x ∈ bufsAt s.heap a, O x)
    (hlt : ∀ a, IsCell s a → a < s.heap.size) :
    Safe (execStmt env bd (.Assign ⟨l, #[]⟩ rv)) s fun _ s' =>
      FrameInv tys bd s' f c (i.run (StmtKind.initOps (.Assign ⟨l, #[]⟩ rv))) ∧
        Foot f O s s' := by
  simp only [assignOk, Bool.or_eq_true] at h
  rcases h with (((((((((((hm | hm) | hm) | hm) | hm) | hm) | hm) | hm) | hm) | hm) | hm) | hm) | hm
  · split at hm
    · rename_i k k' hk hk'
      have hkk : k = k' := by simpa using hm
      subst hkk
      exact assign_step env htys hinv l rv k hcl hk hk' hsz hu
    · cases hm
  · exact ref_assign_step env hinv l rv hcl hsz hu hm
  · exact vec_assign_step env hinv l rv hcl hsz hu hm hO
  · exact vref_assign_step env hinv l rv hcl hsz hu hm
  · exact fn_assign_step env hinv hlt l rv hcl hsz hu hm hclo
  · exact env_assign_step env hinv hvw l rv hcl hsz hu hm
  · exact env_ref_assign_step env hinv hvw hvr l rv hcl hsz hu hm
  · exact env_vref_assign_step env hinv hvw hvr l rv hcl hsz hu hm
  · exact lin_assign_any env htys hinv l rv hcl hsz hu hm
  · obtain ⟨k, hk, hr, hit⟩ := ownAssignOk_sound hm
    exact own_assign_step env htys hinv l rv hcl hsz hu k hk hr hit hO
  · exact itr_assign_step env hinv l rv hcl hsz hu hm
  · exact vec_lit_step env hinv l rv hcl hsz hu hm hO hlt
  · exact env_sref_assign_step env hinv hvw hvr l rv hcl hsz hu hm

/-- The init ops of `Consume` of a whole local: the use, then the kill. -/
theorem initOps_consume (i : Cells) (l : LocalId) :
    i.run (StmtKind.initOps (.Consume ⟨l, #[]⟩)) = i.run [.kill l] := by
  simp only [StmtKind.initOps, Array.isEmpty_empty, ↓reduceIte, Cells.run, List.foldl_append]
  exact congrArg (fun u => Cells.run u [.kill l]) (run_usesOnly i _ (usesOnly_readOps _))

/-- A statement of the fragment has no UB and keeps the frame invariant. -/
theorem stmt_inv (env : Env) (tys : Tys) (bd : Body) (s : State) (f : Frame) (c i : Cells)
    (htys : env.tys = tys) (st : StmtKind) (hinv : FrameInv tys bd s f c i)
    (hvw : ViewVals tys bd s f) (hvr : ViewRefs tys bd s f) (hst : stmtFrag tys bd c i st = true)
    (hclo : StmtClo env tys st) (hlt : ∀ a, IsCell s a → a < s.heap.size) :
    Safe (execStmt env bd st) s fun _ s' =>
      ∃ cs, FrameInv tys bd s' { f with cells := cs } (c.run (bd.stmtOps st))
        (i.run st.initOps) := by
  match st, hst with
  | .Assign ⟨l, proj⟩ rv, hst =>
    have hc : c.run (bd.stmtOps (.Assign ⟨l, proj⟩ rv)) = c :=
      run_usesOnly c _ (usesOnly_append (usesOnly_rvalue rv) (usesOnly_place _))
    rw [hc]
    simp only [stmtFrag, Bool.or_eq_true] at hst
    rcases hst with hst | hst
    · simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hst
      obtain ⟨⟨⟨⟨hp, hcl⟩, hsz⟩, hu⟩, hm⟩ := hst
      have hp' : proj = #[] := by simpa using hp
      subst hp'
      exact safe_mono _ s _ _ (assign_any (O := fun _ => True) env htys hinv hvw hvr l rv hcl hsz hu hm
        (hclo _ rv rfl) (fun _ _ _ _ _ => trivial) hlt)
        (fun _ _ h => ⟨f.cells, h.1⟩)
    · exact safe_mono _ s _ _ (deref_assign_step (O := fun _ => False) env htys hinv _ rv hst)
        (fun _ _ h => ⟨f.cells, h.1⟩)
  | .Live l, hst =>
    simp only [stmtFrag, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hst
    exact safe_mono _ s _ _ (live_inv env tys bd s f c i l hinv hst.1.1.1.1 hst.1.1.1.2 hst.1.1.2 hst.1.2 hst.2)
      (fun _ _ h => h)
  | .Dead l, hst =>
    simp only [stmtFrag, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hst
    obtain ⟨⟨⟨⟨hfor, hcl⟩, hsz⟩, hfree⟩, hcf⟩ := hst
    have hc : l < c.size := hinv.csz ▸ hsz
    have hops : c.run (bd.stmtOps (.Dead l)) = c.run [.kill l] := by
      simp only [Body.stmtOps, hfor, Bool.false_eq_true, ↓reduceIte]
      split <;> rfl
    rw [hops]
    exact safe_mono _ s _ _ (dead_inv env tys bd s f c i l hinv hcl hfor hc hsz hfree hcf)
      (fun _ _ h => h)
  | .Drop _, hst => cases hst
  | .Consume ⟨l, proj⟩, hst =>
    simp only [stmtFrag, Bool.and_eq_true, Bool.not_eq_true'] at hst
    obtain ⟨⟨⟨hp, hi⟩, hlk⟩, hu⟩ := hst
    have hp' : proj = #[] := by simpa using hp
    subst hp'
    obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hlk
    have hc : c.run (bd.stmtOps (.Consume ⟨l, #[]⟩)) = c := run_usesOnly c _ (usesOnly_place _)
    rw [hc, initOps_consume]
    exact safe_mono _ s _ _ (consume_step (O := fun _ => True) env hinv l hi (lt_of_has hi) hk hu)
      (fun _ _ h => ⟨f.cells, h.1⟩)
  | .Uninit p, _ =>
    have hc : c.run (bd.stmtOps (.Uninit p)) = c := run_usesOnly c _ (usesOnly_place p)
    unfold Safe; rw [run_uninit, hc]; exact ⟨f.cells, hinv⟩
  | .Mention p, hst =>
    simp only [stmtFrag, Bool.and_eq_true] at hst
    obtain ⟨hrun, hc, hi⟩ := run_noop env hinv p hst.1 hst.2
    unfold Safe; rw [hrun, hc, hi]; exact ⟨f.cells, hinv⟩
  | .UnwindValue ⟨l, proj⟩ act, hst =>
    simp only [stmtFrag, Bool.and_eq_true] at hst
    obtain ⟨⟨hp, hi⟩, hk⟩ := hst
    have hp' : proj = #[] := by simpa using hp
    subst hp'
    obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hk
    have hc : c.run (bd.stmtOps (.UnwindValue ⟨l, #[]⟩ act)) = c :=
      run_usesOnly c _ (usesOnly_place _)
    unfold Safe; rw [run_unwindValue env hinv l k act hi hk, hc]; exact ⟨f.cells, hinv⟩
  | .Bounds p o, hst =>
    have hc : c.run (bd.stmtOps (.Bounds p o)) = c :=
      run_usesOnly c _ (usesOnly_append (usesOnly_place p) (usesOnly_operand o))
    refine safe_mono _ s _ _ (bounds_safe env hinv p o hst) fun _ s' hs' => ?_
    subst hs'
    rw [hc, run_usesOnly i _ (usesOnly_bounds hst)]
    exact ⟨f.cells, hinv⟩
  | .Print ops, hst =>
    simp only [stmtFrag] at hst
    have hc : c.run (bd.stmtOps (.Print ops)) = c := run_usesOnly c _ (usesOnly_flatMap _)
    have hi : i.run (StmtKind.initOps (.Print ops)) = i :=
      run_usesOnly i _ (usesOnly_showInitV _ hst)
    rw [hc, hi]
    exact safe_mono _ s _ _ (printV_safe env htys hinv hvw ops hst) fun _ s' ⟨o, hs'⟩ => by
      subst hs'; exact ⟨f.cells, inv_out hinv o⟩
  | .UnwindKont _, hst => cases hst

end Weft.Safety
