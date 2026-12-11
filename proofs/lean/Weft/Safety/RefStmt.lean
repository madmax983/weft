/-
Assignments to reference locals (Track M, stage M6 part 1).

`refRvOk` accepts `r = &x` of a whole local `x` with a value, of the target shape of
`r`, where `x` is a target of `r`; and `r = copy r'` of a reference local with a
value, of the same target shape, whose targets are targets of `r`. `ref_assign_step`:
such an assignment has no UB, keeps the frame invariant, and changes only cells of
the frame. After it, `r` holds a good reference (`RefAt`).
-/
import Weft.Safety.RvMove

namespace Weft.Safety

open Weft.Sem Weft.IR

variable {O : Addr → Prop}

theorem flat_ref (p : Ptr) : Flat (.ref p) := by simp [Flat, Data]

/-- A store of a good reference to the cell of reference local `r` keeps the frame
invariant, and `r` has a value after it. -/
theorem ref_store_inv {tys : Tys} {bd : Body} {s : State} {f : Frame} {c i : Cells}
    (h : FrameInv tys bd s f c i) (r : LocalId) (a : Addr) (ha : f.cells[r]? = some (some a))
    (v : Val) (hv : RefAt tys bd s f r v) (hsz : r < i.size) :
    FrameInv tys bd (storeCell s a v) f c (i.run (setOps r)) := by
  have hasz : a < s.heap.size := addr_lt h ha
  have hrk : (refKindOf tys bd r).isSome = true := by
    obtain ⟨k, -, -, -, -, hk, -⟩ := hv; simp [hk]
  -- A local of a value shape has a cell other than `a`.
  have hval : ∀ (x : LocalId) (b : Addr) (k : VTy), kindOf tys bd x = some k →
      f.cells[x]? = some (some b) → a ≠ b := by
    intro x b k hk hb e
    exact ne_of_ref_val hk hrk (h.distinct x r b hb (e ▸ ha))
  refine ⟨topIs_storeCell s f a v h.top, h.noEnv, ?_, h.distinct, h.cell, ?_, ?_,
    by simpa [storeCell] using h.ksz, by rw [size_run]; exact h.fsz,
    by rw [size_run]; exact h.csz,
    own_store_flat h.own (isCell_top h.top ha) hasz
      (by obtain ⟨_, b, _, _, _, _, hvb, _⟩ := hv; rw [hvb]; exact flat_ref _),
    vecs_storeCell h ha hasz (by obtain ⟨k, -, -, -, -, hk, -⟩ := hv; exact .inl (vecOf_of_ref hk))
      (fun l' hl' hne => by rw [has_setOps i r l' hsz] at hl'; simpa [Ne.symm hne] using hl'),
    vrefs_storeCell h ha hasz (by obtain ⟨k, -, -, -, -, hk, -⟩ := hv; exact .inl (vrefOf_of_ref hk))
      (fun l' hl' hne => by rw [has_setOps i r l' hsz] at hl'; simpa [Ne.symm hne] using hl')
      fun _ _ _ _ hx => by obtain ⟨k, -, -, -, -, hk, -⟩ := hv; rw [vecOf_of_ref hk] at hx; cases hx⟩
  · intro l' a' ha'
    obtain ⟨hk', v', hv', hf'⟩ := h.live l' a' ha'
    refine ⟨hk', ?_⟩
    rw [heap_storeCell s a a' v hasz]
    by_cases he : a = a'
    · subst he
      obtain ⟨_, b, ps, _, _, _, rfl, _⟩ := hv
      exact ⟨.ref ⟨b, ps⟩, by simp, .inl (flat_ref _)⟩
    · simp only [he, ↓reduceIte]; exact ⟨v', hv', hf'⟩
  · intro l' hl' hn hvn hvr
    have hne : r ≠ l' := by
      intro e; subst e; rw [hn] at hrk; cases hrk
    rw [has_setOps i r l' hsz] at hl'
    simp only [hne, ↓reduceIte] at hl'
    obtain ⟨a', v', k', ha', hv', hk', hvk⟩ := h.init l' hl' hn hvn hvr
    refine ⟨a', v', k', ha', ?_, hk', hvk⟩
    rw [heap_storeCell s a a' v hasz]
    simp only [hval l' a' k' hk' ha', ↓reduceIte]; exact hv'
  · intro l' hl' hrk'
    have hin : ∀ (x : LocalId) (a'' : Addr) (k : VTy), kindOf tys bd x = some k →
        f.cells[x]? = some (some a'') → (storeCell s a v).heap[a'']? = s.heap[a'']? := by
      intro x a'' k hk hb
      rw [heap_storeCell s a a'' v hasz]; simp [hval x a'' k hk hb]
    rw [has_setOps i r l' hsz] at hl'
    by_cases he : r = l'
    · subst he
      refine ⟨a, v, ha, by rw [heap_storeCell s a a v hasz]; simp, ?_⟩
      obtain ⟨k, b, ps, w, k0, hk, hvb, hw, hwk, hpk, hu, hx⟩ := hv
      have hba : a ≠ b := by
        rcases hx with ⟨x, -, hxb, hxk⟩ | hx
        · exact hval x b k0 hxk hxb
        · exact fun e => hx.1 r (e ▸ ha)
      exact ⟨k, b, ps, w, k0, hk, hvb, by rw [heap_storeCell s a b v hasz]; simp [hba, hw], hwk,
        hpk, hu, hx⟩
    · simp only [he, ↓reduceIte] at hl'
      obtain ⟨b, w, hb, hw, hra⟩ := h.refs l' hl' hrk'
      have hab : a ≠ b := fun e => he (h.distinct r l' a ha (e ▸ hb))
      refine ⟨b, w, hb, by rw [heap_storeCell s a b v hasz]; simp [hab, hw],
        refAt_frame hra rfl (fun _ _ => rfl) (fun x b hb => Or.inl hb) ?_ ?_⟩
      · intro b' _ _ hb' _
        have : a ≠ b' := fun e => hb' r (e ▸ ha)
        refine keeps_of_eq ?_; rw [heap_storeCell s a b' v hasz]; simp [this]
      · intro x _ a'' k hxa hxk
        exact keeps_of_eq (hin x a'' k hxk hxa)

theorem run_ref_local (env : Env) (s : State) (f : Frame) (x : LocalId) (a : Addr)
    (ht : TopIs s f) (hl : PlainLocal f x a) :
    StateT.run (ExceptT.run (evalRvalue env (.Ref ⟨x, #[]⟩))) s = (.ok (.ref ⟨a, []⟩), s) := by
  have hb : elemsBase ⟨x, #[]⟩ = none := by simp [elemsBase]
  simp only [evalRvalue, hb, evalPlace, deepFuel_succ, run_bind,
    run_evalPlace_local s f x a 99999 ht hl, run_pure]

/-- `&(*r')` of a plain reference local `r'` that holds a reference to cell `b` gives
the same reference. -/
theorem run_reborrow (env : Env) (s : State) (f : Frame) (r' : LocalId) (a : Addr) (q : Ptr)
    (ht : TopIs s f) (hl : PlainLocal f r' a) (hv : s.heap[a]? = some (some (.ref q))) :
    StateT.run (ExceptT.run (evalRvalue env (.Ref ⟨r', #[.Deref .Ref]⟩))) s =
      (.ok (.ref q), s) := by
  have hb : elemsBase ⟨r', #[.Deref .Ref]⟩ = none := by simp [elemsBase]; rfl
  simp only [evalRvalue, hb, evalPlace, deepFuel_succ]
  unfold evalPlace.go
  simp only [run_bind, run_top s f ht, hl.copyEnv, hl.view]
  simp only [run_cellOf s f r' a ht hl.cell, run_pure]
  simp only [List.forIn_cons, List.forIn_nil, run_bind, run_load s a _ hv]
  rfl

/-- An rvalue of a reference local of the fragment: `&x` of a whole local `x` with a
value, of the target shape of `r`, where `x` is a target of `r`; or a copy of a whole
reference local with a value, of the same target shape, whose targets are targets of
`r`. -/
def refRvOk (tys : Tys) (bd : Body) (i : Cells) (r : LocalId) : Rvalue → Bool
  | .Ref ⟨x, px⟩ =>
    (isDerefRef px.toList && i.has x && (refKindOf tys bd r).isSome &&
      refKindOf tys bd x == refKindOf tys bd r &&
      ((targets tys bd).getD x []).all (fun y => ((targets tys bd).getD r []).contains y)) ||
    (px.isEmpty && i.has x && (refKindOf tys bd r).isSome &&
      kindOf tys bd x == refKindOf tys bd r && ((targets tys bd).getD r []).contains x)
  | .Use (.Copy ⟨r', p'⟩) =>
    p'.isEmpty && i.has r' && (refKindOf tys bd r).isSome &&
      refKindOf tys bd r' == refKindOf tys bd r &&
      ((targets tys bd).getD r' []).all (fun x => ((targets tys bd).getD r []).contains x)
  | _ => false

/-- An rvalue of `refRvOk` gives a good reference for `r`, with no change of the state. -/
theorem ref_rv_step (env : Env) {tys : Tys} {bd : Body} {s : State} {f : Frame} {c i : Cells}
    (hinv : FrameInv tys bd s f c i) (r : LocalId) (rv : Rvalue)
    (h : refRvOk tys bd i r rv = true) :
    Safe (evalRvalue env rv) s fun v s' =>
      RefAt tys bd s' f r v ∧ FrameInv tys bd s' f c (i.run rv.initOps) ∧ Foot f O s s' := by
  cases rv with
  | Ref p =>
    obtain ⟨x, px⟩ := p
    simp only [refRvOk, Bool.or_eq_true] at h
    rcases h with h | h
    · -- `&(*x)`: the same reference as `x`.
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
      obtain ⟨⟨⟨⟨hp, hx⟩, hrs⟩, hkr⟩, hsub⟩ := h
      have hp' : px = #[.Deref .Ref] := by
        cases px with
        | mk l => have := isDerefRef_eq hp; simp only at this; rw [this]
      subst hp'
      obtain ⟨a, v, ha, hv, hra⟩ := hinv.refs x hx (by rw [hkr]; exact hrs)
      obtain ⟨k, b, ps, w, k0, hk, hvb, hw, hwk, hpk, hu, hxx⟩ := hra
      subst hvb
      unfold Safe
      rw [run_reborrow env s f x a ⟨b, ps⟩ hinv.top (plain_of_inv hinv ha) hv]
      have hi : i.run (Rvalue.initOps (.Ref ⟨x, #[.Deref .Ref]⟩)) = i := by
        simp only [Rvalue.initOps]
        exact run_usesOnly i _ (usesOnly_readOps _)
      rw [hi]
      refine ⟨⟨k, b, ps, w, k0, by rw [← hkr]; exact hk, rfl, hw, hwk, hpk, hu, ?_⟩, hinv,
        foot_refl f s⟩
      rcases hxx with ⟨y, hyt, hyb, hyk⟩ | hxx
      · exact Or.inl ⟨y, List.mem_of_elem_eq_true (hsub y hyt), hyb, hyk⟩
      · exact Or.inr hxx
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨hp, hx⟩, hrs⟩, hkx⟩, hxt⟩ := h
    have hp' : px = #[] := by simpa using hp
    subst hp'
    obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hrs
    rw [hk] at hkx
    obtain ⟨a, w, k', ha, hw, hk', hwk⟩ := hinv.init x hx (refKindOf_of_kind hkx) (vecOf_of_kind hkx) (vrefOf_of_kind hkx)
    rw [hkx] at hk'; cases hk'
    unfold Safe
    rw [run_ref_local env s f x a hinv.top (plain_of_inv hinv ha)]
    have hi : i.run (Rvalue.initOps (.Ref ⟨x, #[]⟩)) = i := by
      simp only [Rvalue.initOps, Place.readOps]
      exact run_usesOnly i _ (fun o ho => by simp at ho; exact ⟨x, ho⟩)
    rw [hi]
    exact ⟨⟨k, a, [], w, k, hk, rfl, hw, hwk, rfl, Or.inl rfl, Or.inl ⟨x, List.mem_of_elem_eq_true hxt, ha, hkx⟩⟩, hinv,
      foot_refl f s⟩
  | Use o =>
    cases o with
    | Copy p => ?_
    | Move _ => simp [refRvOk] at h
    | Const _ => simp [refRvOk] at h
    obtain ⟨r', p'⟩ := p
    simp only [refRvOk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
    obtain ⟨⟨⟨⟨hp, hr'⟩, hrs⟩, hkr⟩, hsub⟩ := h
    have hp' : p' = #[] := by simpa using hp
    subst hp'
    obtain ⟨a, v, ha, hv, hra⟩ := hinv.refs r' hr' (by rw [hkr]; exact hrs)
    unfold Safe
    rw [show evalRvalue env (.Use (.Copy ⟨r', #[]⟩)) = readOperand (.Copy ⟨r', #[]⟩) from rfl,
      run_readOperand_copy s f r' a v hinv.top (plain_of_inv hinv ha) hv]
    have hi : i.run (Rvalue.initOps (.Use (.Copy ⟨r', #[]⟩))) = i := by
      simp only [Rvalue.initOps, Operand.initOps, Place.readOps]
      exact run_usesOnly i _ (fun o ho => by simp at ho; exact ⟨r', ho⟩)
    rw [hi]
    obtain ⟨k, b, ps, w, k0, hk, hvb, hw, hwk, hpk, hu, hx⟩ := hra
    refine ⟨⟨k, b, ps, w, k0, by rw [← hkr]; exact hk, hvb, hw, hwk, hpk, hu, ?_⟩, hinv,
      foot_refl f s⟩
    rcases hx with ⟨x, hxt, hxb, hxk⟩ | hx
    · exact Or.inl ⟨x, List.mem_of_elem_eq_true (hsub x hxt), hxb, hxk⟩
    · exact Or.inr hx
  | _ => simp [refRvOk] at h

/-- An assignment of an rvalue of `refRvOk` to a whole reference local with a cell. -/
theorem ref_assign_step (env : Env) {tys : Tys} {bd : Body} {s : State} {f : Frame}
    {c i : Cells} (hinv : FrameInv tys bd s f c i) (r : LocalId) (rv : Rvalue)
    (hcl : c.has r = true) (hsz : r < i.size) (h : refRvOk tys bd i r rv = true) :
    Safe (execStmt env bd (.Assign ⟨r, #[]⟩ rv)) s fun _ s' =>
      FrameInv tys bd s' f c (i.run (StmtKind.initOps (.Assign ⟨r, #[]⟩ rv))) ∧
        Foot f O s s' := by
  have e : StateT.run (ExceptT.run (execStmt env bd (.Assign ⟨r, #[]⟩ rv))) s =
      StateT.run (ExceptT.run (evalRvalue env rv >>= fun v =>
        evalPlace ⟨r, #[]⟩ >>= fun p => load p >>= fun old => dropVal old >>= fun _ =>
          store p v)) s := rfl
  have hops : StmtKind.initOps (.Assign ⟨r, #[]⟩ rv) = rv.initOps ++ setOps r := by
    simp [StmtKind.initOps, Place.writeOps]
  rw [hops, show i.run (rv.initOps ++ setOps r) = (i.run rv.initOps).run (setOps r) by
    simp only [Cells.run, List.foldl_append]]
  refine (safe_congr _ _ s _ e).mpr ?_
  refine safe_bind _ _ s _ _ (ref_rv_step (O := O) env hinv r rv h) ?_
  rintro v s' ⟨hv, hinv', hfoot⟩
  obtain ⟨a, ha⟩ := hinv'.cell r hcl
  obtain ⟨-, old, ho, hflat⟩ := hinv'.live r a ha
  unfold Safe
  simp only [run_bind, evalPlace, deepFuel_succ,
    run_evalPlace_local s' f r a 99999 hinv'.top (plain_of_inv hinv' ha),
    run_load s' a old ho,
    run_dropVal_flat old s' (hflat.flat (by obtain ⟨k, -, -, -, -, hk, -⟩ := hv; exact vecOf_of_ref hk)),
    run_store_cell s' a old v ho]
  exact ⟨ref_store_inv hinv' r a ha v hv (by rw [size_run]; exact hsz),
    foot_trans hfoot (foot_storeCell f s' r a v ha)⟩

end Weft.Safety
