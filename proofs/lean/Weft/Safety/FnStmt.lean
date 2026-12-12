/-
The statements that give a function local a value (Track M, stage M7 part 1,
`docs/plan/lean-soundness.md` 4.4g).

`fnRvOk` accepts, for a whole function local `l`, a constant function, a closure
aggregate with no operand, or a copy or a move of a whole function local with a value,
where each source of the rvalue is a source of `l` (`fnSrcs`). `fn_assign_step`: such
an assignment has no UB and keeps the frame invariant; `l` then holds a function value
of its sources (`FrameInv.fns`).

A closure aggregate needs the closure declaration to have no capture (`CloOk`): the
machine compares the number of operands with the number of captures.
-/
import Weft.Safety.VecMove

namespace Weft.Safety

open Weft.Sem Weft.IR

variable {O : Addr → Prop}

/-- Each closure aggregate of rvalue `rv` has a declaration with one capture for each
operand. -/
def CloOk (env : Env) (rv : Rvalue) : Prop :=
  ∀ c ops, rv = .Aggregate (.Closure c) ops →
    ∃ d, env.prog.closures[c]? = some d ∧ d.captures.size = ops.size

/-- Each assignment of statement `st` has an rvalue of `CloOk`. -/
def StmtClo (env : Env) (st : StmtKind) : Prop :=
  ∀ p rv, st = .Assign p rv → CloOk env rv

/-- The sources of local `l`. -/
abbrev srcsOf (tys : Tys) (bd : Body) (l : LocalId) : List FnSrc := (fnSrcs tys bd).getD l []

/-- An rvalue that gives a function value of the sources of the function local `l`. -/
def fnRvOk (tys : Tys) (bd : Body) (i : Cells) (l : LocalId) : Rvalue → Bool
  | .Use (.Const (.Fn f _)) => fnOf tys bd l && (srcsOf tys bd l).contains (.item f)
  | .Aggregate (.Closure c) ops =>
    fnOf tys bd l && ops.isEmpty && (srcsOf tys bd l).contains (.clo c)
  | .Use (.Copy ⟨x, px⟩) =>
    px.isEmpty && fnOf tys bd l && fnOf tys bd x && i.has x &&
      (srcsOf tys bd x).all (fun y => (srcsOf tys bd l).contains y)
  | .Use (.Move ⟨x, px⟩) =>
    px.isEmpty && fnOf tys bd l && fnOf tys bd x && i.has x &&
      (srcsOf tys bd x).all (fun y => (srcsOf tys bd l).contains y) &&
      freeOf (targets tys bd) i x
  | _ => false

theorem fnRvOk_fn {tys : Tys} {bd : Body} {i : Cells} {l : LocalId} {rv : Rvalue}
    (h : fnRvOk tys bd i l rv = true) : fnOf tys bd l = true := by
  unfold fnRvOk at h
  split at h <;> simp_all

/-- A store of a function value of the sources of the function local `l` to its cell
keeps the frame invariant, and `l` has a value after it. -/
theorem fn_store_inv {tys : Tys} {bd : Body} {s : State} {f : Frame} {c i : Cells}
    (h : FrameInv tys bd s f c i) (l : LocalId) (a : Addr) (ha : f.cells[l]? = some (some a))
    (hfn : fnOf tys bd l = true) (r : Val) (hr : FnVal (srcsOf tys bd l) r) (hsz : l < i.size) :
    FrameInv tys bd (storeCell s a r) f c (i.run (setOps l)) := by
  have hasz : a < s.heap.size := addr_lt h ha
  have hrf : Flat r := hr.flat
  refine ⟨topIs_storeCell s f a r h.top, h.noEnv, ?_, h.distinct, h.cell, ?_, ?_,
    by simpa [storeCell] using h.ksz, by rw [size_run]; exact h.fsz,
    by rw [size_run]; exact h.csz,
    own_store_flat h.own (isCell_top h.top ha) hasz hrf,
    vecs_storeCell h ha hasz (.inl (vecOf_of_fn hfn)) (fun l' hl' hne => by
      rw [has_setOps i l l' hsz] at hl'; simpa [Ne.symm hne] using hl'),
    vrefs_storeCell h ha hasz (.inl (vrefOf_of_fn hfn)) (fun l' hl' hne => by
      rw [has_setOps i l l' hsz] at hl'; simpa [Ne.symm hne] using hl')
      (fun _ _ _ _ hv => by rw [vecOf_of_fn hfn] at hv; cases hv),
    owns_storeCell h ha hasz (.inl (ownOf_of_fn hfn)) (fun l' hl' hne => by
      rw [has_setOps i l l' hsz] at hl'; simpa [Ne.symm hne] using hl'), ?_⟩
  · intro l' a' ha'
    obtain ⟨hk', v', hv', hf'⟩ := h.live l' a' ha'
    refine ⟨hk', ?_⟩
    rw [heap_storeCell s a a' r hasz]
    by_cases he : a = a'
    · subst he; exact ⟨r, by simp, .inl hrf⟩
    · simp only [he, ↓reduceIte]; exact ⟨v', hv', hf'⟩
  · intro l' hl' hn hvn hvr ho hf
    rw [has_setOps i l l' hsz] at hl'
    by_cases he : l = l'
    · subst he; rw [hfn] at hf; cases hf
    · simp only [he, ↓reduceIte] at hl'
      obtain ⟨a', v', k', ha', hv', hk', hvk⟩ := h.init l' hl' hn hvn hvr ho hf
      refine ⟨a', v', k', ha', ?_, hk', hvk⟩
      rw [heap_storeCell s a a' r hasz]
      have : a ≠ a' := fun hh => he (h.distinct l l' a ha (hh ▸ ha'))
      simp only [this, ↓reduceIte]; exact hv'
  · intro r' hr' hrk
    have hne : l ≠ r' := fun e => by subst e; rw [refKindOf_of_fn hfn] at hrk; cases hrk
    rw [has_setOps i l r' hsz] at hr'
    simp only [hne, ↓reduceIte] at hr'
    obtain ⟨b, v, hb, hv, hra⟩ := h.refs r' hr' hrk
    have hab : a ≠ b := fun hh => hne (h.distinct l r' a ha (hh ▸ hb))
    refine ⟨b, v, hb, by rw [heap_storeCell s a b r hasz]; simp [hab, hv],
      refAt_heap hra rfl ?_ ?_⟩
    · intro b' _ _ hb' _
      have : a ≠ b' := fun hh => hb' l (hh ▸ ha)
      refine keeps_of_eq ?_; rw [heap_storeCell s a b' r hasz]; simp [this]
    · intro x _ a' k' w hxa hxk hw hwk
      rw [heap_storeCell s a a' r hasz]
      by_cases he : a = a'
      · subst he
        have : x = l := h.distinct x l a hxa ha
        subst this
        rw [kindOf_of_fn hfn] at hxk; cases hxk
      · simp only [he, ↓reduceIte]; exact ⟨w, hw, hwk⟩
  · intro l' hl' hf'
    rw [has_setOps i l l' hsz] at hl'
    by_cases he : l = l'
    · subst he
      exact ⟨a, r, ha, by simp [heap_storeCell s a a r hasz], hr⟩
    · simp only [he, ↓reduceIte] at hl'
      obtain ⟨a', v', ha', hv', hvk⟩ := h.fns l' hl' hf'
      refine ⟨a', v', ha', ?_, hvk⟩
      rw [heap_storeCell s a a' r hasz]
      have : a ≠ a' := fun hh => he (h.distinct l l' a ha (hh ▸ ha'))
      simp only [this, ↓reduceIte]; exact hv'

/-- An assignment of a function value to a whole function local: the rvalue gives a
function value of the sources of the local and a state with the invariant; the store
keeps the invariant, and the footprint is the frame. -/
theorem assign_fn_gen (env : Env) (tys : Tys) (bd : Body) (s : State) (f : Frame) (c i1 : Cells)
    (l : LocalId) (rv : Rvalue) (hcl : c.has l = true)
    (hfn : fnOf tys bd l = true) (hsz : l < i1.size)
    (hrv : Safe (evalRvalue env rv) s fun v s' =>
      FnVal (srcsOf tys bd l) v ∧ FrameInv tys bd s' f c i1 ∧ Foot f O s s') :
    Safe (execStmt env bd (.Assign ⟨l, #[]⟩ rv)) s fun _ s'' =>
      FrameInv tys bd s'' f c (i1.run (setOps l)) ∧ Foot f O s s'' := by
  have e : StateT.run (ExceptT.run (execStmt env bd (.Assign ⟨l, #[]⟩ rv))) s =
      StateT.run (ExceptT.run (evalRvalue env rv >>= fun v =>
        evalPlace ⟨l, #[]⟩ >>= fun p => load p >>= fun old => dropVal old >>= fun _ =>
          store p v)) s := rfl
  refine (safe_congr _ _ s _ e).mpr ?_
  refine safe_bind _ _ s _ _ hrv ?_
  rintro v s' ⟨hv, hinv, hfoot⟩
  obtain ⟨a, ha⟩ := hinv.cell l hcl
  obtain ⟨-, old, ho, hflat⟩ := hinv.live l a ha
  unfold Safe
  simp only [run_bind, evalPlace, deepFuel_succ,
    run_evalPlace_local s' f l a 99999 hinv.top (plain_of_inv hinv ha),
    run_load s' a old ho, run_dropVal_flat old s' (hflat.flat (vecOf_of_fn hfn) (ownOf_of_fn hfn)),
    run_store_cell s' a old v ho]
  exact ⟨fn_store_inv hinv l a ha hfn v hv hsz, foot_trans hfoot (foot_storeCell f s' l a v ha)⟩

/-- A closure aggregate with no operand of a closure with no capture: the closure
value with no cell, and no change of the state. -/
theorem run_mkClosure_nil (env : Env) (s : State) (f : Frame) (c : ClosureId) (d : ClosureDecl)
    (ht : TopIs s f) (hd : env.prog.closures[c]? = some d) (hz : d.captures.size = 0) :
    StateT.run (ExceptT.run (mkClosure env c [])) s = (.ok (.closure c [] [] f.henv), s) := by
  have hnil : d.captures.toList = [] := by
    rw [← Array.length_toList] at hz; exact List.eq_nil_of_length_eq_zero hz
  simp only [mkClosure, hd, hz, List.length_nil, bne_self_eq_false, Bool.false_eq_true,
    ↓reduceIte, hnil, List.zip_nil_left, List.forIn_nil, run_bind, run_pure, run_top s f ht]

/-- An rvalue of `fnRvOk`: no UB, a function value of the sources of `l`, the invariant
with the init ops of the rvalue, and a footprint in the frame. -/
theorem fn_rv_step (env : Env) {tys : Tys} {bd : Body} {s : State} {f : Frame} {c i : Cells}
    (hinv : FrameInv tys bd s f c i) (l : LocalId) (rv : Rvalue)
    (h : fnRvOk tys bd i l rv = true) (hclo : CloOk env rv) :
    Safe (evalRvalue env rv) s fun v s' =>
      FnVal (srcsOf tys bd l) v ∧ FrameInv tys bd s' f c (i.run rv.initOps) ∧ Foot f O s s' := by
  cases rv with
  | Use o =>
    cases o with
    | Const cst =>
      cases cst with
      | Fn fn t =>
        simp only [fnRvOk, Bool.and_eq_true, List.contains_iff_mem] at h
        unfold Safe
        simp only [evalRvalue, readOperand, run_pure]
        exact ⟨.inl ⟨fn, rfl, h.2⟩, by simpa [Rvalue.initOps, Operand.initOps, Cells.run] using hinv,
          foot_refl f s⟩
      | _ => simp [fnRvOk] at h
    | Copy p =>
      obtain ⟨x, px⟩ := p
      simp only [fnRvOk, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at h
      obtain ⟨⟨⟨⟨hp, -⟩, hfx⟩, hi⟩, hsub⟩ := h
      have hp' : px = #[] := by simpa using hp
      subst hp'
      obtain ⟨a, v, ha, hv, hfv⟩ := hinv.fns x hi hfx
      unfold Safe
      have e : evalRvalue env (.Use (.Copy ⟨x, #[]⟩)) = readOperand (.Copy ⟨x, #[]⟩) := rfl
      rw [e, run_readOperand_copy s f x a v hinv.top (plain_of_inv hinv ha) hv]
      have hops : i.run (Rvalue.initOps (.Use (.Copy ⟨x, #[]⟩))) = i :=
        run_usesOnly i _ (by
          intro op hop
          simp [Rvalue.initOps, Operand.initOps, Place.readOps] at hop
          exact ⟨x, hop⟩)
      rw [hops]
      exact ⟨hfv.mono hsub, hinv, foot_refl f s⟩
    | Move p =>
      obtain ⟨x, px⟩ := p
      simp only [fnRvOk, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at h
      obtain ⟨⟨⟨⟨⟨hp, -⟩, hfx⟩, hi⟩, hsub⟩, hfree⟩ := h
      have hp' : px = #[] := by simpa using hp
      subst hp'
      obtain ⟨a, v, ha, hv, hfv⟩ := hinv.fns x hi hfx
      obtain ⟨hinv', hfoot⟩ := kill_inv (O := O) hinv x hi a ha hfree
      unfold Safe
      have e : evalRvalue env (.Use (.Move ⟨x, #[]⟩)) = readOperand (.Move ⟨x, #[]⟩) := rfl
      rw [e, run_readOperand_move s f x a v hinv.top (plain_of_inv hinv ha) hv]
      have hops : Rvalue.initOps (.Use (.Move ⟨x, #[]⟩)) = Operand.initOps (.Move ⟨x, #[]⟩) := rfl
      rw [hops, run_kill_use]
      exact ⟨hfv.mono hsub, hinv', hfoot⟩
  | Aggregate k ops =>
    cases k with
    | Closure cl =>
      simp only [fnRvOk, Bool.and_eq_true, List.contains_iff_mem, Array.isEmpty_iff] at h
      obtain ⟨⟨-, hops⟩, hm⟩ := h
      subst hops
      obtain ⟨d, hd, hz⟩ := hclo cl #[] rfl
      unfold Safe
      have e : evalRvalue env (.Aggregate (.Closure cl) #[]) = mkClosure env cl [] := rfl
      rw [e, run_mkClosure_nil env s f cl d hinv.top hd hz]
      exact ⟨.inr ⟨cl, f.henv, rfl, hm⟩,
        by simpa [Rvalue.initOps, operandsInit, Cells.run] using hinv, foot_refl f s⟩
    | _ => simp [fnRvOk] at h
  | _ => simp [fnRvOk] at h

/-- An assignment of an rvalue of `fnRvOk` to a whole function local with a cell: no
UB, the frame invariant with the init ops of the statement, and a footprint in the
frame. -/
theorem fn_assign_step (env : Env) {tys : Tys} {bd : Body} {s : State} {f : Frame}
    {c i : Cells} (hinv : FrameInv tys bd s f c i) (l : LocalId) (rv : Rvalue)
    (hcl : c.has l = true) (hsz : l < i.size) (h : fnRvOk tys bd i l rv = true)
    (hclo : CloOk env rv) :
    Safe (execStmt env bd (.Assign ⟨l, #[]⟩ rv)) s fun _ s' =>
      FrameInv tys bd s' f c (i.run (StmtKind.initOps (.Assign ⟨l, #[]⟩ rv))) ∧
        Foot f O s s' := by
  have hops : StmtKind.initOps (.Assign ⟨l, #[]⟩ rv) = rv.initOps ++ setOps l := by
    simp [StmtKind.initOps, Place.writeOps]
  have hrun : i.run (rv.initOps ++ setOps l) = (i.run rv.initOps).run (setOps l) := by
    simp only [Cells.run, List.foldl_append]
  rw [hops, hrun]
  exact assign_fn_gen env tys bd s f c _ l rv hcl (fnRvOk_fn h) (by rw [size_run]; exact hsz)
    (fn_rv_step env hinv l rv h hclo)

end Weft.Safety
