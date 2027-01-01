/-
The statements with a checked index (Track M, stage E1).

`ixFrag` accepts a statement that reads `v[i]`: a use, a binary operator or a `print` with
operands that are places with an index that is checked right before the statement
(`guardsAt`). `ix_step` shows that such a statement has no UB and keeps the frame
invariant, and `bounds_guard` shows that a bounds check gives the fact of its index.
-/
import Weft.Safety.Index
import Weft.Safety.Foot

namespace Weft.Safety

open Weft.Sem Weft.IR

variable {O : Addr → Prop}

/-- The checked indexes of the bounds checks that stand directly before statement `n` of
block `blk`: the place of the `Vec` and the local of the index. -/
def guardsTo (blk : Block) : Nat → List (Place × LocalId)
  | 0 => []
  | n + 1 =>
    match blk.stmts[n]? with
    | some ⟨.Bounds p (.Copy ⟨j, ⟨[]⟩⟩)⟩ => (elemsPlace p, j) :: guardsTo blk n
    | _ => []

/-- The checked indexes at statement `n` of block `blk`. The terminator has none: a task
can wait or stop there. -/
def guardsAt (blk : Block) (n : Nat) : List (Place × LocalId) :=
  if n < blk.stmts.size then guardsTo blk n else []

theorem guardsAt_zero (blk : Block) : guardsAt blk 0 = [] := by
  unfold guardsAt; split <;> rfl

theorem guardsAt_end (blk : Block) {n : Nat} (h : ¬ n < blk.stmts.size) : guardsAt blk n = [] := by
  unfold guardsAt; rw [ite_eq_right h]

/-- The checked indexes after statement `n`: a bounds check adds its index, another
statement leaves none. -/
theorem guardsAt_succ (blk : Block) {n : Nat} (h : n < blk.stmts.size)
    {g : Place × LocalId} (hg : g ∈ guardsAt blk (n + 1)) :
    ∃ p j, blk.stmts[n].kind = .Bounds p (.Copy ⟨j, #[]⟩) ∧
      (g = (elemsPlace p, j) ∨ g ∈ guardsAt blk n) := by
  unfold guardsAt at hg
  split at hg
  · simp only [guardsTo] at hg
    split at hg
    · rename_i p j he
      rw [Array.getElem?_eq_getElem h] at he
      have he' := Option.some.inj he
      refine ⟨p, j, by rw [he'], ?_⟩
      unfold guardsAt
      rw [ite_eq_left h]
      exact List.mem_cons.mp hg
    · cases hg
  · cases hg

/-- A bounds check of the fragment with a local as the index: after it the index is in
range. -/
theorem bounds_guard (env : Env) {tys : Tys} {bd : Body} {s : State} {f : Frame} {c i : Cells}
    (hinv : FrameInv tys bd s f c i) (p : Place) (j : LocalId)
    (h : stmtFrag tys bd c i (.Bounds p (.Copy ⟨j, #[]⟩)) = true) :
    Safe (execStmt env bd (.Bounds p (.Copy ⟨j, #[]⟩))) s fun _ s' =>
      s' = s ∧ Guard s.heap f.cells (elemsPlace p, j) := by
  simp only [stmtFrag, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨hp, ho⟩ := h
  split at hp
  · rename_i e hpe
    -- The cell of the index.
    obtain ⟨cj, m, hcj, hm⟩ : ∃ (cj : Addr) (m : Int), f.cells[j]? = some (some cj) ∧
        s.heap[cj]? = some (some (.int m)) := by
      simp only [opKind, placeKind] at ho
      split at ho
      · rename_i hi
        split at ho
        · rename_i k0 hk0
          simp only [projKind, Option.some.injEq] at ho
          subst ho
          obtain ⟨a, v, k, ha, hv, hk, hvk⟩ := hinv.init j hi (refKindOf_of_kind hk0)
            (vecOf_of_kind hk0) (vrefOf_of_kind hk0) (ownOf_of_kind hk0) (fnOf_of_kind hk0)
            (kontOf_of_kind hk0) (scpOf_of_kind hk0) (tskOf_of_kind hk0) (itrOf_of_kind hk0) (srefOf_of_kind hk0)
          rw [hk0] at hk; cases hk
          obtain ⟨m, rfl⟩ := valOk_int.mp hvk
          exact ⟨a, m, ha, hv⟩
        · split at ho
          · rename_i k0 hk0
            simp only [projKind] at ho
            split at ho
            · cases ho
              obtain ⟨a, v, ha, hv, hvk, -⟩ := hinv.owns j _ hi hk0
              obtain ⟨m, rfl⟩ := valOk_int.mp hvk
              exact ⟨a, m, ha, hv⟩
            · cases ho
          · simp at ho
      · cases ho
    have hj : StateT.run (ExceptT.run (readOperand (.Copy ⟨j, #[]⟩))) s = (.ok (.int m), s) := by
      simp only [readOperand, run_bind, evalPlace, deepFuel_succ,
        run_evalPlace_local s f j cj 99999 hinv.top (plain_of_inv hinv hcj), run_load s cj _ hm]
    refine (safe_congr _ (evalPlace (elemsPlace p) >>= fun q => (load q >>= elemsOf) >>= fun r =>
      readOperand (.Copy ⟨j, #[]⟩) >>= fun v => intOf v >>= fun j =>
        if j < 0 || r.2.1 + j.toNat ≥ r.2.2 then
          fault s!"index {j} is out of bounds (length {r.2.2 - r.2.1})"
        else pure ()) s _ (by simp only [execStmt, bind_assoc]; rfl)).mpr ?_
    refine safe_bind _ _ s _ (fun q s' => s' = s ∧ ∃ w x, placePtr s.heap f.cells (elemsPlace p) =
      some q ∧ IsCell s q.addr ∧ s.heap[q.addr]? = some (some w) ∧ w.get? q.path = some x ∧
      ValOk (.vec e) x) ?_ ?_
    · have := heavyPlace_steps hinv (elemsPlace p).local (elemsPlace p).proj.toList [] _ hpe
        (fun _ h => by cases h) (fun q s' => s' = s ∧ ∃ w x, placePtr s.heap f.cells (elemsPlace p) =
          some q ∧ IsCell s q.addr ∧ s.heap[q.addr]? = some (some w) ∧ w.get? q.path = some x ∧
          ValOk (.vec e) x) fun b qs w x h1 h2 h3 h4 h5 => ⟨rfl, w, x, h1, h2, h3, h4, h5⟩
      rw [List.append_nil] at this
      exact this
    rintro ⟨b, qs⟩ s1 ⟨hs1, w, x, hptr, hcb, hw, hx, hxk⟩
    rw [hs1]
    cases x <;> simp only [ValOk] at hxk
    rename_i a t
    subst hxk
    obtain ⟨xs, hxs⟩ : ∃ xs, s.heap[a]? = some (some (Val.list (some e) xs)) := by
      rcases hinv.own.treeC b hcb w hw with ⟨bs, hbs⟩ | ⟨tk, htk⟩
      · exact (get_vec_tree _ qs _ w bs a _ hbs hx).2
      · subst htk; cases qs <;> simp [Val.get?, Val.part?] at hx
    refine safe_bind _ _ s _ (fun r s' => s' = s ∧ r = (a, 0, xs.length)) ?_ ?_
    · unfold Safe
      have hd : ∀ S, StateT.run (ExceptT.run (derefVal (.vec a (some e)))) S =
          (.ok (.vec a (some e)), S) := fun _ => rfl
      simp only [run_bind, run_load_path _ b w _ qs hw hx, elemsOf, hd, run_load _ a _ hxs, run_pure]
      exact ⟨trivial, trivial⟩
    rintro _ s2 ⟨hs2, rfl⟩
    rw [hs2]
    unfold Safe
    have hin : ∀ S, StateT.run (ExceptT.run (intOf (.int m))) S = (.ok m, S) := fun _ => rfl
    simp only [run_bind, hj, hin]
    by_cases hr : (decide (m < 0) || decide (0 + m.toNat ≥ xs.length)) = true
    · simp only [hr, ↓reduceIte]; trivial
    · simp only [hr, Bool.false_eq_true, ↓reduceIte, run_pure]
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Nat.zero_add] at hr
      exact ⟨trivial, b, qs, w, a, _, xs, cj, m, hptr, hw, hx, hxs, hcj, hm, by omega, by omega⟩
  · cases hp

/-- The kind of an operand with the checked indexes `G`. -/
def ixOpKind (tys : Tys) (bd : Body) (i : Cells) (G : List (Place × LocalId)) (o : Operand) :
    Option VTy :=
  match opKind tys bd i o with
  | some k => some k
  | none =>
    match o with
    | .Copy p => ixKind tys bd i G p
    | .Move _ | .Const _ => none

/-- A read of an operand of `ixOpKind` keeps the state and gives a value of the kind. -/
theorem ixOp_safe {tys : Tys} {bd : Body} {s : State} {f : Frame} {c i : Cells}
    (hinv : FrameInv tys bd s f c i) (G : List (Place × LocalId))
    (hG : ∀ g ∈ G, Guard s.heap f.cells g) (o : Operand) (k : VTy)
    (h : ixOpKind tys bd i G o = some k) :
    Safe (readOperand o) s fun v s' => s' = s ∧ ValOk k v := by
  unfold ixOpKind at h
  split at h
  · rename_i k' hk; cases h; exact opKind_safe hinv o k hk
  · split at h
    · rename_i p _
      refine (safe_congr _ (evalPlace p >>= load) s _ rfl).mpr ?_
      refine safe_bind _ _ s _ _ (index_safe hinv G hG p k h) ?_
      rintro ⟨a, ps⟩ _ ⟨rfl, w, x, hw, hx, hxk⟩
      unfold Safe
      rw [run_load_path _ a w x ps hw hx]
      exact ⟨rfl, hxk⟩
    all_goals cases h

theorem usesOnly_ixOp {tys : Tys} {bd : Body} {i : Cells} {G : List (Place × LocalId)}
    {o : Operand} {k : VTy} (h : ixOpKind tys bd i G o = some k) : UsesOnly o.initOps := by
  unfold ixOpKind at h
  split at h
  · rename_i k' hk; exact usesOnly_opInit o _ hk
  · split at h
    · exact usesOnly_readOps _
    all_goals cases h

/-- The kind of an rvalue with the checked indexes `G`: a use or a binary operator. -/
def ixRvKind (tys : Tys) (bd : Body) (i : Cells) (G : List (Place × LocalId)) :
    Rvalue → Option VTy
  | .Use o => ixOpKind tys bd i G o
  | .Binary op _ x y =>
    match ixOpKind tys bd i G x, ixOpKind tys bd i G y with
    | some kx, some ky => if kx = ky then binKind op kx else none
    | _, _ => none
  | _ => none

/-- A `print` with the checked indexes `G` shows operand `o`. -/
def showOkIx (tys : Tys) (bd : Body) (i : Cells) (G : List (Place × LocalId)) (o : Operand) :
    Bool :=
  match ixOpKind tys bd i G o with
  | some k => k.adtsIn tys && decide k.flat
  | none => false

/-- A statement of the fragment with the checked indexes `G`, in cell state `c` and init
state `i`. -/
def ixFrag (tys : Tys) (bd : Body) (G : List (Place × LocalId)) (c i : Cells) : StmtKind → Bool
  | .Assign p rv => p.proj.isEmpty && c.has p.local && decide (p.local < i.size) &&
    !upvarL bd p.local && (match ixRvKind tys bd i G rv, kindOf tys bd p.local with
      | some k, some k' => decide (k = k')
      | _, _ => false)
  | .Print ops => ops.toList.all (showOkIx tys bd i G)
  | _ => false

theorem ixRv_safe (env : Env) {tys : Tys} {bd : Body} {s : State} {f : Frame} {c i : Cells}
    (hinv : FrameInv tys bd s f c i) (G : List (Place × LocalId))
    (hG : ∀ g ∈ G, Guard s.heap f.cells g) (rv : Rvalue) (k : VTy)
    (h : ixRvKind tys bd i G rv = some k) :
    Safe (evalRvalue env rv) s fun v s' => s' = s ∧ ValOk k v := by
  match rv, h with
  | .Use o, h => exact ixOp_safe hinv G hG o k h
  | .Binary op t x y, h =>
    simp only [ixRvKind] at h
    split at h
    · rename_i kx ky hx hy
      split at h
      · rename_i he
        subst he
        refine (safe_congr _ (readOperand x >>= fun a => readOperand y >>= fun b =>
          binary op t a b) s _ rfl).mpr ?_
        refine safe_bind _ _ s _ _ (ixOp_safe hinv G hG x _ hx) ?_
        rintro a s1 ⟨hs1, ha⟩
        rw [hs1]
        refine safe_bind _ _ s _ _ (ixOp_safe hinv G hG y _ hy) ?_
        rintro b s2 ⟨hs2, hb⟩
        rw [hs2]
        exact binary_kind op t _ a b s ha hb k h
      · cases h
    · cases h

theorem usesOnly_ixRv {tys : Tys} {bd : Body} {i : Cells} {G : List (Place × LocalId)}
    {rv : Rvalue} {k : VTy} (h : ixRvKind tys bd i G rv = some k) : UsesOnly rv.initOps := by
  match rv, h with
  | .Use o, h =>
    simp only [Rvalue.initOps]; exact usesOnly_ixOp h
  | .Binary op t x y, h =>
    simp only [ixRvKind] at h
    split at h
    · rename_i kx ky hx hy
      simp only [Rvalue.initOps]
      exact usesOnly_append (usesOnly_ixOp hx) (usesOnly_ixOp hy)
    · cases h

theorem opsShowIx_safe {tys : Tys} {bd : Body} {s : State} {f : Frame} {c i : Cells}
    (hinv : FrameInv tys bd s f c i) (G : List (Place × LocalId))
    (hG : ∀ g ∈ G, Guard s.heap f.cells g) :
    ∀ (os : List Operand), os.all (showOkIx tys bd i G) = true →
      Safe (os.mapM readOperand) s fun vs s' => s' = s ∧
        ∀ v ∈ vs, ∃ k, ValOk k v ∧ k.adtsIn tys = true ∧ k.flat
  | [], _ => safe_pure _ _ _ ⟨rfl, fun _ h => by cases h⟩
  | o :: os, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    obtain ⟨ho, hos⟩ := h
    simp only [showOkIx] at ho
    split at ho
    · rename_i k hk
      simp only [Bool.and_eq_true, decide_eq_true_eq] at ho
      rw [List.mapM_cons]
      refine safe_bind _ _ s _ _ (ixOp_safe hinv G hG o k hk) ?_
      rintro v s1 ⟨hs1, hv⟩
      rw [hs1]
      refine safe_bind _ _ s _ _ (opsShowIx_safe hinv G hG os hos) ?_
      rintro vs s2 ⟨hs2, hvs⟩
      refine safe_pure _ _ _ ⟨hs2, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨k, hv, ho.1, ho.2⟩
      · exact hvs x hx
    · cases ho

/-- A statement of `ixFrag` whose checked indexes are in range has no UB, keeps the frame
invariant and has a footprint in the frame. -/
theorem ix_step (env : Env) {tys : Tys} {bd : Body} {s : State} {f : Frame} {c i : Cells}
    (htys : env.tys = tys) (hinv : FrameInv tys bd s f c i) (G : List (Place × LocalId))
    (hG : ∀ g ∈ G, Guard s.heap f.cells g) (st : StmtKind)
    (h : ixFrag tys bd G c i st = true) :
    Safe (execStmt env bd st) s fun _ s' =>
      FrameInv tys bd s' f (c.run (bd.stmtOps st)) (i.run st.initOps) ∧ Foot f O s s' := by
  match st, h with
  | .Assign ⟨l, proj⟩ rv, h =>
    simp only [ixFrag, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
    obtain ⟨⟨⟨⟨hp, hcl⟩, hsz⟩, hu⟩, hm⟩ := h
    have hp' : proj = #[] := by simpa using hp
    subst hp'
    have hc : c.run (bd.stmtOps (.Assign ⟨l, #[]⟩ rv)) = c :=
      run_usesOnly c _ (usesOnly_append (usesOnly_rvalue rv) (usesOnly_place _))
    rw [hc]
    split at hm
    · rename_i k k' hk hk'
      have hkk : k = k' := by simpa using hm
      subst hkk
      have hi : i.run (StmtKind.initOps (.Assign ⟨l, #[]⟩ rv)) = i.run (setOps l) := by
        rw [show StmtKind.initOps (.Assign ⟨l, #[]⟩ rv) = rv.initOps ++ setOps l by
          simp [StmtKind.initOps, Place.writeOps],
          show i.run (rv.initOps ++ setOps l) = (i.run rv.initOps).run (setOps l) by
            simp only [Cells.run, List.foldl_append], run_usesOnly i _ (usesOnly_ixRv hk)]
      rw [hi]
      refine assign_gen env tys bd s f c i l rv k hcl hk' hsz hu
        (safe_mono _ s _ _ (ixRv_safe env hinv G hG rv k hk) ?_)
      rintro v _ ⟨rfl, hv⟩
      exact ⟨hv, hinv, foot_refl f _⟩
    · cases hm
  | .Print ops, h =>
    simp only [ixFrag] at h
    have hc : c.run (bd.stmtOps (.Print ops)) = c := run_usesOnly c _ (usesOnly_flatMap _)
    have hi : i.run (StmtKind.initOps (.Print ops)) = i := by
      refine run_usesOnly i _ fun op hop => ?_
      obtain ⟨o, ho, hop⟩ := List.mem_flatMap.mp hop
      have hs := List.all_eq_true.mp h o ho
      simp only [showOkIx] at hs
      split at hs
      · rename_i k hk; exact usesOnly_ixOp hk op hop
      · cases hs
    rw [hc, hi]
    exact safe_mono _ s _ _ (print_vals_safe env htys ops (opsShowIx_safe hinv G hG _ h))
      fun _ s' ⟨o, hs'⟩ => by
        subst hs'
        exact ⟨inv_out hinv o, foot_frames f s _ rfl rfl rfl rfl (calm_same rfl rfl)⟩

end Weft.Safety
