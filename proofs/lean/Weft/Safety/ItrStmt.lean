/-
The iterators over the elements of a `Vec` (Track M, stage E2).

`itr = Iter (Elems p)` stores an iterator over the buffer of the `Vec` at place `p` in a
whole iterator local (`itrAssignOk`, `itr_assign_step`). `itrNext_run` is one step of a loop
over elements of a scalar shape: the machine reads the length and the element of the buffer,
stores the next iterator, and copies the element to the local of the loop. `ItrAt` keeps the
buffer: it is the buffer of a `Vec` in a cell of a frame. An element of a buffer has the
shape of its tag, so the copy is a value of the local.
-/
import Weft.Safety.VecMove
import Weft.Safety.Rv

namespace Weft.Safety

open Weft.Sem Weft.IR

variable {O : Addr → Prop}

/-- The targets of iterator local `r` have the cells of a place that starts at local `x`:
`x` itself when it has a heavy root shape, or the targets of the reference `x`. -/
def itrSub (tys : Tys) (bd : Body) (r x : LocalId) : Bool :=
  match heavyOf tys bd x with
  | some k0 => decide k0.heavy && ((targets tys bd).getD r []).contains x
  | none => true

/-- An assignment of an iterator over the elements of a `Vec` to a whole iterator local `r`
in init state `i`: the place is a `Vec` in a value of a heavy shape, with elements of the
shape of `r`, and the targets of `r` have its cell. -/
def itrAssignOk (tys : Tys) (bd : Body) (i : Cells) (r : LocalId) : Rvalue → Bool
  | .Iter (.Elems p) =>
    itrSub tys bd r (elemsPlace p).local &&
      ((targets tys bd).getD (elemsPlace p).local []).all ((targets tys bd).getD r []).contains &&
      (match heavyPlace tys bd i (elemsPlace p), itrOf tys bd r with
        | some (.vec e), some e' => decide (e = e')
        | _, _ => false)
  | _ => false

/-- A store of a good iterator to the cell of iterator local `r` keeps the frame invariant,
and `r` has a value after it. -/
theorem itr_store_inv {tys : Tys} {bd : Body} {s : State} {f : Frame} {c i : Cells}
    (h : FrameInv tys bd s f c i) (r : LocalId) (a : Addr) (ha : f.cells[r]? = some (some a))
    (v : Val) (hv : ItrAt tys bd s f r v) (hsz : r < i.size) :
    FrameInv tys bd (storeCell s a v) f c (i.run (setOps r)) := by
  have hasz : a < s.heap.size := addr_lt h ha
  have hk : (itrOf tys bd r).isSome = true := by obtain ⟨e, -, -, -, -, -, -, he, -⟩ := hv; simp [he]
  obtain ⟨buf, j, hi0, hvb⟩ : ∃ buf j hi, v = .iter (.elems buf j hi) := by
    obtain ⟨-, -, buf, -, -, j, hi, -, hvb, -⟩ := hv; exact ⟨buf, j, hi, hvb⟩
  have hnh : ¬ HeavyL tys bd r := not_heavyL (vecOf_of_itr hk) (ownOf_of_itr hk)
  have hi : ∀ l' : LocalId, (i.run (setOps r)).has l' = true → l' ≠ r → i.has l' = true :=
    fun l' hl' hne => by rw [has_setOps i r l' hsz] at hl'; simpa [Ne.symm hne] using hl'
  have hflat : Flat v := by rw [hvb]; exact by simp [Flat]
  refine ⟨topIs_storeCell s f a _ h.top, h.noEnv, ?_, h.distinct, h.cell, ?_, ?_,
    by simpa [storeCell] using h.ksz, by rw [size_run]; exact h.fsz, by rw [size_run]; exact h.csz,
    own_store_flat h.own (isCell_top h.top ha) hasz hflat (linOk_none (by rw [hvb]; rfl))
      (by rw [hvb]; kont_ok),
    vecs_storeCell h ha hasz (.inl (vecOf_of_itr hk)) hi,
    vrefs_storeCell h ha hasz (.inl (vrefOf_of_itr hk)) hi
      (fun _ _ _ _ _ _ hp => absurd hp (vecPath_none (vecOf_of_itr hk) (ownOf_of_itr hk))),
    owns_storeCell h ha hasz (.inl (ownOf_of_itr hk)) hi,
    fns_storeCell h ha hasz (.inl (fnOf_of_itr hk)) hi (fun _ hx => has_setOps_mono hsz hx)
      (fun hv => by rw [vecOf_of_itr hk] at hv; cases hv),
    kontsAt_storeCell h ha hasz (.inl (kontOf_of_itr hk)) hi,
    scpsAt_storeCell h ha hasz (.inl (scpOf_of_itr hk)) hi,
    tsksAt_storeCell h ha hasz (.inl (tskOf_of_itr hk)) hi
      (by rw [hvb]; intro _ e; cases e) (.inl (tskOf_of_itr hk)), h.lent,
    flatv_storeCell h ha hasz (fun k' hk' _ => by rw [kindOf_of_itr hk] at hk'; cases hk'), ?_,
    srefs_storeCell h ha hasz (.inl (srefOf_of_itr hk)) hi,
    kmall_storeCell h.kmall hasz ha h.distinct (by rw [hvb]; kont_no)⟩
  · intro l' a' ha'
    obtain ⟨hk', v', hv', hf'⟩ := h.live l' a' ha'
    refine ⟨hk', ?_⟩
    rw [heap_storeCell s a a' _ hasz]
    by_cases he : a = a'
    · subst he
      have : l' = r := h.distinct l' r a ha' ha
      subst this
      exact ⟨v, by simp, cellVal_of (by rw [hvb]; simp [NoLin]) (vrefOf_of_itr hk)⟩
    · simp only [he, ↓reduceIte]; exact ⟨v', hv', hf'⟩
  · intro l' hl' hn hvn hvr ho hf hkt hsct htkt hitr hsr
    by_cases he : l' = r
    · subst he; rw [hitr] at hk; cases hk
    obtain ⟨a', v', k', ha', hv', hk', hvk⟩ :=
      h.init l' (hi l' hl' he) hn hvn hvr ho hf hkt hsct htkt hitr hsr
    refine ⟨a', v', k', ha', ?_, hk', hvk⟩
    rw [heap_storeCell s a a' _ hasz]
    have : a ≠ a' := fun hh => he (h.distinct l' r a (hh ▸ ha') ha)
    simp only [this, ↓reduceIte]; exact hv'
  · intro r' hr hrk
    have hne : r' ≠ r := fun e => by subst e; rw [refKindOf_of_itr hk] at hrk; cases hrk
    obtain ⟨b, w, hb, hw, hra⟩ := h.refs r' (hi r' hr hne) hrk
    have hab : a ≠ b := fun hh => hne (h.distinct r' r a (hh ▸ hb) ha)
    refine ⟨b, w, hb, by rw [heap_storeCell s a b _ hasz]; simp [hab, hw],
      refAt_heap hra (.of_eq rfl) ?_ ?_ ?_⟩
    · intro b' _ _ hb' _
      have : a ≠ b' := fun hh => hb' r (hh ▸ ha)
      refine keeps_of_eq ?_; rw [heap_storeCell s a b' _ hasz]; simp [this]
    · intro x _ a' k' w hxa hxk hw hwk
      rw [heap_storeCell s a a' _ hasz]
      by_cases he : a = a'
      · subst he
        have : x = r := h.distinct x r a hxa ha
        subst this
        rw [kindOf_of_itr hk] at hxk; cases hxk
      · simp only [he, ↓reduceIte]; exact ⟨w, hw, hwk⟩
    · intro _ b' hl _
      exact bufKeep_storeCell h.own (isCell_top h.top ha) (hl.isCell h.top)
        (hl.ne ha (fun x y h1 h2 => h.distinct x r y h1 h2) fun _ hh => by
          rw [vecOf_of_itr hk, ownOf_of_itr hk] at hh; simp at hh)
  · -- The cells of the `Vec`s are not `a`: `r` has no `Vec` part.
    have hA : ∀ (r' : LocalId) (w : Val), ItrAt tys bd s f r' w →
        ItrAt tys bd (storeCell s a v) f r' w := by
      intro r' w hw
      refine itrAt_frame hw (.of_eq rfl) (fun _ _ => rfl) (fun _ _ h => .inl h) ?_ ?_
      · intro b' _ hnf _
        refine keeps_of_eq ?_
        rw [heap_storeCell s a b' v hasz]
        simp [show a ≠ b' from fun e => hnf r (e ▸ ha)]
      · intro x _ b' hxb hxh
        refine keeps_of_eq ?_
        have hne' : a ≠ b' := fun e => by
          have := h.distinct x r b' hxb (e ▸ ha)
          subst this; exact hnh hxh
        rw [heap_storeCell s a b' v hasz]; simp [hne']
    intro r' hr' hv'
    by_cases e : r' = r
    · subst e
      exact ⟨a, v, ha, by rw [heap_storeCell s a a v hasz]; simp, hA _ v hv⟩
    · obtain ⟨ar, w, har, hw, hvw⟩ := h.itrs r' (hi r' hr' e) hv'
      have har' : a ≠ ar := fun h' => e (h.distinct r' r ar har (h' ▸ ha))
      exact ⟨ar, w, har, by rw [heap_storeCell s a ar _ hasz]; simp [har', hw], hA r' w hvw⟩

/-- An rvalue of `itrAssignOk` gives a good iterator for `r`, with no change of the state. -/
theorem itr_rv_step (env : Env) {tys : Tys} {bd : Body} {s : State} {f : Frame}
    {c i : Cells} (hinv : FrameInv tys bd s f c i) (r : LocalId) (rv : Rvalue)
    (h : itrAssignOk tys bd i r rv = true) :
    i.run rv.initOps = i ∧ Safe (evalRvalue env rv) s fun v s' =>
      ItrAt tys bd s f r v ∧ s' = s := by
  match rv, h with
  | .Iter (.Elems p), h =>
    refine ⟨run_usesOnly i _ (usesOnly_readOps _), ?_⟩
    simp only [itrAssignOk, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at h
    obtain ⟨⟨hs1, hs2⟩, h⟩ := h
    split at h
    · rename_i e e' hp hr
      have he : e = e' := by simpa using h
      subst he
      refine (safe_congr _ (evalPlace (elemsPlace p) >>= fun q => (load q >>= elemsOf) >>= fun x =>
        pure (Val.iter (.elems x.1 x.2.1 x.2.2))) s _
          (by simp only [evalRvalue, bind_assoc]; rfl)).mpr ?_
      refine safe_bind _ _ s _ _ (heavyPlace_cell hinv _ _ hp) ?_
      rintro ⟨b, qs⟩ s1 ⟨hs, hcb, ⟨w, x, hw, hx, hxk, kr, hwk, hkr⟩, hpc⟩
      rw [hs]
      cases x <;> simp only [ValOk] at hxk
      rename_i a t
      subst hxk
      obtain ⟨xs, hxs⟩ : ∃ xs, s.heap[a]? = some (some (Val.list (some e) xs)) := by
        rcases hinv.own.treeC b hcb w hw with ⟨bs, hbs⟩ | ⟨tk, htk⟩
        · exact (get_vec_tree _ qs _ w bs a _ hbs hx).2
        · subst htk; cases qs <;> simp [Val.get?, Val.part?] at hx
      have hd : ∀ S, StateT.run (ExceptT.run (derefVal (.vec a (some e)))) S =
          (.ok (.vec a (some e)), S) := fun _ => rfl
      have hheavy : kr.heavy := by
        rcases hkr with hkr | hkr
        · rw [itrSub, hkr] at hs1
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hs1
          exact hs1.1
        · exact hkr
      unfold Safe
      simp only [run_bind, run_load_path _ b w _ qs hw hx, elemsOf, hd, run_load _ a _ hxs, run_pure]
      refine ⟨⟨e, b, a, qs, w, 0, xs.length, hr, rfl, hw, ⟨kr, hheavy, hwk⟩, hx, ?_⟩, trivial⟩
      rcases hpc with ⟨y, hy, hyb, hyh⟩ | hb
      · refine .inl ⟨y, ?_, hyb, hyh⟩
        rcases hy with ⟨rfl, hk⟩ | hy
        · obtain ⟨k0, hk0⟩ := Option.isSome_iff_exists.mp hk
          rw [itrSub, hk0] at hs1
          simp only [Bool.and_eq_true, List.contains_iff_mem] at hs1
          exact hs1.2
        · exact hs2 y hy
      · exact .inr hb
    · cases h
  | .Iter (.Range ..), h | .Use _, h | .Ref _, h
  | .Binary .., h | .Unary .., h | .Aggregate .., h | .Len _, h
  | .Discriminant _, h | .ClosureIs .., h | .Concat _, h => simp [itrAssignOk] at h

/-- An assignment of an iterator over elements to a whole iterator local with a cell: no UB,
the frame invariant with the init ops of the statement, and a footprint in the frame. -/
theorem itr_assign_step (env : Env) {tys : Tys} {bd : Body} {s : State} {f : Frame}
    {c i : Cells} (hinv : FrameInv tys bd s f c i) (r : LocalId) (rv : Rvalue)
    (hcl : c.has r = true) (hsz : r < i.size) (hu : upvarL bd r = false)
    (h : itrAssignOk tys bd i r rv = true) :
    Safe (execStmt env bd (.Assign ⟨r, #[]⟩ rv)) s fun _ s' =>
      FrameInv tys bd s' f c (i.run (StmtKind.initOps (.Assign ⟨r, #[]⟩ rv))) ∧
        Foot f O s s' := by
  obtain ⟨hi, hrv⟩ := itr_rv_step env hinv r rv h
  have e : StateT.run (ExceptT.run (execStmt env bd (.Assign ⟨r, #[]⟩ rv))) s =
      StateT.run (ExceptT.run (evalRvalue env rv >>= fun v =>
        evalPlace ⟨r, #[]⟩ >>= fun p => load p >>= fun old => dropVal old >>= fun _ =>
          store p v)) s := rfl
  have hops : StmtKind.initOps (.Assign ⟨r, #[]⟩ rv) = rv.initOps ++ setOps r := by
    simp [StmtKind.initOps, Place.writeOps]
  rw [hops, show i.run (rv.initOps ++ setOps r) = (i.run rv.initOps).run (setOps r) by
    simp only [Cells.run, List.foldl_append], hi]
  refine (safe_congr _ _ s _ e).mpr ?_
  refine safe_bind _ _ s _ _ hrv ?_
  rintro v s' ⟨hv, hs⟩
  rw [hs]
  obtain ⟨a, ha⟩ := hinv.cell r hcl
  obtain ⟨-, old, ho, hflat⟩ := hinv.live r a ha
  have hk : (itrOf tys bd r).isSome = true := by obtain ⟨e, -, -, -, -, -, -, he, -⟩ := hv; simp [he]
  unfold Safe
  simp only [run_bind, evalPlace, deepFuel_succ,
    run_evalPlace_local s f r a 99999 hinv.top (plain_of_inv hinv ha),
    run_load s a old ho,
    run_dropVal_flat old s (hflat.flat (vecOf_of_itr hk) (ownOf_of_itr hk) (fnOf_of_itr hk)
      (tskOf_of_itr hk)),
    run_store_cell s a old v ho]
  exact ⟨itr_store_inv hinv r a ha v hv hsz, foot_storeCell f s r a v ha (hinv.notLent hu)⟩

/-- A write to a local that has a value keeps the init state. -/
theorem run_setOps_has {u : Cells} {l : LocalId} (h : u.has l = true) :
    u.run (setOps l) = u := by
  have hl : l < u.size := lt_of_has h
  apply Array.ext (size_run u _)
  intro j h1 h2
  have e := has_setOps u l j hl
  simp only [Cells.has, Array.getD, h1, h2, ↓reduceDIte] at e
  rw [show (u.run (setOps l))[j] = _ from e]
  split
  · subst_vars
    simp only [Cells.has, Array.getD, h2, ↓reduceDIte] at h; exact h.symm
  · rfl

/-- A shape whose values the loop over the elements of a `Vec` copies (`Val.isScalar`). -/
def scalarK : VTy → Bool
  | .int | .str | .bool | .unit | .dur => true
  | _ => false

theorem isScalar_of_valOk {k : VTy} {v : Val} (hk : scalarK k = true) (hv : ValOk k v) :
    v.isScalar = true := by
  cases k <;> simp only [scalarK, Bool.false_eq_true] at hk <;> cases v <;>
    first | rfl | exact hv.elim

/-- The next step of an iterator over the elements of a `Vec` of a scalar shape (stage E2):
it goes to the block after the loop with no change, or it stores the next iterator and a copy
of the element and goes to the loop body. -/
theorem itrNext_run (env : Env) {tys : Tys} {bd : Body} {s : State} {f : Frame} {c i : Cells}
    (hinv : FrameInv tys bd s f c i) (x d : LocalId) (n m : BlockId) (e : VTy)
    (hx : i.has x = true) (hkx : itrOf tys bd x = some e) (hux : upvarL bd x = false)
    (hsc : scalarK e = true) (hkd : kindOf tys bd d = some e) (hud : upvarL bd d = false)
    (hcd : c.has d = true) :
    StateT.run (ExceptT.run (execTerm env bd (.IterNext ⟨x, #[]⟩ ⟨d, #[]⟩ n m))) s =
        StateT.run (ExceptT.run (goto env m)) s ∨
      ∃ s', StateT.run (ExceptT.run (execTerm env bd (.IterNext ⟨x, #[]⟩ ⟨d, #[]⟩ n m))) s =
          StateT.run (ExceptT.run (goto env n)) s' ∧
        FrameInv tys bd s' f c (i.run (setOps d)) ∧ Foot f O s s' := by
  obtain ⟨a, v, ha, hv, hat⟩ := hinv.itrs x hx (by rw [hkx]; rfl)
  obtain ⟨e', b, buf, ps, w, j, hi, he', rfl, hw, hkr, hp, hor⟩ := id hat
  rw [hkx] at he'; cases he'
  have hcb : IsCell s b := by
    rcases hor with ⟨y, -, hyb, -⟩ | ⟨-, w', hw', l, hl⟩
    · exact isCell_top hinv.top hyb
    · exact .inl ⟨w', List.mem_of_mem_tail hw', l, hl⟩
  obtain ⟨hab, xs, hxs⟩ : buf ∈ bufsAt s.heap b ∧
      ∃ xs, s.heap[buf]? = some (some (Val.list (some e) xs)) := by
    rcases hinv.own.treeC b hcb w hw with ⟨bs, hbs⟩ | ⟨tk, htk⟩
    · obtain ⟨h1, h2⟩ := get_vec_tree _ ps _ w bs buf _ hbs hp
      exact ⟨by rw [bufsAt_some hw hbs]; exact h1, h2⟩
    · subst htk; cases ps <;> simp [Val.get?, Val.part?] at hp
  unfold execTerm
  simp only [run_bind, evalPlace, deepFuel_succ,
    run_evalPlace_local s f x a 99999 hinv.top (plain_of_inv hinv ha), run_load s a _ hv,
    run_load s buf _ hxs]
  cases hj : (if j < hi then xs[j]? else none) with
  | none => exact .inl rfl
  | some y =>
    refine .inr ?_
    have hy : xs[j]? = some y := by
      split at hj
      · exact hj
      · cases hj
    have hyk : ValOk e y := (hinv.own.nolin b buf hcb hab xs hxs y (List.mem_of_getElem? hy)).valOk rfl
    have hsy : y.isScalar = true := isScalar_of_valOk hsc hyk
    simp only [run_bind, run_store_cell s a _ _ hv, hsy, ↓reduceIte]
    have h1 := itr_store_inv hinv x a ha (.iter (.elems buf (j + 1) hi))
      ⟨e, b, buf, ps, w, j + 1, hi, hkx, rfl, hw, hkr, hp, hor⟩ (lt_of_has hx)
    rw [run_setOps_has hx] at h1
    obtain ⟨b2, hb⟩ := h1.cell d hcd
    obtain ⟨-, old, ho, -⟩ := h1.live d b2 hb
    have h2 := store_inv h1 d b2 hb e hkd y hyk (h1.fsz ▸ lt_of_getElem? hb)
    refine ⟨_, ?_, h2, foot_trans (foot_storeCell f s x a _ ha (hinv.notLent hux))
      (foot_storeCell f _ d b2 _ hb (hinv.notLent hud))⟩
    simp only [run_evalPlace_local _ f d b2 99999 h1.top (plain_of_inv h1 hb),
      run_store_cell _ b2 _ _ ho]

end Weft.Safety
