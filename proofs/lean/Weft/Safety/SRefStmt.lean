import Weft.Safety.ItrStmt
import Weft.Safety.EnvRead

/-!
# A slice reference from a field of the environment (stage C2)

The item body of a parallel chain reads a slice of a buffer of the parent task:
`t = &(*env.j)`, where field `j` of the environment has the type `&Slice(T)`
(`EnvF.sref`). The value is a reference to a capture cell with the slice. The local
`t` is a slice reference local (`srefOf`). `SRefsAt` gives the facts of the slice.
-/

namespace Weft.Safety
open Weft.Sem Weft.IR

variable {O : Addr → Prop}

/-- The rvalue `&(*env.j)` of a slice field `j` to a slice reference local `r` of the
same element shape (stage C2). -/
def envSRefOk (tys : Tys) (bd : Body) (r : LocalId) : Rvalue → Bool
  | .Ref ⟨e, px⟩ =>
    isEnvL bd e &&
      match px.toList with
      | [.Field j, .Deref .Ref] =>
        match envFieldB tys bd j, srefOf tys bd r with
        | some (.sref k0), some k => k0 == k
        | _, _ => false
      | _ => false
  | _ => false

/-- The destination of `envSRefOk` is a slice reference local. -/
theorem envSRefOk_sref {tys : Tys} {bd : Body} {r : LocalId} {rv : Rvalue}
    (h : envSRefOk tys bd r rv = true) : ∃ k, srefOf tys bd r = some k := by
  cases rv with
  | Ref p =>
    obtain ⟨e, px⟩ := p
    simp only [envSRefOk, Bool.and_eq_true] at h
    obtain ⟨-, h⟩ := h
    split at h
    · split at h
      · rename_i k0 k _ hk
        exact ⟨k, hk⟩
      · cases h
    · cases h
  | _ => simp [envSRefOk] at h

/-- The slice reference locals after a store of a reference to a good slice to the cell
of a slice reference local (stage C2). -/
theorem srefs_store_sref {tys : Tys} {bd : Body} {s : State} {f : Frame} {c i : Cells}
    {r : LocalId} {a : Addr} {k : VTy} {v : Val} (hinv : FrameInv tys bd s f c i)
    (ha : f.cells[r]? = some (some a)) (hasz : a < s.heap.size) (hsz : r < i.size)
    (hk : srefOf tys bd r = some k) (hv : ∃ c' : Addr, v = .ref ⟨c', []⟩ ∧ SliceAt s f c' k) :
    SRefsAt tys bd (storeCell s a v) f (i.run (setOps r)) := by
  have hca : IsCell s a := isCell_top hinv.top ha
  have hkc : ∀ x : Addr, s.capture.getD x false = true →
      Keeps s (storeCell s a v) x ∧ (storeCell s a v).capture.getD x false = true := by
    intro x hx
    have hax : a ≠ x := fun e => by rw [← e, hinv.own.capC a hca] at hx; cases hx
    exact ⟨keeps_of_eq (by rw [heap_storeCell s a x v hasz]; simp [hax]), hx⟩
  have hbk : ∀ b, ForkHeld s b → (∀ x : LocalId, f.cells[x]? ≠ some (some b)) →
      b < s.heap.size → BufKeep s (storeCell s a v) b :=
    fun b hb hnf _ => bufKeep_storeCell hinv.own hca hb.isCell fun e => hnf r (e ▸ ha)
  intro r' e hr' he
  by_cases hre : r' = r
  · subst hre
    rw [hk] at he; cases he
    obtain ⟨c', rfl, hs⟩ := hv
    refine ⟨a, c', ha, by rw [heap_storeCell s a a _ hasz]; simp, ?_⟩
    exact sliceAt_heap hs (hkc c' (by obtain ⟨_, h1, _⟩ := hs; exact h1.1)) (fun _ _ h => .inl h)
      hbk fun _ h => h
  · have hr0 : i.has r' = true := by
      rw [has_setOps i r r' hsz] at hr'; simpa [Ne.symm hre] using hr'
    obtain ⟨a', c', ha', hv', hs⟩ := hinv.srefs r' e hr0 he
    have hab : a ≠ a' := fun e => hre (hinv.distinct r' r a' ha' (e ▸ ha))
    exact ⟨a', c', ha', by rw [heap_storeCell s a a' _ hasz]; simp [hab, hv'],
      sliceAt_heap hs (hkc c' (by obtain ⟨_, h1, _⟩ := hs; exact h1.1)) (fun _ _ h => .inl h)
        hbk fun _ h => h⟩

/-- A store of a reference to a good slice to the cell of a slice reference local keeps
the frame invariant (stage C2). -/
theorem sref_store_inv {tys : Tys} {bd : Body} {s : State} {f : Frame} {c i : Cells}
    (h : FrameInv tys bd s f c i) (r : LocalId) (a : Addr) (ha : f.cells[r]? = some (some a))
    (k : VTy) (hk0 : srefOf tys bd r = some k) (v : Val)
    (hv : ∃ c' : Addr, v = .ref ⟨c', []⟩ ∧ SliceAt s f c' k) (hsz : r < i.size) :
    FrameInv tys bd (storeCell s a v) f c (i.run (setOps r)) := by
  have hasz : a < s.heap.size := addr_lt h ha
  have hk : (srefOf tys bd r).isSome = true := by simp [hk0]
  obtain ⟨c0, hvb0, hsl⟩ := hv
  have hi : ∀ l' : LocalId, (i.run (setOps r)).has l' = true → l' ≠ r → i.has l' = true :=
    fun l' hl' hne => by rw [has_setOps i r l' hsz] at hl'; simpa [Ne.symm hne] using hl'
  have hval : ∀ (x : LocalId) (b : Addr) (k : VTy), kindOf tys bd x = some k →
      f.cells[x]? = some (some b) → a ≠ b := by
    intro x b k hk' hb e
    have := h.distinct x r b hb (e ▸ ha)
    subst this; rw [kindOf_of_sref hk] at hk'; cases hk'
  refine ⟨topIs_storeCell s f a v h.top, h.noEnv, ?_, h.distinct, h.cell, ?_, ?_,
    by simpa [storeCell] using h.ksz, by rw [size_run]; exact h.fsz,
    by rw [size_run]; exact h.csz,
    own_store_flat h.own (isCell_top h.top ha) hasz
      (by rw [hvb0]; exact flat_ref _) (linOk_none (by rw [hvb0]; rfl)) (by rw [hvb0]; kont_ok),
    vecs_storeCell h ha hasz (.inl (vecOf_of_sref hk)) hi,
    vrefs_storeCell h ha hasz (.inl (vrefOf_of_sref hk)) hi
      (fun _ _ _ _ _ _ hp => absurd hp (vecPath_none (vecOf_of_sref hk) (ownOf_of_sref hk))),
    owns_storeCell h ha hasz (.inl (ownOf_of_sref hk)) hi,
    fns_storeCell h ha hasz (.inl (fnOf_of_sref hk)) hi (fun _ hx => has_setOps_mono hsz hx)
      (fun hx _ => by rw [vecOf_of_sref hk] at hx; cases hx),
    kontsAt_storeCell h ha hasz (.inl (kontOf_of_sref hk)) hi,
    scpsAt_storeCell h ha hasz (.inl (scpOf_of_sref hk)) hi,
    tsksAt_storeCell h ha hasz (.inl (tskOf_of_sref hk)) hi
      (by rw [hvb0]; intro _ e; cases e) (.inl (tskOf_of_sref hk)), h.lent,
    flatv_storeCell h ha hasz (fun k' hk' _ => by rw [kindOf_of_sref hk] at hk'; cases hk'),
    itrs_set h ha hasz hsz (itrOf_of_sref hk)
      fun _ _ _ _ => not_heavyL (vecOf_of_sref hk) (ownOf_of_sref hk),
    srefs_store_sref h ha hasz hsz hk0 ⟨c0, hvb0, hsl⟩,
    kmall_storeCell h.kmall hasz ha h.distinct (by rw [hvb0]; kont_no)⟩
  · intro l' a' ha'
    obtain ⟨hk', v', hv', hf'⟩ := h.live l' a' ha'
    refine ⟨hk', ?_⟩
    rw [heap_storeCell s a a' v hasz]
    by_cases he : a = a'
    · subst he
      subst hvb0
      exact ⟨.ref ⟨c0, []⟩, by simp, cellVal_ref _⟩
    · simp only [he, ↓reduceIte]; exact ⟨v', hv', hf'⟩
  · intro l' hl' hn hvn hvr ho hf hkt hsct htkt hitr hsr
    have hne : r ≠ l' := by
      intro e; subst e; rw [hsr] at hk0; cases hk0
    rw [has_setOps i r l' hsz] at hl'
    simp only [hne, ↓reduceIte] at hl'
    obtain ⟨a', v', k', ha', hv', hk', hvk⟩ := h.init l' hl' hn hvn hvr ho hf hkt hsct htkt hitr hsr
    refine ⟨a', v', k', ha', ?_, hk', hvk⟩
    rw [heap_storeCell s a a' v hasz]
    simp only [hval l' a' k' hk' ha', ↓reduceIte]; exact hv'
  · intro l' hl' hrk'
    have hne : r ≠ l' := fun e => by subst e; rw [refKindOf_of_sref hk] at hrk'; cases hrk'
    rw [has_setOps i r l' hsz] at hl'
    simp only [hne, ↓reduceIte] at hl'
    obtain ⟨b, w, hb, hw, hra⟩ := h.refs l' hl' hrk'
    have hab : a ≠ b := fun e => hne (h.distinct r l' a ha (e ▸ hb))
    refine ⟨b, w, hb, by rw [heap_storeCell s a b v hasz]; simp [hab, hw], refAt_heap hra (.of_eq rfl) ?_ ?_ ?_⟩
    · intro b' _ _ hb' _
      have : a ≠ b' := fun hh => hb' r (hh ▸ ha)
      refine keeps_of_eq ?_; rw [heap_storeCell s a b' v hasz]; simp [this]
    · intro x _ a' k' w' hxa hxk hw' hwk
      rw [heap_storeCell s a a' v hasz]
      simp only [hval x a' k' hxk hxa, ↓reduceIte]; exact ⟨w', hw', hwk⟩
    · intro _ b' hl _
      exact bufKeep_storeCell h.own (isCell_top h.top ha) (hl.isCell h.top)
        (hl.ne ha (fun x y h1 h2 => h.distinct x r y h1 h2) fun _ hh => by
          rw [vecOf_of_sref hk, ownOf_of_sref hk] at hh; simp at hh)

/-- An rvalue of `envSRefOk` gives a reference to a capture cell with a good slice, with no
change of the state (stage C2). -/
theorem env_sref_rv_step (env : Env) {tys : Tys} {bd : Body} {s : State} {f : Frame}
    {c i : Cells} (hinv : FrameInv tys bd s f c i) (hvw : ViewVals tys bd s f)
    (hvr : ViewRefs tys bd s f) (r : LocalId) (rv : Rvalue) (k : VTy)
    (hk : srefOf tys bd r = some k) (h : envSRefOk tys bd r rv = true) :
    Safe (evalRvalue env rv) s fun v s' =>
      (∃ c' : Addr, v = .ref ⟨c', []⟩ ∧ SliceAt s' f c' k) ∧ s' = s := by
  cases rv with
  | Ref p =>
    obtain ⟨e, px⟩ := p
    simp only [envSRefOk, Bool.and_eq_true] at h
    obtain ⟨he, h⟩ := h
    split at h
    · rename_i j hpx
      split at h
      · rename_i k0 k1 hef hk1
        simp only [beq_iff_eq] at h
        subst h
        rw [hk] at hk1; cases hk1
        have hpx' : px = ([Proj.Field j, Proj.Deref .Ref] : List Proj).toArray := by
          have := congrArg List.toArray hpx
          simpa using this
        subst hpx'
        obtain ⟨caps, hcaps⟩ := Option.ne_none_iff_exists'.mp (hvw.has e he)
        obtain ⟨hcsz, hval⟩ := hvw.vals e caps hcaps
        have hj : j < caps.size := hcsz ▸ envFieldB_lt hef
        obtain ⟨e1, hk2, hfv⟩ := hval j hj
        rw [hef] at hk2; cases hk2
        obtain ⟨c', b, hc, hsc⟩ := hfv
        have hb : elemsBase ⟨e, (Proj.Field j :: [Proj.Deref .Ref]).toArray⟩ = none :=
          elemsBase_envDeref e j [Proj.Deref .Ref] [] rfl
        unfold Safe
        simp only [evalRvalue, hb, evalPlace, deepFuel_succ, run_bind,
          run_evalPlace_viewDeref s f e caps j 99999 hinv.top hinv.noEnv.1 hcaps hj c' [] hc
            [Proj.Deref .Ref] [] rfl, run_pure]
        exact ⟨⟨c', rfl, b, hsc, hvr.2 b hsc.forkHeld⟩, trivial⟩
      · cases h
    · cases h
  | _ => simp [envSRefOk] at h

/-- An assignment of an rvalue of `envSRefOk` to a whole slice reference local with a cell
(stage C2). -/
theorem env_sref_assign_step (env : Env) {tys : Tys} {bd : Body} {s : State} {f : Frame}
    {c i : Cells} (hinv : FrameInv tys bd s f c i) (hvw : ViewVals tys bd s f)
    (hvr : ViewRefs tys bd s f) (r : LocalId) (rv : Rvalue) (hcl : c.has r = true)
    (hsz : r < i.size) (hu : upvarL bd r = false) (h : envSRefOk tys bd r rv = true) :
    Safe (execStmt env bd (.Assign ⟨r, #[]⟩ rv)) s fun _ s' =>
      FrameInv tys bd s' f c (i.run (StmtKind.initOps (.Assign ⟨r, #[]⟩ rv))) ∧
        Foot f O s s' := by
  obtain ⟨k, hk⟩ := envSRefOk_sref h
  have hks : (srefOf tys bd r).isSome = true := by simp [hk]
  have hi : i.run rv.initOps = i := by
    cases rv with
    | Ref p => simp only [Rvalue.initOps]; exact run_usesOnly i _ (usesOnly_readOps _)
    | _ => simp [envSRefOk] at h
  have e : StateT.run (ExceptT.run (execStmt env bd (.Assign ⟨r, #[]⟩ rv))) s =
      StateT.run (ExceptT.run (evalRvalue env rv >>= fun v =>
        evalPlace ⟨r, #[]⟩ >>= fun p => load p >>= fun old => dropVal old >>= fun _ =>
          store p v)) s := rfl
  have hops : StmtKind.initOps (.Assign ⟨r, #[]⟩ rv) = rv.initOps ++ setOps r := by
    simp [StmtKind.initOps, Place.writeOps]
  rw [hops, show i.run (rv.initOps ++ setOps r) = (i.run rv.initOps).run (setOps r) by
    simp only [Cells.run, List.foldl_append], hi]
  refine (safe_congr _ _ s _ e).mpr ?_
  refine safe_bind _ _ s _ _ (env_sref_rv_step env hinv hvw hvr r rv k hk h) ?_
  rintro v s' ⟨hv, hs⟩
  rw [hs] at hv ⊢
  obtain ⟨a, ha⟩ := hinv.cell r hcl
  obtain ⟨-, old, ho, hflat⟩ := hinv.live r a ha
  unfold Safe
  simp only [run_bind, evalPlace, deepFuel_succ,
    run_evalPlace_local s f r a 99999 hinv.top (plain_of_inv hinv ha),
    run_load s a old ho,
    run_dropVal_flat old s (hflat.flat (vecOf_of_sref hks) (ownOf_of_sref hks) (fnOf_of_sref hks)
      (tskOf_of_sref hks)),
    run_store_cell s a old v ho]
  exact ⟨sref_store_inv hinv r a ha k hk v hv hsz, foot_storeCell f s r a v ha⟩

end Weft.Safety
