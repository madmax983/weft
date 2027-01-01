/-
Assignments to reference locals (Track M, stage M6 part 1).

`refRvOk` accepts `r = &x.ps` of a local `x` with a value, where `x` is a target of
`r` and the part at the `Field` path `ps` has the target shape of `r`; `r = &(*r').ps`
of a reference local `r'` with a value, whose targets are targets of `r`; and
`r = copy r'` of a reference local with a value, of the same target shape, whose
targets are targets of `r`. A non-empty path asks for a unique root shape (part 5). `ref_assign_step`:
such an assignment has no UB, keeps the frame invariant, and changes only cells of
the frame. After it, `r` holds a good reference (`RefAt`).
-/
import Weft.Safety.RvMove

namespace Weft.Safety

open Weft.Sem Weft.IR

variable {O : Addr → Prop}

theorem flat_ref (p : Ptr) : Flat (.ref p) := by simp [Flat, Data]

/-- A good reference has the target shape of its local. -/
theorem RefAt.kind {tys : Tys} {bd : Body} {s : State} {f : Frame} {r : LocalId} {v : Val}
    (h : RefAt tys bd s f r v) : ∃ k, refKindOf tys bd r = some k := by
  rcases h with ⟨k, -, -, -, -, hk, -⟩ | ⟨k, -, -, -, -, -, -, hk, -⟩
  · exact ⟨k, hk⟩
  · exact ⟨k, hk⟩

/-- A good reference is a reference value. -/
theorem RefAt.isRef {tys : Tys} {bd : Body} {s : State} {f : Frame} {r : LocalId} {v : Val}
    (h : RefAt tys bd s f r v) : ∃ b ps, v = .ref ⟨b, ps⟩ := by
  rcases h with ⟨-, b, ps, -, -, -, hv, -⟩ | ⟨-, -, buf, j, -, -, -, -, hv, -⟩
  · exact ⟨b, ps, hv⟩
  · exact ⟨buf, [j], hv⟩

/-- A store to the cell of reference local `r` keeps a good reference of `r`. -/
theorem refAt_store_self {tys : Tys} {bd : Body} {s : State} {f : Frame} {c i : Cells}
    (h : FrameInv tys bd s f c i) {r : LocalId} {a : Addr} (ha : f.cells[r]? = some (some a))
    {v w : Val} (hv : RefAt tys bd s f r v) :
    RefAt tys bd (storeCell s a w) f r v := by
  have hasz : a < s.heap.size := addr_lt h ha
  obtain ⟨k, hk⟩ := hv.kind
  refine refAt_heap hv (.of_eq rfl) ?_ ?_ ?_
  · intro b' _ _ hb' _
    have : a ≠ b' := fun e => hb' r (e ▸ ha)
    refine keeps_of_eq ?_; rw [heap_storeCell s a b' w hasz]; simp [this]
  · intro x _ a' k' w' hxa hxk hw' hwk
    have : a ≠ a' := fun e => ne_of_ref_val hxk (by simp [hk]) (h.distinct x r a' hxa (e ▸ ha))
    rw [heap_storeCell s a a' w hasz]; simp only [this, ↓reduceIte]; exact ⟨w', hw', hwk⟩
  · intro _ b' hl _
    exact bufKeep_storeCell h.own (isCell_top h.top ha) (hl.isCell h.top)
      (hl.ne ha (fun x y h1 h2 => h.distinct x r y h1 h2) fun _ hh => by
        rw [vecOf_of_ref hk, ownOf_of_ref hk] at hh; simp at hh)

/-- A store of a good reference to the cell of reference local `r` keeps the frame
invariant, and `r` has a value after it. -/
theorem ref_store_inv {tys : Tys} {bd : Body} {s : State} {f : Frame} {c i : Cells}
    (h : FrameInv tys bd s f c i) (r : LocalId) (a : Addr) (ha : f.cells[r]? = some (some a))
    (v : Val) (hv : RefAt tys bd s f r v) (hsz : r < i.size) :
    FrameInv tys bd (storeCell s a v) f c (i.run (setOps r)) := by
  have hasz : a < s.heap.size := addr_lt h ha
  have hrk : (refKindOf tys bd r).isSome = true := by
    obtain ⟨k, hk⟩ := hv.kind; simp [hk]
  -- A local of a value shape has a cell other than `a`.
  have hval : ∀ (x : LocalId) (b : Addr) (k : VTy), kindOf tys bd x = some k →
      f.cells[x]? = some (some b) → a ≠ b := by
    intro x b k hk hb e
    exact ne_of_ref_val hk hrk (h.distinct x r b hb (e ▸ ha))
  refine ⟨topIs_storeCell s f a v h.top, h.noEnv, ?_, h.distinct, h.cell, ?_, ?_,
    by simpa [storeCell] using h.ksz, by rw [size_run]; exact h.fsz,
    by rw [size_run]; exact h.csz,
    own_store_flat h.own (isCell_top h.top ha) hasz
      (by obtain ⟨b, _, hvb⟩ := hv.isRef; rw [hvb]; exact flat_ref _)
      (linOk_none (by obtain ⟨b, _, hvb⟩ := hv.isRef; rw [hvb]; rfl))
      (by obtain ⟨b, _, hvb⟩ := hv.isRef; rw [hvb]; kont_ok),
    vecs_storeCell h ha hasz (by obtain ⟨k, hk⟩ := hv.kind; exact .inl (vecOf_of_ref hk))
      (fun l' hl' hne => by rw [has_setOps i r l' hsz] at hl'; simpa [Ne.symm hne] using hl'),
    vrefs_storeCell h ha hasz (by obtain ⟨k, hk⟩ := hv.kind; exact .inl (vrefOf_of_ref hk))
      (fun l' hl' hne => by rw [has_setOps i r l' hsz] at hl'; simpa [Ne.symm hne] using hl')
      (fun _ _ _ _ _ _ hx => by
        obtain ⟨k, hk⟩ := hv.kind; exact absurd hx (vecPath_none (vecOf_of_ref hk) (ownOf_of_ref hk))),
    owns_storeCell h ha hasz (by obtain ⟨k, hk⟩ := hv.kind; exact .inl (ownOf_of_ref hk))
      (fun l' hl' hne => by rw [has_setOps i r l' hsz] at hl'; simpa [Ne.symm hne] using hl'),
    fns_storeCell h ha hasz (by obtain ⟨k, hk⟩ := hv.kind; exact .inl (fnOf_of_ref hk))
      (fun l' hl' hne => by rw [has_setOps i r l' hsz] at hl'; simpa [Ne.symm hne] using hl')
      (fun _ hx => has_setOps_mono hsz hx)
      (fun hx _ => by obtain ⟨k, hk⟩ := hv.kind; rw [vecOf_of_ref hk] at hx; cases hx),
    kontsAt_storeCell h ha hasz (by obtain ⟨k, hk⟩ := hv.kind; exact .inl (kontOf_of_ref hk))
      (fun l' hl' hne => by rw [has_setOps i r l' hsz] at hl'; simpa [Ne.symm hne] using hl'),
    scpsAt_storeCell h ha hasz (by obtain ⟨k, hk⟩ := hv.kind; exact .inl (scpOf_of_ref hk))
      (fun l' hl' hne => by rw [has_setOps i r l' hsz] at hl'; simpa [Ne.symm hne] using hl'),
    tsksAt_storeCell h ha hasz (by obtain ⟨k, hk⟩ := hv.kind; exact .inl (tskOf_of_ref hk))
      (fun l' hl' hne => by rw [has_setOps i r l' hsz] at hl'; simpa [Ne.symm hne] using hl')
      (by obtain ⟨b, _, hvb⟩ := hv.isRef; rw [hvb]; intro _ e; cases e)
      (by obtain ⟨k, hk⟩ := hv.kind; exact .inl (tskOf_of_ref hk)), h.lent,
    flatv_storeCell h ha hasz (fun k' hk' _ => by
      obtain ⟨k, hk⟩ := hv.kind; rw [kindOf_of_ref hk] at hk'; cases hk'),
    itrs_set h ha hasz hsz (by obtain ⟨k, hk⟩ := hv.kind; exact itrOf_of_ref hk)
      fun _ _ _ _ => by
        obtain ⟨k, hk⟩ := hv.kind; exact not_heavyL (vecOf_of_ref hk) (ownOf_of_ref hk),
    srefs_set h ha hasz hsz (by obtain ⟨k, hk⟩ := hv.kind; exact srefOf_of_ref hk),
    kmall_storeCell h.kmall hasz ha h.distinct (by obtain ⟨b, _, hvb⟩ := hv.isRef; rw [hvb]; kont_no)⟩
  · intro l' a' ha'
    obtain ⟨hk', v', hv', hf'⟩ := h.live l' a' ha'
    refine ⟨hk', ?_⟩
    rw [heap_storeCell s a a' v hasz]
    by_cases he : a = a'
    · subst he
      obtain ⟨b, ps, rfl⟩ := hv.isRef
      exact ⟨.ref ⟨b, ps⟩, by simp, cellVal_ref _⟩
    · simp only [he, ↓reduceIte]; exact ⟨v', hv', hf'⟩
  · intro l' hl' hn hvn hvr ho hf hkt hsct htkt hitr hsr
    have hne : r ≠ l' := by
      intro e; subst e; rw [hn] at hrk; cases hrk
    rw [has_setOps i r l' hsz] at hl'
    simp only [hne, ↓reduceIte] at hl'
    obtain ⟨a', v', k', ha', hv', hk', hvk⟩ := h.init l' hl' hn hvn hvr ho hf hkt hsct htkt hitr hsr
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
      exact ⟨a, v, ha, by rw [heap_storeCell s a a v hasz]; simp, refAt_store_self h ha hv⟩
    · simp only [he, ↓reduceIte] at hl'
      obtain ⟨b, w, hb, hw, hra⟩ := h.refs l' hl' hrk'
      have hab : a ≠ b := fun e => he (h.distinct r l' a ha (e ▸ hb))
      refine ⟨b, w, hb, by rw [heap_storeCell s a b v hasz]; simp [hab, hw],
        refAt_frame hra (.of_eq rfl) (fun _ _ => rfl) (fun x b hb => Or.inl hb) ?_ ?_ ?_⟩
      · intro b' _ _ hb' _
        have : a ≠ b' := fun e => hb' r (e ▸ ha)
        refine keeps_of_eq ?_; rw [heap_storeCell s a b' v hasz]; simp [this]
      · intro x _ a'' k hxa hxk
        exact keeps_of_eq (hin x a'' k hxk hxa)
      · intro _ b' hl _
        obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hrk
        exact bufKeep_storeCell h.own (isCell_top h.top ha) (hl.isCell h.top)
          (hl.ne ha (fun x y h1 h2 => h.distinct x r y h1 h2) fun _ hh => by
            rw [vecOf_of_ref hk, ownOf_of_ref hk] at hh; simp at hh)


theorem fieldPath_last : ∀ {l : List Proj} {js : List Nat}, fieldPath l = some js →
    ∀ q ∈ l, ∃ j, q = .Field j
  | [], _, _ => by simp
  | .Field j :: r, js, h => by
    simp only [fieldPath, Option.map_eq_some_iff] at h
    obtain ⟨js', h', -⟩ := h
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact ⟨j, rfl⟩
    · exact fieldPath_last h' q hq
  | .Variant _ :: _, _, h | .Deref _ :: _, _, h | .Index _ :: _, _, h | .Elems :: _, _, h
  | .Split .. :: _, _, h => by simp [fieldPath] at h

theorem elemsBase_fields (x : LocalId) (px : Array Proj) (h : ∀ q ∈ px.toList, q ≠ .Elems) :
    elemsBase ⟨x, px⟩ = none := by
  unfold elemsBase
  simp only
  cases hb : px.back? with
  | none => rfl
  | some q =>
    have hq := h q (Array.mem_toList_iff.mpr (Array.mem_of_back? hb))
    have : (q == Proj.Elems) = false := by
      cases q <;> first | rfl | exact absurd rfl hq
    simp [this]

theorem fields_loop (F : Proj → Ptr → M (ForInStep Ptr)) (s : State)
    (hField : ∀ i p, StateT.run (ExceptT.run (F (.Field i) p)) s =
      (.ok (.yield ⟨p.addr, p.path ++ [i]⟩), s)) :
    ∀ (r : List Proj) (js : List Nat) (p : Ptr), fieldPath r = some js →
      StateT.run (ExceptT.run (forIn r p F)) s = (.ok ⟨p.addr, p.path ++ js⟩, s) := by
  intro r
  induction r with
  | nil => intro js p h; simp only [fieldPath, Option.some.injEq] at h; subst h; simp; rfl
  | cons pr r ih =>
    intro js p h
    cases pr with
    | Field j =>
      simp only [fieldPath, Option.map_eq_some_iff] at h
      obtain ⟨js', h', rfl⟩ := h
      simp only [List.forIn_cons, run_bind, hField]
      rw [ih js' _ h']; simp
    | _ => simp [fieldPath] at h

theorem run_evalPlace_fields (s : State) (f : Frame) (x : LocalId) (a : Addr) (n : Nat)
    (ht : TopIs s f) (hl : PlainLocal f x a) (px : Array Proj) (js : List Nat)
    (hp : fieldPath px.toList = some js) :
    StateT.run (ExceptT.run (evalPlace.go (n + 1) ⟨x, px⟩)) s = (.ok ⟨a, js⟩, s) := by
  unfold evalPlace.go
  simp only [bind_pure, run_bind, run_top s f ht, hl.copyEnv, hl.view]
  simp only [run_cellOf s f x a ht hl.cell, run_pure]
  rw [fields_loop _ s (fun i p => rfl) px.toList js ⟨a, []⟩ hp]
  simp

theorem run_evalPlace_derefFields (s : State) (f : Frame) (r : LocalId) (a : Addr) (q : Ptr)
    (n : Nat) (ht : TopIs s f) (hl : PlainLocal f r a) (hv : s.heap[a]? = some (some (.ref q)))
    (px : Array Proj) (js : List Nat) (hp : derefPath px.toList = some js) :
    StateT.run (ExceptT.run (evalPlace.go (n + 1) ⟨r, px⟩)) s =
      (.ok ⟨q.addr, q.path ++ js⟩, s) := by
  obtain ⟨l⟩ := px
  cases l with
  | nil => simp [derefPath] at hp
  | cons pr rest =>
    cases pr with
    | Deref d =>
      cases d with
      | Ref =>
        simp only [derefPath] at hp
        unfold evalPlace.go
        simp only [bind_pure, run_bind, run_top s f ht, hl.copyEnv, hl.view]
        simp only [run_cellOf s f r a ht hl.cell, run_pure, List.forIn_cons]
        simp only [run_bind, run_load s a _ hv, run_pure]
        rw [fields_loop _ s (fun i p => rfl) rest js q hp]
      | _ => simp [derefPath] at hp
    | _ => simp [derefPath] at hp

theorem pathKind_append : ∀ (k : VTy) (qs js : List Nat),
    pathKind k (qs ++ js) = (pathKind k qs).bind (fun k' => pathKind k' js)
  | k, [], js => by simp [pathKind]
  | k, q :: qs, js => by
    cases k with
    | tuple ks =>
      simp only [List.cons_append, pathKind]
      cases ks[q]? <;> simp [pathKind_append]
    | strct n ks =>
      simp only [List.cons_append, pathKind]
      cases ks[q]? <;> simp [pathKind_append]
    | _ => simp [pathKind]

theorem refKindOf_depth {tys : Tys} {bd : Body} {r : LocalId} {k : VTy}
    (h : refKindOf tys bd r = some k) : k.flat := by
  unfold refKindOf at h
  split at h
  · split at h
    · split at h
      · split at h
        · cases h; assumption
        · cases h
      · cases h
    · cases h
  · cases h

/-- `&x.ps` of a plain local `x` at cell `a`, with `Field` steps only, gives a
reference to the part at path `ps` of `a`. -/
theorem run_ref_path (env : Env) (s : State) (f : Frame) (x : LocalId) (a : Addr)
    (ht : TopIs s f) (hl : PlainLocal f x a) (px : Array Proj) (js : List Nat)
    (hp : fieldPath px.toList = some js) :
    StateT.run (ExceptT.run (evalRvalue env (.Ref ⟨x, px⟩))) s = (.ok (.ref ⟨a, js⟩), s) := by
  have hb := elemsBase_fields x px (fun q hq e => by
    obtain ⟨j, rfl⟩ := fieldPath_last hp q hq; cases e)
  simp only [evalRvalue, hb, evalPlace, deepFuel_succ, run_bind,
    run_evalPlace_fields s f x a 99999 ht hl px js hp, run_pure]

/-- `&(*r').ps` of a plain reference local `r'` that holds a reference `q`, with
`Field` steps only after the dereference, gives a reference to the part at path
`q.path ++ ps` of the cell of `q`. -/
theorem run_reborrow_path (env : Env) (s : State) (f : Frame) (r' : LocalId) (a : Addr)
    (q : Ptr) (ht : TopIs s f) (hl : PlainLocal f r' a) (hv : s.heap[a]? = some (some (.ref q)))
    (px : Array Proj) (js : List Nat) (hp : derefPath px.toList = some js) :
    StateT.run (ExceptT.run (evalRvalue env (.Ref ⟨r', px⟩))) s =
      (.ok (.ref ⟨q.addr, q.path ++ js⟩), s) := by
  have hb := elemsBase_fields r' px (fun pr hq e => by
    subst e
    obtain ⟨l⟩ := px
    cases l with
    | nil => simp [derefPath] at hp
    | cons p0 rest =>
      cases p0 with
      | Deref d =>
        cases d with
        | Ref =>
          simp only [derefPath] at hp
          rcases List.mem_cons.mp hq with h0 | h0
          · cases h0
          · obtain ⟨j, hj⟩ := fieldPath_last hp _ h0; cases hj
        | _ => simp [derefPath] at hp
      | _ => simp [derefPath] at hp)
  simp only [evalRvalue, hb, evalPlace, deepFuel_succ, run_bind,
    run_evalPlace_derefFields s f r' a q 99999 ht hl hv px js hp, run_pure]

/-- An rvalue of a reference local of the fragment: `&(*x).ps` of a reference local
`x` with a value, with `Field` steps `ps` to a part of the target shape of `r`, whose
targets are targets of `r`; `&x.ps` of a local `x` with a value, with `Field` steps
`ps` to a part of the target shape of `r`, where `x` is a target of `r`; or a copy of
a whole reference local with a value, of the same target shape, whose targets are
targets of `r`. A non-empty path asks for a unique root shape (M6 part 5). -/
def refRvOk (tys : Tys) (bd : Body) (i : Cells) (r : LocalId) : Rvalue → Bool
  | .Ref ⟨x, px⟩ =>
    (i.has x && !erefL bd x && !irefL tys bd x && (match derefPath px.toList, refKindOf tys bd x, refKindOf tys bd r with
      | some js, some kx, some k => pathKind kx js == some k && (js.isEmpty || kx.uniq) &&
          ((targets tys bd).getD x []).all (fun y => ((targets tys bd).getD r []).contains y)
      | _, _, _ => false)) ||
    (i.has x && (match fieldPath px.toList, kindOf tys bd x, refKindOf tys bd r with
      | some js, some k0, some k => pathKind k0 js == some k && (js.isEmpty || k0.uniq) &&
          ((targets tys bd).getD r []).contains x
      | _, _, _ => false))
  | .Use (.Copy ⟨r', p'⟩) =>
    p'.isEmpty && i.has r' && (!(erefL bd r' || irefL tys bd r') || erefL bd r || irefL tys bd r) &&
      (!irefL tys bd r || irefL tys bd r' || !erefL bd r') && (refKindOf tys bd r).isSome &&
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
    have hi : i.run (Rvalue.initOps (.Ref ⟨x, px⟩)) = i := by
      simp only [Rvalue.initOps]
      exact run_usesOnly i _ (usesOnly_readOps _)
    simp only [refRvOk, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with ⟨⟨⟨hx, hxe⟩, hxi⟩, h⟩ | ⟨hx, h⟩
    · -- `&(*x).ps`: a reference to a part of the target of `x`.
      simp only [Bool.not_eq_true'] at hxe hxi
      split at h
      · rename_i js kx k hdp hkx hkr
        simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, List.all_eq_true] at h
        obtain ⟨⟨hpk, hu⟩, hsub⟩ := h
        obtain ⟨a, v, ha, hv, hra⟩ := hinv.refs x hx (by rw [hkx]; rfl)
        obtain ⟨k', b, qs, w, kr, hk', rfl, hw, hwk, hpq, hu0, hxx⟩ := hra.cell hxe hxi
        rw [hkx] at hk'; cases hk'
        unfold Safe
        rw [run_reborrow_path env s f x a ⟨b, qs⟩ hinv.top (plain_of_inv hinv ha) hv px js hdp, hi]
        refine ⟨.inl ⟨k, b, qs ++ js, w, kr, hkr, rfl, hw, hwk, ?_, ?_, ?_⟩, hinv, foot_refl f s⟩
        · rw [pathKind_append, hpq]; exact hpk
        · rcases hu0 with rfl | h0
          · simp only [pathKind, Option.some.injEq] at hpq
            subst hpq
            rcases hu with hj | hj
            · left; simpa using hj
            · right; exact ⟨hj, refKindOf_depth hkx⟩
          · right; exact h0
        · rcases hxx with ⟨y, hyt, hyb, hyk⟩ | hxx
          · exact Or.inl ⟨y, List.mem_of_elem_eq_true (hsub y hyt), hyb, hyk⟩
          · exact Or.inr hxx
      · cases h
    · -- `&x.ps`: a reference to a part of the cell of `x`.
      split at h
      · rename_i js k0 k hfp hk0 hkr
        simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at h
        obtain ⟨⟨hpk, hu⟩, hxt⟩ := h
        obtain ⟨a, w, k', ha, hw, hk', hwk⟩ :=
          hinv.init x hx (refKindOf_of_kind hk0) (vecOf_of_kind hk0) (vrefOf_of_kind hk0) (ownOf_of_kind hk0) (fnOf_of_kind hk0) (kontOf_of_kind hk0) (scpOf_of_kind hk0) (tskOf_of_kind hk0) (itrOf_of_kind hk0) (srefOf_of_kind hk0)
        rw [hk0] at hk'; cases hk'
        unfold Safe
        rw [run_ref_path env s f x a hinv.top (plain_of_inv hinv ha) px js hfp, hi]
        refine ⟨.inl ⟨k, a, js, w, k0, hkr, rfl, hw, hwk, hpk, ?_,
          Or.inl ⟨x, List.mem_of_elem_eq_true hxt, ha, hk0⟩⟩, hinv, foot_refl f s⟩
        rcases hu with hj | hj
        · left; simpa using hj
        · right; exact ⟨hj, kindOf_depth hk0⟩
      · cases h
  | Use o =>
    cases o with
    | Copy p => ?_
    | Move _ => simp [refRvOk] at h
    | Const _ => simp [refRvOk] at h
    obtain ⟨r', p'⟩ := p
    simp only [refRvOk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
    obtain ⟨⟨⟨⟨⟨⟨hp, hr'⟩, hre⟩, hri⟩, hrs⟩, hkr⟩, hsub⟩ := h
    simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.not_or] at hre hri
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
    rcases hra with hra | ⟨k, b, buf, j, xs, y, her', hk, hvb, hbuf, hxs, hy, hyk, hel⟩
    · obtain ⟨k, b, ps, w, k0, hk, hvb, hw, hwk, hpk, hu, hx⟩ := hra
      refine ⟨.inl ⟨k, b, ps, w, k0, by rw [← hkr]; exact hk, hvb, hw, hwk, hpk, hu, ?_⟩, hinv,
        foot_refl f s⟩
      rcases hx with ⟨x, hxt, hxb, hxk⟩ | hx
      · exact Or.inl ⟨x, List.mem_of_elem_eq_true (hsub x hxt), hxb, hxk⟩
      · exact Or.inr hx
    · -- An element reference: the copy is an element reference too (stage EL).
      have her : erefL bd r = true ∨ irefL tys bd r = true := by
        revert hre her'
        cases erefL bd r' <;> cases irefL tys bd r' <;> cases erefL bd r <;> cases irefL tys bd r <;>
          simp
      obtain ⟨hel, hli⟩ := hel
      refine ⟨.inr ⟨k, b, buf, j, xs, y, her, by rw [← hkr]; exact hk, hvb, hbuf, hxs, hy, hyk,
        ?_, fun hi => ?_⟩, hinv, foot_refl f s⟩
      rotate_right
      · have hi' : irefL tys bd r' = true := by
          revert hri her' hi
          cases erefL bd r' <;> cases irefL tys bd r' <;> cases irefL tys bd r <;> simp
        exact hli hi'
      rcases hel with ⟨x, hxt, hxb, hxk⟩ | hx
      · exact Or.inl ⟨x, List.mem_of_elem_eq_true (hsub x hxt), hxb, hxk⟩
      · exact Or.inr hx
  | _ => simp [refRvOk] at h

/-- An assignment to a whole reference local with a cell of an rvalue that gives a good
reference for the local (`RefAt`) with no UB. -/
theorem ref_assign_of (env : Env) {tys : Tys} {bd : Body} {s : State} {f : Frame}
    {c i : Cells} (r : LocalId) (rv : Rvalue) (hcl : c.has r = true) (hsz : r < i.size)
    (hu : upvarL bd r = false)
    (hrv : Safe (evalRvalue env rv) s fun v s' =>
      RefAt tys bd s' f r v ∧ FrameInv tys bd s' f c (i.run rv.initOps) ∧ Foot f O s s') :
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
  refine safe_bind _ _ s _ _ hrv ?_
  rintro v s' ⟨hv, hinv', hfoot⟩
  obtain ⟨a, ha⟩ := hinv'.cell r hcl
  obtain ⟨-, old, ho, hflat⟩ := hinv'.live r a ha
  unfold Safe
  simp only [run_bind, evalPlace, deepFuel_succ,
    run_evalPlace_local s' f r a 99999 hinv'.top (plain_of_inv hinv' ha),
    run_load s' a old ho,
    run_dropVal_flat old s' (hflat.flat (by obtain ⟨k, hk⟩ := hv.kind; exact vecOf_of_ref hk)
      (by obtain ⟨k, hk⟩ := hv.kind; exact ownOf_of_ref hk)
      (by obtain ⟨k, hk⟩ := hv.kind; exact fnOf_of_ref hk)
      (by obtain ⟨k, hk⟩ := hv.kind; exact tskOf_of_ref hk)),
    run_store_cell s' a old v ho]
  exact ⟨ref_store_inv hinv' r a ha v hv (by rw [size_run]; exact hsz),
    foot_trans hfoot (foot_storeCell f s' r a v ha (hinv'.notLent hu))⟩

/-- An assignment of an rvalue of `refRvOk` to a whole reference local with a cell. -/
theorem ref_assign_step (env : Env) {tys : Tys} {bd : Body} {s : State} {f : Frame}
    {c i : Cells} (hinv : FrameInv tys bd s f c i) (r : LocalId) (rv : Rvalue)
    (hcl : c.has r = true) (hsz : r < i.size) (hu : upvarL bd r = false)
    (h : refRvOk tys bd i r rv = true) :
    Safe (execStmt env bd (.Assign ⟨r, #[]⟩ rv)) s fun _ s' =>
      FrameInv tys bd s' f c (i.run (StmtKind.initOps (.Assign ⟨r, #[]⟩ rv))) ∧
        Foot f O s s' :=
  ref_assign_of env r rv hcl hsz hu (ref_rv_step (O := O) env hinv r rv h)

end Weft.Safety
