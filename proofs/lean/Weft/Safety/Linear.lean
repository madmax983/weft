/-
Linear structs in the sequential fragment (Track M, stage M8 part 1).

A struct of a linear type has the shape `VTy.lin a ks`; its value has a linear id
(`Val.strct a vs (some n)`). The machine makes the id when it makes the value: it adds
an entry to the table `lins`. A linear local is an owning local (`ownOf`) whose shape is
a linear struct with data fields (`linOf`). Its values are data (`Flat`), so the cell
and buffer facts of the frame invariant do not change; a copy of it is not in the
fragment (its shape is not flat).

`linRv_safe`: a literal `T { ops }` of a linear struct type gives a value of its shape,
and the state changes only in `lins`. `storeOwn_inv`: a store of data of the shape of an
owning local keeps the frame invariant. `lin_assign_step`: the assignment of a literal
to a linear local.
-/
import Weft.Safety.EnvRead

namespace Weft.Safety

open Weft.Sem Weft.IR

variable {O : Addr → Prop}

/-- A type with the shape of a linear struct is a definition of the table with a linear
record. -/
theorem vtyOf_lin {tys : Tys} {n : Nat} {t : TyId} {a : AdtId} {ks : List VTy}
    (h : vtyOf tys n (.mk t []) = some (.lin a ks)) :
    ∃ args d, tys.tys[t]? = some (.Adt a args) ∧ tys.adts[a]? = some d ∧ d.linear = true := by
  cases n with
  | zero => cases h
  | succ n =>
    unfold vtyOf STy.unfold at h
    cases ht : tys.tys[t]? with
    | none => simp [ht] at h
    | some ty =>
      cases ty with
      | Adt a0 args =>
        simp only [ht] at h
        cases hd : tys.adts[a0]? with
        | none => simp [hd] at h
        | some d =>
          cases hl : d.linear with
          | false =>
            simp only [hd, hl, Bool.false_eq_true, ↓reduceIte] at h
            split at h
            · split at h
              · cases h
              · simp [Option.map_eq_some_iff] at h
            · simp [Option.map_eq_some_iff] at h
            · split at h
              · generalize List.map (fun x => STy.mk x []) args.toList = L at h
                rcases L with _ | ⟨e, _ | _⟩ <;> simp [Option.map_eq_some_iff] at h
              · split at h
                · cases h
                · split at h <;> (try split at h) <;> (try split at h) <;> (try split at h) <;>
                    (try split at h) <;> (try split at h) <;> simp_all [Option.map_eq_some_iff]
          | true =>
            simp only [hd, hl, ↓reduceIte] at h
            split at h
            · split at h
              · cases h
              · simp only [Option.map_eq_some_iff, VTy.lin.injEq] at h
                obtain ⟨_, _, rfl, _⟩ := h
                exact ⟨args, d, rfl, hd, hl⟩
            · simp at h
            · split at h
              · generalize List.map (fun x => STy.mk x []) args.toList = L at h
                rcases L with _ | ⟨e, _ | _⟩ <;> simp [Option.map_eq_some_iff] at h
              · simp at h
      | Param i => simp [ht] at h
      | Iter _ => simp only [ht] at h; split at h <;> cases h
      | _ => simp [ht, Option.map_eq_some_iff] at h

/-- The shape of a literal of a linear struct (M8): `T { ops }` with operands of the
shapes of the fields. -/
def linRvKind (tys : Tys) (bd : Body) (i : Cells) : Rvalue → Option VTy
  | .Aggregate (.Struct t) ops =>
    match vtyOf tys 16 (.mk t []) with
    | some (.lin a ks) =>
      if (tys.adts[a]?.bind (·.on_abort)).isSome then
        if ops.toList.mapM (opKind tys bd i) = some ks then some (.lin a ks) else none
      else none
    | _ => none
  | _ => none

/-- A literal of a linear struct gives a value of its shape; the state changes only in
the linear table, which gets one entry. -/
theorem linRv_safe (env : Env) {tys : Tys} {bd : Body} {s : State} {f : Frame} {c i : Cells}
    (htys : env.tys = tys) (hinv : FrameInv tys bd s f c i) (rv : Rvalue) (k : VTy)
    (h : linRvKind tys bd i rv = some k) :
    Safe (evalRvalue env rv) s fun v s' =>
      s' = { s with lins := s.lins.push (.live, true) } ∧ ValOk k v ∧
        linIdOf v = some s.lins.size := by
  cases rv <;> try (simp [linRvKind] at h; done)
  rename_i ak ops
  cases ak <;> try (simp [linRvKind] at h; done)
  rename_i t
  simp only [linRvKind] at h
  split at h
  · rename_i a ks heq
    split at h
    · rename_i hoa
      split at h
      · rename_i hks
        cases h
        obtain ⟨args, d, ht, hd, hl⟩ := vtyOf_lin heq
        rw [hd] at hoa
        have hoa' : d.on_abort.isSome = true := by simpa using hoa
        subst htys
        simp only [evalRvalue]
        refine safe_bind _ _ s _ _ (opKinds_safe hinv _ ks hks) ?_
        rintro vs s1 ⟨hs1, hvs⟩
        subst hs1
        unfold Safe
        simp only [run_bind, adtOf, ht, hd, hl, ↓reduceIte, run_get, run_modify, run_pure, hoa']
        exact ⟨trivial, ⟨rfl, hvs⟩, rfl⟩
      · cases h
    · cases h
  · cases h

theorem mapM_opKind_some {tys : Tys} {bd : Body} {i : Cells} :
    ∀ (os : List Operand) (ks : List VTy), os.mapM (opKind tys bd i) = some ks →
      ∀ o ∈ os, ∃ k, opKind tys bd i o = some k
  | [], _, _, _, ho => by cases ho
  | o :: os, ks, h, x, hx => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at h
    obtain ⟨k, hk, ks', hks', -⟩ := h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨k, hk⟩
    · exact mapM_opKind_some os ks' hks' x hx

/-- The operands of a literal of `linRvKind` move no local. -/
theorem usesOnly_linRv {tys : Tys} {bd : Body} {i : Cells} {rv : Rvalue} {k : VTy}
    (h : linRvKind tys bd i rv = some k) : UsesOnly rv.initOps := by
  cases rv <;> try (simp [linRvKind] at h; done)
  rename_i ak ops
  cases ak <;> try (simp [linRvKind] at h; done)
  simp only [linRvKind] at h
  split at h
  · rename_i a ks _
    split at h
    · split at h
      · rename_i hks
        show UsesOnly (ops.toList.flatMap Operand.initOps)
        intro op hop
        obtain ⟨o, ho, hop⟩ := List.mem_flatMap.mp hop
        obtain ⟨k', hk'⟩ := mapM_opKind_some _ ks hks o ho
        exact usesOnly_opInit o k' hk' op hop
      · cases h
    · cases h
  · cases h

/-- A change of the linear table keeps the frame invariant. -/
theorem inv_lins {tys : Tys} {bd : Body} {s : State} {f : Frame} {c i : Cells}
    (hinv : FrameInv tys bd s f c i) (e : Array (LinSt × Bool)) (hz : LinsUp s { s with lins := e })
    (hkeep : ∀ (l : LocalId) (a : Addr) (v : Val), i.has l = true →
      (ownOf tys bd l).isSome = true → f.cells[l]? = some (some a) →
      s.heap[a]? = some (some v) → LinLive s v → LinLive { s with lins := e } v) :
    FrameInv tys bd { s with lins := e } f c i :=
  ⟨hinv.top, hinv.noEnv, hinv.live, hinv.distinct, hinv.cell, hinv.init, hinv.refs, hinv.ksz,
    hinv.fsz, hinv.csz, own_eq hinv.own rfl rfl rfl rfl hz, hinv.vecs, hinv.vrefs,
    fun l k hl ho => by
      obtain ⟨a, v, ha, hv, hvk, hlv⟩ := hinv.owns l k hl ho
      exact ⟨a, v, ha, hv, hvk, hkeep l a v hl (by rw [ho]; rfl) ha hv hlv⟩, hinv.fns, hinv.konts, hinv.scps, hinv.tsks.cast rfl rfl, hinv.lent, hinv.flatv, hinv.itrs, hinv.srefs, hinv.kmall⟩

/-- A push to the linear table keeps each live record. -/
theorem lins_push_keep (t : Array (LinSt × Bool)) (x : LinSt × Bool) (n : Nat) (oa : LinSt × Bool)
    (h : t[n]? = some oa) : (t.push x)[n]? = some oa := by
  rw [Array.getElem?_push]; simp [Nat.ne_of_lt (lt_of_getElem? h), h]

/-- A store of data to the cell of an owning local keeps the good references. -/
theorem refs_storeOwn {tys : Tys} {bd : Body} {s : State} {f : Frame} {c i : Cells}
    {l : LocalId} {a : Addr} {k : VTy} {new : Val} (hinv : FrameInv tys bd s f c i)
    (ha : f.cells[l]? = some (some a)) (hk : ownOf tys bd l = some k)
    (hasz : a < s.heap.size) (hsz : l < i.size) (hit : itrFree tys bd i l = true) :
    ∀ r, (i.run (setOps l)).has r = true → (refKindOf tys bd r).isSome = true →
      ∃ (b : Addr) (v : Val), f.cells[r]? = some (some b) ∧
        (storeCell s a new).heap[b]? = some (some v) ∧ RefAt tys bd (storeCell s a new) f r v := by
  intro r hr hrk
  have hne : l ≠ r := by
    intro e; subst e; rw [refKindOf_of_own hk] at hrk; cases hrk
  rw [has_setOps i l r hsz] at hr
  simp only [hne, ↓reduceIte] at hr
  obtain ⟨b, v, hb, hv, hra⟩ := hinv.refs r hr hrk
  have hab : a ≠ b := fun hh => hne (hinv.distinct l r a ha (hh ▸ hb))
  refine ⟨b, v, hb, by rw [heap_storeCell s a b new hasz]; simp [hab, hv], refAt_heap hra (.of_eq rfl) ?_ ?_ ?_⟩
  · intro b' _ _ hb' _
    have : a ≠ b' := fun hh => hb' l (hh ▸ ha)
    refine keeps_of_eq ?_; rw [heap_storeCell s a b' new hasz]; simp [this]
  · intro x _ a' k' w hxa hxk hw hwk
    rw [heap_storeCell s a a' new hasz]
    by_cases he : a = a'
    · subst he
      have : x = l := hinv.distinct x l a hxa ha
      subst this
      rw [kindOf_of_own hk] at hxk; cases hxk
    · simp only [he, ↓reduceIte]; exact ⟨w, hw, hwk⟩
  · intro hre b' hl _
    exact bufKeep_storeCell hinv.own (isCell_top hinv.top ha) (hl.isCell hinv.top)
      (hl.ne_itr ha (fun x y h1 h2 => hinv.distinct x l y h1 h2) hit hr hre)

/-- A value of an owning shape is not a continuation. -/
theorem kontV_of_own {tys : Tys} {bd : Body} {l : LocalId} {k : VTy} {s : State} {r : Val}
    (hk : ownOf tys bd l = some k) (hr : ValOk k r) : KontV s r := by
  intro n e; subst e
  have := (ownOf_spec hk).1
  cases k <;> simp [ValOk] at hr
  simp [VTy.isAgg] at this

/-- A value of an owning shape is not `.kont n` (U5g.3). -/
theorem noKont_of_own {tys : Tys} {bd : Body} {l : LocalId} {k : VTy} {r : Val}
    (hk : ownOf tys bd l = some k) (hr : ValOk k r) (n : Nat) : r ≠ .kont n := by
  intro e; subst e
  have := (ownOf_spec hk).1
  cases k <;> simp [ValOk] at hr
  simp [VTy.isAgg] at this

/-- A store of data of the shape of an owning local to its cell keeps the frame
invariant, and the local has a value after it. -/
theorem storeOwn_inv {tys : Tys} {bd : Body} {s : State} {f : Frame} {c i : Cells}
    (h : FrameInv tys bd s f c i) (l : LocalId) (a : Addr) (ha : f.cells[l]? = some (some a))
    (k : VTy) (hk : ownOf tys bd l = some k) (r : Val) (hr : ValOk k r) (hfl : Flat r)
    (hsz : l < i.size) (hit : itrFree tys bd i l = true) (hl : LinOk s a r) (hlr : LinLive s r) :
    FrameInv tys bd (storeCell s a r) f c (i.run (setOps l)) := by
  have hasz : a < s.heap.size := addr_lt h ha
  refine ⟨topIs_storeCell s f a r h.top, h.noEnv, ?_, h.distinct, h.cell, ?_,
    refs_storeOwn h ha hk hasz hsz hit, by simpa [storeCell] using h.ksz,
    by rw [size_run]; exact h.fsz, by rw [size_run]; exact h.csz,
    own_store_flat h.own (isCell_top h.top ha) hasz hfl hl (kontV_of_own hk hr),
    vecs_storeCell h ha hasz (.inl (vecOf_of_own hk)) (fun l' hl' hne => by
      rw [has_setOps i l l' hsz] at hl'; simpa [Ne.symm hne] using hl'),
    vrefs_storeCell h ha hasz (.inl (vrefOf_of_own hk)) (fun l' hl' hne => by
      rw [has_setOps i l l' hsz] at hl'; simpa [Ne.symm hne] using hl')
      (fun _ _ _ _ _ _ hp he _ => heavyPart_own hk hr hp he), ?_, ?_,
    kontsAt_storeCell h ha hasz (.inl (kontOf_of_own hk)) (fun l' hl' hne => by
      rw [has_setOps i l l' hsz] at hl'; simpa [Ne.symm hne] using hl'),
    scpsAt_storeCell h ha hasz (.inl (scpOf_of_own hk)) (fun l' hl' hne => by
      rw [has_setOps i l l' hsz] at hl'; simpa [Ne.symm hne] using hl'),
    tsksAt_storeCell h ha hasz (.inl (tskOf_of_own hk)) (fun l' hl' hne => by
      rw [has_setOps i l l' hsz] at hl'; simpa [Ne.symm hne] using hl') hfl.notTask
      (.inl (tskOf_of_own hk)), h.lent,
    flatv_storeCell h ha hasz (fun k' hk' _ => by rw [kindOf_of_own hk] at hk'; cases hk'),
    itrs_set h ha hasz hsz (itrOf_of_own hk) fun r hr hv hm => (itrFree_spec hit r hr hv hm).elim,
    srefs_set h ha hasz hsz (srefOf_of_own hk),
    kmall_storeCell h.kmall hasz ha h.distinct fun n e => absurd e (noKont_of_own hk hr n)⟩
  · intro l' a' ha'
    obtain ⟨hk', v', hv', hf'⟩ := h.live l' a' ha'
    refine ⟨hk', ?_⟩
    rw [heap_storeCell s a a' r hasz]
    by_cases he : a = a'
    · subst he; have e := h.distinct l l' a ha ha'; subst e; exact ⟨r, by simp, .inr (.inr (.inl ⟨k, hk, hr⟩))⟩
    · simp only [he, ↓reduceIte]; exact ⟨v', hv', hf'⟩
  · intro l' hl' hn hvn hvr ho hf hkt hsct htkt hitr hsr
    rw [has_setOps i l l' hsz] at hl'
    by_cases he : l = l'
    · subst he; rw [hk] at ho; cases ho
    · simp only [he, ↓reduceIte] at hl'
      obtain ⟨a', v', k', ha', hv', hk', hvk⟩ := h.init l' hl' hn hvn hvr ho hf hkt hsct htkt hitr hsr
      refine ⟨a', v', k', ha', ?_, hk', hvk⟩
      rw [heap_storeCell s a a' r hasz]
      have : a ≠ a' := fun hh => he (h.distinct l l' a ha (hh ▸ ha'))
      simp only [this, ↓reduceIte]; exact hv'
  · intro l' kO hl' ho
    rw [has_setOps i l l' hsz] at hl'
    by_cases he : l = l'
    · subst he
      rw [hk] at ho; cases ho
      exact ⟨a, r, ha, by simp [heap_storeCell s a a r hasz], hr, linLive_of_eq rfl hlr⟩
    · simp only [he, ↓reduceIte] at hl'
      obtain ⟨a', v', ha', hv', hvk, hlv⟩ := h.owns l' kO hl' ho
      refine ⟨a', v', ha', ?_, hvk, linLive_of_eq rfl hlv⟩
      rw [heap_storeCell s a a' r hasz]
      have : a ≠ a' := fun hh => he (h.distinct l l' a ha (hh ▸ ha'))
      simp only [this, ↓reduceIte]; exact hv'
  · intro l' hl' ho
    rw [has_setOps i l l' hsz] at hl'
    by_cases he : l = l'
    · subst he; rw [fnOf_of_own hk] at ho; cases ho
    · simp only [he, ↓reduceIte] at hl'
      obtain ⟨a', v', ha', hv', hvk, hko⟩ := h.fns l' hl' ho
      refine ⟨a', v', ha', ?_, hvk, hko.mono (fun _ x _ _ _ _ hx hxb =>
        ⟨hxb, has_setOps_mono hsz hx⟩) fun _ _ _ hC => hC.storeCell h ha hasz
          (fun x hx hne => by rw [has_setOps i l x hsz] at hx; simpa [Ne.symm hne] using hx)
          (fun hv => by rw [vecOf_of_own hk] at hv; cases hv)⟩
      rw [heap_storeCell s a a' r hasz]
      have : a ≠ a' := fun hh => he (h.distinct l l' a ha (hh ▸ ha'))
      simp only [this, ↓reduceIte]; exact hv'

/-- The assignment of a literal of a linear struct to a linear local of its shape: no
UB, the frame invariant with the init ops of the statement, and a footprint in the
frame. -/
theorem lin_assign_step (env : Env) {tys : Tys} {bd : Body} {s : State} {f : Frame}
    {c i : Cells} (htys : env.tys = tys) (hinv : FrameInv tys bd s f c i) (l : LocalId)
    (rv : Rvalue) (k : VTy) (hcl : c.has l = true) (hsz : l < i.size) (hu : upvarL bd l = false)
    (hk : linOf tys bd l = some k) (hrv : linRvKind tys bd i rv = some k)
    (hit : itrFree tys bd i l = true) :
    Safe (execStmt env bd (.Assign ⟨l, #[]⟩ rv)) s fun _ s' =>
      FrameInv tys bd s' f c (i.run (StmtKind.initOps (.Assign ⟨l, #[]⟩ rv))) ∧
        Foot f O s s' := by
  have hops : StmtKind.initOps (.Assign ⟨l, #[]⟩ rv) = rv.initOps ++ setOps l := by
    simp [StmtKind.initOps, Place.writeOps]
  have hrun : i.run (rv.initOps ++ setOps l) = (i.run rv.initOps).run (setOps l) := by
    simp only [Cells.run, List.foldl_append]
  have hi1 : i.run rv.initOps = i := run_usesOnly i _ (usesOnly_linRv hrv)
  rw [hops, hrun, hi1]
  obtain ⟨ho, -⟩ := linOf_own hk
  have e : StateT.run (ExceptT.run (execStmt env bd (.Assign ⟨l, #[]⟩ rv))) s =
      StateT.run (ExceptT.run (evalRvalue env rv >>= fun v =>
        evalPlace ⟨l, #[]⟩ >>= fun p => load p >>= fun old => dropVal old >>= fun _ =>
          store p v)) s := rfl
  refine (safe_congr _ _ s _ e).mpr ?_
  refine safe_bind _ _ s _ _ (linRv_safe env htys hinv rv k hrv) ?_
  rintro v s1 ⟨rfl, hv, hid⟩
  have hinv1 := inv_lins hinv (s.lins.push (.live, true)) (linsUp_push s _)
    fun _ _ _ _ _ _ _ h n hn => by
      obtain ⟨oa', h'⟩ := h n hn
      exact ⟨oa', lins_push_keep _ _ n _ h'⟩
  obtain ⟨a, ha⟩ := hinv1.cell l hcl
  obtain ⟨-, old, hold, hcv⟩ := hinv1.live l a ha
  have hfo : Flat old := hcv.flat' hk
  unfold Safe
  simp only [run_bind, evalPlace, deepFuel_succ,
    run_evalPlace_local { s with lins := s.lins.push (.live, true) } f l a 99999 hinv1.top
      (plain_of_inv hinv1 ha),
    run_load { s with lins := s.lins.push (.live, true) } a old hold,
    run_dropVal_flat old { s with lins := s.lins.push (.live, true) } hfo,
    run_store_cell { s with lins := s.lins.push (.live, true) } a old v hold]
  -- The id of the literal is new: no cell holds it.
  have hl : LinOk { s with lins := s.lins.push (.live, true) } a v := by
    intro n hn
    rw [hid] at hn; cases hn
    refine ⟨by simp, fun b hb _ hbn => ?_, ⟨.live, by simp⟩⟩
    exact Nat.lt_irrefl _ (hinv.own.lid b _ hb hbn)
  have hlr : LinLive { s with lins := s.lins.push (.live, true) } v := by
    intro n hn
    rw [hid] at hn; cases hn
    exact ⟨true, by simp⟩
  refine ⟨storeOwn_inv hinv1 l a ha k ho v hv (flat_of_linOf hk hv) hsz hit hl hlr, ?_⟩
  exact foot_trans (s2 := { s with lins := s.lins.push (.live, true) }) ⟨Nat.le_refl _, fun _ _ _ _ => ⟨keeps_of_eq rfl, rfl, rfl⟩, rfl,
      calm_same rfl rfl, fun n oa h => .inl (lins_push_keep _ _ n oa h)⟩
    (foot_storeCell f _ l a v ha)

/-- The check of an assignment of a literal of a linear struct to a linear local of its
shape. -/
def linAssignOk (tys : Tys) (bd : Body) (i : Cells) (l : LocalId) (rv : Rvalue) : Bool :=
  match linOf tys bd l, linRvKind tys bd i rv with
  | some k, some k' => k == k' && itrFree tys bd i l
  | _, _ => false

theorem lin_assign_any (env : Env) {tys : Tys} {bd : Body} {s : State} {f : Frame}
    {c i : Cells} (htys : env.tys = tys) (hinv : FrameInv tys bd s f c i) (l : LocalId)
    (rv : Rvalue) (hcl : c.has l = true) (hsz : l < i.size) (hu : upvarL bd l = false)
    (h : linAssignOk tys bd i l rv = true) :
    Safe (execStmt env bd (.Assign ⟨l, #[]⟩ rv)) s fun _ s' =>
      FrameInv tys bd s' f c (i.run (StmtKind.initOps (.Assign ⟨l, #[]⟩ rv))) ∧
        Foot f O s s' := by
  unfold linAssignOk at h
  split at h
  · rename_i k k' hk hk'
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨e, hit⟩ := h
    subst e
    exact lin_assign_step env htys hinv l rv k hcl hsz hu hk hk' hit
  · cases h

/-! ### `Consume` of a linear local (M8 part 1, step 2)

`Consume l` ends the linear value in `l`: the machine sets the record of its id to
consumed. The value stays in the cell, but the local leaves the init state (the
statement kills it, `StmtKind.initOps`). The record was live (`FrameInv.owns`), so
there is no linear fault. No other cell holds the id (`OwnInv.luniq`), so the other
owning locals and the frames below keep live ids. -/

/-- The kill of a linear local keeps the frame invariant: no closure keeps it (it has no
field shape). -/
theorem kill_lin_inv {tys : Tys} {bd : Body} {s : State} {f : Frame} {c i : Cells}
    (hinv : FrameInv tys bd s f c i) (l : LocalId) {k : VTy} (hk : linOf tys bd l = some k)
    (hisz : l < i.size) : FrameInv tys bd s f c (i.run [.kill l]) := by
  have hsub : ∀ y, (i.run [.kill l]).has y = true → i.has y = true := fun y hy => by
    rw [has_kill i l y hisz] at hy
    split at hy
    · cases hy
    · exact hy
  refine ⟨hinv.top, hinv.noEnv, hinv.live, hinv.distinct, hinv.cell,
    fun l' hl' => hinv.init l' (hsub l' hl'), fun r hr => hinv.refs r (hsub r hr), hinv.ksz,
    by rw [size_run]; exact hinv.fsz, by rw [size_run]; exact hinv.csz, hinv.own,
    fun l' hl' => hinv.vecs l' (hsub l' hl'), fun r hr hv => ?_,
    fun l' k' hl' ho => hinv.owns l' k' (hsub l' hl') ho, fun l' hl' ho => ?_,
    fun l' hl' hk => hinv.konts l' (hsub l' hl') hk, fun l' hl' hk => hinv.scps l' (hsub l' hl') hk,
    ⟨fun l' hl' hk => hinv.tsks.1 l' (hsub l' hl') hk, hinv.tsks.2, hinv.tsks.3, hinv.tsks.4⟩, hinv.lent,
    hinv.flatv, fun r hr => hinv.itrs r (hsub r hr), fun r e hr => hinv.srefs r e (hsub r hr), hinv.kmall⟩
  · obtain ⟨a, v, ha, hv', hra⟩ := hinv.vrefs r (hsub r hr) hv
    exact ⟨a, v, ha, hv', hra.imp (fun h => h.mono hsub) id⟩
  · obtain ⟨a, v, ha, hv, hfv, hko⟩ := hinv.fns l' (hsub l' hl') ho
    refine ⟨a, v, ha, hv, hfv, hko.mono (fun _ x _ _ _ hkx hx hxa => ⟨hxa, ?_⟩)
      fun _ _ _ hC => hC.keep (fun hcf => ⟨keeps_refl _ _, hcf⟩)
        (fun x _ _ => ⟨rfl, fun _ _ hxi hold => hold (hsub x hxi)⟩) (.of_eq rfl)
        (fun _ _ hb => .inl hb) (fun _ _ _ _ => keeps_refl _ _)⟩
    have hxl : x ≠ l := by
      intro e; subst e
      obtain ⟨e, he⟩ := hkx
      exact notFits_of_own (linOf_own hk).1 e he
    rw [has_kill i l x hisz]; simp [Ne.symm hxl, hx]

/-- `Consume` of a whole linear local with a value: no UB, the local leaves the init
state, and the step has the footprint of the frame. -/
theorem consume_step (env : Env) {tys : Tys} {bd : Body} {s : State} {f : Frame}
    {c i : Cells} (hinv : FrameInv tys bd s f c i) (l : LocalId) (hi : i.has l = true)
    (hisz : l < i.size) {k : VTy} (hk : linOf tys bd l = some k) (hu : upvarL bd l = false) :
    Safe (execStmt env bd (.Consume ⟨l, #[]⟩)) s fun _ s' =>
      FrameInv tys bd s' f c (i.run [.kill l]) ∧ Foot f O s s' := by
  obtain ⟨a, v, ha, hv, hvk, hlv⟩ := hinv.owns l k hi (linOf_own hk).1
  obtain ⟨a0, ks, rfl, -⟩ := (linOf_own hk).2
  cases v with
  | strct a' vs id =>
    cases id with
    | none =>
      -- The argument of an `on abort` function has no id (U5f): `Consume` does nothing.
      unfold Safe
      simp only [execStmt, run_bind, evalPlace, deepFuel_succ,
        run_evalPlace_local s f l a 99999 hinv.top (plain_of_inv hinv ha), run_load s a _ hv,
        run_pure]
      exact ⟨kill_lin_inv hinv l hk hisz, foot_refl f s⟩
    | some n =>
    obtain ⟨oa, hn⟩ := hlv n rfl
    have hca : IsCell s a := isCell_top hinv.top ha
    have hcan : cellId s.heap a = some n := by rw [cellId_some hv]; rfl
    unfold Safe
    simp only [execStmt, run_bind, evalPlace, deepFuel_succ,
      run_evalPlace_local s f l a 99999 hinv.top (plain_of_inv hinv ha), run_load s a _ hv, run_get,
      hn, run_modify]
    -- A live id other than `n` stays live.
    have hkeep : ∀ m (e : LinSt × Bool), m ≠ n → s.lins[m]? = some e →
        (s.lins.set! n (LinSt.consumed, oa))[m]? = some e := by
      intro m oa' hne h
      simp only [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
      simp [Ne.symm hne, h]
    refine ⟨inv_lins (kill_lin_inv hinv l hk hisz) _ (linsUp_set s n _ oa _ hn) ?_,
      ⟨Nat.le_refl _, fun _ _ _ _ => ⟨keeps_refl _ _, rfl, rfl⟩, rfl, calm_same rfl rfl, ?_⟩⟩
    · intro l' a' v' hl' _ ha' hv' hlv' m hm
      obtain ⟨oa', h⟩ := hlv' m hm
      have hl'l : l' ≠ l := fun e => by
        subst e; rw [has_kill i l' l' hisz] at hl'; simp at hl'
      have hne : m ≠ n := by
        intro e; subst e
        have haa := hinv.own.luniq a' a m (isCell_top hinv.top ha')
          hca (by rw [cellId_some hv']; exact hm) hcan
        subst haa
        exact hl'l (hinv.distinct l' l a' ha' ha)
      exact ⟨oa', hkeep m _ hne h⟩
    · intro m oa' h
      by_cases hne : m = n
      · subst hne
        refine .inr fun w hw l' b hb _ hnf _ hbn => ?_
        have hcb : IsCell s b := by
          obtain ⟨fs, hfs⟩ := hinv.top
          rw [hfs] at hw
          rcases List.mem_append.mp hw with hw | hw
          · exact .inl ⟨w, by rw [hfs]; exact List.mem_cons_of_mem _ hw, l', hb⟩
          · exact .inr ⟨w, hw, l', hb⟩
        have := hinv.own.luniq b a m hcb hca hbn hcan
        subst this
        exact hnf l (hinv.notLent hu) ha
      · exact .inl (hkeep m oa' hne h)
  | _ => exact hvk.elim

end Weft.Safety
