/-
The frame of a clause (Track M, stage M9 step B.2).

A `perform` pushes a frame of the clause body on top of a `clause` mark. The frame gets
the arguments of the operation in its parameters and the continuation in its
continuation local (`mkFrame` with `kontVal`).
-/
import Weft.Safety.Handle

namespace Weft.Safety

open Weft.Sem Weft.IR

/-- Body `cb` with no continuation local. -/
def noKont (cb : Body) : Body := { cb with kont := none }

/-- The conditions on a clause body (M9 step B.2): parameters only, no capability local,
one continuation local `kl` of the continuation shape, plain locals, and no foreign local. -/
structure ClauseOk (env : Env) (tys : Tys) (b : BodyId) (cb : Body) (kl : LocalId) : Prop where
  body : env.prog.bodies[b]? = some cb
  par : ∀ l ∈ cb.params.toList, ∃ n, (cb.locals[l]?.map (·.kind)) = some (.Param n)
  caps : cb.caps = #[]
  kont : ∃ t : Bool, cb.kont = some (kl, t)
  plain : ∀ l < cb.locals.size, plainKind (cb.locals[l]?.map (·.kind)) = true
  foreign : ∀ l, cb.foreign l = false
  ret : cb.ret < cb.locals.size
  klLt : kl < cb.locals.size
  kind : kontOf tys cb kl = true
  reg : NoRegion env b
  entry : ∀ blk, cb.blocks[cb.entry]? = some blk → blk.cleanup = false
  envz : envSizeB tys cb = 0
  kret : kl ≠ cb.ret
  kpar : kl ∉ cb.params.toList
  free : freeOf (targets tys (noKont cb)) (entryI (noKont cb)) kl = true
  capf : capFree tys (noKont cb) (entryI (noKont cb)) kl = true

/-- `mkFrame` of a clause body: the parameters get the arguments, then the result local
and the continuation local get new cells. -/
theorem run_mkFrameKont (env : Env) (b : BodyId) (cb : Body) (args : List Val) (henv : HEnv)
    (kv : Val) (s : State) (hb : env.prog.bodies[b]? = some cb)
    (hlen : (parsOf cb).length = args.length) (hcaps : cb.caps = #[]) (kl : LocalId) (t : Bool)
    (hkont : cb.kont = some (kl, t))
    (hloc : ∀ l < cb.locals.size, plainKind (cb.locals[l]?.map (·.kind)) = true)
    (hret : cb.ret < cb.locals.size) (hkl : kl < cb.locals.size) (hreg : NoRegion env b) :
    StateT.run (ExceptT.run (mkFrame env b args henv (binds := []) (kontVal := some kv))) s =
      (.ok { body := b, block := cb.entry, stmt := 0,
             cells := ((argCells cb args s).1.set! cb.ret
               (some (argCells cb args s).2.heap.size)).set! kl
               (some ((argCells cb args s).2.heap.size + 1)),
             views := envViews cb #[], henv := henv },
       allocState (allocState (argCells cb args s).2 .moved) kv) := by
  unfold mkFrame
  simp only [run_bind, body, hb, run_pure]
  split
  · rename_i h; rw [bne_iff_ne] at h; exact absurd hlen h
  rw [run_bind, run_forIn_st _ _ _ (fun x p => argStep x p) (fun a b s => by
    unfold argStep; split <;> rfl)]
  dsimp only
  rw [foldl_argStep_size, Array.size_replicate]
  simp only [hret, ↓reduceIte]
  simp only [run_bind, run_alloc, hcaps, hkont]
  have he : ∀ (a : Array (Option Addr)) (s' : State), StateT.run (ExceptT.run (forIn (#[] : Array (EffectId × LocalId)) a
      (fun x (__s : Array (Option Addr)) => (do
        ub "a body with a capability local gets no capability"
        pure (ForInStep.yield __s) : M (ForInStep (Array (Option Addr))))))) s' = (.ok a, s') := fun _ _ => rfl
  rw [he]
  dsimp only
  simp only [Array.size_set!, foldl_argStep_size, Array.size_replicate, hkl, ↓reduceIte, run_bind,
    run_alloc]
  rw [run_forIn_st_mem' _ _ _ (envStep cb #[])]
  · rw [foldl_envStep]
    have hc : List.filterMap (fun r => if (r.body == b) = true then Option.map (fun x => (x, r.value)) r.env_local
        else none) env.prog.regions.toList = [] := by
      rw [List.filterMap_eq_nil_iff]
      intro r hr
      simp [hreg r hr]
    simp only [hc, argCells, lentOf_nil]
    have hsz : ∀ (t : State), (allocState t Val.moved).heap.size = t.heap.size + 1 := by
      intro t; simp [allocState]
    simp only [hsz]
    rfl
  · intro l hl bs st
    have := hloc l (List.mem_range.mp hl)
    unfold envStep isEnvL at *
    generalize Option.map (fun x => x.kind) cb.locals[l]? = ok at this ⊢
    rcases ok with _ | k
    · rfl
    · cases k <;> first | rfl | simp [plainKind] at this

/-- The type of a continuation local is not a reference and not a function. -/
theorem unfold_of_kont {tys : Tys} {bd : Body} {l : LocalId} (h : kontOf tys bd l = true) :
    ∃ d, bd.locals[l]? = some d ∧ (∀ t env, STy.unfold tys 64 (.mk d.ty []) ≠ some (.Ref t, env)) ∧
      (∀ x env, STy.unfold tys 64 (.mk d.ty []) ≠ some (.Fn x, env)) ∧
      vtyOf tys 16 (.mk d.ty []) = some .kont := by
  obtain ⟨d, hd, hv⟩ := kontOf_eq h
  refine ⟨d, hd, fun t env hu => ?_, fun x env hu => ?_, hv⟩
  · unfold vtyOf at hv; rw [hu] at hv; cases hv
  · unfold vtyOf at hv; rw [hu] at hv; cases hv

theorem kindOf_of_kont {tys : Tys} {bd : Body} {l : LocalId} (h : kontOf tys bd l = true) :
    kindOf tys bd l = none := by
  obtain ⟨d, hd, -, -, hv⟩ := unfold_of_kont h
  unfold kindOf; rw [hd]; simp only [hv]
  split
  · rename_i hf; simp [VTy.flat, VTy.noVec] at hf
  · rfl

theorem vecOf_of_kont {tys : Tys} {bd : Body} {l : LocalId} (h : kontOf tys bd l = true) :
    vecOf tys bd l = none := by
  obtain ⟨d, hd, -, -, hv⟩ := unfold_of_kont h
  unfold vecOf; rw [hd]; simp only [hv]

theorem ownOf_of_kont {tys : Tys} {bd : Body} {l : LocalId} (h : kontOf tys bd l = true) :
    ownOf tys bd l = none := by
  obtain ⟨d, hd, -, -, hv⟩ := unfold_of_kont h
  unfold ownOf; rw [hd]; simp only [hv]
  split
  · rename_i hf; simp [VTy.isAgg] at hf
  · rfl

theorem refKindOf_of_kont {tys : Tys} {bd : Body} {l : LocalId} (h : kontOf tys bd l = true) :
    refKindOf tys bd l = none := by
  obtain ⟨d, hd, hr, -, -⟩ := unfold_of_kont h
  unfold refKindOf; simp only [hd]
  all_goals (split <;> first | rfl | (rename_i hu; exact absurd hu (hr _ _)))

theorem vrefOf_of_kont {tys : Tys} {bd : Body} {l : LocalId} (h : kontOf tys bd l = true) :
    vrefOf tys bd l = none := by
  obtain ⟨d, hd, hr, -, -⟩ := unfold_of_kont h
  unfold vrefOf; simp only [hd]
  all_goals (split <;> first | rfl | (rename_i hu; exact absurd hu (hr _ _)))

theorem fnOf_of_kont {tys : Tys} {bd : Body} {l : LocalId} (h : kontOf tys bd l = true) :
    fnOf tys bd l = false := by
  obtain ⟨d, hd, -, hf, -⟩ := unfold_of_kont h
  unfold fnOf; simp only [hd]
  all_goals (split <;> first | rfl | (rename_i hu; exact absurd hu (hf _ _)))

theorem flat_kont (k : Nat) : Flat (.kont k) := by simp [Flat, Data]

theorem scpOf_of_kont {tys : Tys} {bd : Body} {l : LocalId} (h : kontOf tys bd l = true) :
    scpOf tys bd l = false := by
  obtain ⟨d, hd, hv⟩ := kontOf_eq h
  exact scpOf_false fun d' hd' hv' => by rw [hd] at hd'; cases hd'; rw [hv] at hv'; cases hv'

/-- A store of continuation `k` to the cell of a continuation local keeps the frame
invariant, and the local has a value after it. -/
theorem store_kont_inv {tys : Tys} {bd : Body} {s : State} {f : Frame} {c i : Cells}
    (h : FrameInv tys bd s f c i) (l : LocalId) (a : Addr) (ha : f.cells[l]? = some (some a))
    (hk : kontOf tys bd l = true) (k : Nat) (hlt : k < s.conts.size) (hsz : l < i.size) :
    FrameInv tys bd (storeCell s a (.kont k)) f c (i.run (setOps l)) := by
  have hasz : a < s.heap.size := addr_lt h ha
  have hi : ∀ l' : LocalId, (i.run (setOps l)).has l' = true → l' ≠ l → i.has l' = true :=
    fun l' hl' hne => by rw [has_setOps i l l' hsz] at hl'; simpa [Ne.symm hne] using hl'
  refine ⟨topIs_storeCell s f a _ h.top, h.noEnv, ?_, h.distinct, h.cell, ?_, ?_,
    by simpa [storeCell] using h.ksz, by rw [size_run]; exact h.fsz, by rw [size_run]; exact h.csz,
    own_store_flat h.own (isCell_top h.top ha) hasz (flat_kont k) (linOk_none rfl),
    vecs_storeCell h ha hasz (.inl (vecOf_of_kont hk)) hi,
    vrefs_storeCell h ha hasz (.inl (vrefOf_of_kont hk)) hi
      (fun _ _ _ _ _ _ hp => absurd hp (vecPath_none (vecOf_of_kont hk) (ownOf_of_kont hk))),
    owns_storeCell h ha hasz (.inl (ownOf_of_kont hk)) hi,
    fns_storeCell h ha hasz (.inl (fnOf_of_kont hk)) hi (fun _ hx => has_setOps_mono hsz hx)
      (fun hv => by rw [vecOf_of_kont hk] at hv; cases hv), ?_,
    scpsAt_storeCell h ha hasz (.inl (scpOf_of_kont hk)) hi,
    tsksAt_storeCell h ha hasz (.inl (tskOf_of_kont hk)) hi (fun _ e => by cases e)
      (.inl (tskOf_of_kont hk)), h.lent,
    flatv_storeCell h ha hasz fun k' hk' _ => by
      rw [kindOf_of_kont hk] at hk'; cases hk'⟩
  · intro l' a' ha'
    obtain ⟨hk', v', hv', hf'⟩ := h.live l' a' ha'
    refine ⟨hk', ?_⟩
    rw [heap_storeCell s a a' _ hasz]
    by_cases he : a = a'
    · subst he; exact ⟨_, by simp, .inl (noLin_kont k)⟩
    · simp only [he, ↓reduceIte]; exact ⟨v', hv', hf'⟩
  · intro l' hl' hn hvn hvr ho hf hkt hsct htkt
    by_cases he : l' = l
    · subst he; rw [hk] at hkt; cases hkt
    obtain ⟨a', v', k', ha', hv', hk', hvk⟩ := h.init l' (hi l' hl' he) hn hvn hvr ho hf hkt hsct htkt
    refine ⟨a', v', k', ha', ?_, hk', hvk⟩
    rw [heap_storeCell s a a' _ hasz]
    have : a ≠ a' := fun hh => he (h.distinct l' l a (hh ▸ ha') ha)
    simp only [this, ↓reduceIte]; exact hv'
  · intro r hr hrk
    have hne : r ≠ l := fun e => by subst e; rw [refKindOf_of_kont hk] at hrk; cases hrk
    obtain ⟨b, v, hb, hv, hra⟩ := h.refs r (hi r hr hne) hrk
    have hab : a ≠ b := fun hh => hne (h.distinct r l a (hh ▸ hb) ha)
    refine ⟨b, v, hb, by rw [heap_storeCell s a b _ hasz]; simp [hab, hv],
      refAt_heap hra (.of_eq rfl) ?_ ?_⟩
    · intro b' _ _ hb' _
      have : a ≠ b' := fun hh => hb' l (hh ▸ ha)
      refine keeps_of_eq ?_; rw [heap_storeCell s a b' _ hasz]; simp [this]
    · intro x _ a' k' w hxa hxk hw hwk
      rw [heap_storeCell s a a' _ hasz]
      by_cases he : a = a'
      · subst he
        have : x = l := h.distinct x l a hxa ha
        subst this
        rw [kindOf_of_kont hk] at hxk; cases hxk
      · simp only [he, ↓reduceIte]; exact ⟨w, hw, hwk⟩
  · intro l' hl' hv'
    by_cases he : l' = l
    · subst he
      exact ⟨a, k, ha, by rw [heap_storeCell s a a _ hasz]; simp, hlt⟩
    obtain ⟨a', k', ha', hb, hlt'⟩ := h.konts l' (hi l' hl' he) hv'
    refine ⟨a', k', ha', ?_, hlt'⟩
    rw [heap_storeCell s a a' _ hasz]
    have : a ≠ a' := fun hh => he (h.distinct l' l a (hh ▸ ha') ha)
    simp only [this, ↓reduceIte]; exact hb

/-- The frame invariant does not read the continuation local of the body. -/
theorem inv_noKont {tys : Tys} {cb : Body} {s : State} {f : Frame} {c i : Cells}
    (h : FrameInv tys (noKont cb) s f c i) : FrameInv tys cb s f c i :=
  ⟨h.top, h.noEnv, h.live, h.distinct, h.cell, h.init, h.refs, h.ksz, h.fsz, h.csz, h.own,
    h.vecs, h.vrefs, h.owns, h.fns, h.konts, h.scps, h.tsks.cast rfl rfl, h.lent, h.flatv⟩

/-- The clause body with no continuation local is a body of `EntryOk` in the environment
where it is body `b`. -/
theorem clause_entryOk {env : Env} {tys : Tys} {b : BodyId} {cb : Body} {kl : LocalId}
    (hok : ClauseOk env tys b cb kl) : EntryOk (envWith env b (noKont cb)) b (noKont cb) := by
  have hlt : b < env.prog.bodies.size := lt_of_getElem? hok.body
  refine ⟨?_, fun l hl => .inl (hok.par l hl), hok.caps, rfl, fun l hl => .inl (hok.plain l hl),
    isEnvL_plain (cb := noKont cb) hok.plain _, fun l h => ?_, hok.ret, ?_, hok.entry⟩
  · simp [envWith, Array.set!_eq_setIfInBounds, hlt]
  · have : cb.foreign l = true := h
    rw [hok.foreign l] at this; cases this
  · intro r hr; exact hok.reg r hr

/-- `argCells` does not read the frames. -/
theorem argCells_frames (cb : Body) (args : List Val) (s : State) (x : List SFrame) :
    argCells cb args { s with frames := x } =
      ((argCells cb args s).1, { (argCells cb args s).2 with frames := x }) := by
  have : ∀ (xs : List (LocalId × Val)) (a : Array (Option Addr)) (t : State),
      xs.foldl (fun p x => argStep x p) (a, { t with frames := x }) =
        ((xs.foldl (fun p x => argStep x p) (a, t)).1,
          { (xs.foldl (fun p x => argStep x p) (a, t)).2 with frames := x }) := by
    intro xs
    induction xs with
    | nil => intro a t; rfl
    | cons y ys ih =>
      intro a t
      simp only [List.foldl_cons]
      unfold argStep
      split
      · exact ih _ (allocState t y.2)
      · exact ih a t
  exact this _ _ _

theorem conts_argCells (cb : Body) (args : List Val) (s : State) :
    (argCells cb args s).2.conts = s.conts := by
  have : ∀ (xs : List (LocalId × Val)) (p : Array (Option Addr) × State),
      (xs.foldl (fun p x => argStep x p) p).2.conts = p.2.conts := by
    intro xs
    induction xs with
    | nil => intro p; rfl
    | cons x xs ih =>
      intro p
      simp only [List.foldl_cons]; rw [ih]
      unfold argStep; split <;> rfl
  exact this _ _

/-- The cells at the entry of a clause body: the cells of the analysis with the
continuation local. -/
def cEntryC (cb : Body) (kl : LocalId) : Cells := (entryC (noKont cb)).run [.live kl]

/-- The values at the entry of a clause body: the values of the analysis and the
continuation local. -/
def cEntryI (cb : Body) (kl : LocalId) : Cells :=
  ((entryI (noKont cb)).run [.kill kl]).run (setOps kl)

theorem withTop_same (s : State) (g : Frame) (fs : List SFrame) (dest : Place)
    (next : Option BlockId) (hfr : s.frames = .code g :: fs) (hp : g.pending = some ⟨dest, next⟩) :
    withTop s { g with pending := some ⟨dest, next⟩ } = s := by
  rw [← hp]
  unfold withTop
  rw [hfr]
  cases s; cases g
  simp_all

/-- The frame of a clause body `b` at its entry (`run_mkFrameKont`). -/
def cFrame (b : BodyId) (cb : Body) (henv : HEnv) (kl : LocalId)
    (P : Array (Option Addr) × State) : Frame :=
  { body := b, block := cb.entry, stmt := 0,
    cells := (P.1.set! cb.ret (some P.2.heap.size)).set! kl (some (P.2.heap.size + 1)),
    views := envViews cb #[], henv := henv }

/-- The state after the entry of a clause body `b` from state `s` with the frames
`g :: fs`: the clause mark of continuation `k` goes on top of `g`, then the frame of the
clause (`cFrame`). -/
def clauseState (s : State) (g : Frame) (fs : List SFrame) (b : BodyId) (cb : Body) (kl : LocalId)
    (henv : HEnv) (args : List Val) (k : Nat) : State :=
  let P := argCells cb args s
  { allocState (allocState P.2 .moved) (.kont k) with
    frames := .code (cFrame b cb henv kl P) :: .clause k :: .code g :: fs }

/-- The cell of the continuation local of body `bd` in frame `f` holds the continuation
`k` (U5g.7 part 3). -/
def KontCell (bd : Body) (s : State) (f : Frame) (k : Nat) : Prop :=
  ∃ (kl : LocalId) (t : Bool) (a : Addr), bd.kont = some (kl, t) ∧
    f.cells[kl]? = some (some a) ∧ s.heap[a]? = some (some (.kont k))

/-- The entry of a clause body gives its frame the frame invariant with the cells and
the values at the entry (`cEntryC`, `cEntryI`); only new cells are its cells, and the
old cells keep their values. -/
theorem clause_entry (env : Env) (tys : Tys) (s : State) (g : Frame) (fs : List SFrame)
    (dest : Place) (next : Option BlockId) (b : BodyId) (cb : Body) (kl : LocalId) (henv : HEnv)
    (args : List Val) (k : Nat)
    (hfr : s.frames = .code g :: fs) (hp : g.pending = some ⟨dest, next⟩)
    (hok : ClauseOk env tys b cb kl) (hlen : (parsOf cb).length = args.length)
    (hty : ∀ x ∈ (parsOf cb).zip args, ArgV tys (noKont cb) s henv x.1 x.2)
    (hks : s.kept.size ≤ s.heap.size) (hown : OwnInv s) (hL : Loose s args)
    (hlt : ∀ a, IsCell s a → a < s.heap.size) (hk : k < s.conts.size) :
    let R := clauseState s g fs b cb kl henv args k
    let G := cFrame b cb henv kl (argCells cb args s)
    FrameInv tys cb R G (cEntryC cb kl) (cEntryI cb kl) ∧
    s.heap.size ≤ R.heap.size ∧
    (∀ a : Addr, a < s.heap.size → R.heap[a]? = s.heap[a]? ∧ R.kept.getD a false = s.kept.getD a false ∧
      R.capture.getD a false = s.capture.getD a false) ∧
    (∀ (l : LocalId) (a : Addr), G.cells[l]? = some (some a) → s.heap.size ≤ a) ∧
    R.lins = s.lins ∧ R.conts = s.conts ∧ KontCell cb R G k := by
  intro R G
  have he := clause_entryOk hok
  have hw := withTop_same s g fs dest next hfr hp
  obtain ⟨h1, h2, h3, h4, h5⟩ := entry_inv (envWith env b (noKont cb)) tys b (noKont cb) henv g
    dest next args s fs hfr he.base hks hlen hty hown hL hlt #[]
  generalize hS : callState b (noKont cb) henv g dest next args s #[] = S at h1 h2 h3 h4 h5
  generalize hG0 : entryFrame b (noKont cb) henv
    (argCells (noKont cb) args (withTop s { g with pending := some ⟨dest, next⟩ })) #[] = G0
    at h1 h2 h5
  rw [hw] at hG0
  have hS' : S = { allocState (argCells cb args s).2 .moved with
      frames := .code G0 :: (argCells cb args s).2.frames } := by
    rw [← hS, ← hG0]; simp only [callState, hw]; rfl
  have hI : kl < (entryI (noKont cb)).size := by rw [size_entryI]; exact hok.klLt
  have L := live_inv_st tys (noKont cb) S G0 _ _ kl h1 hI hok.free
    (isEnvL_plain (cb := noKont cb) hok.plain kl) hok.capf (by rw [← hG0]; simp [entryFrame])
  have hcl : kl < G0.cells.size := h1.fsz ▸ hI
  have hcell : ({ G0 with cells := G0.cells.set! kl (some S.heap.size) } : Frame).cells[kl]? =
      some (some S.heap.size) := by
    show (G0.cells.set! kl (some S.heap.size))[kl]? = _
    rw [cells_set _ _ _ _ hcl]; simp
  have hSc : S.conts = s.conts := by
    rw [hS']; simp only [allocState]; rw [conts_argCells]
  have St := store_kont_inv L kl S.heap.size hcell hok.kind k
    (by simp [withTop, allocState, h2, hSc, hk]) (by rw [size_run]; exact hI)
  have hfr2 : (storeCell (withTop (allocState S .moved)
      { G0 with cells := G0.cells.set! kl (some S.heap.size) }) S.heap.size (.kont k)).frames =
      .code { G0 with cells := G0.cells.set! kl (some S.heap.size) } ::
        .code { g with pending := some ⟨dest, next⟩ } :: fs := by
    simp [storeCell, withTop, allocState, h2]
  have M := inv_noKont (inv_marks St _ [.clause k] hfr2 (fun w hw l => by
    rw [List.mem_singleton.mp hw]; rfl))
  have hge : { g with pending := some ⟨dest, next⟩ } = g := by rw [← hp]
  have hSh : S.heap = (argCells cb args s).2.heap.push (some .moved) := by
    rw [hS']; rfl
  have eG : G = { G0 with cells := G0.cells.set! kl (some S.heap.size) } := by
    rw [← hG0, hSh]
    simp only [Array.size_push]
    rfl
  have eR : R = { storeCell (withTop (allocState S .moved)
      { G0 with cells := G0.cells.set! kl (some S.heap.size) }) S.heap.size (.kont k) with
        frames := .code { G0 with cells := G0.cells.set! kl (some S.heap.size) } ::
          ([SFrame.clause k] ++ SFrame.code { g with pending := some ⟨dest, next⟩ } :: fs) } := by
    rw [← eG, hge]
    have hp2 := push_set_last ((argCells cb args s).2.heap.push (some Val.moved)) (some Val.moved)
      (some (Val.kont k))
    simp only [Array.size_push, Array.set!_eq_setIfInBounds] at hp2
    rw [hS']
    simp [R, G, clauseState, allocState, withTop, storeCell, hp2, frames_argCells, hfr]
  have hRS : R.heap = S.heap.push (some (.kont k)) ∧ R.kept = S.kept.push false ∧
      R.capture = S.capture.push false := by
    rw [hS']; exact ⟨rfl, rfl, rfl⟩
  refine ⟨by rw [eR, eG]; exact M, by rw [hRS.1]; simp; omega, fun a ha => ?_,
    fun l a hl => ?_, ?_, ?_, ?_⟩
  rotate_right
  · obtain ⟨t, ht⟩ := hok.kont
    refine ⟨kl, t, S.heap.size, ht, by rw [eG]; exact hcell, ?_⟩
    rw [hRS.1]; simp
  · obtain ⟨e1, e2, e3⟩ := h4 a ha
    have haS : a < S.heap.size := Nat.lt_of_lt_of_le ha h3
    refine ⟨by rw [hRS.1, ← e1]; simp [Array.getElem?_push, Nat.ne_of_lt haS], ?_, ?_⟩
    · rw [hRS.2.1, getD_push_false]; exact e2
    · rw [hRS.2.2, getD_push_false]; exact e3
  · rw [eG] at hl
    change (G0.cells.set! kl (some S.heap.size))[l]? = some (some a) at hl
    rw [cells_set _ _ _ _ hcl] at hl
    split at hl
    · simp only [Option.some.injEq] at hl; rw [← hl]; exact h3
    · exact h5 l a hl
  · simp only [R, clauseState, allocState]
    simp only [argCells, foldl_argStep_lins]
  · simp only [R, clauseState, allocState, conts_argCells]

/-- A local with a cell at the entry of a clause body is the continuation local or a
local with a cell at the entry of the body with no continuation local. -/
theorem clause_entryCells {env : Env} {tys : Tys} {b : BodyId} {cb : Body} {kl : LocalId}
    (hok : ClauseOk env tys b cb kl) (l : LocalId) (h : cb.entryCells.has l = true) :
    l = kl ∨ (noKont cb).entryCells.has l = true := by
  obtain ⟨t, ht⟩ := hok.kont
  unfold Body.entryCells at h
  rcases has_foldl_set _ _ _ h with h | h
  · simp only [Body.entryLocals, hok.caps, ht, List.mem_append, List.mem_filter] at h
    rcases h with (((h | h) | h) | h) | ⟨-, hf⟩
    · right
      obtain ⟨n, hn⟩ := hok.par l h
      have hl : l < cb.locals.size := by
        by_cases hc : l < cb.locals.size
        · exact hc
        · rw [Array.getElem?_eq_none (Nat.le_of_not_lt hc)] at hn; cases hn
      exact has_foldl_set_mem _ _ _ (by simp [Body.entryLocals, noKont, h])
        (by simp [noKont]; exact hl)
    · right
      simp only [List.mem_singleton] at h
      subst h
      exact has_foldl_set_mem _ _ _ (by simp [Body.entryLocals, noKont])
        (by simp [noKont]; exact hok.ret)
    · simp at h
    · simp at h; exact .inl h
    · rw [hok.foreign] at hf; cases hf
  · simp only [Cells.has, Array.getD_eq_getD_getElem?, Array.getElem?_replicate] at h
    split at h <;> simp at h

theorem size_cEntryC (cb : Body) (kl : LocalId) : (cEntryC cb kl).size = cb.locals.size := by
  rw [cEntryC, size_run, size_entryC]; rfl

theorem size_cEntryI (cb : Body) (kl : LocalId) : (cEntryI cb kl).size = cb.locals.size := by
  rw [cEntryI, size_run, size_run, size_entryI]; rfl

theorem entryC_noKont_has {env : Env} {tys : Tys} {b : BodyId} {cb : Body} {kl : LocalId}
    (hok : ClauseOk env tys b cb kl) {l : LocalId} (h : (noKont cb).entryCells.has l = true) :
    (entryC (noKont cb)).has l = true := by
  rw [entryC, upClear_has, envClear_has, h]
  simp only [Bool.true_and, Bool.and_eq_true, Bool.not_eq_true']
  exact ⟨isEnvL_plain (cb := noKont cb) hok.plain l, upvarL_plain (cb := noKont cb) hok.plain l⟩

/-- The cells of the analysis at the entry of a clause body are cells of `cEntryC`. -/
theorem sub_cEntryC {env : Env} {tys : Tys} {b : BodyId} {cb : Body} {kl : LocalId}
    (hok : ClauseOk env tys b cb kl) {t : Cells} (ht : Cells.Sub t cb.entryCells) :
    Cells.Sub t (cEntryC cb kl) := by
  refine ⟨by rw [ht.1, size_entryCells, size_cEntryC], fun i hi hti => ?_⟩
  have hsz : (entryC (noKont cb)).size = cb.locals.size := size_entryC _
  simp only [cEntryC, Cells.run, List.foldl]
  rw [Cells.has_step]
  rcases clause_entryCells hok i (ht.2 i hi hti) with rfl | hc
  · simp [hsz, hok.klLt]
  · simp [entryC_noKont_has hok hc]

/-- The values of the analysis at the entry of a clause body are values of `cEntryI`. -/
theorem sub_cEntryI {env : Env} {tys : Tys} {b : BodyId} {cb : Body} {kl : LocalId}
    (hok : ClauseOk env tys b cb kl) {t : Cells} (ht : Cells.Sub t cb.entryInit) :
    Cells.Sub t (cEntryI cb kl) := by
  refine ⟨by rw [ht.1, size_entryInit, size_cEntryI], fun i hi hti => ?_⟩
  obtain ⟨hne, hc⟩ := entryInit_has cb i (ht.2 i hi hti)
  rw [cEntryI, has_setOps _ _ _ (by rw [size_run, size_entryI]; exact hok.klLt)]
  split
  · rfl
  rename_i hik
  rcases clause_entryCells hok i hc with rfl | hc
  · exact absurd rfl hik
  simp only [Cells.run, List.foldl]
  rw [Cells.has_step]
  simp only [hik, false_and, ↓reduceIte]
  rw [entryI, upClear_has, envClear_has]
  simp only [Bool.and_eq_true, Bool.not_eq_true']
  refine ⟨⟨?_, isEnvL_plain (cb := noKont cb) hok.plain i⟩, upvarL_plain (cb := noKont cb) hok.plain i⟩
  simp only [Body.entryInit, Cells.has, Array.getD_eq_getD_getElem?,
    Array.getElem?_setIfInBounds]
  have hr : (noKont cb).ret ≠ i := fun e => hne e.symm
  simp only [hr, ↓reduceIte]
  simpa [Cells.has, Array.getD_eq_getD_getElem?] using hc

/-- Flat values with no linear id are loose. -/
theorem loose_flat (s : State) (vs : List Val) (h : ∀ v ∈ vs, Flat v ∧ linIdOf v = none) :
    Loose s vs := by
  have ht : ∀ (xs : List Val), (∀ v ∈ xs, Flat v ∧ linIdOf v = none) →
      treeBufsL s.heap treeDepth xs = some [] := by
    intro xs
    induction xs with
    | nil => intro _; simp [treeBufsL]
    | cons x xs ih =>
      intro hx
      simp only [treeBufsL, flat_tree s.heap (hx x List.mem_cons_self).1,
        ih fun v hv => hx v (List.mem_cons_of_mem _ hv)]
      rfl
  have hl : linIds vs = [] := by
    unfold linIds
    rw [List.filterMap_eq_nil_iff]
    intro v hv; exact (h v hv).2
  refine ⟨[], ht vs h, List.nodup_nil, ?_, ?_, ?_, looseIds_nil_ids hl, ?_⟩ <;> simp [BufsFlat]

/-- Values of the shapes `ks` are flat and have no linear id when each shape is the
shape of a local. -/
theorem valOks_flat {tys : Tys} {cb : Body} :
    ∀ (ls : List LocalId) (ks : List VTy) (vs : List Val),
      ls.map (kindOf tys cb) = ks.map some → ValOks ks vs →
      ls.length = vs.length ∧ (∀ v ∈ vs, Flat v ∧ linIdOf v = none) ∧
      ∀ x ∈ ls.zip vs, ∃ k, kindOf tys cb x.1 = some k ∧ ValOk k x.2
  | [], [], [], _, _ => ⟨rfl, by simp, by simp⟩
  | l :: ls, k :: ks, v :: vs, hm, hv => by
    simp only [List.map_cons, List.cons.injEq] at hm
    obtain ⟨h1, h2⟩ := hm
    obtain ⟨hv1, hv2⟩ := hv
    obtain ⟨e1, e2, e3⟩ := valOks_flat ls ks vs h2 hv2
    have hfl := kindOf_depth h1
    refine ⟨by simp [e1], fun w hw => ?_, fun x hx => ?_⟩
    · rcases List.mem_cons.mp hw with rfl | hw
      · exact ⟨flat_of_valOk hv1 hfl, linIdOf_flat hfl hv1⟩
      · exact e2 w hw
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨k, h1, hv1⟩
      · exact e3 x hx
  | [], _ :: _, _, hm, _ => by simp at hm
  | _ :: _, [], _, hm, _ => by simp at hm
  | [], [], _ :: _, _, hv => hv.elim
  | _ :: _, _ :: _, [], _, hv => hv.elim

/-- The mark that `findH` finds: a handler of `henv` for the effect, the first mark with
its id on the frames, and a clause of the mark for the operation. -/
theorem findH_some (frames : List SFrame) (eff : EffectId) (op : OpIdx) :
    ∀ (henv : HEnv) (idx : Nat) (cl : Clause) (outer : HEnv),
      findH frames eff op henv = some (idx, cl, outer) →
      ∃ id c, (eff, id) ∈ henv ∧ frames.findIdx? (isMark id) = some idx ∧
        frames[idx]? = some (.handle id c outer) ∧ c.find? (·.op == op) = some cl
  | [], _, _, _, h => by simp [findH] at h
  | (e, id) :: hs, idx, cl, outer, h => by
    have ih := findH_some frames eff op hs idx cl outer
    have hmem : ∀ p, p ∈ hs → p ∈ (e, id) :: hs := fun p hp => List.mem_cons_of_mem _ hp
    unfold findH at h
    by_cases he : e = eff
    · subst he
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
      split at h
      · obtain ⟨id', c, h1, h2, h3, h4⟩ := ih h
        exact ⟨id', c, hmem _ h1, h2, h3, h4⟩
      · rename_i j hj
        split at h
        · rename_i i' cls o' hfj
          split at h
          · rename_i cl' hcl
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            obtain ⟨hlt, hp, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hj
            rw [List.getElem?_eq_getElem hlt, Option.some.injEq] at hfj
            have : i' = id := by
              rw [hfj] at hp; simpa [isMark] using hp
            subst this
            refine ⟨i', cls, List.mem_cons_self, hj, ?_, hcl⟩
            rw [List.getElem?_eq_getElem hlt, hfj]
          · obtain ⟨id', c, h1, h2, h3, h4⟩ := ih h
            exact ⟨id', c, hmem _ h1, h2, h3, h4⟩
        · obtain ⟨id', c, h1, h2, h3, h4⟩ := ih h
          exact ⟨id', c, hmem _ h1, h2, h3, h4⟩
    · have : (e != eff) = true := by simpa using he
      simp only [this, ↓reduceIte] at h
      obtain ⟨id', c, h1, h2, h3, h4⟩ := ih h
      exact ⟨id', c, hmem _ h1, h2, h3, h4⟩

/-- The state after a `perform` from state `s` before the frame of the clause: the frames
from the mark up are continuation `s.conts.size`. -/
def performState (s : State) (idx : Nat) : State :=
  { s with conts := s.conts.push { multi := false, st := .fresh, frames := s.frames.take (idx + 1) },
           frames := s.frames.drop (idx + 1) }

/-- A `perform` that finds the clause `cl` of a `once` operation, whose body is a clause
body of `ClauseOk`: the clause frame goes on top of the clause mark. -/
theorem run_perform (env : Env) (tys : Tys) (eff : EffectId) (op : OpIdx) (vs : List Val)
    (henv : HEnv) (s : State) (idx : Nat) (cl : Clause) (outer : HEnv) (g : Frame)
    (fs : List SFrame) (cb : Body) (kl : LocalId)
    (hf : findH s.frames eff op henv = some (idx, cl, outer))
    (hm : ((env.tys.effects[eff]?.bind (·.ops[op]?)).map (·.multi)).getD false = false)
    (hbinds : cl.binds = []) (hok : ClauseOk env tys cl.body cb kl)
    (hlen : (parsOf cb).length = vs.length) (hdr : s.frames.drop (idx + 1) = .code g :: fs) :
    StateT.run (ExceptT.run (perform env eff op vs henv)) s =
      (.ok (), clauseState (performState s idx) g fs cl.body cb kl outer vs s.conts.size) := by
  obtain ⟨t, ht⟩ := hok.kont
  unfold perform findHandler
  simp only [run_bind, run_get, run_pure, hf, hm, run_modify]
  simp only [push, run_modify, hbinds]
  rw [run_mkFrameKont env cl.body cb vs outer _ _ hok.body hlen hok.caps kl t ht hok.plain
    hok.ret hok.klLt hok.reg]
  dsimp only
  unfold pushCode enterBlock enterAt
  simp only [push, run_bind, run_modify]
  rw [run_top _ _ ⟨_, rfl⟩]
  dsimp only
  have hr : env.prog.regions.toList.find? (fun r => r.body == cl.body &&
      r.blocks.contains cb.entry) = none := by
    rw [List.find?_eq_none]; intro r hr; simp [hok.reg r hr]
  rw [hr]
  simp only [run_pure]
  rw [run_setTop _ _ _ ⟨_, rfl⟩]
  have ha := argCells_frames cb vs (performState s idx)
    (.clause s.conts.size :: s.frames.drop (idx + 1))
  simp only [performState] at ha
  rw [ha]
  simp only [withTop, clauseState, performState, allocState, cFrame, hdr]

end Weft.Safety
