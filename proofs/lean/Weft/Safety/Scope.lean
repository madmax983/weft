/-
Scopes (Track M, stage M10 part 2, part 3, step 3c.2).

A `Scope` terminator makes a scope (`newScope`), pushes a `scope` mark, then a frame of
the scope body on top of the mark. The scope capability local of the body gets a new
cell that holds the scope. As for a `handle` (`Handle.lean`), the frame of the scope
body is the entry frame of the body with no parameter (`noPars`), with a new cell for
the scope capability local (`scope_entry`).
-/
import Weft.Safety.Clause

namespace Weft.Safety

open Weft.Sem Weft.IR

/-- The type of a scope capability local is not a reference and not a function. -/
theorem unfold_of_scp {tys : Tys} {bd : Body} {l : LocalId} (h : scpOf tys bd l = true) :
    ∃ d, bd.locals[l]? = some d ∧ (∀ t env, STy.unfold tys 64 (.mk d.ty []) ≠ some (.Ref t, env)) ∧
      (∀ x env, STy.unfold tys 64 (.mk d.ty []) ≠ some (.Fn x, env)) ∧
      vtyOf tys 16 (.mk d.ty []) = some .scp := by
  obtain ⟨d, hd, hv⟩ := scpOf_eq h
  refine ⟨d, hd, fun t env hu => ?_, fun x env hu => ?_, hv⟩
  · unfold vtyOf at hv; rw [hu] at hv; cases hv
  · unfold vtyOf at hv; rw [hu] at hv; cases hv

theorem kindOf_of_scp {tys : Tys} {bd : Body} {l : LocalId} (h : scpOf tys bd l = true) :
    kindOf tys bd l = none := by
  obtain ⟨d, hd, -, -, hv⟩ := unfold_of_scp h
  unfold kindOf; rw [hd]; simp only [hv]
  split
  · rename_i hf; simp [VTy.flat, VTy.noVec] at hf
  · rfl

theorem vecOf_of_scp {tys : Tys} {bd : Body} {l : LocalId} (h : scpOf tys bd l = true) :
    vecOf tys bd l = none := by
  obtain ⟨d, hd, -, -, hv⟩ := unfold_of_scp h
  unfold vecOf; rw [hd]; simp only [hv]

theorem ownOf_of_scp {tys : Tys} {bd : Body} {l : LocalId} (h : scpOf tys bd l = true) :
    ownOf tys bd l = none := by
  obtain ⟨d, hd, -, -, hv⟩ := unfold_of_scp h
  unfold ownOf; rw [hd]; simp only [hv]
  split
  · rename_i hf; simp [VTy.isAgg] at hf
  · rfl

theorem refKindOf_of_scp {tys : Tys} {bd : Body} {l : LocalId} (h : scpOf tys bd l = true) :
    refKindOf tys bd l = none := by
  obtain ⟨d, hd, hr, -, -⟩ := unfold_of_scp h
  unfold refKindOf; simp only [hd]
  all_goals (split <;> first | rfl | (rename_i hu; exact absurd hu (hr _ _)))

theorem vrefOf_of_scp {tys : Tys} {bd : Body} {l : LocalId} (h : scpOf tys bd l = true) :
    vrefOf tys bd l = none := by
  obtain ⟨d, hd, hr, -, -⟩ := unfold_of_scp h
  unfold vrefOf; simp only [hd]
  all_goals (split <;> first | rfl | (rename_i hu; exact absurd hu (hr _ _)))

theorem fnOf_of_scp {tys : Tys} {bd : Body} {l : LocalId} (h : scpOf tys bd l = true) :
    fnOf tys bd l = false := by
  obtain ⟨d, hd, -, hf, -⟩ := unfold_of_scp h
  unfold fnOf; simp only [hd]
  all_goals (split <;> first | rfl | (rename_i hu; exact absurd hu (hf _ _)))

theorem kontOf_of_scp {tys : Tys} {bd : Body} {l : LocalId} (h : scpOf tys bd l = true) :
    kontOf tys bd l = false := by
  cases e : kontOf tys bd l with
  | false => rfl
  | true => rw [scpOf_of_kont e] at h; cases h

theorem flat_scope (k : Nat) : Flat (.scope k) := by simp [Flat, Data]

theorem noLin_scope (k : Nat) : NoLin (.scope k) := by simp [NoLin, NoLinD]

/-- A store of scope `k` to the cell of a scope capability local keeps the frame
invariant, and the local has a value after it. -/
theorem store_scp_inv {tys : Tys} {bd : Body} {s : State} {f : Frame} {c i : Cells}
    (h : FrameInv tys bd s f c i) (l : LocalId) (a : Addr) (ha : f.cells[l]? = some (some a))
    (hk : scpOf tys bd l = true) (k : Nat)
    (hlt : ∃ sc : ScopeRec, s.scopes[k]? = some sc ∧ sc.owner = s.cur) (hsz : l < i.size) :
    FrameInv tys bd (storeCell s a (.scope k)) f c (i.run (setOps l)) := by
  have hasz : a < s.heap.size := addr_lt h ha
  have hi : ∀ l' : LocalId, (i.run (setOps l)).has l' = true → l' ≠ l → i.has l' = true :=
    fun l' hl' hne => by rw [has_setOps i l l' hsz] at hl'; simpa [Ne.symm hne] using hl'
  refine ⟨topIs_storeCell s f a _ h.top, h.noEnv, ?_, h.distinct, h.cell, ?_, ?_,
    by simpa [storeCell] using h.ksz, by rw [size_run]; exact h.fsz, by rw [size_run]; exact h.csz,
    own_store_flat h.own (isCell_top h.top ha) hasz (flat_scope k) (linOk_none rfl),
    vecs_storeCell h ha hasz (.inl (vecOf_of_scp hk)) hi,
    vrefs_storeCell h ha hasz (.inl (vrefOf_of_scp hk)) hi
      (fun _ _ _ _ hv => by rw [vecOf_of_scp hk] at hv; cases hv),
    owns_storeCell h ha hasz (.inl (ownOf_of_scp hk)) hi,
    fns_storeCell h ha hasz (.inl (fnOf_of_scp hk)) hi (fun _ hx => has_setOps_mono hsz hx)
      (fun hv => by rw [vecOf_of_scp hk] at hv; cases hv),
    kontsAt_storeCell h ha hasz (.inl (kontOf_of_scp hk)) hi, ?_,
    tsksAt_storeCell h ha hasz (.inl (tskOf_of_scp hk)) hi (fun _ e => by cases e)
      (.inl (tskOf_of_scp hk)), h.lent⟩
  · intro l' a' ha'
    obtain ⟨hk', v', hv', hf'⟩ := h.live l' a' ha'
    refine ⟨hk', ?_⟩
    rw [heap_storeCell s a a' _ hasz]
    by_cases he : a = a'
    · subst he; exact ⟨_, by simp, .inl (noLin_scope k)⟩
    · simp only [he, ↓reduceIte]; exact ⟨v', hv', hf'⟩
  · intro l' hl' hn hvn hvr ho hf hkt hsct htkt
    by_cases he : l' = l
    · subst he; rw [hk] at hsct; cases hsct
    obtain ⟨a', v', k', ha', hv', hk', hvk⟩ := h.init l' (hi l' hl' he) hn hvn hvr ho hf hkt hsct htkt
    refine ⟨a', v', k', ha', ?_, hk', hvk⟩
    rw [heap_storeCell s a a' _ hasz]
    have : a ≠ a' := fun hh => he (h.distinct l' l a (hh ▸ ha') ha)
    simp only [this, ↓reduceIte]; exact hv'
  · intro r hr hrk
    have hne : r ≠ l := fun e => by subst e; rw [refKindOf_of_scp hk] at hrk; cases hrk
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
        rw [kindOf_of_scp hk] at hxk; cases hxk
      · simp only [he, ↓reduceIte]; exact ⟨w, hw, hwk⟩
  · intro l' hl' hv'
    by_cases he : l' = l
    · subst he
      exact ⟨a, k, ha, by rw [heap_storeCell s a a _ hasz]; simp, hlt⟩
    obtain ⟨a', k', ha', hb, hlt'⟩ := h.scps l' (hi l' hl' he) hv'
    refine ⟨a', k', ha', ?_, hlt'⟩
    rw [heap_storeCell s a a' _ hasz]
    have : a ≠ a' := fun hh => he (h.distinct l' l a (hh ▸ ha') ha)
    simp only [this, ↓reduceIte]; exact hb


/-! ## The scope body and its frame -/

/-- The conditions on a scope body (M10 part 3, step 3c.2): its only parameter is the
scope capability local `scL`, it has no capability local and no continuation local, its
other locals are plain (no upvar, no environment), and it has no foreign local. -/
structure ScopeBodyOk (env : Env) (tys : Tys) (sd : ScopeDecl) (cb : Body) (scL : LocalId) :
    Prop where
  body : env.prog.bodies[sd.body]? = some cb
  params : cb.params = #[scL]
  caps : cb.caps = #[]
  kont : cb.kont = none
  scK : cb.locals[scL]?.map (·.kind) = some .ScopeCap
  plain : ∀ l < cb.locals.size, l ≠ scL → plainKind (cb.locals[l]?.map (·.kind)) = true
  foreign : ∀ l, cb.foreign l = false
  ret : cb.ret < cb.locals.size
  retNe : cb.ret ≠ scL
  scLt : scL < cb.locals.size
  kind : scpOf tys cb scL = true
  reg : NoRegion env sd.body
  entry : ∀ blk, cb.blocks[cb.entry]? = some blk → blk.cleanup = false
  /-- The scope body has no environment (it is not a closure body). -/
  envz : envSizeB tys cb = 0

theorem ScopeBodyOk.isEnv {env : Env} {tys : Tys} {sd : ScopeDecl} {cb : Body} {scL : LocalId}
    (hok : ScopeBodyOk env tys sd cb scL) (l : LocalId) : isEnvL cb l = false := by
  unfold isEnvL
  by_cases hl : l < cb.locals.size
  · by_cases e : l = scL
    · subst e; rw [hok.scK]
    · have := hok.plain l hl e
      revert this
      generalize cb.locals[l]?.map (·.kind) = ok
      rcases ok with _ | k
      · simp
      · cases k <;> simp [plainKind]
  · rw [Array.getElem?_eq_none (Nat.not_lt.mp hl)]; rfl

theorem ScopeBodyOk.upvarL {env : Env} {tys : Tys} {sd : ScopeDecl} {cb : Body} {scL : LocalId}
    (hok : ScopeBodyOk env tys sd cb scL) (l : LocalId) : Weft.Safety.upvarL cb l = false := by
  unfold Weft.Safety.upvarL
  by_cases hl : l < cb.locals.size
  · by_cases e : l = scL
    · subst e; rw [hok.scK]
    · have := hok.plain l hl e
      revert this
      generalize cb.locals[l]?.map (·.kind) = ok
      rcases ok with _ | k
      · simp
      · cases k <;> simp [plainKind]
  · rw [Array.getElem?_eq_none (Nat.not_lt.mp hl)]; rfl

theorem ScopeBodyOk.parsOf_nil {env : Env} {tys : Tys} {sd : ScopeDecl} {cb : Body}
    {scL : LocalId} (hok : ScopeBodyOk env tys sd cb scL) : parsOf cb = [] := by
  simp [parsOf, hok.params, hok.scK]

/-- One step of the loop of `mkFrame` over the locals of a scope body: the scope
capability local `scL` gets a new cell with the scope `sv`. -/
def scpStep (scL : LocalId) (sv : Val) (l : LocalId)
    (p : (Array (Option Addr) × List (LocalId × Array Addr)) × State) :
    (Array (Option Addr) × List (LocalId × Array Addr)) × State :=
  if l = scL then ((p.1.1.set! l (some p.2.heap.size), p.1.2), allocState p.2 sv) else p

theorem foldl_scpStep (scL : LocalId) (sv : Val) : ∀ (xs : List LocalId), xs.Nodup →
    ∀ (c : Array (Option Addr)) (v : List (LocalId × Array Addr)) (s : State),
    xs.foldl (fun p l => scpStep scL sv l p) ((c, v), s) =
      if scL ∈ xs then ((c.set! scL (some s.heap.size), v), allocState s sv) else ((c, v), s)
  | [], _, _, _, _ => by simp
  | x :: xs, hnd, c, v, s => by
    have hnd' := List.nodup_cons.mp hnd
    rw [List.foldl_cons]
    by_cases e : x = scL
    · subst e
      have h1 : scpStep x sv x ((c, v), s) = ((c.set! x (some s.heap.size), v), allocState s sv) := by
        simp [scpStep]
      rw [h1, foldl_scpStep x sv xs hnd'.2]
      simp [hnd'.1]
    · have h1 : scpStep scL sv x ((c, v), s) = ((c, v), s) := by simp [scpStep, e]
      rw [h1, foldl_scpStep scL sv xs hnd'.2]
      simp [List.mem_cons, Ne.symm e]

/-- `mkFrame` of a scope body with the scope `sv`: the result local and the scope
capability local get new cells. -/
theorem run_mkFrameScope (env : Env) (tys : Tys) (sd : ScopeDecl) (cb : Body) (henv : HEnv)
    (scL : LocalId) (sv : Val) (s : State) (hok : ScopeBodyOk env tys sd cb scL) :
    StateT.run (ExceptT.run (mkFrame env sd.body [] henv (binds := []) (scopeVal := some sv))) s =
      (.ok { body := sd.body, block := cb.entry, stmt := 0,
             cells := ((Array.replicate cb.locals.size none).set! cb.ret (some s.heap.size)).set!
               scL (some (s.heap.size + 1)),
             views := [], henv := henv },
       allocState (allocState s .moved) sv) := by
  unfold mkFrame
  simp only [run_bind, body, hok.body, run_pure]
  have hlen : (parsOf cb).length = ([] : List Val).length := by rw [hok.parsOf_nil]; rfl
  split
  · rename_i h; rw [bne_iff_ne] at h; exact absurd hlen h
  simp only [List.zip_nil_right, List.forIn_nil, run_bind, run_pure, Array.size_replicate,
    hok.ret, ↓reduceIte, run_alloc, hok.caps, hok.kont]
  have he : ∀ (a : Array (Option Addr)) (s' : State), StateT.run (ExceptT.run (forIn (#[] : Array (EffectId × LocalId)) a
      (fun x (__s : Array (Option Addr)) => (do
        ub "a body with a capability local gets no capability"
        pure (ForInStep.yield __s) : M (ForInStep (Array (Option Addr))))))) s' = (.ok a, s') := fun _ _ => rfl
  rw [he]
  dsimp only
  rw [run_forIn_st_mem' _ _ _ (scpStep scL sv)]
  · rw [foldl_scpStep scL sv _ List.nodup_range]
    have hm : scL ∈ List.range cb.locals.size := List.mem_range.mpr hok.scLt
    simp only [hm, ↓reduceIte]
    have hc : List.filterMap (fun r => if (r.body == sd.body) = true then Option.map (fun x => (x, r.value)) r.env_local
        else none) env.prog.regions.toList = [] := by
      rw [List.filterMap_eq_nil_iff]
      intro r hr
      simp [hok.reg r hr]
    simp only [hc, lentOf_nil]
    have hsz : (allocState s Val.moved).heap.size = s.heap.size + 1 := by simp [allocState]
    rw [hsz]
  · intro l hl bs st
    unfold scpStep
    by_cases e : l = scL
    · subst e
      simp only [hok.scK, ↓reduceIte, run_bind, run_alloc]
      rfl
    · simp only [e, ↓reduceIte]
      have := hok.plain l (List.mem_range.mp hl) e
      generalize Option.map (fun x => x.kind) cb.locals[l]? = ok at this ⊢
      rcases ok with _ | k
      · rfl
      · cases k <;> first | rfl | simp [plainKind] at this


/-- `bindsFor` of a body with no upvar local: no bind, no change of the state. -/
theorem run_bindsFor_noUp (env : Env) (b : BodyId) (cb : Body) (s : State) (f : Frame)
    (hb : env.prog.bodies[b]? = some cb) (ht : TopIs s f)
    (hloc : ∀ l < cb.locals.size, ∀ x, cb.locals[l]?.map (·.kind) ≠ some (.Upvar x)) :
    StateT.run (ExceptT.run (bindsFor env b)) s = (.ok [], s) := by
  unfold bindsFor
  simp only [run_bind, body, hb, run_pure, run_top s f ht]
  rw [run_forIn_st_mem' _ _ _ (fun _ p => p)]
  · have : ∀ (xs : List Nat) (p : List (LocalId × Bind) × State),
        xs.foldl (fun p _ => p) p = p := by
      intro xs; induction xs with
      | nil => intro p; rfl
      | cons x xs ih => intro p; exact ih p
    rw [this]
  · intro l hl acc st
    have := hloc l (List.mem_range.mp hl)
    generalize Option.map (fun x => x.kind) cb.locals[l]? = ok at this ⊢
    rcases ok with _ | k
    · rfl
    · cases k <;> first | rfl | exact absurd rfl (this _)

theorem ScopeBodyOk.noUp {env : Env} {tys : Tys} {sd : ScopeDecl} {cb : Body} {scL : LocalId}
    (hok : ScopeBodyOk env tys sd cb scL) :
    ∀ l < cb.locals.size, ∀ x, cb.locals[l]?.map (·.kind) ≠ some (.Upvar x) := by
  intro l hl x e
  by_cases el : l = scL
  · subst el; rw [hok.scK] at e; cases e
  · have := hok.plain l hl el; rw [e] at this; simp [plainKind] at this

/-- The frame of a scope body `b` at its entry: new cells for the result and for the
scope capability local `scL`, at the heap size `n` and the next address. -/
def sFrame (b : BodyId) (cb : Body) (henv : HEnv) (scL : LocalId) (n : Nat) : Frame :=
  { body := b, block := cb.entry, stmt := 0,
    cells := ((Array.replicate cb.locals.size none).set! cb.ret (some n)).set! scL (some (n + 1)),
    views := [], henv := henv }

/-- The state after a `Scope` terminator of frame `f` (M10 part 3): a new scope whose
owner is the current task, a `scope` mark on the frame, which waits, and the frame of the
scope body on top. -/
def scopeState (s : State) (f : Frame) (fs : List SFrame) (dest : Place) (next : BlockId)
    (sd : ScopeDecl) (cb : Body) (scL : LocalId) : State :=
  let f1 : Frame := { f with pending := some ⟨dest, some next⟩ }
  let s2 : State :=
    { s with scopes := s.scopes.push { owner := s.cur, henv := f.henv }
             frames := .scope s.scopes.size :: .code f1 :: fs }
  let G := sFrame sd.body cb f.henv scL s.heap.size
  { allocState (allocState s2 .moved) (.scope s.scopes.size) with frames := .code G :: s2.frames }

/-- A `Scope` terminator of a scope body of `ScopeBodyOk`. -/
theorem run_scope {tys : Tys} (env : Env) (bd : Body) (sc : ScopeId) (dest : Place)
    (next : BlockId) (u : Option BlockId) (s : State) (f : Frame) (fs : List SFrame)
    (sd : ScopeDecl) (cb : Body) (scL : LocalId) (hfr : s.frames = .code f :: fs)
    (hsd : env.prog.scopes[sc]? = some sd) (hok : ScopeBodyOk env tys sd cb scL) :
    StateT.run (ExceptT.run (execTerm env bd (.Scope sc dest next u))) s =
      (.ok (), scopeState s f fs dest next sd cb scL) := by
  have ht : TopIs s f := ⟨fs, hfr⟩
  unfold execTerm
  simp only [hsd, run_bind, run_top s f ht]
  unfold newScope
  simp only [run_bind, run_get, run_set, run_pure]
  have ht1 : TopIs { s with scopes := s.scopes.push { owner := s.cur, henv := f.henv } } f := ⟨fs, hfr⟩
  rw [run_bindsFor_noUp env sd.body cb _ f hok.body ht1 hok.noUp]
  dsimp only
  unfold await
  simp only [run_bind, run_top _ f ht1, run_setTop _ f _ ht1]
  simp only [push, run_modify]
  rw [run_mkFrameScope env tys sd cb f.henv scL _ _ hok]
  dsimp only
  unfold pushCode enterBlock enterAt
  simp only [push, run_bind, run_modify]
  rw [run_top _ _ ⟨_, rfl⟩]
  dsimp only
  have hr : env.prog.regions.toList.find? (fun r => r.body == sd.body &&
      r.blocks.contains cb.entry) = none := by
    rw [List.find?_eq_none]; intro r hr; simp [hok.reg r hr]
  rw [hr]
  simp only [run_pure]
  rw [run_setTop _ _ _ ⟨_, rfl⟩]
  simp only [withTop, hfr, scopeState, allocState, sFrame]


/-! ## The entry of a scope body -/

theorem envViews_plain {cb : Body} (h : ∀ l, isEnvL cb l = false) (caps : Array Addr) :
    envViews cb caps = [] := by
  unfold envViews
  have : ∀ (xs : List Nat) (acc : List (LocalId × Array Addr)),
      xs.foldl (fun vs l => if isEnvL cb l = true then (l, caps) :: vs else vs) acc = acc := by
    intro xs; induction xs with
    | nil => intro acc; rfl
    | cons x xs ih => intro acc; simp only [List.foldl_cons, h x]; exact ih acc
  exact this _ _


/-- Body `cb` with no parameter: the scope body without its scope capability local as a
parameter. -/
def noPars (cb : Body) : Body := { cb with params := #[] }

/-- The frame invariant does not read the parameters of the body. -/
theorem inv_noPars {tys : Tys} {cb : Body} {s : State} {f : Frame} {c i : Cells}
    (h : FrameInv tys (noPars cb) s f c i) : FrameInv tys cb s f c i :=
  ⟨h.top, h.noEnv, h.live, h.distinct, h.cell, h.init, h.refs, h.ksz, h.fsz, h.csz, h.own,
    h.vecs, h.vrefs, h.owns, h.fns, h.konts, h.scps, h.tsks.cast rfl rfl, h.lent⟩

/-- The scope body with no parameter is a body of `EntryBase` in the environment where it
is the body of the scope. -/
theorem scope_entryBase {env : Env} {tys : Tys} {sd : ScopeDecl} {cb : Body} {scL : LocalId}
    (hok : ScopeBodyOk env tys sd cb scL) :
    EntryBase (envWith env sd.body (noPars cb)) sd.body (noPars cb) := by
  have hlt : sd.body < env.prog.bodies.size := lt_of_getElem? hok.body
  refine ⟨?_, fun l hl => by simp [noPars] at hl, hok.caps, hok.kont, hok.isEnv _,
    fun l h => ?_, hok.ret, fun r hr => hok.reg r hr, hok.entry⟩
  · simp [envWith, Array.set!_eq_setIfInBounds, hlt]
  · have : cb.foreign l = true := h
    rw [hok.foreign l] at this; cases this

/-- The entry state of the scope body with no parameter has no value. -/
theorem entryI_noPars_none {env : Env} {tys : Tys} {sd : ScopeDecl} {cb : Body} {scL : LocalId}
    (hok : ScopeBodyOk env tys sd cb scL) (l : LocalId) : (entryI (noPars cb)).has l = false := by
  cases h : (entryI (noPars cb)).has l with
  | false => rfl
  | true =>
    exfalso
    obtain ⟨hne, hc⟩ := entryInit_has _ l (by
      have := h; rw [entryI, upClear_has, envClear_has] at this; simp at this; exact this.1.1)
    have hcE : (entryC (noPars cb)).has l = true := by
      rw [entryC, upClear_has, envClear_has, hc]
      simp only [Bool.true_and, Bool.and_eq_true, Bool.not_eq_true']
      exact ⟨hok.isEnv l, hok.upvarL l⟩
    rcases entry_has _ _ _ (scope_entryBase hok) l hcE with hp | hp
    · simp [parsOf, noPars] at hp
    · exact hne hp

/-- The cells at the entry of a scope body: the cells of the analysis with the scope
capability local. -/
def sEntryC (cb : Body) (scL : LocalId) : Cells := (entryC (noPars cb)).run [.live scL]

/-- The values at the entry of a scope body: only the scope capability local. -/
def sEntryI (cb : Body) (scL : LocalId) : Cells :=
  ((entryI (noPars cb)).run [.kill scL]).run (setOps scL)

/-- A `Scope` terminator (`run_scope`) gives the frame of the scope body the frame
invariant with the cells and the values at the entry (`sEntryC`, `sEntryI`); only new
cells are its cells, and the old cells keep their values. -/
theorem scope_entry (env : Env) (tys : Tys) (s : State) (f : Frame) (fs : List SFrame)
    (dest : Place) (next : BlockId) (sd : ScopeDecl) (cb : Body) (scL : LocalId)
    (hfr : s.frames = .code f :: fs) (hok : ScopeBodyOk env tys sd cb scL)
    (hks : s.kept.size ≤ s.heap.size) (hown : OwnInv s) (hlt : ∀ a, IsCell s a → a < s.heap.size) :
    let R := scopeState s f fs dest next sd cb scL
    let G := sFrame sd.body cb f.henv scL s.heap.size
    FrameInv tys cb R G (sEntryC cb scL) (sEntryI cb scL) ∧
    R.frames = .code G :: .scope s.scopes.size ::
      .code { f with pending := some ⟨dest, some next⟩ } :: fs ∧
    s.heap.size ≤ R.heap.size ∧
    (∀ a : Addr, a < s.heap.size → R.heap[a]? = s.heap[a]? ∧ R.kept.getD a false = s.kept.getD a false ∧
      R.capture.getD a false = s.capture.getD a false) ∧
    (∀ (l : LocalId) (a : Addr), G.cells[l]? = some (some a) → s.heap.size ≤ a) ∧
    R.lins = s.lins := by
  intro R G
  let s1 : State := { s with scopes := s.scopes.push { owner := s.cur, henv := f.henv } }
  have he := scope_entryBase hok
  have hown1 : OwnInv s1 := own_eq hown rfl rfl rfl rfl (Nat.le_refl _)
  obtain ⟨h1, h2, h3, h4, h5⟩ := entry_inv (envWith env sd.body (noPars cb)) tys sd.body
    (noPars cb) f.henv f dest (some next) [] s1 fs hfr he hks
    (by simp [parsOf, noPars]) (fun _ h => by simp at h) hown1 (loose_nil s1) hlt #[]
  generalize hS : callState sd.body (noPars cb) f.henv f dest (some next) [] s1 #[] = S at h1 h2 h3 h4 h5
  generalize hG0 : entryFrame sd.body (noPars cb) f.henv
    (argCells (noPars cb) [] (withTop s1 { f with pending := some ⟨dest, some next⟩ })) #[] = G0
    at h1 h2 h5
  have hI : scL < (entryI (noPars cb)).size := by rw [size_entryI]; exact hok.scLt
  have L := live_inv_st tys (noPars cb) S G0 _ _ scL h1 hI
    (by simp [freeOf, entryI_noPars_none hok]) (hok.isEnv scL)
    (by simp [capFree, entryI_noPars_none hok]) (by rw [← hG0]; simp [entryFrame])
  have hcl : scL < G0.cells.size := h1.fsz ▸ hI
  have hcell : ({ G0 with cells := G0.cells.set! scL (some S.heap.size) } : Frame).cells[scL]? =
      some (some S.heap.size) := by
    show (G0.cells.set! scL (some S.heap.size))[scL]? = _
    rw [cells_set _ _ _ _ hcl]; simp
  have hSsc : S.scopes = s1.scopes := by
    rw [← hS]; simp [callState, argCells, allocState, scopes_withTop, parsOf, noPars]
  have hScur : S.cur = s.cur := by
    rw [← hS]; simp [callState, argCells, allocState, cur_withTop, parsOf, noPars, s1]
  have St := store_scp_inv L scL S.heap.size hcell hok.kind s.scopes.size
    ⟨{ owner := s.cur, henv := f.henv }, by
        show (withTop (allocState S .moved) _).scopes[s.scopes.size]? = _
        simp [hSsc, s1, scopes_withTop, allocState],
      by show s.cur = (withTop (allocState S .moved) _).cur
         simp [cur_withTop, allocState, hScur]⟩
    (by rw [size_run]; exact hI)
  have hfr2 : (storeCell (withTop (allocState S .moved)
      { G0 with cells := G0.cells.set! scL (some S.heap.size) }) S.heap.size
      (.scope s.scopes.size)).frames =
      .code { G0 with cells := G0.cells.set! scL (some S.heap.size) } ::
        .code { f with pending := some ⟨dest, some next⟩ } :: fs := by
    simp [storeCell, withTop, allocState, h2]
  have M := inv_noPars (inv_marks St _ [.scope s.scopes.size] hfr2
    (noCells_marks (s := s) (.inr (.inr (.inr ⟨_, rfl⟩)))))
  have hSh : S.heap = s.heap.push (some .moved) := by
    rw [← hS]; simp [callState, argCells, allocState, heap_withTop, parsOf, noPars, s1]
  have eG : G = { G0 with cells := G0.cells.set! scL (some S.heap.size) } := by
    rw [← hG0, hSh]
    simp [G, sFrame, entryFrame, argCells, heap_withTop, parsOf, noPars]
    exact ⟨rfl, envViews_plain (cb := noPars cb) hok.isEnv #[]⟩
  have eR : R = { storeCell (withTop (allocState S .moved)
      { G0 with cells := G0.cells.set! scL (some S.heap.size) }) S.heap.size
      (.scope s.scopes.size) with
        frames := .code { G0 with cells := G0.cells.set! scL (some S.heap.size) } ::
          ([SFrame.scope s.scopes.size] ++
            SFrame.code { f with pending := some ⟨dest, some next⟩ } :: fs) } := by
    rw [← eG]
    have hSs : S.heap.size = s.heap.size + 1 := by rw [hSh]; simp
    rw [hSs]
    rw [← hS]
    have hp := push_set_last (s.heap.push (some Val.moved)) (some Val.moved)
      (some (Val.scope s.scopes.size))
    simp only [Array.size_push, Array.set!_eq_setIfInBounds] at hp
    simp [R, scopeState, callState, argCells, allocState, withTop, hfr, storeCell, hp, s1, parsOf,
      noPars]
    rfl
  have hRh : R.heap = (s.heap.push (some .moved)).push (some (.scope s.scopes.size)) := by
    simp [R, scopeState, allocState]
  refine ⟨by rw [eR, eG]; exact M, by rw [eR, eG]; rfl, by rw [hRh]; simp; omega, fun a ha => ?_,
    fun l a hl => ?_, by simp [R, scopeState, allocState]⟩
  · refine ⟨by rw [hRh]; simp [Array.getElem?_push, Nat.ne_of_lt ha,
      Nat.ne_of_lt (Nat.lt_succ_of_lt ha)], ?_, ?_⟩
    · simp only [R, scopeState, allocState]
      rw [getD_push_false, getD_push_false]
    · simp only [R, scopeState, allocState]
      rw [getD_push_false, getD_push_false]
  · simp only [G, sFrame] at hl
    rw [cells_set _ _ _ _ (by simp [hok.scLt])] at hl
    split at hl
    · simp at hl; omega
    rw [cells_set _ _ _ _ (by simp [hok.ret])] at hl
    split at hl
    · simp at hl; omega
    simp [Array.getElem?_replicate] at hl


/-- A local with a cell at the entry of a scope body is its result or its scope
capability local. -/
theorem scope_entryCells {env : Env} {tys : Tys} {sd : ScopeDecl} {cb : Body} {scL : LocalId}
    (hok : ScopeBodyOk env tys sd cb scL) (l : LocalId) (h : cb.entryCells.has l = true) :
    l = cb.ret ∨ l = scL := by
  unfold Body.entryCells at h
  rcases has_foldl_set _ _ _ h with h | h
  · simp only [Body.entryLocals, hok.params, hok.caps, hok.kont] at h
    simp at h
    rcases h with h | h | ⟨-, hf⟩
    · exact .inr h
    · exact .inl h
    · rw [hok.foreign] at hf; cases hf
  · simp only [Cells.has, Array.getD_eq_getD_getElem?, Array.getElem?_replicate] at h
    split at h <;> simp at h

theorem size_sEntryC (cb : Body) (scL : LocalId) : (sEntryC cb scL).size = cb.locals.size := by
  rw [sEntryC, size_run, size_entryC]; rfl

theorem size_sEntryI (cb : Body) (scL : LocalId) : (sEntryI cb scL).size = cb.locals.size := by
  rw [sEntryI, size_run, size_run, size_entryI]; rfl

/-- The cells of the analysis at the entry of a scope body are cells of `sEntryC`. -/
theorem sub_sEntryC {env : Env} {tys : Tys} {sd : ScopeDecl} {cb : Body} {scL : LocalId}
    (hok : ScopeBodyOk env tys sd cb scL) {t : Cells} (ht : Cells.Sub t cb.entryCells) :
    Cells.Sub t (sEntryC cb scL) := by
  refine ⟨by rw [ht.1, size_entryCells, size_sEntryC], fun i hi hti => ?_⟩
  have hc := ht.2 i hi hti
  have hsz : (entryC (noPars cb)).size = cb.locals.size := size_entryC _
  rcases scope_entryCells hok i hc with rfl | rfl
  · have hR : (entryC (noPars cb)).has cb.ret = true := by
      rw [entryC, upClear_has, envClear_has]
      simp only [Bool.and_eq_true, Bool.not_eq_true']
      exact ⟨⟨has_foldl_set_mem _ _ _ (by simp [Body.entryLocals, noPars]) (by simp [hok.ret, noPars]),
        hok.isEnv _⟩, hok.upvarL _⟩
    simp only [sEntryC, Cells.run, List.foldl]
    rw [Cells.has_step]
    simp [hR]
  · simp only [sEntryC, Cells.run, List.foldl]
    rw [Cells.has_step]
    simp [hsz, hok.scLt]

/-- The values of the analysis at the entry of a scope body are values of `sEntryI`. -/
theorem sub_sEntryI {env : Env} {tys : Tys} {sd : ScopeDecl} {cb : Body} {scL : LocalId}
    (hok : ScopeBodyOk env tys sd cb scL) {t : Cells} (ht : Cells.Sub t cb.entryInit) :
    Cells.Sub t (sEntryI cb scL) := by
  refine ⟨by rw [ht.1, size_entryInit, size_sEntryI], fun i hi hti => ?_⟩
  obtain ⟨hne, hc⟩ := entryInit_has cb i (ht.2 i hi hti)
  rcases scope_entryCells hok i hc with rfl | rfl
  · exact absurd rfl hne
  · rw [sEntryI, has_setOps _ _ _ (by rw [size_run, size_entryI]; exact hok.scLt)]
    simp

end Weft.Safety
