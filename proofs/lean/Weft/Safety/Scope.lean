/-
Scopes (Track M, stage M10 part 2, part 3, step 3c.2).

A `Scope` terminator makes a scope (`newScope`), pushes a `scope` mark, then a frame of
the scope body on top of the mark. The scope capability local of the body gets a new
cell that holds the scope. As for a `handle` (`Handle.lean`), the frame of the scope
body is the entry frame of the body with no parameter (`noPars`), with a new cell for
the scope capability local (`scope_entry`).
-/
import Weft.Safety.Clause
import Weft.Safety.SiteBinds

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
other locals are plain or upvar locals (step R2), and its only foreign locals are upvar
locals. -/
structure ScopeBodyOk (env : Env) (tys : Tys) (sd : ScopeDecl) (cb : Body) (scL : LocalId) :
    Prop where
  body : env.prog.bodies[sd.body]? = some cb
  params : cb.params = #[scL]
  caps : cb.caps = #[]
  kont : cb.kont = none
  scK : cb.locals[scL]?.map (·.kind) = some .ScopeCap
  plain : ∀ l < cb.locals.size, l ≠ scL →
    plainKind (cb.locals[l]?.map (·.kind)) = true ∨ upvarL cb l = true
  foreign : ∀ l, cb.foreign l = true → upvarL cb l = true
  ret : cb.ret < cb.locals.size
  retNe : cb.ret ≠ scL
  retUp : upvarL cb cb.ret = false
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
    · rcases hok.plain l hl e with h | h
      · revert h
        generalize cb.locals[l]?.map (·.kind) = ok
        rcases ok with _ | k
        · simp
        · cases k <;> simp [plainKind]
      · revert h
        unfold upvarL
        generalize cb.locals[l]?.map (·.kind) = ok
        rcases ok with _ | k
        · simp
        · cases k <;> simp
  · rw [Array.getElem?_eq_none (Nat.not_lt.mp hl)]; rfl

theorem ScopeBodyOk.scUp {env : Env} {tys : Tys} {sd : ScopeDecl} {cb : Body} {scL : LocalId}
    (hok : ScopeBodyOk env tys sd cb scL) : upOf cb scL = none := by
  unfold upOf; rw [hok.scK]

theorem ScopeBodyOk.parsOf_nil {env : Env} {tys : Tys} {sd : ScopeDecl} {cb : Body}
    {scL : LocalId} (hok : ScopeBodyOk env tys sd cb scL) : parsOf cb = [] := by
  simp [parsOf, hok.params, hok.scK]

/-- One step of the loop of `mkFrame` over the locals of a scope body: the scope
capability local `scL` gets a new cell with the scope `sv`, and an upvar local gets the
cell of its source in the site frame `f`. -/
def scpStep (cb : Body) (f : Frame) (scL : LocalId) (sv : Val) (l : LocalId)
    (p : (Array (Option Addr) × List (LocalId × Array Addr)) × State) :
    (Array (Option Addr) × List (LocalId × Array Addr)) × State :=
  if l = scL then ((p.1.1.set! l (some p.2.heap.size), p.1.2), allocState p.2 sv) else
  match upOf cb l with
  | some x => ((p.1.1.set! l (some (siteCell f x)), p.1.2), p.2)
  | none => p

theorem foldl_scpStep (cb : Body) (f : Frame) (scL : LocalId) (sv : Val) :
    ∀ (xs : List LocalId), xs.Nodup →
    ∀ (c : Array (Option Addr)) (v : List (LocalId × Array Addr)) (s : State),
    xs.foldl (fun p l => scpStep cb f scL sv l p) ((c, v), s) =
      ((xs.foldl (cellStep cb f scL s.heap.size) c, v),
        if scL ∈ xs then allocState s sv else s)
  | [], _, _, _, _ => by simp
  | x :: xs, hnd, c, v, s => by
    have hnd' := List.nodup_cons.mp hnd
    rw [List.foldl_cons, List.foldl_cons]
    by_cases e : x = scL
    · subst e
      have h1 : scpStep cb f x sv x ((c, v), s) =
          ((cellStep cb f x s.heap.size c x, v), allocState s sv) := by
        simp [scpStep, cellStep]
      rw [h1, foldl_scpStep cb f x sv xs hnd'.2,
        foldl_cellStep_a cb f x _ s.heap.size xs _ hnd'.1]
      simp [hnd'.1]
    · have h1 : scpStep cb f scL sv x ((c, v), s) = ((cellStep cb f scL s.heap.size c x, v), s) := by
        simp only [scpStep, cellStep, e, ↓reduceIte]
        cases upOf cb x <;> rfl
      rw [h1, foldl_scpStep cb f scL sv xs hnd'.2]
      simp [List.mem_cons, Ne.symm e]

/-- The frame of a scope body `b` at its entry with no lent cell: new cells for the result
and for the scope capability local `scL`, at the heap size `n` and the next address. -/
def sFrame0 (b : BodyId) (cb : Body) (henv : HEnv) (scL : LocalId) (n : Nat) : Frame :=
  { body := b, block := cb.entry, stmt := 0,
    cells := ((Array.replicate cb.locals.size none).set! cb.ret (some n)).set! scL (some (n + 1)),
    views := [], henv := henv }

/-- The frame of a scope body `b` at its entry: `sFrame0` with the lent cells of the
site frame `f` for the upvar locals (step R2). -/
def sFrame (b : BodyId) (cb : Body) (henv : HEnv) (scL : LocalId) (n : Nat) (f : Frame) : Frame :=
  lendAll (sFrame0 b cb henv scL n) (sitePairs cb f)

theorem lendAll_eq (g : Frame) (ps : List (LocalId × Addr)) :
    lendAll g ps = { g with cells := (lendAll g ps).cells, lent := (lendAll g ps).lent } := by
  induction ps generalizing g with
  | nil => rfl
  | cons p ps ih =>
    simp only [lendAll, List.foldl_cons] at ih ⊢
    rw [ih]; rfl

/-- Frame `g` with the cells `c` and the lent locals `l`. -/
def withCL (g : Frame) (c : Array (Option Addr)) (l : List LocalId) : Frame :=
  { g with cells := c, lent := l }

section
variable (b : BodyId) (cb : Body) (henv : HEnv) (scL : LocalId) (n : Nat) (f : Frame)
@[simp] theorem sFrame_body : (sFrame b cb henv scL n f).body = b := by rw [sFrame, lendAll_eq]; rfl
@[simp] theorem sFrame_block : (sFrame b cb henv scL n f).block = cb.entry := by
  rw [sFrame, lendAll_eq]; rfl
@[simp] theorem sFrame_stmt : (sFrame b cb henv scL n f).stmt = 0 := by rw [sFrame, lendAll_eq]; rfl
@[simp] theorem sFrame_views : (sFrame b cb henv scL n f).views = [] := by
  rw [sFrame, lendAll_eq]; rfl
@[simp] theorem sFrame_henv : (sFrame b cb henv scL n f).henv = henv := by
  rw [sFrame, lendAll_eq]; rfl
@[simp] theorem sFrame_owned : (sFrame b cb henv scL n f).owned = [] := by
  rw [sFrame, lendAll_eq]; rfl
@[simp] theorem sFrame_chain : (sFrame b cb henv scL n f).chain = false := by
  rw [sFrame, lendAll_eq]; rfl
@[simp] theorem sFrame_pending : (sFrame b cb henv scL n f).pending = none := by
  rw [sFrame, lendAll_eq]; rfl
@[simp] theorem sFrame_copyEnvs : (sFrame b cb henv scL n f).copyEnvs = [] := by
  rw [sFrame, lendAll_eq]; rfl
theorem sFrame_saved : (sFrame b cb henv scL n f).saved = (sFrame0 b cb henv scL n).saved := by
  rw [sFrame, lendAll_eq]
theorem sFrame_eta : sFrame b cb henv scL n f =
    withCL (sFrame0 b cb henv scL n) (sFrame b cb henv scL n f).cells (sFrame b cb henv scL n f).lent :=
  lendAll_eq _ _
end

/-- `mkFrame` of a scope body with the scope `sv` and the binds of the site frame `f`:
the result local and the scope capability local get new cells, and the upvar locals the
cells of the site. -/
theorem run_mkFrameScope (env : Env) (tys : Tys) (sd : ScopeDecl) (cb : Body) (henv : HEnv)
    (scL : LocalId) (sv : Val) (s : State) (f : Frame) (hok : ScopeBodyOk env tys sd cb scL) :
    StateT.run (ExceptT.run (mkFrame env sd.body [] henv (binds := siteBinds cb f)
      (scopeVal := some sv))) s =
      (.ok (sFrame sd.body cb henv scL s.heap.size f), allocState (allocState s .moved) sv) := by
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
  rw [run_forIn_st_mem' _ _ _ (scpStep cb f scL sv)]
  · rw [foldl_scpStep cb f scL sv _ List.nodup_range]
    have hm : scL ∈ List.range cb.locals.size := List.mem_range.mpr hok.scLt
    simp only [hm, ↓reduceIte]
    have hc : List.filterMap (fun r => if (r.body == sd.body) = true then Option.map (fun x => (x, r.value)) r.env_local
        else none) env.prog.regions.toList = [] := by
      rw [List.filterMap_eq_nil_iff]
      intro r hr
      simp [hok.reg r hr]
    simp only [hc]
    have hsz : (allocState s Val.moved).heap.size = s.heap.size + 1 := by simp [allocState]
    rw [hsz]
    rw [sFrame, lendAll_eq, lendAll_lent,
      ← cellStep_lendAll cb f scL (s.heap.size + 1) (sFrame0 sd.body cb henv scL s.heap.size)
        (by simp [sFrame0]) hok.scUp hok.scLt
        (by simp only [sFrame0]; rw [cells_set _ _ _ _ (by simp [hok.scLt])]; simp)
        ((Array.replicate cb.locals.size none).setIfInBounds cb.ret (some s.heap.size)) (by simp)
        (fun j hj => by
          simp only [sFrame0]; rw [cells_set _ _ _ _ (by simp [hok.scLt])]
          simp [Ne.symm hj, Array.set!_eq_setIfInBounds]),
      sitePairs_lent]
    simp [sFrame0]
  · intro l hl bs st
    unfold scpStep
    by_cases e : l = scL
    · subst e
      simp only [hok.scK, ↓reduceIte, run_bind, run_alloc]
      rfl
    · simp only [e, ↓reduceIte]
      have hlt := List.mem_range.mp hl
      have hlk := siteBinds_lookup cb f l
      rw [ite_eq_left hlt] at hlk
      rcases hok.plain l hlt e with h | h
      · have hu : upOf cb l = none := by
          unfold upOf
          revert h
          generalize Option.map (fun x => x.kind) cb.locals[l]? = ok
          rcases ok with _ | k
          · simp
          · cases k <;> simp [plainKind]
        rw [hu]
        revert h
        generalize Option.map (fun x => x.kind) cb.locals[l]? = ok
        rcases ok with _ | k
        · intro; rfl
        · cases k <;> first | (intro; rfl) | simp [plainKind]
      · obtain ⟨x, hx⟩ := upOf_of_upvarL h
        rw [hx]
        rw [hx] at hlk
        have hk : cb.locals[l]?.map (·.kind) = some (.Upvar x) := by
          unfold upOf at hx
          revert hx
          generalize Option.map (fun x => x.kind) cb.locals[l]? = ok
          rcases ok with _ | k
          · simp
          · cases k <;> simp
        simp only [hk, hlk, Option.map_some]
        rfl


/-- The state after a `Scope` terminator of frame `f` (M10 part 3): a new scope whose
owner is the current task, a `scope` mark on the frame, which waits, and the frame of the
scope body on top. -/
def scopeState (s : State) (f : Frame) (fs : List SFrame) (dest : Place) (next : BlockId)
    (sd : ScopeDecl) (cb : Body) (scL : LocalId) : State :=
  let f1 : Frame := { f with pending := some ⟨dest, some next⟩ }
  let s2 : State :=
    { s with scopes := s.scopes.push { owner := s.cur, henv := f.henv }
             frames := .scope s.scopes.size :: .code f1 :: fs }
  let G := sFrame sd.body cb f.henv scL s.heap.size f
  { allocState (allocState s2 .moved) (.scope s.scopes.size) with frames := .code G :: s2.frames }

/-- A `Scope` terminator of a scope body of `ScopeBodyOk`, with the site conditions. -/
theorem run_scope {tys : Tys} (env : Env) (bd : Body) (sc : ScopeId) (dest : Place)
    (next : BlockId) (u : Option BlockId) (s : State) (f : Frame) (fs : List SFrame)
    (sd : ScopeDecl) (cb : Body) (scL : LocalId) (hfr : s.frames = .code f :: fs)
    (hsd : env.prog.scopes[sc]? = some sd) (hok : ScopeBodyOk env tys sd cb scL)
    (hsite : SiteOk cb f) :
    StateT.run (ExceptT.run (execTerm env bd (.Scope sc dest next u))) s =
      (.ok (), scopeState s f fs dest next sd cb scL) := by
  have ht : TopIs s f := ⟨fs, hfr⟩
  unfold execTerm
  simp only [hsd, run_bind, run_top s f ht]
  unfold newScope
  simp only [run_bind, run_get, run_set, run_pure]
  have ht1 : TopIs { s with scopes := s.scopes.push { owner := s.cur, henv := f.henv } } f := ⟨fs, hfr⟩
  rw [run_bindsFor env sd.body cb _ f hok.body ht1 hsite]
  dsimp only
  unfold await
  simp only [run_bind, run_top _ f ht1, run_setTop _ f _ ht1]
  simp only [push, run_modify]
  rw [run_mkFrameScope env tys sd cb f.henv scL _ _ f hok]
  dsimp only
  unfold pushCode enterBlock enterAt
  simp only [push, run_bind, run_modify]
  rw [run_top _ _ ⟨_, rfl⟩]
  dsimp only
  simp only [sFrame_body, sFrame_block]
  have hr : env.prog.regions.toList.find? (fun r => r.body == sd.body &&
      r.blocks.contains cb.entry) = none := by
    rw [List.find?_eq_none]; intro r hr; simp [hok.reg r hr]
  rw [hr]
  simp only [run_pure]
  rw [run_setTop _ _ _ ⟨_, rfl⟩]
  simp only [withTop, hfr, scopeState, allocState]
  simp only [sFrame_pending, sFrame_views, sFrame_copyEnvs, sFrame_owned, sFrame_henv,
    sFrame_saved, sFrame_chain]
  conv => rhs; rw [sFrame_eta]
  simp only [withCL, sFrame0]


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
  · exact .inr (hok.foreign l h)

/-- The entry state of the scope body with no parameter has no value. -/
theorem entryI_noPars_none {env : Env} {tys : Tys} {sd : ScopeDecl} {cb : Body} {scL : LocalId}
    (hok : ScopeBodyOk env tys sd cb scL) (l : LocalId) : (entryI (noPars cb)).has l = false := by
  cases h : (entryI (noPars cb)).has l with
  | false => rfl
  | true =>
    exfalso
    have h' := h
    rw [entryI, upClear_has, envClear_has] at h'
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h'
    obtain ⟨hne, hc⟩ := entryInit_has _ l h'.1.1
    have hcE : (entryC (noPars cb)).has l = true := by
      rw [entryC, upClear_has, envClear_has, hc]
      simp only [Bool.true_and, Bool.and_eq_true, Bool.not_eq_true']
      exact ⟨hok.isEnv l, h'.2⟩
    rcases entry_has _ _ _ (scope_entryBase hok) l hcE with hp | hp
    · simp [parsOf, noPars] at hp
    · exact hne hp

/-- The upvar locals of `cb`, the first local first. -/
def upLocals (cb : Body) : List LocalId :=
  (List.range cb.locals.size).filter fun l => (upOf cb l).isSome

/-- The `live` operations of the upvar locals of `cb`, in the order of `lendAll`. -/
def upOps (cb : Body) : List CellOp := (upLocals cb).reverse.map .live

theorem lendOps_sitePairs (cb : Body) (f : Frame) : lendOps (sitePairs cb f) = upOps cb := by
  rw [lendOps, upOps, upLocals, ← pairsA_fst, sitePairs_eq, List.map_reverse, List.map_reverse,
    List.map_map]
  rfl

theorem has_lives (u : Cells) (j : LocalId) :
    ∀ xs : List LocalId, (∀ l ∈ xs, l < u.size) →
    (u.run (xs.map .live)).has j = (decide (j ∈ xs) || u.has j) := by
  intro xs
  induction xs generalizing u with
  | nil => intro _; simp; rfl
  | cons x xs ih =>
    intro hlt
    have hx : x < u.size := hlt x (List.mem_cons_self ..)
    have e : u.run ((x :: xs).map .live) = (u.run [.live x]).run (xs.map .live) := rfl
    rw [e, ih _ (fun l hl => by rw [size_run]; exact hlt l (List.mem_cons_of_mem _ hl)),
      has_live u x j hx]
    by_cases h1 : x = j
    · subst h1; simp
    · simp [h1, Ne.symm h1]

theorem has_upOps (cb : Body) (u : Cells) (hu : u.size = cb.locals.size) (j : LocalId) :
    (u.run (upOps cb)).has j = ((upOf cb j).isSome || u.has j) := by
  rw [upOps, has_lives u j _ (fun l hl => by
    have := (List.mem_filter.mp (List.mem_reverse.mp hl)).1
    rw [hu]; exact List.mem_range.mp this)]
  congr 1
  simp only [upLocals, List.mem_reverse, List.mem_filter, List.mem_range]
  cases h : upOf cb j with
  | none => simp
  | some x => simp [upOf_lt h]

/-- The cells at the entry of a scope body with no lent cell: the cells of the analysis
with the scope capability local. -/
def sEntryC0 (cb : Body) (scL : LocalId) : Cells := (entryC (noPars cb)).run [.live scL]

/-- The values at the entry of a scope body with no lent cell: only the scope capability
local. -/
def sEntryI0 (cb : Body) (scL : LocalId) : Cells :=
  ((entryI (noPars cb)).run [.kill scL]).run (setOps scL)

/-- The cells at the entry of a scope body: `sEntryC0` and the upvar locals (step R2). -/
def sEntryC (cb : Body) (scL : LocalId) : Cells := (sEntryC0 cb scL).run (upOps cb)

/-- The values at the entry of a scope body: the scope capability local and the upvar
locals (step R2). -/
def sEntryI (cb : Body) (scL : LocalId) : Cells := (sEntryI0 cb scL).run (upOps cb)

/-- The site conditions of the lent cells of a scope body `cb` at a `Scope` of frame `f`
in state `s`: each source local has a cell and no view, the sources are distinct, and the
cell of a source has a value of the kind of the upvar local and no `kept` mark. -/
structure LendOk (tys : Tys) (cb : Body) (s : State) (f : Frame) : Prop where
  site : SiteOk cb f
  src : ∀ l₁ l₂ x, upOf cb l₁ = some x → upOf cb l₂ = some x → l₁ = l₂
  val : ∀ l x a, upOf cb l = some x → f.cells[x]? = some (some a) →
    ∃ k v, kindOf tys cb l = some k ∧ s.heap[a]? = some (some v) ∧ ValOk k v ∧
      s.kept.getD a false = false
  distinct : ∀ (x₁ x₂ : LocalId) (a : Addr), f.cells[x₁]? = some (some a) →
    f.cells[x₂]? = some (some a) → x₁ = x₂

/-- The checked conditions on the upvar locals of a scope body `cb` at a `Scope` of body
`bd` with the values `i` (step R2): each source local has a value of the kind of the upvar
local, no `kept` mark and is not an environment local, and no two upvar locals have the
same source. -/
structure UpSite (tys : Tys) (bd cb : Body) (i : Cells) : Prop where
  init : ∀ l x, upOf cb l = some x → i.has x = true
  kind : ∀ l x, upOf cb l = some x → ∃ k, kindOf tys bd x = some k ∧ kindOf tys cb l = some k
  kept : ∀ l x, upOf cb l = some x → keptL bd x = false
  env : ∀ l x, upOf cb l = some x → isEnvL bd x = false
  src : ∀ l₁ l₂ x, upOf cb l₁ = some x → upOf cb l₂ = some x → l₁ = l₂

/-- The checked conditions and the frame invariant of the site give `LendOk`. -/
theorem lendOk_of_site {tys : Tys} {bd cb : Body} {s : State} {f : Frame} {c i : Cells}
    (hinv : FrameInv tys bd s f c i) (hvw : ViewVals tys bd s f) (hu : UpSite tys bd cb i) :
    LendOk tys cb s f := by
  have hval : ∀ l x, upOf cb l = some x → ∃ a v k, f.cells[x]? = some (some a) ∧
      s.heap[a]? = some (some v) ∧ kindOf tys bd x = some k ∧ kindOf tys cb l = some k ∧
      ValOk k v := by
    intro l x hx
    obtain ⟨k, hk, hk'⟩ := hu.kind l x hx
    obtain ⟨a, v, k', ha, hv, hk2, hvk⟩ := hinv.init x (hu.init l x hx) (refKindOf_of_kind hk)
      (vecOf_of_kind hk) (vrefOf_of_kind hk) (ownOf_of_kind hk) (fnOf_of_kind hk)
      (kontOf_of_kind hk) (scpOf_of_kind hk) (tskOf_of_kind hk)
    rw [hk] at hk2; cases hk2
    exact ⟨a, v, k, ha, hv, hk, hk', hvk⟩
  refine ⟨fun l x hx => ⟨?_, ?_⟩, hu.src, fun l x a hx ha => ?_, hinv.distinct⟩
  · cases e : f.views.lookup x with
    | none => rfl
    | some caps => have := hvw.keys x caps e; rw [hu.env l x hx] at this; cases this
  · obtain ⟨a, -, -, ha, -⟩ := hval l x hx
    exact ⟨a, ha⟩
  · obtain ⟨a', v, k, ha', hv, -, hk', hvk⟩ := hval l x hx
    rw [ha] at ha'; cases ha'
    refine ⟨k, v, hk', hv, hvk, ?_⟩
    rcases (hinv.live x a ha).1 with h | h
    · exact h
    · rw [hu.kept l x hx] at h; cases h

/-- A `Scope` terminator (`run_scope`) gives the frame of the scope body the frame
invariant with the cells and the values at the entry (`sEntryC`, `sEntryI`); only new
cells are its cells, and the old cells keep their values. -/
theorem scope_entry (env : Env) (tys : Tys) (s : State) (f : Frame) (fs : List SFrame)
    (dest : Place) (next : BlockId) (sd : ScopeDecl) (cb : Body) (scL : LocalId)
    (hfr : s.frames = .code f :: fs) (hok : ScopeBodyOk env tys sd cb scL)
    (hks : s.kept.size ≤ s.heap.size) (hown : OwnInv s) (hlt : ∀ a, IsCell s a → a < s.heap.size)
    (hlend : LendOk tys cb s f) :
    let R := scopeState s f fs dest next sd cb scL
    let G := sFrame sd.body cb f.henv scL s.heap.size f
    FrameInv tys cb R G (sEntryC cb scL) (sEntryI cb scL) ∧
    R.frames = .code G :: .scope s.scopes.size ::
      .code { f with pending := some ⟨dest, some next⟩ } :: fs ∧
    s.heap.size ≤ R.heap.size ∧
    (∀ a : Addr, a < s.heap.size → R.heap[a]? = s.heap[a]? ∧ R.kept.getD a false = s.kept.getD a false ∧
      R.capture.getD a false = s.capture.getD a false) ∧
    (∀ (l : LocalId) (a : Addr), G.cells[l]? = some (some a) →
      (l ∉ G.lent ∧ s.heap.size ≤ a) ∨ (l ∈ G.lent ∧ ∃ x : LocalId, f.cells[x]? = some (some a))) ∧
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
  have eG1 : ({ G0 with cells := G0.cells.set! scL (some S.heap.size) } : Frame) =
      sFrame0 sd.body cb f.henv scL s.heap.size := by
    rw [← hG0, hSh]
    simp [sFrame0, entryFrame, argCells, heap_withTop, parsOf, noPars]
    exact ⟨rfl, envViews_plain (cb := noPars cb) hok.isEnv #[]⟩
  generalize hG1 : ({ G0 with cells := G0.cells.set! scL (some S.heap.size) } : Frame) = G1 at M eG1
  generalize hps : sitePairs cb f = ps
  have eG : G = lendAll G1 ps := by rw [eG1, ← hps]; rfl
  let f1 : Frame := { f with pending := some ⟨dest, some next⟩ }
  let R1 : State := { storeCell (withTop (allocState S .moved) G1) S.heap.size
      (.scope s.scopes.size) with
        frames := .code G1 :: ([SFrame.scope s.scopes.size] ++ SFrame.code f1 :: fs) }
  have eR : R = withTop R1 (lendAll G1 ps) := by
    rw [← eG]
    have hSs : S.heap.size = s.heap.size + 1 := by rw [hSh]; simp
    simp only [R1]
    rw [hSs, eG1]
    rw [← hS]
    have hp := push_set_last (s.heap.push (some Val.moved)) (some Val.moved)
      (some (Val.scope s.scopes.size))
    simp only [Array.size_push, Array.set!_eq_setIfInBounds] at hp
    simp [R, G, scopeState, callState, argCells, allocState, withTop, hfr, storeCell, hp, s1, parsOf,
      noPars]
    rfl
  have hRh : R.heap = (s.heap.push (some .moved)).push (some (.scope s.scopes.size)) := by
    simp [R, scopeState, allocState]
  have hR1h : R1.heap = R.heap := by rw [eR, heap_withTop]
  have hR1k : R1.kept = R.kept := by rw [eR, kept_withTop]
  have hRk : R.kept = (s.kept.push false).push false := by simp [R, scopeState, allocState]
  have hG1c : ∀ j : LocalId, G1.cells[j]? = (((Array.replicate cb.locals.size (none : Option Addr)).set! cb.ret
      (some s.heap.size)).set! scL (some (s.heap.size + 1)))[j]? := by
    intro j; rw [eG1]; rfl
  have hG1l : G1.lent = [] := by rw [eG1]; rfl
  have hG1new : ∀ (l : LocalId) (a : Addr), G1.cells[l]? = some (some a) → s.heap.size ≤ a := by
    intro l a hl
    rw [hG1c] at hl
    rw [cells_set _ _ _ _ (by simp [hok.scLt])] at hl
    split at hl
    · simp at hl; rw [← hl]; exact Nat.le_succ _
    rw [cells_set _ _ _ _ (by simp [hok.ret])] at hl
    split at hl
    · simp at hl; rw [← hl]; exact Nat.le_refl _
    simp [Array.getElem?_replicate] at hl
  have hsz : s.heap.size ≤ R.heap.size := by rw [hRh]; simp; omega
  have hold : ∀ a : Addr, a < s.heap.size → R.heap[a]? = s.heap[a]? ∧
      R.kept.getD a false = s.kept.getD a false := by
    intro a ha
    refine ⟨by rw [hRh]; simp [Array.getElem?_push, Nat.ne_of_lt ha,
      Nat.ne_of_lt (Nat.lt_succ_of_lt ha)], ?_⟩
    rw [hRk, getD_push_false, getD_push_false]
  -- The pairs of the site.
  have hpair : ∀ p ∈ ps, ∃ x, upOf cb p.1 = some x ∧ f.cells[x]? = some (some p.2) := by
    intro p hp
    rw [← hps] at hp
    obtain ⟨x, hx, e⟩ := sitePairs_mem hp
    obtain ⟨-, a, ha⟩ := hlend.site p.1 x hx
    exact ⟨x, hx, by rw [e, siteCell_eq ha]; exact ha⟩
  have hn1 : (ps.map Prod.fst).Nodup := by rw [← hps]; exact sitePairs_nodup1 cb f
  have hn2 : (ps.map Prod.snd).Nodup := by
    have h1 := List.pairwise_map.mp hn1
    refine List.pairwise_map.mpr (h1.imp_of_mem fun {p q} hp hq hne e => hne ?_)
    obtain ⟨x, hx, hxa⟩ := hpair p hp
    obtain ⟨y, hy, hya⟩ := hpair q hq
    rw [e] at hxa
    have := hlend.distinct x y _ hxa hya
    subst this
    exact hlend.src _ _ _ hx hy
  have hni : ∀ r : LocalId, (sEntryI0 cb scL).has r = true →
      (refKindOf tys cb r).isSome = false ∧ (vrefOf tys cb r).isSome = false ∧
      fnOf tys cb r = false := by
    intro r hr
    have hr' : r = scL := by
      rw [sEntryI0, has_setOps _ _ _ (by rw [size_run, size_entryI]; exact hok.scLt)] at hr
      split at hr
      · rename_i e; exact e.symm
      · rw [has_kill _ _ _ (by rw [size_entryI]; exact hok.scLt)] at hr
        split at hr
        · cases hr
        · rw [entryI_noPars_none hok] at hr; cases hr
    subst hr'
    exact ⟨by rw [refKindOf_of_scp hok.kind]; rfl, by rw [vrefOf_of_scp hok.kind]; rfl,
      fnOf_of_scp hok.kind⟩
  have B := bindAll_inv (tys := tys) (bd := cb) ps R1 G1 _ _ M hn1 hn2 (fun p hp => ?_) hni
  · have hops : lendOps ps = upOps cb := by rw [← hps]; exact lendOps_sitePairs cb f
    rw [hops] at B
    refine ⟨by rw [eR, eG]; exact B, by simp [R, G, scopeState, allocState], hsz,
      fun a ha => ⟨(hold a ha).1, (hold a ha).2, ?_⟩, fun l a hl => ?_,
      by simp [R, scopeState, allocState]⟩
    · simp only [R, scopeState, allocState]
      rw [getD_push_false, getD_push_false]
    · have hsz1 : ∀ p ∈ ps, p.1 < G1.cells.size := fun p hp => by
        obtain ⟨x, hx, -⟩ := hpair p hp
        rw [eG1]; simp [sFrame0]; exact upOf_lt hx
      have hlent : ∀ l, l ∈ G.lent → (upOf cb l).isSome = true := fun l hm => by
        rw [eG, lendAll_lent, hG1l, List.append_nil, ← hps, sitePairs_lent, lentOf_siteBinds] at hm
        exact (List.mem_filter.mp hm).2
      rw [eG, lendAll_cells _ _ hsz1] at hl
      have hlk := sitePairs_reverse_lookup cb f l
      rw [hps] at hlk
      cases hq : ps.reverse.lookup l with
      | some b =>
        simp only [hq, Option.some.injEq] at hl
        rw [hq] at hlk
        split at hlk
        · cases hu : upOf cb l with
          | none => rw [hu] at hlk; cases hlk
          | some x =>
            rw [hu] at hlk
            simp only [Option.map_some, Option.some.injEq] at hlk
            obtain ⟨-, c, hc⟩ := hlend.site l x hu
            rw [siteCell_eq hc] at hlk
            subst hlk; subst hl
            refine .inr ⟨?_, x, hc⟩
            rw [eG, lendAll_lent, hG1l, List.append_nil, ← hps, sitePairs_lent, lentOf_siteBinds]
            rename_i hln
            exact List.mem_filter.mpr ⟨List.mem_range.mpr hln, by simp [hu]⟩
        · cases hlk
      | none =>
        simp only [hq] at hl
        refine .inl ⟨fun hm => ?_, hG1new l a hl⟩
        obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (hlent l hm)
        rw [hq, ite_eq_left (upOf_lt hx), hx] at hlk
        cases hlk
  · obtain ⟨x, hx, hxa⟩ := hpair p hp
    have halt : p.2 < s.heap.size := hlt p.2 (.inl ⟨.code f, by rw [hfr]; exact List.mem_cons_self ..,
      x, (cellOf_code f x p.2).mpr hxa⟩)
    obtain ⟨k, v, hk, hv, hvk, hka⟩ := hlend.val p.1 x p.2 hx hxa
    have hpl := upOf_lt hx
    have hne1 : p.1 ≠ scL := fun e => by rw [e, hok.scUp] at hx; cases hx
    have hne2 : p.1 ≠ cb.ret := fun e => by
      have := upvarL_of_upOf hx; rw [e, hok.retUp] at this; cases this
    refine ⟨by simp only [size_run, size_entryI]; exact hpl, fun b hb => ?_,
      upvarL_of_upOf hx, isEnvL_of_upOf hx,
      ⟨k, v, hk, by rw [hR1h, (hold _ halt).1]; exact hv, hvk⟩,
      by rw [hR1k, (hold _ halt).2]; exact hka,
      fun j hj => absurd (hG1new j _ hj) (Nat.not_le.mpr halt),
      ⟨.code f1, by simp [R1], x, (cellOf_code f1 x p.2).mpr hxa⟩⟩
    rw [hG1c, cells_set _ _ _ _ (by simp [hok.scLt]), ite_eq_right (Ne.symm hne1),
      cells_set _ _ _ _ (by simp [hok.ret]), ite_eq_right (Ne.symm hne2)] at hb
    simp [Array.getElem?_replicate] at hb

/-- A local with a cell at the entry of a scope body is its result, its scope capability
local or an upvar local. -/
theorem scope_entryCells {env : Env} {tys : Tys} {sd : ScopeDecl} {cb : Body} {scL : LocalId}
    (hok : ScopeBodyOk env tys sd cb scL) (l : LocalId) (h : cb.entryCells.has l = true) :
    l = cb.ret ∨ l = scL ∨ upvarL cb l = true := by
  unfold Body.entryCells at h
  rcases has_foldl_set _ _ _ h with h | h
  · simp only [Body.entryLocals, hok.params, hok.caps, hok.kont] at h
    simp at h
    rcases h with h | h | ⟨-, hf⟩
    · exact .inr (.inl h)
    · exact .inl h
    · exact .inr (.inr (hok.foreign l hf))
  · simp only [Cells.has, Array.getD_eq_getD_getElem?, Array.getElem?_replicate] at h
    split at h <;> simp at h

theorem size_sEntryC0 (cb : Body) (scL : LocalId) : (sEntryC0 cb scL).size = cb.locals.size := by
  rw [sEntryC0, size_run, size_entryC]; rfl

theorem size_sEntryI0 (cb : Body) (scL : LocalId) : (sEntryI0 cb scL).size = cb.locals.size := by
  rw [sEntryI0, size_run, size_run, size_entryI]; rfl

theorem size_sEntryC (cb : Body) (scL : LocalId) : (sEntryC cb scL).size = cb.locals.size := by
  rw [sEntryC, size_run, size_sEntryC0]

theorem size_sEntryI (cb : Body) (scL : LocalId) : (sEntryI cb scL).size = cb.locals.size := by
  rw [sEntryI, size_run, size_sEntryI0]

/-- The cells of the analysis at the entry of a scope body are cells of `sEntryC`. -/
theorem sub_sEntryC {env : Env} {tys : Tys} {sd : ScopeDecl} {cb : Body} {scL : LocalId}
    (hok : ScopeBodyOk env tys sd cb scL) {t : Cells} (ht : Cells.Sub t cb.entryCells) :
    Cells.Sub t (sEntryC cb scL) := by
  refine ⟨by rw [ht.1, size_entryCells, size_sEntryC], fun i hi hti => ?_⟩
  have hc := ht.2 i hi hti
  have hsz : (entryC (noPars cb)).size = cb.locals.size := size_entryC _
  rw [sEntryC, has_upOps cb _ (size_sEntryC0 cb scL)]
  rcases scope_entryCells hok i hc with rfl | rfl | hu
  · have hR : (entryC (noPars cb)).has cb.ret = true := by
      rw [entryC, upClear_has, envClear_has]
      simp only [Bool.and_eq_true, Bool.not_eq_true']
      exact ⟨⟨has_foldl_set_mem _ _ _ (by simp [Body.entryLocals, noPars]) (by simp [hok.ret, noPars]),
        hok.isEnv _⟩, hok.retUp⟩
    rw [sEntryC0, has_live_mono _ _ _ hR]; simp
  · rw [sEntryC0, has_live _ _ _ (by rw [hsz]; exact hok.scLt)]; simp
  · obtain ⟨x, hx⟩ := upOf_of_upvarL hu
    simp [hx]

/-- The values of the analysis at the entry of a scope body are values of `sEntryI`. -/
theorem sub_sEntryI {env : Env} {tys : Tys} {sd : ScopeDecl} {cb : Body} {scL : LocalId}
    (hok : ScopeBodyOk env tys sd cb scL) {t : Cells} (ht : Cells.Sub t cb.entryInit) :
    Cells.Sub t (sEntryI cb scL) := by
  refine ⟨by rw [ht.1, size_entryInit, size_sEntryI], fun i hi hti => ?_⟩
  obtain ⟨hne, hc⟩ := entryInit_has cb i (ht.2 i hi hti)
  rw [sEntryI, has_upOps cb _ (size_sEntryI0 cb scL)]
  rcases scope_entryCells hok i hc with rfl | rfl | hu
  · exact absurd rfl hne
  · rw [sEntryI0, has_setOps _ _ _ (by rw [size_run, size_entryI]; exact hok.scLt)]
    simp
  · obtain ⟨x, hx⟩ := upOf_of_upvarL hu
    simp [hx]

end Weft.Safety
