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
    (hlt : ∃ sc : ScopeRec, s.scopes[k]? = some sc ∧ sc.owner = s.cur ∧ sc.henv = f.henv) (hsz : l < i.size) :
    FrameInv tys bd (storeCell s a (.scope k)) f c (i.run (setOps l)) := by
  have hasz : a < s.heap.size := addr_lt h ha
  have hi : ∀ l' : LocalId, (i.run (setOps l)).has l' = true → l' ≠ l → i.has l' = true :=
    fun l' hl' hne => by rw [has_setOps i l l' hsz] at hl'; simpa [Ne.symm hne] using hl'
  refine ⟨topIs_storeCell s f a _ h.top, h.noEnv, ?_, h.distinct, h.cell, ?_, ?_,
    by simpa [storeCell] using h.ksz, by rw [size_run]; exact h.fsz, by rw [size_run]; exact h.csz,
    own_store_flat h.own (isCell_top h.top ha) hasz (flat_scope k) (linOk_none rfl),
    vecs_storeCell h ha hasz (.inl (vecOf_of_scp hk)) hi,
    vrefs_storeCell h ha hasz (.inl (vrefOf_of_scp hk)) hi
      (fun _ _ _ _ _ _ hp => absurd hp (vecPath_none (vecOf_of_scp hk) (ownOf_of_scp hk))),
    owns_storeCell h ha hasz (.inl (ownOf_of_scp hk)) hi,
    fns_storeCell h ha hasz (.inl (fnOf_of_scp hk)) hi (fun _ hx => has_setOps_mono hsz hx)
      (fun hv => by rw [vecOf_of_scp hk] at hv; cases hv),
    kontsAt_storeCell h ha hasz (.inl (kontOf_of_scp hk)) hi, ?_,
    tsksAt_storeCell h ha hasz (.inl (tskOf_of_scp hk)) hi (fun _ e => by cases e)
      (.inl (tskOf_of_scp hk)), h.lent,
    flatv_storeCell h ha hasz (fun k' hk' _ => by rw [kindOf_of_scp hk] at hk'; cases hk'),
    itrs_set h ha hasz hsz (itrOf_of_scp hk)
      fun _ _ _ _ => not_heavyL (vecOf_of_scp hk) (ownOf_of_scp hk),
    srefs_set h ha hasz hsz (srefOf_of_scp hk),
    kmall_storeCell h.kmall hasz ha h.distinct (by kont_no)⟩
  · intro l' a' ha'
    obtain ⟨hk', v', hv', hf'⟩ := h.live l' a' ha'
    refine ⟨hk', ?_⟩
    rw [heap_storeCell s a a' _ hasz]
    by_cases he : a = a'
    · subst he; obtain rfl := h.distinct l l' a ha ha'
      exact ⟨_, by simp, cellVal_of (noLin_scope k) (vrefOf_of_scp hk)⟩
    · simp only [he, ↓reduceIte]; exact ⟨v', hv', hf'⟩
  · intro l' hl' hn hvn hvr ho hf hkt hsct htkt hitr hsr
    by_cases he : l' = l
    · subst he; rw [hk] at hsct; cases hsct
    obtain ⟨a', v', k', ha', hv', hk', hvk⟩ := h.init l' (hi l' hl' he) hn hvn hvr ho hf hkt hsct htkt hitr hsr
    refine ⟨a', v', k', ha', ?_, hk', hvk⟩
    rw [heap_storeCell s a a' _ hasz]
    have : a ≠ a' := fun hh => he (h.distinct l' l a (hh ▸ ha') ha)
    simp only [this, ↓reduceIte]; exact hv'
  · intro r hr hrk
    have hne : r ≠ l := fun e => by subst e; rw [refKindOf_of_scp hk] at hrk; cases hrk
    obtain ⟨b, v, hb, hv, hra⟩ := h.refs r (hi r hr hne) hrk
    have hab : a ≠ b := fun hh => hne (h.distinct r l a (hh ▸ hb) ha)
    refine ⟨b, v, hb, by rw [heap_storeCell s a b _ hasz]; simp [hab, hv],
      refAt_heap hra (.of_eq rfl) ?_ ?_ ?_⟩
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
    · intro _ b' hl _
      exact bufKeep_storeCell h.own (isCell_top h.top ha) (hl.isCell h.top)
        (hl.ne ha (fun x y h1 h2 => h.distinct x l y h1 h2) fun _ hh => by
          rw [vecOf_of_scp hk, ownOf_of_scp hk] at hh; simp at hh)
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

/-- Body `cb` with no parameter: the scope body without its scope capability local as a
parameter. -/
def noPars (cb : Body) : Body := { cb with params := #[] }

/-- The frame invariant does not read the parameters of the body. -/
theorem inv_noPars {tys : Tys} {cb : Body} {s : State} {f : Frame} {c i : Cells}
    (h : FrameInv tys (noPars cb) s f c i) : FrameInv tys cb s f c i :=
  ⟨h.top, h.noEnv, h.live, h.distinct, h.cell, h.init, h.refs, h.ksz, h.fsz, h.csz, h.own,
    h.vecs, h.vrefs, h.owns, h.fns, h.konts, h.scps, h.tsks.cast rfl rfl, h.lent, h.flatv, h.itrs, h.srefs, h.kmall⟩

/-- The scope body with no parameter is a body of `EntryBase` in the environment where it
is the body of the scope. -/
theorem scope_entryBase {env : Env} {tys : Tys} {sd : ScopeDecl} {cb : Body} {scL : LocalId}
    (hok : ScopeBodyOk env tys sd cb scL) :
    EntryBase (envWith env sd.body (noPars cb)) sd.body (noPars cb) := by
  have hlt : sd.body < env.prog.bodies.size := lt_of_getElem? hok.body
  refine ⟨?_, fun l hl => by simp [noPars] at hl, hok.caps, hok.kont, hok.isEnv _,
    fun l h => ?_, hok.ret, fun r hr => hok.reg r hr, hok.entry, hok.retUp⟩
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
  have hown1 : OwnInv s1 := own_eq hown rfl rfl rfl rfl (linsUp_of_eq rfl)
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
    (by unfold upvarL; first | rw [hok.scK] | simp [noPars, hok.scK])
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
         simp [cur_withTop, allocState, hScur],
      by show f.henv = G0.henv; rw [← hG0]; rfl⟩
    (by rw [size_run]; exact hI)
  have hfr2 : (storeCell (withTop (allocState S .moved)
      { G0 with cells := G0.cells.set! scL (some S.heap.size) }) S.heap.size
      (.scope s.scopes.size)).frames =
      .code { G0 with cells := G0.cells.set! scL (some S.heap.size) } ::
        .code { f with pending := some ⟨dest, some next⟩ } :: fs := by
    simp [storeCell, withTop, allocState, h2]
  have M := inv_noPars (inv_marks St _ [.scope s.scopes.size] hfr2
    (noCells_marks (s := s) (.inr (.inr (.inr (.inl ⟨_, rfl⟩))))))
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
  have hni : ∀ r : LocalId, (sEntryI0 cb scL).has r = true →
      (refKindOf tys cb r).isSome = false ∧ (vrefOf tys cb r).isSome = false ∧
      fnOf tys cb r = false ∧ (itrOf tys cb r).isSome = false ∧
      (srefOf tys cb r).isSome = false := by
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
      fnOf_of_scp hok.kind, by rw [itrOf_of_scp hok.kind]; rfl,
        by rw [srefOf_of_scp hok.kind]; rfl⟩
  obtain ⟨B, hcells⟩ := lend_site (s := s) (f := f) (R1 := R1) M hlend
    (fun a ha => by rw [hR1h]; exact (hold a ha).1)
    (fun x a hx => hlt a (.inl ⟨.code f, by rw [hfr]; exact List.mem_cons_self .., x,
      (cellOf_code f x a).mpr hx⟩))
    hG1l (by simp only [size_run, size_entryI]; rfl)
    (fun l a hl => ⟨hG1new l a hl, by
      cases hu : upOf cb l with
      | none => rfl
      | some x =>
        have hne1 : l ≠ scL := fun e => by rw [e, hok.scUp] at hu; cases hu
        have hne2 : l ≠ cb.ret := fun e => by
          have := upvarL_of_upOf hu; rw [e, hok.retUp] at this; cases this
        rw [hG1c, cells_set _ _ _ _ (by simp [hok.scLt]), ite_eq_right (Ne.symm hne1),
          cells_set _ _ _ _ (by simp [hok.ret]), ite_eq_right (Ne.symm hne2)] at hl
        simp [Array.getElem?_replicate] at hl⟩)
    ⟨.code f1, by simp [R1], fun x a hx => (cellOf_code f1 x a).mpr hx⟩ hni
  rw [hps] at B hcells
  refine ⟨by rw [eR, eG]; exact B, by simp [R, G, scopeState, allocState], hsz,
    fun a ha => ⟨(hold a ha).1, (hold a ha).2, ?_⟩, fun l a hl => ?_,
    by simp [R, scopeState, allocState]⟩
  · simp only [R, scopeState, allocState]
    rw [getD_push_false, getD_push_false]
  · rw [eG] at hl ⊢; exact hcells l a hl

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
