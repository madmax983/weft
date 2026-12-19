/-
A clause that returns while its continuation is fresh (Track M, stage M9 step D part 4).

The `Return` of the clause frame gives the result to the clause mark of the fresh
continuation `k`. `deliver` drops `k` and puts its parked frames into an unwinding that
delivers the result on the frame `g` that waits at the `handle` (`freshDrop`). The stack
then has the invariant `UnwD`: the unwinding (`UnwInvR` with the frames `g :: fs` below
it), and `g` waits with its invariant (`Waits`, `Chain`). Each step of the unwinding keeps
the frames below it (`RestKeep`, part 4b), so `unwD_step` keeps `UnwD`. At the end the
value goes to `g` (`deliver_waits`), and `checkInterrupt` finds nothing to do: the stack
has the invariant `StackInv0` again (`unwD_end`).
-/
import Weft.Safety.Fail
namespace Weft.Safety
open Weft.Sem Weft.IR

/-- The state after `deliver` of `v` to the clause mark of the fresh continuation `k`
(M9 step D part 4): the parked frames of `k` go into an unwinding, and `k` is dropped. -/
def freshDrop (s : State) (k : Nat) (r : ContRec) (g : Frame) (rest : List SFrame) (v : Val) :
    State :=
  { s with frames := .unwind r.frames [] (.deliver v) false [] :: .code g :: rest,
           conts := (s.conts.set! k { r with frames := [] }).set! k
             { r with frames := [], st := .dropped } }

/-- The stack while the parked frames of a dropped continuation unwind (M9 step D part
4): an unwinding that delivers `v` is on the frame `g`, which waits at a `handle` with
the frames `fs` below it. The value `v` fits the destination local `l` of `g`. -/
def UnwD (env : Env) (tys : Tys) (B : BodyId → Prop) (ann : BodyId → CellAnn × CellAnn)
    (s : State) : Prop :=
  ∃ (v : Val) (g : Frame) (fs : List SFrame) (b : BodyId) (bd : Body) (l : LocalId)
    (n : BlockId) (k : VTy),
    UnwInvR env (.deliver v) (.code g :: fs) s ∧ Waits env tys B ann s g fs b ∧
    Chain env tys B ann s g.body g.henv fs ∧ (∀ p ∈ g.henv, p.2 < s.nextId) ∧
    s.kept.size ≤ s.heap.size ∧ env.prog.bodies[g.body]? = some bd ∧
    g.pending = some ⟨⟨l, #[]⟩, some n⟩ ∧ kindOf tys bd l = some k ∧ ValOk k v ∧
    env.tys = tys

theorem deliver_clause_fresh (env : Env) (s : State) (k : Nat) (r : ContRec) (g : Frame)
    (rest : List SFrame) (v : Val) (hfr : s.frames = .clause k :: .code g :: rest)
    (hr : s.conts[k]? = some r) (hst : r.st = .fresh) :
    StateT.run (ExceptT.run (deliver env v)) s = (.ok (), freshDrop s k r g rest v) := by
  unfold deliver
  rw [deepFuel_succ]
  unfold deliver.go
  simp only [run_bind, run_get, hfr]
  rw [run_pop _ _ _ hfr]
  have hk : k < s.conts.size := lt_of_getElem? hr
  unfold takeFrames dropNow
  simp only [run_bind, run_get, hr, run_modify, run_pure]
  have h1 : (s.conts.set! k { r with frames := [] })[k]? = some { r with frames := [] } := by
    simp [Array.set!_eq_setIfInBounds, hk]
  rw [h1]
  have hst' : ({ r with frames := [] } : ContRec).st == ContSt.fresh := by show (r.st == _) = true; rw [hst]; rfl
  simp only [hst', ↓reduceIte, run_modify, run_pure, run_bind]
  rfl

theorem heap_endState_congr {s t : State} (h : t.heap = s.heap) (xs : List Addr) :
    (endState t xs).heap = (endState s xs).heap := by
  unfold endState
  rw [h]
  generalize s.heap = H
  induction xs generalizing s t with
  | nil => exact h
  | cons a xs ih =>
    simp only [List.foldl_cons]
    refine ih ?_
    simp only [dropState, freeState]
    congr 1
    have hf : ∀ (ys : List Addr) (t s : State), t.heap = s.heap →
        (List.foldl freeState t ys).heap = (List.foldl freeState s ys).heap := by
      intro ys
      induction ys with
      | nil => intro t s h; exact h
      | cons b ys ih => intro t s h; exact ih _ _ (by simp only [freeState, h])
    exact hf _ t s h

/-- `Return` of the frame of a clause whose continuation is fresh (M9 step D part 4):
the own cells of the frame are dropped, and the parked frames go into an unwinding that
delivers the result to the frame below the clause mark. -/
theorem run_clause_return (env : Env) (cb : Body) (s : State) (f g : Frame) (k : Nat)
    (r : ContRec) (rest : List SFrame) (a : Addr) (v : Val)
    (hfr : s.frames = .code f :: .clause k :: .code g :: rest)
    (hb : env.prog.bodies[f.body]? = some cb)
    (hret : f.cells[cb.ret]? = some (some a)) (hv : s.heap[a]? = some (some v))
    (hown : OwnInv (storeCell s a .moved))
    (hcl : ∀ x ∈ ownList (storeCell s a .moved) cb f, IsCell (storeCell s a .moved) x)
    (hnd : (ownList (storeCell s a .moved) cb f).Nodup)
    (hnt : NoTaskIn (storeCell s a .moved) (ownList (storeCell s a .moved) cb f))
    (hr : s.conts[k]? = some r) (hst : r.st = .fresh) :
    StateT.run (ExceptT.run (execTerm env cb .Return)) s =
      (.ok (), freshDrop (popState (storeCell s a .moved) cb f (.code g :: rest)) k r g rest v) := by
  let s1 := storeCell s a .moved
  have e0 : StateT.run (ExceptT.run (execTerm env cb .Return)) s =
      StateT.run (ExceptT.run (deliver env v))
        { popState s1 cb f (.code g :: rest) with frames := .clause k :: .code g :: rest } := by
    show StateT.run (ExceptT.run (top >>= fun f => match f.cells[cb.ret]? with
      | some (some a) => load ⟨a, []⟩ >>= fun v => store ⟨a, []⟩ .moved >>= fun _ =>
          endFrame env f >>= fun _ => pop >>= fun _ => deliver env v
      | _ => ub "the result has no cell")) s = _
    simp only [run_bind, run_top s f ⟨_, hfr⟩, hret, run_load s a v hv, run_store_cell s a v _ hv,
      run_endFrame env _ f cb hb hown hcl hnd hnt]
    rw [run_pop _ (.code f) (.clause k :: .code g :: rest) (by rw [frames_endState]; exact hfr)]
    rfl
  rw [e0]
  have hr2 : ({ popState s1 cb f (.code g :: rest) with frames := .clause k :: .code g :: rest } :
      State).conts[k]? = some r := by
    show (endState s1 _).conts[k]? = _
    rw [endState_eq]; exact hr
  rw [deliver_clause_fresh env _ k r g rest v rfl hr2 hst]
  rfl


theorem MarkU.size {s s' : State} {w : SFrame} (h : MarkU s w)
    (hz : s'.conts.size = s.conts.size) : MarkU s' w := by
  rcases h with hm | ⟨k, r, hw, hr⟩ | hm
  · exact .inl hm
  · have hlt : k < s'.conts.size := hz ▸ lt_of_getElem? hr
    exact .inr (.inl ⟨k, s'.conts[k], hw, Array.getElem?_eq_getElem hlt⟩)
  · exact .inr (.inr hm)

/-- A frame of an unwinding keeps `FrameU` when one cell `a` gets the value `.moved` and
the other cells keep their values. -/
theorem frameU_moved {env : Env} {s s' : State} {f : Frame} {a : Addr} (h : FrameU env s f)
    (hh : ∀ x, x ≠ a → s'.heap[x]? = s.heap[x]?) (ha : s'.heap[a]? = some (some .moved)) :
    FrameU env s' f := by
  refine ⟨h.body, h.noRegion, h.owned, fun l x hx => ?_, h.distinct, h.lent⟩
  by_cases e : x = a
  · subst e; exact ⟨_, ha, noLin_moved⟩
  · rw [hh x e]; exact h.cells l x hx

/-- The continuations after `deliver` to the clause mark of a fresh continuation `k`. -/
def dropConts (c : Array ContRec) (k : Nat) (r : ContRec) : Array ContRec :=
  (c.set! k { r with frames := [] }).set! k { r with frames := [], st := .dropped }

theorem dropConts_size (c : Array ContRec) (k : Nat) (r : ContRec) :
    (dropConts c k r).size = c.size := by
  simp [dropConts, Array.set!_eq_setIfInBounds]

theorem dropConts_get (c : Array ContRec) (k : Nat) (r : ContRec) (j : Nat) :
    (dropConts c k r)[j]? =
      if k = j ∧ k < c.size then some { r with frames := [], st := .dropped } else c[j]? := by
  simp only [dropConts, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds,
    Array.size_setIfInBounds]
  by_cases e : k = j
  · subst e; by_cases h : k < c.size <;> simp [h]
  · simp [e]

/-- After the drop of the fresh continuation `k`, no continuation is fresh or holds
frames. -/
theorem noFresh_dropConts {s s' : State} {k : Nat} {r : ContRec} (hm : r.multi = false)
    (hoth : ∀ (j : Nat) (r' : ContRec), j ≠ k → s.conts[j]? = some r' →
      r'.st ≠ .fresh ∧ r'.frames = [] ∧ r'.multi = false)
    (hc : s'.conts = dropConts s.conts k r) : NoFresh s' := by
  intro j r' hj
  rw [hc, dropConts_get] at hj
  split at hj
  · cases hj; exact ⟨by simp, rfl, hm⟩
  · rename_i hn
    by_cases e : j = k
    · subst e
      have hlt := lt_of_getElem? hj
      exact absurd ⟨rfl, hlt⟩ hn
    · exact hoth j r' e hj


/-- The `Return` of a clause frame whose continuation is fresh (M9 step D part 4): no
UB, and the parked frames of the continuation unwind on the frame that waits at the
`handle` (`UnwD`). -/
theorem stack_clause_ret (env : Env) (tys : Tys) (B : BodyId → Prop)
    (ann : BodyId → CellAnn × CellAnn) (hP : ProgFrag env tys B ann) (s : State)
    (hs : FreshInv env tys B ann s) (hO : Others s)
    (hk0 : ¬ ∀ f ws, s.frames = .code f :: ws → ∀ bd blk, env.prog.bodies[f.body]? = some bd →
      bd.blocks[f.block]? = some blk → f.stmt < blk.stmts.size)
    (hR : ¬ ∀ f ws, s.frames = .code f :: ws → ∀ bd blk, env.prog.bodies[f.body]? = some bd →
      bd.blocks[f.block]? = some blk → blk.term.kind ≠ .Return) :
    Safe (step env) s fun _ s' => (UnwD env tys B ann s' ∧ Still s s') ∧ OthersStep s s' := by
  obtain ⟨f, ws, bd, k, r, f0, Q, i, c, o, g, fs, vk, hfr, hws, hB, hb, hat, hch, hvw, hpm, hid, hfo,
    hd, hent, hra, hwg, hhe, hcg, hk, hrst, hrm, hrf, hcf, hoth, hpk, hcq, hid0, hcl0⟩ := hs
  subst hws
  obtain ⟨-, -, ⟨blk, c0, i0, hblk, hc0, hi0, hcl, hle, hinv⟩, -⟩ := id hat
  have hb' := hat.body
  rw [hb] at hb'; cases hb'
  have hst : f.stmt = blk.stmts.size := by
    refine Nat.le_antisymm hle (Nat.not_lt.mp fun h => hk0 fun f' ws' hfr' bd' blk' hb' hblk' => ?_)
    rw [hfr] at hfr'
    have e := List.cons.inj hfr'
    injection e.1 with e1
    subst e1
    rw [hb] at hb'; cases hb'
    rw [hblk] at hblk'; cases hblk'
    exact h
  rw [hst] at hinv
  have hkR : blk.term.kind = .Return := by
    by_cases e : blk.term.kind = .Return
    · exact e
    refine absurd (fun f' ws' hfr' bd' blk' hb' hblk' => ?_) hR
    rw [hfr] at hfr'
    have e' := List.cons.inj hfr'
    injection e'.1 with e1
    subst e1
    rw [hb] at hb'; cases hb'
    rw [hblk] at hblk'; cases hblk'
    exact e
  have hab : (∀ b bd', B b → env.prog.bodies[b]? = some bd' → Abortable env tys bd') ∧
      plainL tys bd bd.ret = true := by
    rcases hra with ⟨blk2, i02, kl, arg, l, n, u, hblk2, -, hterm, -⟩ | ⟨-, hab⟩
    · rw [← hent, hblk] at hblk2; cases hblk2; rw [hkR] at hterm; cases hterm
    · exact hab
  obtain ⟨hab, hpr0⟩ := hab
  have hfrag := (frag_unique hP f.body bd hB hb).1
  have hlt : f.block < bd.blocks.size := lt_of_getElem? hblk
  have hbe : bd.blocks[f.block] = blk := by
    rw [Array.getElem?_eq_getElem hlt] at hblk; exact Option.some.inj hblk
  -- The result of the frame has a value.
  obtain ⟨-, hrd, -⟩ := (hbe ▸ hfrag.init.2.2 f.block hlt) i0 hi0
  rw [initBlockOpsE, readsOk_append, run_envOps, ← stmtsInit_all, hkR] at hrd
  have hre : envOps bd (TermKind.initOps bd.ret .Return) = [.use bd.ret] := by
    simp [envOps, TermKind.initOps, hfrag.ret]
  rw [hre] at hrd
  have hret : (i0.run (stmtsInit blk blk.stmts.size)).has bd.ret = true := by
    simp only [Bool.and_eq_true] at hrd
    exact readsOk_uses _ [.use bd.ret] (fun o ho => by simp at ho; exact ⟨_, ho⟩) hrd.2 bd.ret
      (by simp)
  -- The frame that waits at the `handle`.
  have hwg0 := hwg
  obtain ⟨hvg, hBg, hwog, bdg, blkg, c0g, i0g, args, l, n, cb, hbg, hblkg, hc0g,
    hi0g, hclg, hendg, hwt, hpg, hchg, he, hro, hinvg⟩ := hwg0
  rw [he] at hb; cases hb
  have hpr := hpr0
  simp only [plainL, Bool.and_eq_true, Option.isNone_iff_eq_none, Bool.not_eq_true'] at hpr
  obtain ⟨kv, hkcb, hkl⟩ : ∃ kv, kindOf tys bd bd.ret = some kv ∧ kindOf tys bdg l = some kv := by
    rcases hro with h | ⟨e, hecb, -⟩ | ⟨k1, hkcb, -⟩ | ⟨hkcb, -⟩ | ⟨k1, hkcb, -⟩
    · exact h
    · rw [hpr.1.1.1] at hecb; cases hecb
    · rw [(linOf_own hkcb).1] at hpr; cases hpr.1.1.2
    · rw [hkcb] at hpr; cases hpr.2
    · rw [hkcb] at hpr; cases hpr.1.1.2
  obtain ⟨a, v, k', ha, hv, hkr, hvk⟩ := hinv.init _ hret (refKindOf_of_kind hkcb)
    (vecOf_of_kind hkcb) (vrefOf_of_kind hkcb) (ownOf_of_kind hkcb) (fnOf_of_kind hkcb)
    (kontOf_of_kind hkcb) (scpOf_of_kind hkcb) (tskOf_of_kind hkcb)
  rw [hkcb] at hkr; cases hkr
  -- The state after the move of the result and the end of the clause frame.
  have hca : IsCell s a := isCell_top hinv.top ha
  have hax : a < s.heap.size := addr_lt hinv ha
  have hown1 : OwnInv (storeCell s a .moved) := own_store_flat hinv.own hca hax flat_moved
  have ht1 : TopIs (storeCell s a .moved) f := topIs_storeCell s f a .moved hinv.top
  have hcl1 : ∀ x ∈ ownList (storeCell s a .moved) bd f, IsCell (storeCell s a .moved) x :=
    fun x hx => by obtain ⟨j, hj⟩ := mem_ownList hx; exact isCell_top ht1 hj
  have hnd1 : (ownList (storeCell s a .moved) bd f).Nodup := ownList_nodup hinv.distinct
  unfold Safe
  rw [run_step_code env s f _ bd blk hfr he hblk]
  simp only [show ¬ f.stmt < blk.stmts.size by omega, ↓reduceDIte, hkR]
  rw [run_clause_return env bd s f g k r fs a v hfr he ha hv hown1 hcl1 hnd1 (ownList_noTask hinv a hax ha (hfrag.noTskAtRet hblk hc0 hkR)) hk hrst]
  show (UnwD env tys B ann _ ∧ Still s _) ∧ OthersStep s _
  have h1h : ∀ x, x ≠ a → (storeCell s a .moved).heap[x]? = s.heap[x]? := fun x hx => by
    rw [heap_storeCell s a x _ hax]; simp [Ne.symm hx]
  have h1a : (storeCell s a .moved).heap[a]? = some (some .moved) := by
    rw [heap_storeCell s a a _ hax]; simp
  -- The frames of the unwinding with the clause frame on top, in the state with the new
  -- continuations.
  let W := r.frames ++ .code g :: fs
  let S1 : State := { storeCell s a .moved with conts := dropConts s.conts k r }
  have hnf1 : NoFresh S1 := noFresh_dropConts hrm hoth rfl
  have hd2 : List.Pairwise Disj (.code f :: W) := by
    rw [hcf] at hd
    exact hd.sublist (List.Sublist.cons_cons _ (List.Sublist.cons _ (List.Sublist.refl _)))
  have hdf := (List.pairwise_cons.mp hd2).1
  have hfU : FrameU env s f :=
    frameInv_U hinv he (hab _ _ hB he) (hP.body _ hB).choose_spec.2.2 hfo
  have hWU : ∀ w ∈ W, (∃ g', w = .code g' ∧ FrameU env s g') ∨ MarkU s w := by
    intro w hw
    simp only [W, hrf, List.cons_append, List.mem_cons, List.append_assoc,
      List.mem_append] at hw
    rcases hw with rfl | hw
    · obtain ⟨bd0, _, _, _, _, _, _, _, _, _, hb0, -, -, -, -, -, -, -, -, -, hinv0⟩ := hpk.pos
      refine .inl ⟨f0, rfl, frameU_keep (frameInv_U hinv0 hb0 (hab _ _ hpk.inB hb0)
        (hP.body _ hpk.inB).choose_spec.2.2 hpk.owned) fun _ _ _ => keeps_refl _ _⟩
    · refine chain_U hP hab _ f0.body f0.henv hcq w ?_
      simpa [List.mem_append, List.mem_cons] using hw
  have hWs : ∀ w ∈ (SFrame.code f :: W), w ∈ s.frames ++ contFrames s := by
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · rw [hfr]; exact List.mem_append_left _ (List.mem_cons_self ..)
    rcases List.mem_append.mp hw with hw | hw
    · exact List.mem_append_right _ (by rw [hcf]; exact hw)
    · exact List.mem_append_left _ (by rw [hfr]; simp_all)
  have hFU1 : FramesU env S1 (.code f :: W) := by
    refine ⟨?_, hd2, ?_, hnf1, hO.step (fun w hw l' x hx => .inl ⟨w, hWs w ?_, l', hx⟩) rfl
      (Nat.le_of_eq (storeCell_size _ _ _).symm)⟩
    · refine own_cells hown1 rfl rfl rfl (fun x hx => .inl ?_) (Nat.le_refl _)
      rcases hx with ⟨w, hw, l', hl'⟩ | ⟨w, hw, l', hl'⟩
      · rcases List.mem_cons.mp hw with rfl | hw
        · exact .inl ⟨.code f, by show _ ∈ s.frames; rw [hfr]; exact List.mem_cons_self .., l', hl'⟩
        rcases List.mem_append.mp hw with hw | hw
        · exact .inr ⟨w, park_of_cont (by show w ∈ contFrames s; rw [hcf]; exact hw), l', hl'⟩
        · exact .inl ⟨w, by show _ ∈ s.frames; rw [hfr]; simp_all, l', hl'⟩
      · have hw' : w ∈ contFrames S1 ++ taskFrames s := hw
        rw [hnf1.frames, List.nil_append] at hw'
        exact .inr ⟨w, List.mem_append_right _ hw', l', hl'⟩
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | hw
      · exact .inl ⟨f, rfl, frameU_moved hfU h1h h1a⟩
      have hna : ∀ (l' : LocalId) (x : Addr), w.cellOf l' = some x → x ≠ a := fun l' x hx e =>
        hdf w hw bd.ret l' x (ownCell_code (hinv.notLent hfrag.uret) (e ▸ ha)) hx
      rcases hWU w hw with ⟨g', rfl, hU⟩ | hm
      · exact .inl ⟨g', rfl, frameU_keep hU fun l' x hx =>
          keeps_of_eq (h1h x (hna l' x ((cellOf_code g' l' x).mpr hx)))⟩
      · exact .inr (hm.size (dropConts_size _ _ _))
    · rcases List.mem_append.mp hw with hw | hw
      · exact hw
      · have hw' : w ∈ contFrames S1 := hw
        rw [hnf1.frames] at hw'; cases hw'
  -- The state after the step.
  generalize hs' : freshDrop (popState (storeCell s a .moved) bd f (.code g :: fs)) k r g fs v = s'
  have hs'h : s'.heap = (endState S1 (ownList S1 bd f)).heap := by
    rw [← hs']
    show (endState (storeCell s a .moved) (ownList (storeCell s a .moved) bd f)).heap = _
    exact heap_endState_congr (t := storeCell s a .moved) (s := S1) rfl _
  have hs'k : s'.kept = s.kept := by
    rw [← hs']; show (endState _ _).kept = _; rw [kept_endState]; rfl
  have hs'cp : s'.capture = s.capture := by
    rw [← hs']; show (endState _ _).capture = _; rw [capture_endState]; rfl
  have hs'l : s'.lins = s.lins := by
    rw [← hs']; show (endState _ _).lins = _; rw [lins_endState]; rfl
  have hs'c : s'.conts = dropConts s.conts k r := by
    rw [← hs']; show dropConts (endState _ _).conts k r = _; rw [endState_eq]; rfl
  have hs'n : s'.nextId = s.nextId := by
    rw [← hs']; show (endState _ _).nextId = _; rw [endState_eq]; rfl
  have hs'f : s'.frames = .unwind r.frames [] (.deliver v) false [] :: .code g :: fs := by
    rw [← hs']; rfl
  have hs'z : s'.heap.size = s.heap.size := by
    rw [hs'h, size_endState]; exact storeCell_size _ _ _
  have hs'sc : ScopesKeep s s' := by
    rw [← hs']
    exact ScopesKeep.of_eq (by show (endState _ _).scopes = _; rw [endState_eq]; rfl)
      (by show (endState _ _).cur = _; rw [endState_eq]; rfl)
      (.of_eq (by show (endState _ _).tasks = _; rw [endState_eq]; rfl))
  have hs'r : RootOf s' = RootOf s := by
    rw [← hs']; show RootOf (endState _ _) = _; unfold RootOf; rw [endState_eq]; rfl
  have hs't : taskFrames s' = taskFrames s := by
    rw [← hs']; show taskFrames (endState _ _) = _; rw [taskFrames_endState]; rfl
  have hFU : FramesU env s' W :=
    framesU_congr (framesU_pop bd hFU1 he) hs'h hs'k hs'cp hs'l hs'c hs't
  obtain ⟨hk1, hk2⟩ := keep_endState bd hFU1 he
  -- The frame at the `handle` and the frames below it keep their invariants.
  have hgW : ∀ w ∈ (SFrame.code g :: fs), w ∈ W := fun w hw => List.mem_append_right _ hw
  have hh : ∀ w ∈ (SFrame.code g :: fs), ∀ (l' : LocalId) (x : Addr), w.cellOf l' = some x →
      Keeps s s' x ∧ s'.kept.getD x false = s.kept.getD x false := by
    intro w hw l' x hx
    refine ⟨keeps_of_eq ?_, by rw [hs'k]⟩
    rw [hs'h, hk1 w (hgW w hw) l' x hx]
    exact h1h x fun e => hdf w (hgW w hw) bd.ret l' x
      (ownCell_code (hinv.notLent hfrag.uret) (e ▸ ha)) hx
  have hcapa : s.capture.getD a false = false := hinv.own.capC a hca
  have hkc : ∀ x : Addr, s.capture.getD x false = true →
      Keeps s s' x ∧ s'.capture.getD x false = true := by
    intro x hx
    refine ⟨keeps_of_eq ?_, by rw [hs'cp]; exact hx⟩
    rw [hs'h, hk2 x hx]
    exact h1h x fun e => by subst e; rw [hcapa] at hx; cases hx
  have hks : s'.kept.size ≤ s'.heap.size := by
    rw [hs'k, hs'z]; exact hinv.ksz
  have hown' : OwnInv s' := by
    refine own_subC hFU.own rfl rfl rfl (fun x ⟨w, hw, l', hl'⟩ => .inl ⟨w, ?_, l', hl'⟩)
      (Nat.le_refl _) (contsSame_of_eq rfl)
    rw [hs'f] at hw
    rcases List.mem_cons.mp hw with rfl | hw
    · cases hl'
    · exact hgW w hw
  have hsub : ∀ w ∈ (SFrame.code g :: fs), w ∈ s'.frames ∨ w ∈ contFrames s' :=
    fun w hw => .inl (by rw [hs'f]; exact List.mem_cons_of_mem _ hw)
  have hct : s.conts.size ≤ s'.conts.size := by rw [hs'c, dropConts_size]; exact Nat.le_refl _
  have hW' : Waits env tys B ann s' g fs f.body :=
    waits_keep g fs _ hwg hh hkc hks hown' hsub (fun _ _ _ _ _ => linKeepAt_of_eq hs'l) hct hs'sc
  have hC' : Chain env tys B ann s' g.body g.henv fs := by
    refine chain_keep fs g.body g.henv hcg (fun w hw => hh w (List.mem_cons_of_mem _ hw)) hkc hks
      hown' (fun w hw => hsub w (List.mem_cons_of_mem _ hw))
      (fun _ _ _ _ _ => linKeepAt_of_eq hs'l) hct (by rw [hs'n]; exact Nat.le_refl _) ?_ hs'sc
      (fun h => h.of_eq hs'r)
    rintro j ⟨r', hr', hst', hfr', hm'⟩
    have hjk : k ≠ j := by
      rintro rfl; rw [hk] at hr'; cases hr'; exact hst' hrst
    refine ⟨r', ?_, hst', hfr', hm'⟩
    rw [hs'c, dropConts_get]
    simp only [hjk, false_and, ↓reduceIte]
    exact hr'
  have hOS : OthersStep s s' := by
    refine ⟨fun w hw l' x hx => ⟨keeps_of_eq ?_, by rw [hs'k], linKeepAt_of_eq hs'l⟩,
      fun w hw l' x hx => ?_, hkc, hct, by rw [hs'n]; exact Nat.le_refl _, fun j hj => ?_, hs'sc⟩
    rotate_right
    · obtain ⟨r', hr', hst', hfr', hm'⟩ := hj
      unfold ClauseDone
      rw [hs'c, dropConts_get]
      by_cases e : k = j
      · subst e
        rw [hk] at hr'; cases hr'
        have hlt := lt_of_getElem? hk
        simp only [true_and, hlt, ↓reduceIte]
        exact ⟨_, rfl, by simp, rfl, hm'⟩
      · simp only [e, false_and, ↓reduceIte]
        exact ⟨r', hr', hst', hfr', hm'⟩
    · rw [hs'h, keep_endState_ot bd hFU1 w hw l' x hx]
      exact h1h x fun e => (hO w hw l' x hx).2 (.code f)
        (by rw [hfr]; exact List.mem_append_left _ (List.mem_cons_self ..)) bd.ret
        ((cellOf_code f bd.ret x).mpr (e ▸ ha))
    · have hc' : contFrames s' = [] := by unfold contFrames; rw [hs'c]; exact hnf1.frames
      rw [hs'f, hc', List.append_nil] at hw
      rcases List.mem_cons.mp hw with rfl | hw
      · simp [SFrame.cellOf] at hx
      · exact .inl ⟨w, hWs w (List.mem_cons_of_mem _ (hgW w hw)), l', hx⟩
  refine ⟨⟨⟨v, g, fs, f.body, bdg, l, n, kv, ⟨r.frames, .inl ⟨false, hs'f, hFU⟩⟩, hW', hC',
    fun p hp => by rw [hs'n]; exact hid p (hhe ▸ hp), hks, hbg, hpg, hkl, hvk, hat.tyEq⟩, ?_⟩, hOS⟩
  rw [← hs']
  show Still s { endState (storeCell s a .moved) _ with
    frames := _, conts := _ }
  rw [endState_eq]
  exact ⟨rfl, rfl⟩

/-- A value `v` of the shape of the destination local `l` comes to the frame `g` that
waits for it on top of the stack (M9 step D part 4: the end of an unwinding that
delivers): no UB, and the stack has the invariant `StackInv0` with `g` at its next
block. -/
theorem deliver_waits (env : Env) (tys : Tys) (B : BodyId → Prop)
    (ann : BodyId → CellAnn × CellAnn) (hP : ProgFrag env tys B ann) (s : State) (g : Frame)
    (fs : List SFrame) (b : BodyId) (bdg : Body) (l : LocalId) (n : BlockId) (kv : VTy) (v : Val)
    (hfr : s.frames = .code g :: fs) (hW : Waits env tys B ann s g fs b)
    (hC : Chain env tys B ann s g.body g.henv fs) (hid : ∀ p ∈ g.henv, p.2 < s.nextId)
    (hks0 : s.kept.size ≤ s.heap.size) (hd : List.Pairwise Disj s.frames) (hown : OwnInv s)
    (hbd : env.prog.bodies[g.body]? = some bdg) (hp : g.pending = some ⟨⟨l, #[]⟩, some n⟩)
    (hkl : kindOf tys bdg l = some kv) (hvk : ValOk kv v) (htys : env.tys = tys)
    (hO : Others s) :
    Safe (deliver env v) s fun _ s' => ((StackInv0 env tys B ann s' ∧ CalmP s s') ∧
      OthersStep s s') ∧ PreMoveS env tys s' := by
  obtain ⟨hvg, hBg, hwog, bdg', blkg, c0g, i0g, args, l', n', cb, hbg, hblkg, hc0g,
    hi0g, hclg, hendg, hwt, hpg, hchg, he, hro, hinvg⟩ := hW
  rw [hbd] at hbg; cases hbg
  rw [hp] at hpg; cases hpg
  have es : ({ s with frames := .code g :: fs } : State) = s := by rw [← hfr]
  rw [es] at hinvg
  obtain ⟨hug, hul, hn1, hn2, hedge⟩ := wterm_facts hwt
  have hfragg := (frag_unique hP g.body bdg hBg hbd).1
  have hrg := (frag_unique hP g.body bdg hBg hbd).2
  have hltg : g.block < bdg.blocks.size := lt_of_getElem? hblkg
  have hbeg : bdg.blocks[g.block] = blkg := by
    rw [Array.getElem?_eq_getElem hltg] at hblkg; exact Option.some.inj hblkg
  -- The destination local of the frame has a cell.
  obtain ⟨-, hops, -, hsucc⟩ := (hbeg ▸ hfragg.cells.2.2 g.block hltg) c0g hc0g
  rw [blockOpsE, opsOk_append, run_envOps, ← stmtsOps_all] at hops
  have hcl : (c0g.run (stmtsOps bdg blkg blkg.stmts.size)).has l = true := by
    simp only [Bool.and_eq_true] at hops
    refine opsOk_uses bdg _ _ (fun op ho => hug op (List.mem_filter.mp ho).1) hops.2 l
      (mem_envOps hul ?_)
    rcases hwt with ⟨callee, caps, u, hkg, -⟩ | ⟨hh, hd, u, hkg, -⟩ | ⟨kl, arg, u, hh, hd, hkg, -⟩ |
      ⟨sc, sd, u, hkg, -⟩
    · exact hfragg.dests _ _ hblkg _ _ _ _ _ _ hkg
    · exact hfragg.hdests _ _ hblkg _ _ _ _ hkg
    · exact hfragg.rdests _ _ hblkg _ _ _ _ _ hkg
    · exact hfragg.sdests _ _ hblkg _ _ _ _ hkg
  obtain ⟨b0, hbc⟩ := hinvg.cell l hcl
  obtain ⟨-, old, ho, hcv⟩ := hinvg.live l b0 hbc
  have hulg : l ∉ g.lent := by
    refine hinvg.notLent ?_
    rcases hwt with ⟨callee, caps, u, hkg, -⟩ | ⟨hh, hd, u, hkg, -⟩ | ⟨kl, arg, u, hh, hd, hkg, -⟩ |
      ⟨sc, sd, u, hkg, -⟩ <;> exact hfragg.udests _ _ hblkg _ (by rw [hkg]; rfl)
  have hfo : Flat old := hcv.flat (vecOf_of_kind hkl) (ownOf_of_kind hkl) (fnOf_of_kind hkl) (tskOf_of_kind hkl)
  have hlsz : l < ((i0g.run (stmtsInit blkg blkg.stmts.size)).run
      (args.toList.flatMap Operand.initOps)).size := by
    rw [← hinvg.fsz]; exact lt_of_getElem? hbc
  have h2 := store_inv hinvg l b0 hbc kv hkl v hvk hlsz
  have hdg : ∀ w ∈ fs, Disj (.code g) w := by
    rw [hfr] at hd; exact (List.pairwise_cons.mp hd).1
  have hcb0 : IsCell s b0 := isCell_top hinvg.top hbc
  refine safe_mono _ s _ _ (deliver_code env s g fs v l b0 old n hfr hchg hp
    (plain_of_inv hinvg hbc) ho hfo hrg) ?_
  rintro _ s' ⟨htop, hheap, hkept, hcapt, htl, hli, hcm⟩
  obtain ⟨xs, hxs⟩ := htop
  rw [hxs] at htl; simp only [List.tail_cons] at htl; subst htl
  have hb0 : b0 < s.heap.size := addr_lt hinvg hbc
  have hsh : ∀ x : Addr, x ≠ b0 → s'.heap[x]? = s.heap[x]? := by
    intro x hx
    rw [hheap, heap_storeCell s b0 x v hb0]
    simp [Ne.symm hx]
  have hgs : SFrame.code g ∈ s.frames ++ contFrames s := by
    rw [hfr]; exact List.mem_append_left _ (List.mem_cons_self ..)
  have hkc : ∀ x : Addr, s.capture.getD x false = true →
      Keeps s s' x ∧ s'.capture.getD x false = true := by
    intro x hx
    have hxb : x ≠ b0 := fun e => by
      subst e; rw [hown.capC _ hcb0] at hx; cases hx
    exact ⟨keeps_of_eq (hsh x hxb), by rw [hcapt]; exact hx⟩
  have hOS : OthersStep s s' := by
    refine ⟨fun w hw y x hy => ⟨keeps_of_eq (hsh x fun e => ?_), by rw [hkept],
      linKeepAt_of_eq hli⟩, fun w hw y x hy => ?_, bgKeep_of_calmP hkc hcm⟩
    · exact (hO w hw y x hy).2 (.code g) hgs l ((cellOf_code g l x).mpr (e ▸ hbc))
    · rw [hxs, hcm.conts.frames] at hw
      rcases List.mem_append.mp hw with hw | hw
      · rcases List.mem_cons.mp hw with rfl | hw
        · exact .inl ⟨.code g, hgs, y, (cellOf_code g y x).mpr ((cellOf_code _ y x).mp hy)⟩
        · exact .inl ⟨w, by rw [hfr]; exact List.mem_append_left _ (List.mem_cons_of_mem _ hw),
            y, hy⟩
      · exact .inl ⟨w, List.mem_append_right _ hw, y, hy⟩
  have hne : n ≠ bdg.entry := fun e => hfragg.entry _ _ hblkg (by
    show bdg.entry ∈ blkg.term.kind.succs
    rw [← e]; exact hn1)
  refine ⟨⟨⟨?_, hcm⟩, hOS⟩, preMoveS_top hxs hbd (.inl hne)⟩
  -- The frame at its next block.
  obtain ⟨t, ht, hsub⟩ := hsucc n hn1
  obtain ⟨-, -, hisucc⟩ := (hbeg ▸ hfragg.init.2.2 g.block hltg) i0g hi0g
  obtain ⟨t', ht', -, hsub'⟩ := hisucc n hn1
  have hnl : n < bdg.blocks.size := hfragg.cells.1 ▸ lt_of_getElem? ht
  have hncl : bdg.blocks[n].cleanup = false := by
    obtain ⟨b', hb', hc'⟩ := (hfragg.blocks g.block blkg c0g i0g hblkg hc0g hi0g hclg).2.2 n
      hn2
    rw [Array.getElem?_eq_getElem hnl] at hb'; cases hb'; exact hc'
  rw [Body.blockOps, run_append, run_usesOnly _ _ hug, ← stmtsOps_all] at hsub
  rw [Body.initBlockOps, run_append, ← stmtsInit_all, hedge] at hsub'
  have h3 := inv_move (s' := s')
    (g := { g with pending := none, chain := false, block := n, stmt := 0 })
    h2 ⟨xs, hxs⟩ rfl rfl rfl hheap (by rw [hkept]; rfl) (by rw [hcapt]; rfl)
    (by rw [hxs]; show _ = s.frames.tail; rw [hfr]; rfl) (by rw [hli]; rfl)
    (ContsSame.trans (contsSame_of_eq rfl) hcm.conts)
  have htc := hfragg.tedges g.block blkg c0g hblkg hc0g n hn1 t ht
  rw [Body.blockOps, run_append, run_usesOnly _ _ hug, ← stmtsOps_all] at htc
  have h4 := inv_sub h3 hsub hsub' (hfragg.closed n t' ht') htc
  -- A cell of a frame below keeps its value.
  have hkx : ∀ w ∈ xs, ∀ (l' : LocalId) (x : Addr), w.cellOf l' = some x →
      Keeps s s' x ∧ s'.kept.getD x false = s.kept.getD x false := by
    intro w hw l' x hx
    have hxb : x ≠ b0 := fun e => hdg w hw l l' x (ownCell_code hulg (e ▸ hbc)) hx
    exact ⟨keeps_of_eq (hsh x hxb), by rw [hkept]⟩
  have hks : s'.kept.size ≤ s'.heap.size := by
    rw [hkept, hheap, storeCell_size]; exact hks0
  refine ⟨{ g with pending := none, chain := false, block := n, stmt := 0 }, xs, bdg, hxs, hBg,
    hbd, ⟨hbd, hrg, ⟨bdg.blocks[n], t, t', Array.getElem?_eq_getElem hnl, ht, ht', hncl,
      Nat.zero_le _, ?_⟩, htys⟩, rfl, ?_, ?_, ?_⟩
  · simp only [stmtsOps, stmtsInit, List.take_zero, List.flatMap_nil]
    exact h4
  · refine chain_keep xs g.body g.henv hC hkx hkc hks h4.own
      (fun w hw => .inl (by rw [hxs]; exact List.mem_cons_of_mem _ hw))
  · rw [hxs]
    rw [hfr] at hd
    exact List.pairwise_cons.mpr ⟨fun w hw => hdg w hw, (List.pairwise_cons.mp hd).2⟩
  · refine ⟨views_keep (hvg bdg hbd) rfl (fun l' x hx => .inl ⟨l', hx⟩)
      (fun w hw y x hy => (hkx w hw y x hy).1) hkc, .inl hne,
      fun p hp => Nat.lt_of_lt_of_le (hid p hp) hcm.nextId, hwog⟩

/-- The real state of an unwinding on the frames `rest` has the ownership invariant. -/
theorem unwInvR_own {env : Env} {after : After} {rest : List SFrame} {s : State}
    (h : UnwInvR env after rest s) : OwnInv s := by
  obtain ⟨fs, ⟨pre, hfr, hU⟩ | ⟨g, hfr, -, hU⟩⟩ := h
  · refine own_subC hU.own rfl rfl rfl (fun x ⟨w, hw, l, hl⟩ => .inl ⟨w, ?_, l, hl⟩)
      (Nat.le_refl _) (contsSame_of_eq rfl)
    rw [hfr] at hw
    rcases List.mem_cons.mp hw with rfl | hw
    · cases hl
    · exact List.mem_append_right _ hw
  · refine own_subC hU.own rfl rfl rfl (fun x ⟨w, hw, l, hl⟩ => .inl ⟨w, ?_, l, hl⟩)
      (Nat.le_refl _) (contsSame_of_eq rfl)
    rw [hfr] at hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact List.mem_cons_self ..
    rcases List.mem_cons.mp hw with rfl | hw
    · cases hl
    · exact List.mem_cons_of_mem _ (List.mem_append_right _ hw)

/-- The frames `rest` below an unwinding are frames of the stack. -/
theorem unwInvR_rest {env : Env} {after : After} {rest : List SFrame} {s : State}
    (h : UnwInvR env after rest s) : ∀ w ∈ rest, w ∈ s.frames := by
  obtain ⟨fs, ⟨pre, hfr, -⟩ | ⟨g, hfr, -, -⟩⟩ := h <;> intro w hw <;> rw [hfr]
  · exact List.mem_cons_of_mem _ hw
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw)

/-- The unwinding of `UnwD` has no frame left: the next step ends it. -/
def UnwDEnd (s : State) : Prop :=
  ∃ v g fs pre, s.frames = .unwind [] [] (.deliver v) pre [] :: .code g :: fs

/-- A step of the unwinding of `UnwD` that is not at its end: no UB, and `UnwD` holds
after it. -/
theorem unwD_step (env : Env) (tys : Tys) (B : BodyId → Prop)
    (ann : BodyId → CellAnn × CellAnn) (s : State) (h : UnwD env tys B ann s)
    (he : ¬ UnwDEnd s) :
    Safe (step env) s fun _ s' =>
      (UnwD env tys B ann s' ∧ StillD s s') ∧ OthersKept s s' ∧ BgKeep s s' := by
  obtain ⟨v, g, fs, b, bd, l, n, k, hU, hW, hC, hid, hks, hbd, hp, hkl, hvk, hty⟩ := h
  refine safe_mono _ s _ _ (unw_step env (.deliver v) (.code g :: fs) s hU
    fun pre e => he ⟨v, g, fs, pre, e⟩) ?_
  rintro _ s' ⟨hU', hS, hRK⟩
  obtain ⟨hrc, hcap, hkept, hcapt, hlins, hcs, hnid, hsz, -⟩ := id hRK
  have hown' := unwInvR_own hU'
  have hsub : ∀ w ∈ (SFrame.code g :: fs), w ∈ s'.frames ∨ w ∈ contFrames s' :=
    fun w hw => .inl (unwInvR_rest hU' w hw)
  have hh : ∀ w ∈ (SFrame.code g :: fs), ∀ (l' : LocalId) (x : Addr), w.cellOf l' = some x →
      Keeps s s' x ∧ s'.kept.getD x false = s.kept.getD x false :=
    fun w hw l' x hx => ⟨keeps_of_eq (hrc w hw l' x hx), by rw [hkept]⟩
  have hkc : ∀ x : Addr, s.capture.getD x false = true →
      Keeps s s' x ∧ s'.capture.getD x false = true :=
    fun x hx => ⟨keeps_of_eq (hcap x hx), by rw [hcapt]; exact hx⟩
  have hks' : s'.kept.size ≤ s'.heap.size := by rw [hkept, hsz]; exact hks
  have hct : s.conts.size ≤ s'.conts.size := by rw [hcs.1]; exact Nat.le_refl _
  refine ⟨⟨⟨v, g, fs, b, bd, l, n, k, hU', waits_keep g fs b hW hh hkc hks' hown' hsub
    (fun _ _ _ _ _ => linKeepAt_of_eq hlins) hct hS.scopesLe, ?_, fun p hp => by rw [hnid]; exact hid p hp,
    hks', hbd, hp, hkl, hvk, hty⟩, hS⟩, hRK.others, hRK.bg hS⟩
  exact chain_keep fs g.body g.henv hC (fun w hw => hh w (List.mem_cons_of_mem _ hw)) hkc hks'
    hown' (fun w hw => hsub w (List.mem_cons_of_mem _ hw))
    (fun _ _ _ _ _ => linKeepAt_of_eq hlins) hct (by rw [hnid]; exact Nat.le_refl _)
    (fun _ h => h.keep hcs) hS.scopesLe

/-- `checkInterrupt` of a task that is not cancelled, with no expired timeout and no
scope frame: no UB, and nothing changes. -/
theorem safe_checkInterrupt (s : State) (t : Weft.Sem.Task) (ht : s.tasks[s.cur]? = some t)
    (hcn : t.cancel = false) (hex : s.expired = []) (hc : AllCode s.frames) (hso : ScopesOk s) :
    Safe checkInterrupt s fun _ s' => s' = s := by
  unfold checkInterrupt lateTimeout liveFrames defers framesOf taskOf
  simp only [Safe, run_bind, run_get, ht, run_pure, hcn, Bool.false_and, Bool.false_eq_true,
    ↓reduceIte, hex, List.isEmpty_nil, beq_self_eq_true]
  rw [List.findSome?_eq_none_iff.mpr ?_]
  · rfl
  · intro x hx
    rcases hc x ((List.takeWhile_sublist _).subset (List.mem_reverse.mp hx)) with
      ⟨g, rfl⟩ | ⟨i, c, o, rfl⟩ | ⟨k, rfl⟩ | ⟨sid, rfl⟩ | ⟨id, th, rfl⟩ <;> try rfl
    show (match s.scopes[sid]? with
      | some sc => if !sc.propagated && sc.failure.isSome && sc.owner == s.cur then some sid else none
      | none => none) = none
    rcases e : s.scopes[sid]? with _ | sc
    · rfl
    · simp [(hso sid sc e).1]

/-- `checkInterrupt` of a cancelled task with no unwinding: no UB, and the task aborts
(U4a). -/
theorem safe_checkInterrupt_cancel (s : State) (t : Weft.Sem.Task) (ht : s.tasks[s.cur]? = some t)
    (hcn : t.cancel = true) (hc : AllCode s.frames) :
    Safe checkInterrupt s fun _ s' => s' = abortedState s .cancelled := by
  have e := run_checkInterrupt_cancel s t ht hcn hc
  unfold Safe; rw [e]

theorem unwD_end (env : Env) (tys : Tys) (B : BodyId → Prop)
    (ann : BodyId → CellAnn × CellAnn) (hP : ProgFrag env tys B ann) (s : State)
    (h : UnwD env tys B ann s) (he : UnwDEnd s) (t : Weft.Sem.Task)
    (ht : s.tasks[s.cur]? = some t) (hca : t.cancel = true → AllAbort env tys B)
    (hex : s.expired = []) (hso : ScopesOk s) :
    Safe (step env) s fun _ s' =>
      (((StackInv0 env tys B ann s' ∧ NoFresh s') ∧ Steady s s') ∧ OthersKept s s' ∧ Others s' ∧
        BgKeep s s' ∧ PreMoveS env tys s') ∨
      (t.cancel = true ∧ ((UnwF env s' ∧ AllAbort env tys B) ∧ Steady s s') ∧ OthersKept s s' ∧
        Others s' ∧ BgKeep s s') := by
  obtain ⟨v, g, fs, b, bd, l, n, k, hU, hW, hC, hid, hks, hbd, hp, hkl, hvk, hty⟩ := h
  obtain ⟨v', g', fs', pre, hfr⟩ := he
  obtain ⟨W, ⟨pre', hfr', hFU⟩ | ⟨g2, hfr', -⟩⟩ := hU
  rotate_left
  · rw [hfr] at hfr'; cases hfr'
  rw [hfr] at hfr'
  simp only [List.cons.injEq, SFrame.unwind.injEq] at hfr'
  obtain ⟨⟨rfl, -, ⟨⟩, rfl, -⟩, ⟨⟩, rfl⟩ := hfr'
  have hFU' : FramesU env s (.code g :: fs') := by simpa using hFU
  have hmain : Safe (deliver env v >>= fun _ => (get >>= fun st =>
      if (st.flow != Flow.done) = true then (checkInterrupt >>= fun _ => pure ()) else pure ()) :
      M Unit) { s with frames := .code g :: fs' }
      (fun _ s' => (((StackInv0 env tys B ann s' ∧ NoFresh s') ∧ Steady s s') ∧
        OthersKept s s' ∧ Others s' ∧ BgKeep s s' ∧ PreMoveS env tys s') ∨
      (t.cancel = true ∧ ((UnwF env s' ∧ AllAbort env tys B) ∧ Steady s s') ∧ OthersKept s s' ∧
        Others s' ∧ BgKeep s s')) := by
    have hsub : ∀ w ∈ (SFrame.code g :: fs'), w ∈ ({ s with frames := .code g :: fs' } : State).frames ∨
        w ∈ contFrames ({ s with frames := .code g :: fs' } : State) := fun w hw => .inl hw
    have hW1 : Waits env tys B ann { s with frames := .code g :: fs' } g fs' b :=
      waits_keep g fs' b hW (fun _ _ _ _ _ => ⟨keeps_of_eq rfl, rfl⟩)
        (fun _ hx => ⟨keeps_of_eq rfl, hx⟩) hks hFU'.own hsub (fun _ _ _ _ _ => linKeepAt_of_eq rfl)
        (Nat.le_refl _)
    have hC1 : Chain env tys B ann { s with frames := .code g :: fs' } g.body g.henv fs' :=
      chain_keep fs' g.body g.henv hC (fun _ _ _ _ _ => ⟨keeps_of_eq rfl, rfl⟩)
        (fun _ hx => ⟨keeps_of_eq rfl, hx⟩) hks hFU'.own
        (fun w hw => hsub w (List.mem_cons_of_mem _ hw)) (fun _ _ _ _ _ => linKeepAt_of_eq rfl)
        (Nat.le_refl _) (Nat.le_refl _) (fun _ h => h.keep (contsSame_of_eq rfl))
    refine safe_bind _ _ _ _ _ (deliver_waits env tys B ann hP _ g fs' b bd l n k v rfl hW1 hC1 hid
      hks hFU'.disj hFU'.own hbd hp hkl hvk hty hFU'.ot) ?_
    rintro _ s2 ⟨⟨⟨h0, hcm⟩, hOS⟩, hpm2⟩
    have hOK : OthersKept s s2 := hOS.1
    have hBG : BgKeep s s2 := hOS.2.2
    have hO2 : Others s2 := hFU'.ot.step' hOS.1 hOS.2.1 (taskFrames_of_view hcm.1)
    have hnf2 : NoFresh s2 := hFU'.nf.keep hcm.conts
    have hS : Steady s s2 := hcm.steady
    refine safe_bind _ _ s2 _ (fun st s' => s' = s2 ∧ st = s2) ⟨rfl, rfl⟩ ?_
    rintro st s3 ⟨e1, e2⟩
    subst e2; subst e1
    split
    · have hv2 := hcm.1
      simp only [schedView, Prod.mk.injEq] at hv2
      have ht2 : s3.tasks[s3.cur]? = some t := by rw [hv2.1, hv2.2.1]; exact ht
      have hex2 : s3.expired = [] := by rw [hv2.2.2.2.2.2.2.2.2]; exact hex
      have hc2 : AllCode s3.frames := by
        obtain ⟨f2, ws3, _, hfr2, -, -, -, -, hc2, -⟩ := h0
        rw [hfr2]
        intro w hw
        rcases List.mem_cons.mp hw with rfl | hw
        · exact .inl ⟨f2, rfl⟩
        · exact chain_code ws3 _ _ hc2 w hw
      cases hcn : t.cancel
      · refine safe_bind _ _ s3 _ _ (safe_checkInterrupt s3 t ht2 hcn hex2 hc2
          (hso.of_view hcm.1)) ?_
        rintro _ _ rfl
        exact .inl ⟨⟨⟨h0, hnf2⟩, hS⟩, hOK, hO2, hBG, hpm2⟩
      · -- A cancelled task aborts (U4a).
        refine safe_bind _ _ s3 _ _ (safe_checkInterrupt_cancel s3 t ht2 hcn hc2) ?_
        rintro _ _ rfl
        obtain ⟨⟨hU, hst⟩, hOS'⟩ := abort_inv0 hP (hca hcn) h0 hnf2 hO2 .cancelled
        exact .inr ⟨rfl, ⟨hU, hS.trans hst.steady⟩, hOK, hO2.step' hOS'.1 hOS'.2.1 rfl, hBG⟩
    · exact .inl ⟨⟨⟨h0, hnf2⟩, hS⟩, hOK, hO2, hBG, hpm2⟩
  have hfm : ∀ (s0 : State), StateT.run (ExceptT.run (List.filterM (fun t => do
      let x ← isDone t
      pure !x) ([] : List Nat))) s0 = (.ok [], s0) := fun _ => rfl
  have hch : StateT.run (ExceptT.run (childrenIn [])) s = (.ok [], s) := by
    unfold childrenIn; rw [show deepFuel = 99999 + 1 from rfl]; exact childrenIn_go_nil _ _
  unfold Safe step unwindStep
  simp only [run_bind, run_get, hfr]
  cases pre <;>
  · simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, run_bind, hch, hfm,
      List.forIn_nil, run_pure, run_modify, List.isEmpty_nil, run_get]
    unfold Safe at hmain
    simp only [run_bind, run_get] at hmain
    exact hmain

/-- `UnwD` does not depend on the parts of the state that the scheduler changes. -/
theorem unwD_congr {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s s' : State} (h : UnwD env tys B ann s)
    (hh : s'.heap = s.heap) (hk : s'.kept = s.kept) (hcp : s'.capture = s.capture)
    (hf : s'.frames = s.frames) (hl : s'.lins = s.lins) (hct : ContsSame s s')
    (hn : s.nextId ≤ s'.nextId) (hsc : ScopesKeep s s') (hrt : RootOf s' = RootOf s) :
    UnwD env tys B ann s' := by
  obtain ⟨v, g, fs, b, bd, l, n, k, hU, hW, hC, hid, hks, hbd, hp, hkl, hvk, hty⟩ := h
  have hU' : UnwInvR env (.deliver v) (.code g :: fs) s' := by
    obtain ⟨W, ⟨pre, hfr, hFU⟩ | ⟨g2, hfr, hCA, hFU⟩⟩ := hU
    · exact ⟨W, .inl ⟨pre, hf.trans hfr, framesU_keepC hFU hh hk hcp hl hct⟩⟩
    · exact ⟨W, .inr ⟨g2, hf.trans hfr, hCA, framesU_keepC hFU hh hk hcp hl hct⟩⟩
  have hown' := unwInvR_own hU'
  have hsub : ∀ w ∈ (SFrame.code g :: fs), w ∈ s'.frames ∨ w ∈ contFrames s' :=
    fun w hw => .inl (unwInvR_rest hU' w hw)
  have hks' : s'.kept.size ≤ s'.heap.size := by rw [hk, hh]; exact hks
  have hct' : s.conts.size ≤ s'.conts.size := by rw [hct.1]; exact Nat.le_refl _
  refine ⟨v, g, fs, b, bd, l, n, k, hU', waits_keep g fs b hW
    (fun _ _ _ _ _ => ⟨keeps_of_eq (by rw [hh]), by rw [hk]⟩)
    (fun _ hx => ⟨keeps_of_eq (by rw [hh]), by rw [hcp]; exact hx⟩) hks' hown' hsub
    (fun _ _ _ _ _ => linKeepAt_of_eq hl) hct' hsc, ?_,
    fun p hp => Nat.lt_of_lt_of_le (hid p hp) hn, hks', hbd, hp, hkl, hvk, hty⟩
  exact chain_keep fs g.body g.henv hC (fun _ _ _ _ _ => ⟨keeps_of_eq (by rw [hh]), by rw [hk]⟩)
    (fun _ hx => ⟨keeps_of_eq (by rw [hh]), by rw [hcp]; exact hx⟩) hks' hown'
    (fun w hw => hsub w (List.mem_cons_of_mem _ hw)) (fun _ _ _ _ _ => linKeepAt_of_eq hl) hct' hn
    (fun _ h => h.keep hct) hsc (fun h => h.of_eq hrt)

end Weft.Safety
