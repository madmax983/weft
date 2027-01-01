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
    env.tys = tys ∧ AllAbort env tys B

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
    (hz : s'.conts.size = s.conts.size) (hsz : MarksLe s s' := by marks_le) :
    MarkU s' w := h.keepSz (Nat.le_of_eq hz.symm) hsz

/-- A frame of an unwinding keeps `FrameU` when one cell `a` gets the value `.moved` and
the other cells keep their values. -/
theorem frameU_moved {env : Env} {s s' : State} {f : Frame} {a : Addr} (h : FrameU env s f)
    (hh : ∀ x, x ≠ a → s'.heap[x]? = s.heap[x]?) (ha : s'.heap[a]? = some (some .moved))
    (hl : s'.lins = s.lins)
    (hz : ∀ t, ResT s t → ResT s' t := by first | exact fun _ h => h | exact MarksLe.tsk (by marks_le))
    (hkm : KMineUp s s' := by first | kmine | exact MarksLe.km (by marks_le))
    (hc : s.conts.size ≤ s'.conts.size := by first | assumption | conts_le) :
    FrameU env s' f := by
  refine ⟨h.body, h.noRegion, h.owned, fun l x hx => ?_, h.distinct, h.lent, fun l x k hx hv => ?_⟩
  rotate_left
  · by_cases e : x = a
    · subst e; rw [ha] at hv; cases hv
    · obtain ⟨hlt, hm⟩ := h.kmine l x k hx (by rw [← hh x e]; exact hv)
      exact ⟨Nat.lt_of_lt_of_le hlt hc, hkm k hlt hm⟩
  by_cases e : x = a
  · subst e; exact ⟨_, ha, .inl noLin_moved, fun _ => noLin_moved⟩
  · rw [hh x e]
    obtain ⟨v, hv, hn, hln⟩ := h.cells l x hx
    exact ⟨v, hv, cellU_of_eq hn hl hz, hln⟩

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

/-- `dropConts` keeps `KMine` of each task: the record `k` becomes dropped. -/
theorem kmineA0_dropConts {s s' : State} {k : Nat} {r : ContRec}
    (hc : s'.conts = dropConts s.conts k r) : KMineAll0 s s' := by
  intro t j hm _ r' hr' he
  rw [hc, dropConts_get] at hr'
  split at hr'
  · cases hr'; cases he
  · exact hm (Array.getElem?_eq_some_iff.mp hr').1 r' hr' he

/-- The drop of a record of the running task keeps the records of the other tasks. -/
theorem kmineA_dropConts {s s' : State} {k : Nat} {r : ContRec}
    (hc : s'.conts = dropConts s.conts k r) (hk : s.conts[k]? = some r := by assumption)
    (ho : r.owner = s.cur := by assumption) : KMineAll s s' := by
  refine ⟨kmineA0_dropConts hc, fun j r0 hr0 _ hne => ?_, fun hN j r0 hr0 hst => ?_⟩
  · have hjk : ¬ (k = j ∧ k < s.conts.size) := fun ⟨e, _⟩ => by
      subst e; rw [hk] at hr0; cases hr0; exact hne ho
    rw [hc, dropConts_get]
    simp only [hjk, ↓reduceIte]
    exact hr0
  · rw [hc, dropConts_get] at hr0
    split at hr0
    · cases hr0; exact settled_dropped rfl rfl
    · exact hN j r0 hr0 hst

theorem kmineUp_dropConts {s s' : State} {k : Nat} {r : ContRec}
    (hc : s'.conts = dropConts s.conts k r) (hcur : s'.cur = s.cur := by cur_eq) : KMineUp s s' :=
  (kmineA0_dropConts hc).up hcur

/-- The drop of the fresh continuation `k` keeps the templates and the frames of the
other tasks. -/
theorem map_templFr_dropConts {c : Array ContRec} {k : Nat} {r : ContRec}
    (hr : c[k]? = some r) (hst : r.st = .fresh) :
    (dropConts c k r).toList.map templFr = c.toList.map templFr := by
  unfold dropConts
  rw [map_templFr_set _ _ _ fun x hx => ?_, map_templFr_set _ _ _ fun x hx => ?_]
  · rw [hr] at hx; cases hx; unfold templFr; rw [hst]
  · simp only [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_self_of_lt
      (lt_of_getElem? hr)] at hx
    cases hx; unfold templFr; rw [hst]; rfl

theorem map_templR_dropConts {c : Array ContRec} {k : Nat} {r : ContRec}
    (hr : c[k]? = some r) (hst : r.st = .fresh) :
    (dropConts c k r).toList.map templR = c.toList.map templR := by
  unfold dropConts
  rw [map_templR_set _ _ _ fun x hx => ?_, map_templR_set _ _ _ fun x hx => ?_]
  · rw [hr] at hx; cases hx; unfold templR; rw [hst]
  · simp only [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_self_of_lt
      (lt_of_getElem? hr)] at hx
    cases hx; unfold templR; rw [hst]

theorem templFrames_dropConts {s s' : State} {k : Nat} {r : ContRec} (hr : s.conts[k]? = some r)
    (hst : r.st = .fresh) (hc : s'.conts = dropConts s.conts k r) : templFrames s' = templFrames s :=
  templFrames_eq_of_map (by rw [hc]; exact map_templFr_dropConts hr hst)

theorem map_freshFrO_dropConts {c : Array ContRec} {k : Nat} {r : ContRec} {t : Nat}
    (hr : c[k]? = some r) (ho : r.owner = t) :
    (dropConts c k r).toList.map (freshFrO t) = c.toList.map (freshFrO t) := by
  unfold dropConts
  rw [map_set_of _ _ _ fun x hx => ?_, map_set_of _ _ _ fun x hx => ?_]
  · rw [hr] at hx; cases hx; unfold freshFrO; simp [ho]
  · simp only [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_self_of_lt
      (lt_of_getElem? hr)] at hx
    cases hx; unfold freshFrO; simp [ho]

theorem taskFrames_dropConts {s s' : State} {k : Nat} {r : ContRec} (hr : s.conts[k]? = some r)
    (hst : r.st = .fresh) (hc : s'.conts = dropConts s.conts k r) (ht : s'.tasks = s.tasks)
    (hcur : s'.cur = s.cur) (ho : r.owner = s.cur) : taskFrames s' = taskFrames s :=
  taskFrames_eq_of_map ht hcur (by rw [hc]; exact map_templFr_dropConts hr hst)
    (by rw [hc]; exact map_freshFrO_dropConts hr ho)

theorem heldFrames_dropConts {s s' : State} {k : Nat} {r : ContRec} (hr : s.conts[k]? = some r)
    (hc : s'.conts = dropConts s.conts k r) (hcur : s'.cur = s.cur) (ho : r.owner = s.cur) :
    heldFrames s' = heldFrames s := by
  unfold heldFrames
  have e := map_freshFrO_dropConts (t := s.cur) hr ho
  rw [hc, hcur]
  simp only [List.flatMap_def, e]

theorem templEq_dropConts {s s' : State} {k : Nat} {r : ContRec} (hr : s.conts[k]? = some r)
    (hst : r.st = .fresh) (hc : s'.conts = dropConts s.conts k r) (hcur : s'.cur = s.cur)
    (ho : r.owner = s.cur) : TemplEq s s' :=
  templEq_of_map (by rw [hc]; exact map_templR_dropConts hr hst) (heldFrames_dropConts hr hc hcur ho)

/-- After the drop of the fresh continuation `k`, no continuation is fresh or holds
frames. -/
theorem noFresh_dropConts {s s' : State} {k : Nat} {r : ContRec}
    (hoth : ∀ (j : Nat) (r' : ContRec), j ≠ k → s.conts[j]? = some r' →
      (r'.st ≠ .fresh ∨ r'.owner = s.cur) → Settled r')
    (hc : s'.conts = dropConts s.conts k r) (hcur : s'.cur = s.cur := by cur_eq) :
    NoFresh s' := by
  intro j r' hj ho
  rw [hc, dropConts_get] at hj
  split at hj
  · cases hj; exact settled_dropped rfl rfl
  · rename_i hn
    by_cases e : j = k
    · subst e
      have hlt := lt_of_getElem? hj
      exact absurd ⟨rfl, hlt⟩ hn
    · exact hoth j r' e hj (by rw [hcur] at ho; exact ho)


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
    hd, hra, hwg, hhe, hcg, hk, hrst, hrm, hrf, hcf, hoth, hpk, hcq, hcl0, hQu, -, -, -, hkow⟩ :=
    hs.toO_ret hR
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
  have hab : AllAbort env tys B ∧
      plainL tys bd bd.ret = true := by
    rcases hra with ⟨P, hPb, hPre⟩ | ⟨-, hab⟩
    · exfalso
      rcases hPre.1 f.block blk hPb hblk with ⟨blk2, _, _, _, _, _, _, hblk2, -, hterm, -⟩ |
        ⟨-, ⟨_, hk', -⟩ | ⟨_, _, _, hk', -⟩ | ⟨⟨⟨_, _, _, _, _, _, _, _, hk', -⟩, -⟩, -⟩ |
          ⟨_, _, _, _, _, _, _, _, hk', -⟩ | ⟨_, _, _, _, _, _, hk', -⟩ |
          ⟨_, _, _, _, _, _, _, _, _, hk', -⟩⟩
      · rw [hblk] at hblk2; cases hblk2; rw [hkR] at hterm; cases hterm
      all_goals (rw [hkR] at hk'; cases hk')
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
  obtain ⟨hvg, hBg, hwog, htkg, -, herg, bdg, blkg, c0g, i0g, args, l, n, cb, hbg, hblkg, hc0g,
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
    (kontOf_of_kind hkcb) (scpOf_of_kind hkcb) (tskOf_of_kind hkcb) (itrOf_of_kind hkcb) (srefOf_of_kind hkcb)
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
  have hnf1 : NoFresh S1 := noFresh_dropConts hoth rfl
  have hkm1 : KMineUp s S1 := kmineUp_dropConts rfl rfl
  have htS1 : taskFrames S1 = taskFrames s :=
    taskFrames_dropConts (s' := S1) hk hrst rfl rfl rfl hkow
  have hd2 : List.Pairwise Disj (.code f :: W) := by
    rw [hcf] at hd
    exact hd.sublist (List.Sublist.cons_cons _ (List.Sublist.cons _ (List.Sublist.refl _)))
  have hdf := (List.pairwise_cons.mp hd2).1
  have hfU : FrameU env s f :=
    frameInv_U hinv he (hab.1 _ _ hB he) (hP.body _ hB).choose_spec.2.2 hfo
  have hWU : ∀ w ∈ W, (∃ g', w = .code g' ∧ FrameU env s g') ∨ MarkU s w := by
    intro w hw
    simp only [W, hrf, List.cons_append, List.mem_cons, List.append_assoc,
      List.mem_append] at hw
    rcases hw with rfl | hw
    · obtain ⟨hB0, hfo0, bd0, _, _, hb0, hinv0⟩ := parkedT_inv hpk
      refine .inl ⟨f0, rfl, frameU_keep (frameInv_U hinv0 hb0 (hab.1 _ _ hB0 hb0)
        (hP.body _ hB0).choose_spec.2.2 hfo0) fun _ _ _ => keeps_refl _ _⟩
    · refine chain_U hP hab _ f0.body f0.henv hcq (fun x hx => ?_) w ?_
      · rcases List.mem_append.mp hx with hx | hx
        · exact hQu x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · rfl
        rcases List.mem_cons.mp hx with rfl | hx
        · rfl
        · exact (chain_code_nl hcg fun hl => hwg.not_leaf hl).noU x hx
      · simpa [List.mem_append, List.mem_cons] using hw
  have hWs : ∀ w ∈ (SFrame.code f :: W), w ∈ s.frames ++ contFrames s := by
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · rw [hfr]; exact List.mem_append_left _ (List.mem_cons_self ..)
    rcases List.mem_append.mp hw with hw | hw
    · exact List.mem_append_right _ (by rw [hcf]; exact hw)
    · exact List.mem_append_left _ (by rw [hfr]; simp_all)
  have hFU1 : FramesU env S1 (.code f :: W) := by
    refine ⟨?_, hd2, ?_, hnf1, hO.step (fun w hw l' x hx => .inl ⟨w, hWs w ?_, l', hx⟩) htS1
      (Nat.le_of_eq (storeCell_size _ _ _).symm), ?_⟩
    · refine own_cells hown1 rfl rfl rfl (fun x hx => .inl ?_) (linsUp_of_eq rfl)
        (Nat.le_of_eq (dropConts_size _ _ _).symm)
      rcases hx with ⟨w, hw, l', hl'⟩ | ⟨w, hw, l', hl'⟩
      · rcases List.mem_cons.mp hw with rfl | hw
        · exact .inl ⟨.code f, by show _ ∈ s.frames; rw [hfr]; exact List.mem_cons_self .., l', hl'⟩
        rcases List.mem_append.mp hw with hw | hw
        · exact .inr ⟨w, park_of_cont (by show w ∈ contFrames s; rw [hcf]; exact hw), l', hl'⟩
        · exact .inl ⟨w, by show _ ∈ s.frames; rw [hfr]; simp_all, l', hl'⟩
      · have hw' : w ∈ contFrames S1 ++ taskFrames S1 := hw
        rw [hnf1.frames, List.nil_append, htS1] at hw'
        exact .inr ⟨w, List.mem_append_right _ hw', l', hl'⟩
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | hw
      · exact .inl ⟨f, rfl, frameU_moved hfU h1h h1a rfl (hkm := hkm1)
          (hc := Nat.le_of_eq (dropConts_size _ _ _).symm)⟩
      have hna : ∀ (l' : LocalId) (x : Addr), w.cellOf l' = some x → x ≠ a := fun l' x hx e =>
        hdf w hw bd.ret l' x (ownCell_code (hinv.notLent hfrag.uret) (e ▸ ha)) hx
      rcases hWU w hw with ⟨g', rfl, hU⟩ | hm
      · exact .inl ⟨g', rfl, frameU_keep hU (fun l' x hx =>
          keeps_of_eq (h1h x (hna l' x ((cellOf_code g' l' x).mpr hx)))) (hkm := hkm1)
          (hc := Nat.le_of_eq (dropConts_size _ _ _).symm)⟩
      · exact .inr (hm.size (dropConts_size _ _ _) (.of_eq rfl rfl rfl rfl hkm1))
    · rcases List.mem_append.mp hw with hw | hw
      · exact hw
      · have hw' : w ∈ contFrames S1 := hw
        rw [hnf1.frames] at hw'; cases hw'
    · refine lentIn_code (fun l' hl' => ?_) ?_
      · obtain ⟨x, hx, w, hw, l'', hl''⟩ := lentIn_head hinv hfr l' hl'
        refine ⟨x, hx, w, ?_, l'', hl''⟩
        rcases List.mem_cons.mp hw with rfl | hw
        · simp [SFrame.cellOf] at hl''
        · exact List.mem_append_right _ hw
      · obtain ⟨-, -, bd0, c0', i0', -, hinv0⟩ := parkedT_inv hpk
        have e : W = .code f0 :: (Q ++ .handle i c o :: .code g :: fs) := by simp [W, hrf]
        rw [e]
        exact lentIn_code (lentIn_head hinv0 rfl) (chain_lentIn _ _ _ _ (Nat.le_refl _) hcq)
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
  have hs'x : s'.expired = s.expired := by
    rw [← hs']; show (endState _ _).expired = _; rw [endState_eq]; rfl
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
    rw [← hs']
    refine (taskFrames_dropConts (s := popState (storeCell s a .moved) bd f (.code g :: fs))
      (s' := freshDrop (popState (storeCell s a .moved) bd f (.code g :: fs)) k r g fs v) (k := k) (r := r) (by rw [popState, endState_eq]; exact hk) hrst rfl rfl rfl
      (by rw [popState, endState_eq]; exact hkow)).trans ?_
    rw [taskFrames_popState]; rfl
  have hs'sm : s'.sims = S1.sims := by
    rw [← hs']; show (endState _ _).sims = _; rw [endState_eq]
  have hs'o : s'.scopes = S1.scopes := by
    rw [← hs']; show (endState _ _).scopes = _; rw [endState_eq]
  have hs'u : s'.cur = S1.cur := by
    rw [← hs']; show (endState _ _).cur = _; rw [endState_eq]
  have hs'q : s'.tasks = S1.tasks := by
    rw [← hs']; show (endState _ _).tasks = _; rw [endState_eq]
  have hFU : FramesU env s' W :=
    framesU_congr (framesU_pop bd hFU1 he) hs'h hs'k hs'cp hs'l hs'c (hs't.trans htS1.symm)
      (.of_eq hs'sm hs'o hs'u hs'q (KMineUp.of_eq hs'c hs'u))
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
    refine own_subC hFU.own rfl rfl rfl (fun x ⟨w, hw, l', hl'⟩ => .inl ?_)
      (linsUp_of_eq rfl) (contsSame_of_eq rfl)
    rw [hs'f] at hw
    rcases List.mem_cons.mp hw with rfl | hw
    · obtain ⟨w', hw', l'', hl''⟩ := cellOf_unwind_mem hl'
      exact ⟨w', List.mem_append_left _ hw', l'', hl''⟩
    · exact ⟨w, hgW w hw, l', hl'⟩
  have hsub : ∀ w ∈ (SFrame.code g :: fs), w ∈ s'.frames ∨ w ∈ contFrames s' :=
    fun w hw => .inl (by rw [hs'f]; exact List.mem_cons_of_mem _ hw)
  have hct : s.conts.size ≤ s'.conts.size := by rw [hs'c, dropConts_size]; exact Nat.le_refl _
  have hsz : s.sims.size ≤ s'.sims.size := Nat.le_of_eq (by
    rw [← hs']; show _ = (endState _ _).sims.size; rw [endState_eq]; rfl)
  -- The timeout marks: the frames of the unwinding are frames of the continuation.
  have hmf : MarkFrom s s' := by
    have hc' : contFrames s' = [] := by rw [← hnf1.frames]; exact contFrames_of_conts hs'c hs'u
    have hin : ∀ w ∈ W, w ∈ flatU (s.frames ++ contFrames s) :=
      fun w hw => mem_flatU.mpr (.inl (hWs w (List.mem_cons_of_mem _ hw)))
    refine markFrom_flat (fun w hw => ?_) (fun x hx => .inl ?_)
    · rw [hc', List.append_nil, hs'f] at hw
      rcases mem_flatU.mp hw with hw | ⟨fs1, ds, a1, p1, xs1, hu, hm⟩
      · rcases List.mem_cons.mp hw with rfl | hw
        · exact .inr (.inl rfl)
        · exact .inr (.inr (hin w (List.mem_append_right _ hw)))
      · rcases List.mem_cons.mp hu with hu | hu
        · simp only [SFrame.unwind.injEq] at hu
          rw [hu.1] at hm
          exact .inr (.inr (hin w (List.mem_append_left _ hm)))
        · exact .inr (.inr (mem_flatU.mpr (.inr ⟨fs1, ds, a1, p1, xs1,
            hWs _ (List.mem_cons_of_mem _ (List.mem_append_right _ hu)), hm⟩)))
    · have e : s'.expired = s.expired := by
        rw [← hs']; show (endState _ _).expired = _; rw [endState_eq]; rfl
      rw [e]; exact hx
  have hOS : OthersStep s s' := by
    refine ⟨fun w hw _ l' x hx => ⟨keeps_of_eq ?_, by rw [hs'k], linKeepAt_of_eq hs'l,
        fun b hb => keeps_of_eq (by
          -- A buffer of a cell of another task: not `a`, and the pop keeps it.
          have hxa : x ≠ a := fun e => (hO w hw l' x hx).2 (.code f)
            (by rw [hfr]; exact List.mem_append_left _ (List.mem_cons_self ..)) bd.ret
            ((cellOf_code f bd.ret x).mpr (e ▸ ha))
          have hxc : IsCell s x := .inr ⟨w, List.mem_append_right _ hw, l', hx⟩
          have hba : b ≠ a := fun e => (hinv.own.out x b hxc hb).1 (e ▸ hca)
          have hb1 : b ∈ bufsAt S1.heap x := by
            show b ∈ bufsAt (storeCell s a .moved).heap x
            rw [bufsAt_store_other hinv.own hxc hca hxa]; exact hb
          rw [hs'h, keep_endState_otB bd hFU1 b ⟨w, by rw [htS1]; exact hw, l', x, hx, hb1⟩]
          exact h1h b hba)⟩,
      fun w hw l' x hx => ?_, ⟨hkc, hct, by rw [hs'n]; exact Nat.le_refl _, fun j h0 hj => ?_, hs'sc, hsz,
        templEq_dropConts hk hrst hs'c hs'u hkow, kmineA_dropConts hs'c⟩, hmf⟩
    rotate_right
    · obtain ⟨r', hr', hst', hto⟩ := hj
      unfold ClauseDone
      rw [hs'c, dropConts_get]
      by_cases e : k = j
      · subst e
        rw [hk] at hr'; cases hr'
        have hlt := lt_of_getElem? hk
        simp only [true_and, hlt, ↓reduceIte]
        exact ⟨_, rfl, by simp, by first | exact .inl rfl | simp [TemplO]⟩
      · simp only [e, false_and, ↓reduceIte]
        exact ⟨r', hr', hst', hto⟩
    · rw [hs'h, keep_endState_ot bd hFU1 w (by rw [htS1]; exact hw) l' x hx]
      exact h1h x fun e => (hO w hw l' x hx).2 (.code f)
        (by rw [hfr]; exact List.mem_append_left _ (List.mem_cons_self ..)) bd.ret
        ((cellOf_code f bd.ret x).mpr (e ▸ ha))
    · have hc' : contFrames s' = [] := by rw [← hnf1.frames]; exact contFrames_of_conts hs'c hs'u
      rw [hs'f, hc', List.append_nil] at hw
      rcases List.mem_cons.mp hw with rfl | hw
      · obtain ⟨w', hw', l'', hl''⟩ := cellOf_unwind_mem hx
        exact .inl ⟨w', hWs w' (List.mem_cons_of_mem _ (List.mem_append_left _ hw')), l'', hl''⟩
      · exact .inl ⟨w, hWs w (List.mem_cons_of_mem _ (hgW w hw)), l', hx⟩
  have hkmS : KMineUp s s' := kmineUp_dropConts hs'c hs'u
  have hob : OthersHoldB s s' := othersHoldB_of_kept hinv.own hOS.1
    (fun w hw => by rw [hs't]; exact List.mem_append_left _ hw)
    fun b hb => hb.congr (by rw [hs'u]; rfl) (by rw [hs'q]; rfl) (.of_eq (by rw [hs'o]; rfl))
  have hW' : Waits env tys B ann s' g fs f.body :=
    waits_keep (hob := hob) (hkm := hkmS) g fs _ hwg hh hkc hks hown' hsub (fun _ _ _ _ _ => linKeepAt_of_eq hs'l) hct hs'sc
  have hC' : Chain env tys B ann s' g.body g.henv fs := by
    refine chain_keep (hob := hob) (hkm := hkmS) fs g.body g.henv hcg (fun w hw => hh w (List.mem_cons_of_mem _ hw)) hkc hks
      hown' (fun w hw => hsub w (List.mem_cons_of_mem _ hw))
      (fun _ _ _ _ _ => linKeepAt_of_eq hs'l) hct (by rw [hs'n]; exact Nat.le_refl _) ?_ hs'sc
      (fun h => h.of_eq hs'r)
    rintro j h0 ⟨r', hr', hst', hto⟩
    have hjk : k ≠ j := by
      rintro rfl; rw [hk] at hr'; cases hr'; exact hst' hrst
    refine ⟨r', ?_, hst', hto⟩
    rw [hs'c, dropConts_get]
    simp only [hjk, false_and, ↓reduceIte]
    exact hr'
  refine ⟨⟨⟨v, g, fs, f.body, bdg, l, n, kv, ⟨_, .inl ⟨r.frames, [], _, false, _, _, hs'f, .base, abVs_nil, .inr rfl, rfl⟩, hFU⟩, hW', hC',
    fun p hp => by rw [hs'n]; exact hid p (hhe ▸ hp), hks, hbg, hpg, hkl, hvk, hat.tyEq, hab⟩, ?_⟩, hOS⟩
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
    Safe (deliver env v) s fun _ s' => (((StackInv0 env tys B ann s' ∧
      ∀ w ∈ s'.frames, isUnwind w = false) ∧ CalmP s s') ∧
      OthersStep s s') ∧ PreMoveS env tys s' := by
  have hfsU := (chain_code_nl hC fun hl => hW.not_leaf hl).noU
  obtain ⟨hvg, hBg, hwog, htkg, -, herg, bdg', blkg, c0g, i0g, args, l', n', cb, hbg, hblkg, hc0g,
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
    refine ⟨fun w hw _ y x hy => ⟨keeps_of_eq (hsh x fun e => ?_), by rw [hkept],
      linKeepAt_of_eq hli, fun b hb => keeps_of_eq (hsh b fun e =>
        (hown.out x b (.inr ⟨w, List.mem_append_right _ hw, y, hy⟩) hb).1 (e ▸ hcb0))⟩, fun w hw y x hy => ?_, bgKeep_of_calmP hkc hcm,
      markFrom_top hfr hxs hcm.conts.frames hcm.expired⟩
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
  refine ⟨⟨⟨⟨?_, fun w hw => ?_⟩, hcm⟩, hOS⟩, preMoveS_top hxs hbd (.inl hne)⟩
  rotate_left
  · rw [hxs] at hw
    rcases List.mem_cons.mp hw with rfl | hw
    · rfl
    · exact hfsU w hw
  -- The frame at its next block.
  obtain ⟨t, ht, hsub⟩ := hsucc n hn1
  obtain ⟨-, -, hisucc⟩ := (hbeg ▸ hfragg.init.2.2 g.block hltg) i0g hi0g
  obtain ⟨t', ht', -, hsub'⟩ := hisucc n hn1
  have hnl : n < bdg.blocks.size := hfragg.cells.1 ▸ lt_of_getElem? ht
  have hncl : bdg.blocks[n].cleanup = false := by
    obtain ⟨b', hb', hc'⟩ := (hfragg.blocks g.block blkg c0g i0g hblkg hc0g hi0g hclg).2.2.1 n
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
  have hob : OthersHoldB s s' := othersHoldB_store hown hO hfr hbc hsh (by fork_held)
  refine ⟨{ g with pending := none, chain := false, block := n, stmt := 0 }, xs, bdg, hxs, hBg,
    hbd, ⟨hbd, hrg, ⟨bdg.blocks[n], t, t', Array.getElem?_eq_getElem hnl, ht, ht', hncl,
      Nat.zero_le _, ?_⟩, htys, noGuard_start rfl⟩, rfl, ?_, ?_, ?_⟩
  · simp only [stmtsOps, stmtsInit, List.take_zero, List.flatMap_nil]
    exact h4
  · refine chain_keep (hob := hob) xs g.body g.henv hC hkx hkc hks h4.own
      (fun w hw => .inl (by rw [hxs]; exact List.mem_cons_of_mem _ hw))
  · rw [hxs]
    rw [hfr] at hd
    exact List.pairwise_cons.mpr ⟨fun w hw => hdg w hw, (List.pairwise_cons.mp hd).2⟩
  · refine ⟨views_keep (hvg bdg hbd) rfl (fun l' x hx => .inl ⟨l', hx⟩)
      (fun w hw y x hy => (hkx w hw y x hy).1) hkc (fun _ => hob), .inl hne,
      fun p hp => Nat.lt_of_lt_of_le (hid p hp) hcm.nextId, hwog,
      topKont_ret htkg hbd hblkg (wterm_waitDest hwt) (by simp [pendNext, hp]) rfl rfl rfl fun y x hy hx =>
        hsh x fun e => hy (hinvg.distinct y l x hx (e ▸ hbc))⟩

/-- The real state of an unwinding on the frames `rest` has the ownership invariant. -/
theorem unwInvR_own {env : Env} {after : After} {rest : List SFrame} {s : State}
    (h : UnwInvR env after rest s) : OwnInv s := by
  obtain ⟨W, hA, hU⟩ := h
  exact own_subC hU.own rfl rfl rfl (fun x ⟨w, hw, l, hl⟩ => .inl (hA.cells w hw l x hl))
    (linsUp_of_eq rfl) (contsSame_of_eq rfl)

/-- The frames `rest` below an unwinding are frames of the stack. -/
theorem unwInvR_rest {env : Env} {after : After} {rest : List SFrame} {s : State}
    (h : UnwInvR env after rest s) : ∀ w ∈ rest, w ∈ s.frames :=
  h.choose_spec.1.rest

/-- The unwinding of `UnwD` has no frame left: the next step ends it. The frame below it
is not in chain mode (U5f.4: an inner unwinding of `UnwindValue` is on a frame in chain
mode). -/
def UnwDEnd (s : State) : Prop :=
  ∃ v g fs pre, s.frames = .unwind [] [] (.deliver v) pre [] :: .code g :: fs ∧ g.chain = false

/-- A step of the unwinding of `UnwD` that is not at its end: no UB, and `UnwD` holds
after it. -/
theorem unwD_step (env : Env) (tys : Tys) (B : BodyId → Prop)
    (ann : BodyId → CellAnn × CellAnn) (s : State) (h : UnwD env tys B ann s)
    (he : ¬ UnwDEnd s) (hab : ¬ UnwAb s) (hnw : NoWait s)
    (htk : ∃ t, s.tasks[s.cur]? = some t ∧ t.simWorker = 0) (hTd : TemplDrop env s) :
    Safe (step env) s fun _ s' =>
      (UnwD env tys B ann s' ∧ StillD s s') ∧ OthersKept s s' ∧ BgKeepS s s' ∧ MarkFrom s s' := by
  obtain ⟨v, g, fs, b, bd, l, n, k, hU, hW, hC, hid, hks, hbd, hp, hkl, hvk, hty, haa⟩ := h
  refine safe_mono _ s _ _ (unw_step env (.deliver v) (.code g :: fs) s hU
    (fun pre e => he ⟨v, g, fs, pre, e, hW.chain⟩) hab hnw htk hTd) ?_
  rintro _ s' ⟨hU', hS, hMF, hRK⟩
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
  have hob : OthersHoldB s s' := othersHoldB_of_kept (unwInvR_own hU) hRK.others
    (fun w hw => List.mem_append_left _ (by rw [hcs.2.2.1]; exact hw))
    hS.forkHeld
  refine ⟨⟨⟨v, g, fs, b, bd, l, n, k, hU', waits_keep (hob := hob) g fs b hW hh hkc hks' hown' hsub
    (fun w hw l a ha => hlins.2 w (List.mem_append_left _ hw) l a ha) hct hS.scopesLe, ?_, fun p hp => by rw [hnid]; exact hid p hp,
    hks', hbd, hp, hkl, hvk, hty, haa⟩, hS⟩, hRK.others, hRK.bg hS, hMF⟩
  exact chain_keep (hob := hob) fs g.body g.henv hC (fun w hw => hh w (List.mem_cons_of_mem _ hw)) hkc hks'
    hown' (fun w hw => hsub w (List.mem_cons_of_mem _ hw))
    (fun w hw l a ha => hlins.2 w (List.mem_append_left _ (List.mem_cons_of_mem _ hw)) l a ha) hct (by first | (apply linsUp_of_eq; rw [hnid]; done) | (apply linsUp_of_eq; rw [hnid]; rfl) | (rw [hnid]; exact Nat.le_refl _))
    (fun _ _ h => h.keepD hcs) hS.scopesLe

/-- `checkInterrupt` of a cancelled task with no unwinding: no UB, and the task aborts
(U4a). -/
theorem safe_checkInterrupt_cancel (s : State) (t : Weft.Sem.Task) (ht : s.tasks[s.cur]? = some t)
    (hcn : t.cancel = true) (hc : AllCode s.frames) :
    Safe checkInterrupt s fun _ s' => s' = abortedState s .cancelled := by
  have e := run_checkInterrupt_cancel s t ht hcn hc
  unfold Safe; rw [e]

/-- `UnwD` does not depend on the parts of the state that the scheduler changes. -/
theorem unwD_congr {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s s' : State} (h : UnwD env tys B ann s)
    (hh : s'.heap = s.heap) (hk : s'.kept = s.kept) (hcp : s'.capture = s.capture)
    (hf : s'.frames = s.frames) (hl : s'.lins = s.lins) (hct : ContsSame s s')
    (hn : s.nextId ≤ s'.nextId) (hsc : ScopesKeep s s') (hrt : RootOf s' = RootOf s)
    (hsz : s.sims.size ≤ s'.sims.size := by sims_le)
    (hfh : ∀ b, ForkHeld s b → ForkHeld s' b := by fork_held) :
    UnwD env tys B ann s' := by
  obtain ⟨v, g, fs, b, bd, l, n, k, hU, hW, hC, hid, hks, hbd, hp, hkl, hvk, hty, haa⟩ := h
  have hU' : UnwInvR env (.deliver v) (.code g :: fs) s' := by
    obtain ⟨W, hA, hFU⟩ := hU
    exact ⟨W, by rw [hf]; exact hA.mono (MarksLe.of hsc hsz).tsk, framesU_keepC hFU hh hk hcp hl hct (.of hsc hsz)⟩
  have hown' := unwInvR_own hU'
  have hsub : ∀ w ∈ (SFrame.code g :: fs), w ∈ s'.frames ∨ w ∈ contFrames s' :=
    fun w hw => .inl (unwInvR_rest hU' w hw)
  have hks' : s'.kept.size ≤ s'.heap.size := by rw [hk, hh]; exact hks
  have hct' : s.conts.size ≤ s'.conts.size := by rw [hct.1]; exact Nat.le_refl _
  refine ⟨v, g, fs, b, bd, l, n, k, hU', waits_keep (hob := othersHoldB_of_eq hfh hh) g fs b hW
    (fun _ _ _ _ _ => ⟨keeps_of_eq (by rw [hh]), by rw [hk]⟩)
    (fun _ hx => ⟨keeps_of_eq (by rw [hh]), by rw [hcp]; exact hx⟩) hks' hown' hsub
    (fun _ _ _ _ _ => linKeepAt_of_eq hl) hct' hsc, ?_,
    fun p hp => Nat.lt_of_lt_of_le (hid p hp) hn, hks', hbd, hp, hkl, hvk, hty, haa⟩
  exact chain_keep (hob := othersHoldB_of_eq hfh hh) fs g.body g.henv hC (fun _ _ _ _ _ => ⟨keeps_of_eq (by rw [hh]), by rw [hk]⟩)
    (fun _ hx => ⟨keeps_of_eq (by rw [hh]), by rw [hcp]; exact hx⟩) hks' hown'
    (fun w hw => hsub w (List.mem_cons_of_mem _ hw)) (fun _ _ _ _ _ => linKeepAt_of_eq hl) hct' hn
    (fun _ _ h => h.keep hct) hsc (fun h => h.of_eq hrt)

end Weft.Safety
