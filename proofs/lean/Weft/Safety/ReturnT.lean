/-
The return of a clause frame through the clause mark of a continuation with a template
(Track M, stage MM).

A `multi` continuation that has resumed keeps its template frames. The `Return` of the
clause frame goes through the clause mark: the machine drops the record and its
template (`takeFrames`, `endCont`, `dropFrames`), then it gives the value to the frame
below the mark. The drop of the template changes only cells of the template. These
cells are no cells of the stack, of the other tasks or of the other templates.
-/
import Weft.Safety.PadFresh

namespace Weft.Safety

open Weft.Sem Weft.IR

/-! ## The drop of the template at the clause mark -/

theorem deliver_clauseT (env : Env) (s : State) (k : Nat) (r : ContRec) (g : Frame)
    (rest : List SFrame) (v : Val) (hfr : s.frames = .clause k :: .code g :: rest)
    (hk : s.conts[k]? = some r) (hst : r.st ≠ .fresh) (hsh : CopyShape env r.frames)
    (hv : ∀ a ∈ dropCells env r.frames, ∀ x, s.heap[a]? = some (some x) → RefOrFree x) :
    ∃ t', StateT.run (ExceptT.run (deliver env v)) s = StateT.run (ExceptT.run (deliver env v)) t' ∧
      DropKeep (endRecS { s with frames := .code g :: rest } k r) (dropCells env r.frames) t' := by
  have hlt : k < s.conts.size := lt_of_getElem? hk
  obtain ⟨t', h1, h2⟩ := run_dropFrames_flat env (endRecS { s with frames := .code g :: rest } k r)
    r.frames hsh hv
  refine ⟨t', ?_, h2⟩
  have htf : t'.frames = .code g :: rest := by rw [h2.rest]
  unfold deliver
  rw [deepFuel_succ]
  conv => lhs; unfold deliver.go
  simp only [run_bind, run_get, hfr]
  rw [run_pop _ _ _ hfr]
  have hk1 : ({ s with frames := .code g :: rest } : State).conts[k]? = some r := hk
  unfold takeFrames dropNow endCont
  simp only [run_bind, run_get, hk1, run_modify]
  have h3 : (s.conts.set! k { r with frames := [] })[k]? = some { r with frames := [] } := by
    simp [Array.set!_eq_setIfInBounds, hlt]
  have hb : (({ r with frames := [] } : ContRec).st == .fresh) = false := by
    cases h : r.st <;> first | rfl | exact absurd h hst
  simp only [h3, hb, Bool.false_eq_true, ↓reduceIte, run_pure, run_bind, run_get, run_modify]
  have e : ({ s with frames := (.code g :: rest), conts := ((s.conts.set! k { r with frames := [] }).set! k { r with st := .dropped, frames := [] }) } : State) =
      endRecS { s with frames := .code g :: rest } k r := by
    simp only [endRecS, dropRec, Array.set!_eq_setIfInBounds, Array.setIfInBounds_setIfInBounds]
  rw [e, h1]
  dsimp only
  rw [show (99999 : Nat) = 99998 + 1 from rfl]
  exact deliver_go_code env t' g rest v htf 99998 99999

/-- `Return` of a frame through the clause mark of a continuation that is not fresh, with
a template (stage MM): the callee's own cells are dropped, the record is dropped and its
template drops (state `T`), then the value goes to the caller as in `return_drop`. -/
theorem return_dropT (env : Env) (bd : Body) (s : State) (f g : Frame)
    (rest : List SFrame) (a : Addr) (v : Val) (l : LocalId) (b : Addr) (old : Val)
    (n : BlockId) (k : Nat) (r : ContRec)
    (hfr : s.frames = .code f :: .clause k :: .code g :: rest) (hk : s.conts[k]? = some r)
    (hst : r.st ≠ .fresh) (hb : env.prog.bodies[f.body]? = some bd)
    (hret : f.cells[bd.ret]? = some (some a)) (hv : s.heap[a]? = some (some v))
    (hown : OwnInv (storeCell s a .moved))
    (hcl : ∀ x ∈ ownList (storeCell s a .moved) bd f, IsCell (storeCell s a .moved) x)
    (hnd : (ownList (storeCell s a .moved) bd f).Nodup)
    (hnt : NoTaskIn (storeCell s a .moved) (ownList (storeCell s a .moved) bd f))
    (hch : g.chain = false) (hp : g.pending = some ⟨⟨l, #[]⟩, some n⟩)
    (hl : PlainLocal g l b) (hr : NoRegion env g.body) (hsh : CopyShape env r.frames)
    (hvP : ∀ x ∈ dropCells env r.frames, ∀ u,
      (popState (storeCell s a .moved) bd f (.code g :: rest)).heap[x]? = some (some u) →
        RefOrFree u) :
    ∃ T : State, DropKeep (endRecS (popState (storeCell s a .moved) bd f (.code g :: rest)) k r)
        (dropCells env r.frames) T ∧
      (OwnInv T → T.heap[b]? = some (some old) →
        Safe (execTerm env bd .Return) s fun _ s' =>
          TopIs s' { g with pending := none, chain := false, block := n, stmt := 0 } ∧
          s'.heap = (storeCell (dropBufs T.heap T b) b v).heap ∧
          s'.kept = s.kept ∧ s'.capture = s.capture ∧ s'.frames.tail = rest ∧ s'.lins = s.lins ∧
          CalmP T s') := by
  let s1 := storeCell s a .moved
  let s2 := popState s1 bd f (.code g :: rest)
  have e0 : StateT.run (ExceptT.run (execTerm env bd .Return)) s =
      StateT.run (ExceptT.run (deliver env v)) { s2 with frames := .clause k :: .code g :: rest } := by
    show StateT.run (ExceptT.run (top >>= fun f => match f.cells[bd.ret]? with
      | some (some a) => load ⟨a, []⟩ >>= fun v => store ⟨a, []⟩ .moved >>= fun _ =>
          endFrame env f >>= fun _ => pop >>= fun _ => deliver env v
      | _ => ub "the result has no cell")) s = _
    simp only [run_bind, run_top s f ⟨_, hfr⟩, hret, run_load s a v hv, run_store_cell s a v _ hv,
      run_endFrame env _ f bd hb hown hcl hnd hnt]
    rw [run_pop _ (.code f) (.clause k :: .code g :: rest) (by rw [frames_endState]; exact hfr)]
    rfl
  have hk2 : ({ s2 with frames := .clause k :: .code g :: rest } : State).conts[k]? = some r := by
    show (endState s1 _).conts[k]? = _
    rw [endState_eq]; exact hk
  obtain ⟨T, eT, hT⟩ := deliver_clauseT env { s2 with frames := .clause k :: .code g :: rest } k r g
    rest v rfl hk2 hst hsh hvP
  refine ⟨T, hT, fun hownT ho2 => ?_⟩
  have htf : T.frames = .code g :: rest := by rw [hT.rest]
  have h := deliver_drop env T g rest v l b old n htf hch hp hl ho2 hownT hr
  unfold Safe at h ⊢
  rw [e0, eT]
  split at h
  · rename_i heq
    rw [heq]
    obtain ⟨ht, hh, hk, hcp, htl, hli, hcm⟩ := h
    have eK : T.kept = s.kept := by
      rw [hT.rest]; show (endState s1 (ownList s1 bd f)).kept = s.kept
      rw [kept_endState]; rfl
    have eC : T.capture = s.capture := by
      rw [hT.rest]; show (endState s1 (ownList s1 bd f)).capture = s.capture
      rw [capture_endState]; rfl
    have eL : T.lins = s.lins := by
      rw [hT.rest]; show (endState s1 (ownList s1 bd f)).lins = s.lins
      rw [lins_endState]; rfl
    exact ⟨ht, hh, hk.trans eK, hcp.trans eC, htl, hli.trans eL, hcm⟩
  · rename_i heq; rw [heq]; exact h
  · rename_i heq; rw [heq]; split <;> simp_all

/-! ## Facts of the drop -/

/-- `ContsSameD`, then `ContsSame`. -/
theorem ContsSameD.trans_same {s1 s2 s3 : State} (h1 : ContsSameD s1 s2) (h2 : ContsSame s2 s3) :
    ContsSameD s1 s3 := by
  refine ⟨h2.1.trans h1.1, fun k r hr => ?_, ?_, h2.2.2.2.trans h1.2.2.2⟩
  · obtain ⟨r2, hr2, h12⟩ := h1.2.1 k r hr
    obtain ⟨r3, hr3, h23⟩ := h2.2.1 k r2 hr2
    refine ⟨r3, hr3, ?_⟩
    rcases h12 with h12 | ⟨hn, hd, hm, hf⟩
    · exact .inl (h12.trans h23)
    · obtain ⟨e1, e2, e3⟩ := h23
      refine .inr ⟨hn, ?_, e2.trans hm, e1.trans hf⟩
      rcases e3 with e | ⟨-, e⟩
      · rw [e, hd]
      · exact e
  · have ht := h2.2.2.1
    have hT := h2.templ
    unfold taskFrames at ht
    rw [hT] at ht
    exact (List.append_cancel_right ht).trans h1.2.2.1

/-- `Others` after a step that keeps the cells of the frames of the other tasks and of
the templates that stay, when each such frame was such a frame before the step. -/
theorem Others.stepS {s s' : State} (h : Others s) (hk : OthersKept s s') (hs : CellsFrom s s')
    (ht : ∀ w ∈ taskFrames s', w ∈ taskFrames s) : Others s' := by
  intro w hw l a ha
  have hw0 := ht w hw
  obtain ⟨hlt, hno⟩ := h w hw0 l a ha
  have hlt' : a < s'.heap.size := by
    rcases (hk w hw0 hw l a ha).1 with e | ⟨-, -, w', -, -, e, -, -⟩
    · obtain ⟨x, hx⟩ : ∃ x, s.heap[a]? = some x := ⟨_, Array.getElem?_eq_getElem hlt⟩
      rw [hx] at e
      exact lt_of_getElem? e
    · exact lt_of_getElem? e
  refine ⟨hlt', fun w' hw' l' hl' => ?_⟩
  rcases hs w' hw' l' a hl' with ⟨w0, hw0', l0, hl0⟩ | hge
  · exact hno w0 hw0' l0 hl0
  · exact absurd hlt (Nat.not_lt.mpr hge)

/-- The drop of the template of record `k` changes only cells of the template: such a
cell is a cell of a frame of the templates, and no cell of the stack, of a fresh
continuation, or of a frame of the other tasks or of the templates that stay. -/
theorem dropT_cellsO {env : Env} {s t : State} {k : Nat} {r : ContRec}
    (ho : Others s) (hF : TemplFacts env s) (hk : s.conts[k]? = some r)
    (hst : r.st ≠ .fresh) (hd : DropKeep (endRecS s k r) (dropCells env r.frames) t) :
    ∀ x : Addr, t.heap[x]? ≠ s.heap[x]? →
      (∃ w0 ∈ taskFrames s, ∃ l0 : LocalId, w0.cellOf l0 = some x) ∧
      (∀ w ∈ s.frames ++ contFrames s, ∀ l : LocalId, w.cellOf l ≠ some x) ∧
      ∀ w ∈ taskFrames (endRecS s k r), ∀ l : LocalId, w.cellOf l ≠ some x := by
  intro x hx
  have hxS : x ∈ dropCells env r.frames := by
    by_cases hm : x ∈ dropCells env r.frames
    · exact hm
    · exact absurd (hd.out x hm) hx
  obtain ⟨w0, hw0, l0, hl0⟩ := mem_dropCells_own (hF.rec_of hk hst).1 hxS
  have hw0T : stripF w0 ∈ taskFrames s := List.mem_append_right _ (mem_templFrames_of hk hst hw0)
  have hl0' : (stripF w0).cellOf l0 = some x := by rw [cellOf_stripF]; exact hl0
  exact ⟨⟨stripF w0, hw0T, l0, hl0'⟩, fun w hw l => (ho _ hw0T l0 x hl0').2 w hw l,
    dropT_notLeft hF hk hst (templFr_dropRec r) hw0 hl0⟩

/-! ## The return -/

/-- A `Return` of the top frame through the clause mark of continuation `k`, which is
not fresh, to the frame that waits below the mark keeps the stack invariant (stage MM):
the record and its template drop, the caller gets the result in its destination local,
and it goes on at the next block. -/
theorem stack_returnT (env : Env) (tys : Tys) (B : BodyId → Prop)
    (ann : BodyId → CellAnn × CellAnn) (hP : ProgFrag env tys B ann) (s : State) (f g : Frame)
    (rest : List SFrame) (bd : Body) (k : Nat) (r : ContRec)
    (hkr : s.conts[k]? = some r) (hst : r.st ≠ .fresh) (hTF : TemplFacts env s)
    (hfr : s.frames = .code f :: .clause k :: .code g :: rest)
    (hB : B f.body) (hb : env.prog.bodies[f.body]? = some bd)
    (hat : At env tys bd (ann f.body).1 (ann f.body).2 s f)
    (hc : Waits env tys B ann s g rest f.body ∧ Chain env tys B ann s g.body g.henv rest)
    (hgid : ∀ p ∈ g.henv, p.2 < s.nextId)
    (hd : List.Pairwise Disj s.frames) (blk : Block)
    (hblk : bd.blocks[f.block]? = some blk) (hend : f.stmt = blk.stmts.size)
    (hk : blk.term.kind = .Return)
    (hnc : contFrames s = []) (hO : Others s) :
    Safe (step env) s fun _ s' =>
      (StackInv0 env tys B ann s' ∧ Steady s s' ∧ ContsSameD s s') ∧
      (OthersKept s s' ∧ CellsFrom s s' ∧ BgKeepS s s' ∧ MarkFrom s s') ∧
      FlowPM env tys s s' := by
  have htys := hat.tyEq
  obtain ⟨-, -, ⟨blk', c0, i0, hblk', hc0, hi0, -, -, hinv⟩, -⟩ := hat
  rw [hblk] at hblk'; cases hblk'
  rw [hend] at hinv
  have hfrag := (frag_unique hP f.body bd hB hb).1
  have hlt : f.block < bd.blocks.size := lt_of_getElem? hblk
  have hbe : bd.blocks[f.block] = blk := by
    rw [Array.getElem?_eq_getElem hlt] at hblk; exact Option.some.inj hblk
  -- The result of the frame has a value.
  obtain ⟨-, hrd, -⟩ := (hbe ▸ hfrag.init.2.2 f.block hlt) i0 hi0
  rw [initBlockOpsE, readsOk_append, run_envOps, ← stmtsInit_all, hk] at hrd
  have hre : envOps bd (TermKind.initOps bd.ret .Return) = [.use bd.ret] := by
    simp [envOps, TermKind.initOps, hfrag.ret]
  rw [hre] at hrd
  have hret : (i0.run (stmtsInit blk blk.stmts.size)).has bd.ret = true := by
    simp only [Bool.and_eq_true] at hrd
    exact readsOk_uses _ [.use bd.ret] (fun o ho => by simp at ho; exact ⟨_, ho⟩) hrd.2 bd.ret
      (by simp)
  -- The caller.
  obtain ⟨⟨hvg, hBg, hwog, htkg, -, herg, bdg, blkg, c0g, i0g, args, l, n, cb, hbg, hblkg, hc0g,
    hi0g, hclg, hendg, hwt, hpg, hchg, he, hro, hinvg⟩, hcr⟩ := hc
  rw [he] at hb; cases hb
  obtain ⟨hug, hul, hn1, hn2, hedge⟩ := wterm_facts hwt
  -- The result: a value of the kind of the destination, or a `Vec`.
  obtain ⟨a, v, ha, hv, hV⟩ : ∃ (a : Addr) (v : Val), f.cells[bd.ret]? = some (some a) ∧
      s.heap[a]? = some (some v) ∧
      ((∃ k, kindOf tys bdg l = some k ∧ ValOk k v) ∨
        (∃ e b0, vecOf tys bdg l = some e ∧ v = .vec b0 (some e)) ∨
        (∃ k, linOf tys bdg l = some k ∧ ValOk k v ∧ LinLive s v) ∨
        (∃ t, tskOf tys bdg l = true ∧ v = .task t ∧ ResTS s t (tskShape tys bdg l)) ∨
        (∃ k, ownOf tys bdg l = some k ∧ ValOk k v ∧ linIdOf v = none)) := by
    rcases hro with ⟨k, hkcb, hkl⟩ | ⟨e, hecb, hel⟩ | ⟨k, hkcb, hkl⟩ | ⟨hkcb, hkl, hksh⟩ |
      ⟨k, hkcb, hkl, hnl⟩
    · obtain ⟨a, v, k', ha, hv, hkr, hvk⟩ := hinv.init _ hret (refKindOf_of_kind hkcb)
        (vecOf_of_kind hkcb) (vrefOf_of_kind hkcb) (ownOf_of_kind hkcb) (fnOf_of_kind hkcb) (kontOf_of_kind hkcb) (scpOf_of_kind hkcb) (tskOf_of_kind hkcb) (itrOf_of_kind hkcb) (srefOf_of_kind hkcb)
      rw [hkcb] at hkr; cases hkr
      exact ⟨a, v, ha, hv, Or.inl ⟨k, hkl, hvk⟩⟩
    · obtain ⟨a, b0, ha, hv⟩ := hinv.vecs _ hret (by rw [hecb]; rfl)
      exact ⟨a, _, ha, hv, Or.inr (Or.inl ⟨e, b0, hel, by rw [hecb]⟩)⟩
    · obtain ⟨a, v, ha, hv, hvk, hlv⟩ := hinv.owns _ k hret (linOf_own hkcb).1
      exact ⟨a, v, ha, hv, Or.inr (Or.inr (Or.inl ⟨k, hkl, hvk, hlv⟩))⟩
    · -- A task handle (step T).
      obtain ⟨a, t, ha, hv⟩ := hinv.tsks.1 _ hret hkcb
      exact ⟨a, _, ha, hv, Or.inr (Or.inr (Or.inr (Or.inl ⟨t, hkl, rfl, hksh ▸ hinv.tsks.res _ a t hkcb ha hv⟩)))⟩
    · -- A value of an owning shape (stage O3).
      obtain ⟨a, v, ha, hv, hvk, -⟩ := hinv.owns _ k hret hkcb
      exact ⟨a, v, ha, hv, Or.inr (Or.inr (Or.inr (Or.inr ⟨k, hkl, hvk,
        linIdOf_valOk_notLin (ownOf_spec hkcb).1 hnl hvk⟩)))⟩
  have hfragg := (frag_unique hP g.body bdg hBg hbg).1
  have hrg := (frag_unique hP g.body bdg hBg hbg).2
  have hltg : g.block < bdg.blocks.size := lt_of_getElem? hblkg
  have hbeg : bdg.blocks[g.block] = blkg := by
    rw [Array.getElem?_eq_getElem hltg] at hblkg; exact Option.some.inj hblkg
  -- The destination local of the caller has a cell.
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
  obtain ⟨b, hbc⟩ := hinvg.cell l hcl
  obtain ⟨-, old, ho, hcvo⟩ := hinvg.live l b hbc
  have hulg : l ∉ g.lent := by
    refine hinvg.notLent ?_
    rcases hwt with ⟨callee, caps, u, hkg, -⟩ | ⟨hh, hd, u, hkg, -⟩ | ⟨kl, arg, u, hh, hd, hkg, -⟩ |
      ⟨sc, sd, u, hkg, -⟩ <;> exact hfragg.udests _ _ hblkg _ (by rw [hkg]; rfl)
  -- No cell of the callee is a cell of the caller or of a frame below it.
  have hsubm : ∀ w ∈ (SFrame.code g :: rest), w ∈ s.frames := fun w hw => by
    rw [hfr]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw)
  have hd0 : List.Pairwise Disj (SFrame.code f :: SFrame.code g :: rest) :=
    (hfr ▸ hd).sublist (List.Sublist.cons_cons _ (List.Sublist.cons _ (List.Sublist.refl _)))
  have hdf : ∀ w ∈ (SFrame.code g :: rest), Disj (.code f) w := (List.pairwise_cons.mp hd0).1
  have hdg' : ∀ w ∈ rest, Disj (.code g) w :=
    (List.pairwise_cons.mp (List.pairwise_cons.mp hd0).2).1
  have hnf : ∀ (w : SFrame), w ∈ (SFrame.code g :: rest) → ∀ (l' : LocalId) (x : Addr),
      w.cellOf l' = some x → x ∉ ownList (storeCell s a .moved) bd f ∧ x ≠ a := by
    intro w hw l' x hx
    refine ⟨fun hm => ?_, fun he' => ?_⟩
    · obtain ⟨j, hjf, hj⟩ := mem_ownList_fg hm
      exact hdf w hw j l' x (ownCell_code (hinv.notLent (upvarL_of_foreign hjf)) hj) hx
    · subst he'; exact hdf w hw bd.ret l' x (ownCell_code (hinv.notLent hfrag.uret) ha) hx
  have hgb := hnf (.code g) (List.mem_cons_self ..) l b ((cellOf_code g l b).mpr hbc)
  -- The same for the frames of the other tasks.
  have hnfR : ∀ (w : SFrame), w ∈ (SFrame.code g :: rest) ++ taskFrames s → ∀ (l' : LocalId)
      (x : Addr), w.cellOf l' = some x → x ∉ ownList (storeCell s a .moved) bd f ∧ x ≠ a := by
    intro w hw l' x hx
    rcases List.mem_append.mp hw with hw | hw
    · exact hnf w hw l' x hx
    refine ⟨fun hm => ?_, fun he' => ?_⟩
    · obtain ⟨j, hj⟩ := mem_ownList hm
      exact hO.not_frame hw hx (by rw [hfr]; exact List.mem_cons_self ..) j
        ((cellOf_code f j x).mpr hj)
    · subst he'
      exact hO.not_frame hw hx (by rw [hfr]; exact List.mem_cons_self ..) bd.ret
        ((cellOf_code f _ x).mpr ha)
  -- The end of the callee drops its own cells: no cell of a frame below is one of
  -- them or one of their buffers.
  have hax : a < s.heap.size := addr_lt hinv ha
  have hca : IsCell s a := isCell_top hinv.top ha
  have ht1 : TopIs (storeCell s a .moved) f := topIs_storeCell s f a .moved hinv.top
  have hown1 : OwnInv (storeCell s a .moved) :=
    own_store_flat hinv.own hca hax flat_moved
  have hcl1 : ∀ x ∈ ownList (storeCell s a .moved) bd f, IsCell (storeCell s a .moved) x :=
    fun x hx => by obtain ⟨j, hj⟩ := mem_ownList hx; exact isCell_top ht1 hj
  have hnd1 : (ownList (storeCell s a .moved) bd f).Nodup := ownList_nodup hinv.distinct
  have hcb : ∀ x, IsCell (storeCell s a .moved) x → ∀ y ∈ ownList (storeCell s a .moved) bd f,
      x ∉ bufsAt (storeCell s a .moved).heap y :=
    fun x hx y hy hm => (hown1.out y x (hcl1 y hy) hm).1 hx
  have hcs : ∀ w ∈ (SFrame.code g :: rest), ∀ (l' : LocalId) (x : Addr), w.cellOf l' = some x →
      IsCell (storeCell s a .moved) x :=
    fun w hw l' x hx => .inl ⟨w, hsubm w hw, l', hx⟩
  have hcsR : ∀ w ∈ (SFrame.code g :: rest) ++ taskFrames s, ∀ (l' : LocalId) (x : Addr),
      w.cellOf l' = some x → IsCell (storeCell s a .moved) x := by
    intro w hw l' x hx
    rcases List.mem_append.mp hw with hw | hw
    · exact hcs w hw l' x hx
    · exact .inr ⟨w, List.mem_append_right _ hw, l', hx⟩
  obtain ⟨fs, hfs⟩ := hinv.top
  rw [hfr] at hfs; cases hfs
  -- The state after the pop, before the store of the result.
  let P := popState (storeCell s a .moved) bd f (.code g :: rest)
  have hPh : ∀ x : Addr, x ∉ ownList (storeCell s a .moved) bd f → x ≠ a →
      (∀ y ∈ ownList (storeCell s a .moved) bd f, x ∉ bufsAt (storeCell s a .moved).heap y) →
      P.heap[x]? = s.heap[x]? := by
    intro x hx hxa hxb
    show (endState (storeCell s a .moved) (ownList (storeCell s a .moved) bd f)).heap[x]? = _
    rw [heap_endState _ _ _ hx hxb]
    have hne : ¬ a = x := fun h => hxa h.symm
    simp only [storeCell, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds, hne,
      ↓reduceIte]
  -- An address that is not a callee cell, not `a`, and not a buffer of another
  -- callee cell keeps its value.
  have hPh' : ∀ x : Addr, x ∉ ownList (storeCell s a .moved) bd f → x ≠ a →
      (∀ y ∈ ownList (storeCell s a .moved) bd f, y ≠ a → x ∉ bufsAt s.heap y) →
      P.heap[x]? = s.heap[x]? := by
    intro x hx hxa hxb
    refine hPh x hx hxa fun y hy hm => ?_
    have hyc : IsCell s y := by obtain ⟨j, hj⟩ := mem_ownList hy; exact isCell_top ⟨_, hfr⟩ hj
    by_cases e : y = a
    · subst e
      have h0 : (storeCell s y .moved).heap[y]? = some (some .moved) := by
        rw [heap_storeCell s y y _ hax]; simp
      rw [bufsAt_some h0 (flat_tree _ flat_moved)] at hm
      cases hm
    · rw [bufsAt_store_other hinv.own hyc hca e] at hm
      exact hxb y hy e hm
  have hPk : P.kept = s.kept := by
    show (endState (storeCell s a .moved) (ownList (storeCell s a .moved) bd f)).kept = _
    rw [kept_endState]; rfl
  have hPc : P.capture = s.capture := by
    show (endState (storeCell s a .moved) (ownList (storeCell s a .moved) bd f)).capture = _
    rw [capture_endState]; rfl
  have hPs : P.heap.size = s.heap.size := by
    show (endState (storeCell s a .moved) (ownList (storeCell s a .moved) bd f)).heap.size = _
    rw [size_endState, storeCell_size]
  have hPf : P.frames = .code g :: rest := rfl
  have hncP : contFrames P = [] := by
    have e := endState_eq (storeCell s a .moved) (ownList (storeCell s a .moved) bd f)
    show contFrames (endState (storeCell s a .moved) (ownList (storeCell s a .moved) bd f)) = []
    rw [e]; exact hnc
  have htP : taskFrames P = taskFrames s := by
    show taskFrames (endState (storeCell s a .moved) (ownList (storeCell s a .moved) bd f)) = _
    rw [taskFrames_endState, taskFrames_storeCell]
  have frR : ∀ x, IsCell P x →
      ∃ w ∈ (SFrame.code g :: rest) ++ taskFrames s, ∃ l' : LocalId, w.cellOf l' = some x := by
    intro x hx
    have h := hx.frT hncP
    rwa [hPf, htP] at h
  have hPl : P.lins = s.lins := by
    show (endState (storeCell s a .moved) (ownList (storeCell s a .moved) bd f)).lins = _
    rw [lins_endState]; rfl
  have hPct : P.conts = s.conts := by
    show (endState (storeCell s a .moved) (ownList (storeCell s a .moved) bd f)).conts = _
    rw [endState_eq]; rfl
  have hPsc : P.scopes = s.scopes := by
    show (endState (storeCell s a .moved) (ownList (storeCell s a .moved) bd f)).scopes = _
    rw [endState_eq]; rfl
  have hPcur : P.cur = s.cur := by
    show (endState (storeCell s a .moved) (ownList (storeCell s a .moved) bd f)).cur = _
    rw [endState_eq]; rfl
  have hPtk : P.tasks = s.tasks := by
    show (endState (storeCell s a .moved) (ownList (storeCell s a .moved) bd f)).tasks = _
    rw [endState_eq]; rfl
  have hbP : b < P.heap.size := hPs ▸ addr_lt hinvg hbc
  -- The pop frees only cells of the callee: the buffers of the other cells stay.
  have hownP : OwnInv P := by
    refine own_change hown1 (fun x hx' => by
      obtain ⟨w, hw, l', hl'⟩ := frR _ hx'
      exact hcsR w hw l' x hl')
      (by rw [hPk]; rfl)
      (by show (endState (storeCell s a .moved) _).capture = _; rw [capture_endState])
      (by rw [hPs, storeCell_size]) (fun x hx => ?_) (by first | (apply linsUp_of_eq; rw [hPl]; done) | (apply linsUp_of_eq; rw [hPl]; rfl) | (rw [hPl]; exact Nat.le_refl _))
      (Nat.le_of_eq (by rw [hPct]; rfl))
    rcases heap_endState_ch _ _ x hx with h | ⟨y, hy, hm⟩
    · refine ⟨fun hx' => ?_, Or.inl (hcl1 x h)⟩
      obtain ⟨w, hw, l', hl'⟩ := frR _ hx'
      exact (hnfR w hw l' x hl').1 h
    · refine ⟨fun hx' => ?_, Or.inr ⟨y, hcl1 y hy, fun hy' => ?_, hm⟩⟩
      · obtain ⟨w, hw, l', hl'⟩ := frR _ hx'
        exact hcb x (hcsR w hw l' x hl') y hy hm
      · obtain ⟨w, hw, l', hl'⟩ := frR _ hy'
        exact (hnfR w hw l' y hl').1 hy
  have hcbP : IsCell P b := .inl ⟨.code g, List.mem_cons_self .., l, (cellOf_code g l b).mpr hbc⟩
  have ho2 : P.heap[b]? = some (some old) := by
    rw [hPh b hgb.1 (fun e => hgb.2 e)
      (hcb b (hcs _ (List.mem_cons_self ..) l b ((cellOf_code g l b).mpr hbc)))]
    exact ho
  have hPn : P.nextId = s.nextId := by
    show (endState (storeCell s a .moved) (ownList (storeCell s a .moved) bd f)).nextId = _
    rw [endState_eq]; rfl
  have hPfl : P.flow = s.flow := by
    show (endState (storeCell s a .moved) (ownList (storeCell s a .moved) bd f)).flow = _
    rw [endState_eq]; rfl
  have hPv : schedView P = schedView s := by
    show schedView (endState (storeCell s a .moved) (ownList (storeCell s a .moved) bd f)) = _
    rw [endState_eq]; rfl
  -- The drop of the template at the clause mark: the state `T`.
  have hkP : P.conts[k]? = some r := by rw [hPct]; exact hkr
  have hTc0 : ∀ w ∈ taskFrames s, ∀ (l' : LocalId) (x : Addr), w.cellOf l' = some x →
      P.heap[x]? = s.heap[x]? := by
    intro w hw l' x hx
    have hn := hnfR w (List.mem_append_right _ hw) l' x hx
    exact hPh x hn.1 hn.2 (hcb x (hcsR w (List.mem_append_right _ hw) l' x hx))
  have hRs := hTF.rec_of hkr hst
  have hvP : ∀ x ∈ dropCells env r.frames, ∀ u, P.heap[x]? = some (some u) →
      RefOrFree u := by
    intro x hx u hu
    obtain ⟨w0, hw0, l0, hl0⟩ := mem_dropCells_own hRs.1 hx
    have hw0T : stripF w0 ∈ taskFrames s := List.mem_append_right _ (mem_templFrames_of hkr hst hw0)
    rw [hTc0 _ hw0T l0 x (by rw [cellOf_stripF]; exact hl0)] at hu
    exact hRs.2.2 x hx u hu
  have hOP : Others P := by
    intro w hw l' x hx
    rw [htP] at hw
    obtain ⟨hlt, hno⟩ := hO w hw l' x hx
    refine ⟨hPs ▸ hlt, fun w' hw' l2 => ?_⟩
    rw [hPf, hncP, List.append_nil] at hw'
    exact hno w' (List.mem_append_left _ (hsubm w' hw')) l2
  have hTFP : TemplFacts env P := by
    have e1 : templFrames P = templFrames s := by unfold templFrames; rw [hPct]
    have e1R : templRs P = templRs s := by unfold templRs; rw [hPct]
    have e2 : otherTaskFrames P = otherTaskFrames s := by
      unfold otherTaskFrames stackFrames heldFrames; rw [hPtk, hPcur, hPct]
    obtain ⟨t1, t2, t3⟩ := hTF
    refine ⟨?_, e1 ▸ t2, by rw [e1, e2]; exact t3⟩
    rw [e1R]
    exact t1.keep fun w hw l' x hx => keeps_of_eq (hTc0 (stripF w)
      (List.mem_append_right _ (strip_mem_templFrames hw)) l' x (by rw [cellOf_stripF]; exact hx))
  obtain ⟨T, hT, hrun⟩ := return_dropT env bd s f g rest a v l b old n k r hfr hkr hst he ha hv
    hown1 hcl1 hnd1 (ownList_noTask hinv a hax ha (hfrag.noTskAtRet hblk hc0 hk)) hchg hpg
    (plain_of_inv hinvg hbc) hrg hRs.1 hvP
  have hD := dropT_cellsO hOP hTFP hkP hst hT
  have hTr := hT.rest
  have eTk' : T.kept = P.kept := by rw [hTr]
  have eTc' : T.capture = P.capture := by rw [hTr]
  have eTl' : T.lins = P.lins := by rw [hTr]
  have eTf : T.frames = .code g :: rest := by rw [hTr]; rfl
  have eTct : T.conts = (endRecS P k r).conts := by rw [hTr]
  have eTsc : T.scopes = P.scopes := by rw [hTr]
  have eTcur : T.cur = P.cur := by rw [hTr]
  have eTtk : T.tasks = P.tasks := by rw [hTr]
  have eTn : T.nextId = P.nextId := by rw [hTr]
  have eTfl : T.flow = P.flow := by rw [hTr]
  have hTv : schedView T = schedView P := by rw [hTr]; rfl
  have eTsz : T.heap.size = P.heap.size := hT.size
  have hTsims : T.sims = s.sims := by
    have h0 := hTv.trans hPv
    simp only [schedView, Prod.mk.injEq] at h0
    exact h0.2.2.2.1
  have hcsT : ContsSameD s T := by
    obtain ⟨c1, c2, c3, -⟩ := contsSameD_endRec hkP hst
    refine ⟨by rw [eTct, c1, hPct], fun j r0 hj => ?_, ?_, by rw [eTcur, hPcur]⟩
    · rw [eTct]; exact c2 j r0 (by rw [hPct]; exact hj)
    · have e0 : otherTaskFrames T = otherTaskFrames (endRecS P k r) := by
        unfold otherTaskFrames stackFrames heldFrames; rw [eTtk, eTcur, eTct]
      rw [e0, c3]
      unfold otherTaskFrames stackFrames heldFrames; rw [hPtk, hPcur, hPct]
  have htkT : ∀ w ∈ taskFrames T, w ∈ taskFrames s := hcsT.task
  have hncT : contFrames T = [] := by rw [hcsT.frames]; exact hnc
  have htT' : taskFrames T = taskFrames (endRecS P k r) := by
    unfold taskFrames otherTaskFrames stackFrames heldFrames templFrames; rw [eTtk, eTcur, eTct]
  have hcT : ∀ x, IsCell T x → IsCell P x := by
    rintro x (⟨w, hw, l', hl⟩ | ⟨w, hw, l', hl⟩)
    · exact .inl ⟨w, by rw [eTf] at hw; exact hw, l', hl⟩
    · rcases List.mem_append.mp hw with hw | hw
      · rw [hncT] at hw; cases hw
      · exact .inr ⟨w, List.mem_append_right _ (by rw [htP]; exact htkT w hw), l', hl⟩
  have hTc : ∀ x, IsCell T x → T.heap[x]? = P.heap[x]? := by
    intro x hx
    by_cases e : T.heap[x]? = P.heap[x]?
    · exact e
    · exfalso
      obtain ⟨-, hno, hnt'⟩ := hD x e
      rcases hx with ⟨w, hw, l', hl⟩ | ⟨w, hw, l', hl⟩
      · exact hno w (List.mem_append_left _ (by rw [eTf] at hw; exact hw)) l' hl
      · rcases List.mem_append.mp hw with hw | hw
        · rw [hncT] at hw; cases hw
        · exact hnt' w (htT' ▸ hw) l' hl
  have hTn : ∀ x, ¬ IsCell P x → T.heap[x]? = P.heap[x]? := by
    intro x hx
    by_cases e : T.heap[x]? = P.heap[x]?
    · exact e
    · obtain ⟨⟨w0, hw0, l0, hl0⟩, -, -⟩ := hD x e
      exact absurd (.inr ⟨w0, List.mem_append_right _ hw0, l0, hl0⟩) hx
  have hownT : OwnInv T := by
    refine own_change hownP hcT eTk' eTc' (eTsz) (fun x hx => ⟨fun hc => hx (hTc x hc), ?_⟩)
      (linsUp_of_eq eTl') (by rw [eTct]; simp)
    by_cases hc : IsCell P x
    · exact .inl hc
    · exact absurd (hTn x hc) hx
  have hcbT : IsCell T b :=
    .inl ⟨.code g, by rw [eTf]; exact List.mem_cons_self .., l, (cellOf_code g l b).mpr hbc⟩
  have ho2T : T.heap[b]? = some (some old) := by rw [hTc b hcbT]; exact ho2
  have hcPs : ∀ x, IsCell P x → IsCell s x := fun x hx => by
    obtain ⟨w, hw, l', hl'⟩ := frR x hx
    exact hcsR w hw l' x hl'
  have frT : ∀ x, IsCell T x →
      ∃ w ∈ (SFrame.code g :: rest) ++ taskFrames s, ∃ l' : LocalId, w.cellOf l' = some x :=
    fun x hx => frR x (hcT x hx)
  have hQh : ∀ x : Addr, (IsCell T x ∨ ¬ IsCell P x) → x ∉ ownList (storeCell s a .moved) bd f →
      x ≠ a → (∀ y ∈ ownList (storeCell s a .moved) bd f, x ∉ bufsAt (storeCell s a .moved).heap y) →
      T.heap[x]? = s.heap[x]? := by
    intro x hx h1 h2 h3
    rw [show T.heap[x]? = P.heap[x]? from hx.elim (hTc x) (hTn x)]
    exact hPh x h1 h2 h3
  have hQh' : ∀ x : Addr, ¬ IsCell s x → x ∉ ownList (storeCell s a .moved) bd f → x ≠ a →
      (∀ y ∈ ownList (storeCell s a .moved) bd f, y ≠ a → x ∉ bufsAt s.heap y) →
      T.heap[x]? = s.heap[x]? := by
    intro x hxs h1 h2 h3
    rw [hTn x (fun hc => hxs (hcPs x hc))]
    exact hPh' x h1 h2 h3
  refine (safe_congr _ _ s _ (run_step_code env s f _ bd blk hfr he hblk)).mpr ?_
  simp only [show ¬ f.stmt < blk.stmts.size by omega, ↓reduceDIte, hk]
  refine safe_mono _ s _ _ (hrun hownT ho2T) ?_
  rintro _ s' ⟨htop, hheap, hkept, hcapt, htl, hli, hcm⟩
  have hcmC : ContsSame T s' := hcm.conts
  have hcmD : ContsSameD s s' := hcsT.trans_same hcmC
  have hcmS : ScopesKeep s s' := (ScopesKeep.of_eq (eTsc.trans hPsc) (eTcur.trans hPcur)
    (.of_eq (eTtk.trans hPtk))).trans hcm.scopesLe
  have hcmN : s.nextId ≤ s'.nextId := (eTn.trans hPn) ▸ hcm.nextId
  have hcmZ : s.sims.size ≤ s'.sims.size := by have := hcm.simsLe; rwa [hTsims] at this
  have hview : schedView s' = schedView s := hcm.1.trans (hTv.trans hPv)
  have hexp : s'.expired = s.expired := by
    have h0 := hview
    simp only [schedView, Prod.mk.injEq] at h0
    exact h0.2.2.2.2.2.2.2.2
  have hflow : s'.flow = s.flow ∨ s'.flow = .preempt := by
    rcases hcm.2.1 with e | e
    · exact .inl (e.trans (eTfl.trans hPfl))
    · exact .inr e
  obtain ⟨xs, hxs⟩ := htop
  rw [hxs] at htl; simp only [List.tail_cons] at htl; subst htl
  have hfrP := freed_dropBufs T.heap T b
  have hsh : ∀ x : Addr, x ≠ b → IsCell T x → x ∉ ownList (storeCell s a .moved) bd f → x ≠ a →
      (∀ y ∈ ownList (storeCell s a .moved) bd f, x ∉ bufsAt (storeCell s a .moved).heap y) →
      s'.heap[x]? = s.heap[x]? := by
    intro x hxb hxc hx hxa hbx
    have hxB : x ∉ bufsAt T.heap b := fun hm => (hownT.out b x hcbT hm).1 hxc
    rw [hheap, storeCell_heap, hfrP.2.2 x]
    have hne : ¬ b = x := fun h => hxb h.symm
    simp only [hne, not_mem_dropAt hxB, ↓reduceIte]
    exact hQh x (.inl hxc) hx hxa hbx
  have hks : s'.kept.size ≤ s'.heap.size := by
    rw [hkept, hheap]
    show s.kept.size ≤ (storeCell (dropBufs T.heap T b) b v).heap.size
    rw [storeCell_size, hfrP.2.1]
    exact Nat.le_trans hinv.ksz (Nat.le_of_eq (eTsz.trans hPs).symm)
  -- The caller at its next block.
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
  -- A cell of a parent task at its `fork` mark keeps its value and its buffers (stage C2).
  have hobT : OthersHoldB s T := by
    intro b hb
    have hbT : ForkHeld T b :=
      hb.congr (eTcur.trans hPcur) (eTtk.trans hPtk) (.of_eq (eTsc.trans hPsc))
    refine ⟨hbT, fun _ => ?_⟩
    have hbc : IsCell s b := hb.isCell
    have hmf : SFrame.code f ∈ s.frames ++ contFrames s := by
      rw [hfr]; exact List.mem_append_left _ (List.mem_cons_self ..)
    have hyc : ∀ y ∈ ownList (storeCell s a .moved) bd f, IsCell s y := fun y hy => by
      obtain ⟨j, hj⟩ := mem_ownList hy; exact isCell_top ⟨_, hfr⟩ hj
    have hnb : b ∉ ownList (storeCell s a .moved) bd f := fun hm => by
      obtain ⟨j, hj⟩ := mem_ownList hm
      exact ForkHeld.ne_run hO hmf ((cellOf_code f j b).mpr hj) hb rfl
    have hba : b ≠ a := ForkHeld.ne_run hO hmf ((cellOf_code f _ a).mpr ha) hb
    have e1 : T.heap[b]? = s.heap[b]? :=
      hQh b (.inl hbT.isCell) hnb hba fun y hy hm => (hown1.out y b (hcl1 y hy) hm).1 hbc
    refine ⟨keeps_of_eq e1, bufKeep_of_same hinv.own hbc e1 fun x hx =>
      hQh' x (hinv.own.out b x hbc hx).1 ?_ ?_ ?_⟩
    · exact fun hm => (hinv.own.out b x hbc hx).1 (hyc x hm)
    · exact fun e => (hinv.own.out b x hbc hx).1 (e ▸ hca)
    · intro y hy _ hm
      exact hinv.own.disj b y hbc (hyc y hy) (fun e => hnb (e ▸ hy)) x hx hm
  have h1 : FrameInv tys bdg T g (c0g.run (stmtsOps bdg blkg blkg.stmts.size))
      ((i0g.run (stmtsInit blkg blkg.stmts.size)).run (args.toList.flatMap Operand.initOps)) := by
    refine inv_keepB (s' := T) (hkm := hcsT.kmine) (hsc := ScopesKeep.of_eq (eTsc.trans hPsc) (eTcur.trans hPcur)
      (.of_eq (eTtk.trans hPtk))) hinvg ⟨xs, eTf⟩ ?_
      (by rw [eTk', hPk]; exact Nat.le_trans hinv.ksz (Nat.le_of_eq (eTsz.trans hPs).symm))
      (by rw [eTf] <;> rfl) ?_ hownT ?_ (hlk := fun _ _ _ => linKeepAt_of_eq (eTl'.trans hPl))
      (hct := Nat.le_of_eq hcsT.1.symm)
      (hbs := fun he => absurd he (erefFreeL_none (erefFreeL_mono
        (herg bdg blkg c0g i0g hbg hblkg hc0g hi0g) fun x hx => has_of_initOps _ _ x hx)))
      (hot := fun _ => hobT)
    rotate_left 2
    · -- A capture cell is not a cell, nor a buffer of a cell: it keeps its value.
      intro x hx
      have hnc : ¬ IsCell s x := fun h => by rw [hinv.own.capC x h] at hx; cases hx
      refine ⟨keeps_of_eq ?_, by rw [eTc', hPc]; exact hx⟩
      refine hQh' x hnc (fun hm => hnc ?_) (fun e => hnc (e ▸ hca)) fun y hy _ hm => ?_
      · obtain ⟨j, hj⟩ := mem_ownList hm; exact isCell_top ⟨_, hfr⟩ hj
      · have hyc : IsCell s y := by
          obtain ⟨j, hj⟩ := mem_ownList hy; exact isCell_top ⟨_, hfr⟩ hj
        have h0 := hinv.own.capB y x hyc hm
        rw [hx] at h0; cases h0
    · intro l' x hx
      have := hnf (.code g) (List.mem_cons_self ..) l' x ((cellOf_code g l' x).mpr hx)
      exact ⟨keeps_of_eq (hQh x (.inl (.inl ⟨.code g, by rw [eTf]; exact List.mem_cons_self .., l',
        (cellOf_code g l' x).mpr hx⟩)) this.1 this.2
        (hcb x (hcs _ (List.mem_cons_self ..) l' x ((cellOf_code g l' x).mpr hx)))), by rw [eTk', hPk]⟩
    · intro w hw l' x hx
      have := hnf w (List.mem_cons_of_mem _ hw) l' x hx
      exact keeps_of_eq (hQh x (.inl (.inl ⟨w, by rw [eTf]; exact List.mem_cons_of_mem _ hw, l', hx⟩))
        this.1 this.2 (hcb x (hcs w (List.mem_cons_of_mem _ hw) l' x hx)))
  have hlsz : l < ((i0g.run (stmtsInit blkg blkg.stmts.size)).run
      (args.toList.flatMap Operand.initOps)).size := by
    rw [← hinvg.fsz]; exact lt_of_getElem? hbc
  have hit : itrFree tys bdg ((i0g.run (stmtsInit blkg blkg.stmts.size)).run
      (args.toList.flatMap Operand.initOps)) l = true :=
    itrFree_mono (hfragg.idests g.block blkg i0g hblkg hi0g l (wterm_termDest hwt))
      (has_of_initOps _ _)
  -- The store of the result to the caller's cell.
  have h2 : FrameInv tys bdg (storeCell (dropBufs T.heap T b) b v) g
      (c0g.run (stmtsOps bdg blkg blkg.stmts.size))
      (((i0g.run (stmtsInit blkg blkg.stmts.size)).run
        (args.toList.flatMap Operand.initOps)).run (setOps l)) := by
    rcases hV with ⟨k, hkl, hvk⟩ | ⟨e, b0, hel, rfl⟩ | ⟨k, hkl, hvk, hlv⟩ | ⟨t, htk, rfl, hrt⟩ |
      ⟨k, hkl, hvk, hwl⟩
    rotate_right 3
    · -- A linear struct (M8): the old value of the cell is data, so nothing is freed.
      obtain ⟨-, old', ho', hcv⟩ := h1.live l b hbc
      rw [ho2T] at ho'; cases ho'
      have hown := (linOf_own hkl).1
      have hB : bufsAt T.heap b = [] :=
        bufsAt_some ho2T (flat_tree _ (hcv.flat' hkl))
      have hdrop : dropBufs T.heap T b = T := by simp [dropBufs, dropAt_nil hB]
      rw [hdrop]
      -- The id of the result was in the result cell `a` only, which the pop ended.
      refine storeOwn_inv h1 l b hbc k hown v hvk (flat_of_linOf hkl hvk) hlsz hit (fun m hm => ?_)
        (linLive_of_eq (eTl'.trans hPl) hlv)
      have hma : cellId s.heap a = some m := by rw [cellId_some hv]; exact hm
      refine ⟨by rw [eTl', hPl]; exact hinv.own.lid a m hca hma, fun c hc _ hcm => ?_,
        (by rw [eTl', hPl]; exact hinv.own.lflag a m hca hma)⟩
      obtain ⟨w, hw, l', hl'⟩ := frT _ hc
      have hn := hnfR w hw l' c hl'
      have e : T.heap[c]? = s.heap[c]? := hQh c (.inl hc) hn.1 hn.2 (hcb c (hcsR w hw l' c hl'))
      rw [cellId_congr e] at hcm
      exact hn.2 (hinv.own.luniq c a m (hcsR w hw l' c hl') hca hcm hma)
    · -- A task handle (step T): the old value of the cell is flat or a task handle, so
      -- nothing is freed.
      have hB : bufsAt T.heap b = [] := by
        rcases h1.tsks.3 l b old htk hbc ho2T with hf | ⟨t', rfl⟩
        · exact bufsAt_some ho2T (flat_tree _ hf)
        · exact bufsAt_task ho2T
      have hdrop : dropBufs T.heap T b = T := by simp [dropBufs, dropAt_nil hB]
      rw [hdrop]
      exact store_tsk_inv h1 l b hbc htk hcl t hlsz
        (hrt.keep (ScopesKeep.of_eq (eTsc.trans hPsc) (eTcur.trans hPcur) (.of_eq (eTtk.trans hPtk))))
    · -- A value of an owning shape (stage O3): its buffers were the buffers of the
      -- result cell `a`.
      have hown0 := hinv.own
      rcases hown0.treeC a hca _ hv with ⟨bx, hbx⟩ | ⟨tk, htk⟩
      rotate_left
      · exact absurd htk (valOk_own_notTask hkl hvk tk)
      have hbA : bufsAt s.heap a = bx := bufsAt_some hv hbx
      have hout : ∀ y ∈ bx, ¬ IsCell s y ∧ y < s.heap.size ∧ s.kept.getD y false = false :=
        fun y hy => hown0.out a y hca (hbA ▸ hy)
      -- A buffer of `a` or of a cell of the caller (or below) keeps its value in `P`.
      have hkeep : ∀ x, ¬ IsCell s x → (x ∈ bx ∨ ∃ w ∈ (SFrame.code g :: xs) ++ taskFrames s, ∃ (l' : LocalId)
          (z : Addr), w.cellOf l' = some z ∧ x ∈ bufsAt s.heap z) → T.heap[x]? = s.heap[x]? := by
        intro x hxc hx
        refine hQh' x hxc (fun hm => hxc ?_) (fun e => hxc (e ▸ hca)) fun y hy hya hm => ?_
        · obtain ⟨j, hj⟩ := mem_ownList hm; exact isCell_top ⟨_, hfr⟩ hj
        · have hyc : IsCell s y := by
            obtain ⟨j, hj⟩ := mem_ownList hy; exact isCell_top ⟨_, hfr⟩ hj
          rcases hx with hx | ⟨w, hw, l', z, hz, hxz⟩
          · exact hown0.disj a y hca hyc (Ne.symm hya) x (hbA ▸ hx) hm
          · have hzc : IsCell s z := (hcsR w hw l' z hz)
            have hzy : z ≠ y := fun e => (hnfR w hw l' z hz).1 (e ▸ hy)
            exact hown0.disj z y hzc hyc hzy x hxz hm
      have hx : treeBufs T.heap treeDepth v = some bx :=
        treeBufs_congr _ _ _ _ _ hbx fun y hy => hkeep y (hout y hy).1 (Or.inl hy)
      refine store_own_inv h1 l b hbc k hkl hlsz hit v hvk hwl bx hx (hbA ▸ hown0.nodup a hca) ?_ ?_
        (fun y hy => by rw [eTc', hPc]; exact hown0.capB a y hca (hbA ▸ hy))
        (fun y hy _ xs hxs => hown0.elemF hca (hbA ▸ hy) (hown0.tagsFlat hca hv hvk (ownOf_spec hkl).2.2.2)
          (by rw [hkeep y (hout y hy).1 (Or.inl hy)] at hxs; exact hxs))
      · -- No cell of `P` owns a buffer of `bx`.
        intro z hz y hy hm
        obtain ⟨w, hw, l', hl'⟩ := frT _ hz
        have hzc : IsCell s z := hcsR w hw l' z hl'
        have hza : z ≠ a := (hnfR w hw l' z hl').2
        have hzP : T.heap[z]? = s.heap[z]? :=
          hQh z (.inl hz) (hnfR w hw l' z hl').1 hza (hcb z (hcsR w hw l' z hl'))
        have hBz : bufsAt T.heap z = bufsAt s.heap z := by
          unfold bufsAt
          rw [hzP]
          split
          · rename_i u hu
            rcases hown0.treeC z hzc u hu with ⟨cs, hcs'⟩ | ⟨tk, htk⟩
            rotate_left
            · subst htk; simp [treeBufs, treeDepth]
            rw [hcs', treeBufs_congr _ _ _ _ _ hcs' fun x hx => hkeep x
              (hown0.out z x hzc (bufsAt_some hu hcs' ▸ hx)).1
              (Or.inr ⟨w, hw, l', z, hl', bufsAt_some hu hcs' ▸ hx⟩)]
          · rfl
        rw [hBz] at hm
        exact hown0.disj a z hca hzc (Ne.symm hza) y (hbA ▸ hy) hm
      · intro y hy
        obtain ⟨o1, o2, o3⟩ := hout y hy
        refine ⟨fun hy' => ?_, (eTsz.trans hPs) ▸ o2, by rw [eTk', hPk]; exact o3⟩
        obtain ⟨w, hw, l', hl'⟩ := frT _ hy'
        exact o1 (hcsR w hw l' y hl')
    · -- A value of a kind: the old value of the cell is flat, so nothing is freed.
      obtain ⟨-, old', ho', hcv⟩ := h1.live l b hbc
      rw [ho2T] at ho'; cases ho'
      have hB : bufsAt T.heap b = [] :=
        bufsAt_some ho2T (flat_tree _ (hcv.flat (vecOf_of_kind hkl) (ownOf_of_kind hkl) (fnOf_of_kind hkl) (tskOf_of_kind hkl)))
      have hdrop : dropBufs T.heap T b = T := by simp [dropBufs, dropAt_nil hB]
      rw [hdrop]
      exact store_inv h1 l b hbc k hkl v hvk hlsz
    · -- A `Vec`: its buffers were the buffers of the result cell `a`.
      have hown0 := hinv.own
      rcases hown0.treeC a hca _ hv with ⟨bx, hbx⟩ | ⟨tk, htk⟩
      rotate_left
      · cases htk
      have hbA : bufsAt s.heap a = bx := bufsAt_some hv hbx
      have hout : ∀ y ∈ bx, ¬ IsCell s y ∧ y < s.heap.size ∧ s.kept.getD y false = false :=
        fun y hy => hown0.out a y hca (hbA ▸ hy)
      -- A buffer of `a` or of a cell of the caller (or below) keeps its value in `P`.
      have hkeep : ∀ x, ¬ IsCell s x → (x ∈ bx ∨ ∃ w ∈ (SFrame.code g :: xs) ++ taskFrames s, ∃ (l' : LocalId)
          (z : Addr), w.cellOf l' = some z ∧ x ∈ bufsAt s.heap z) → T.heap[x]? = s.heap[x]? := by
        intro x hxc hx
        refine hQh' x hxc (fun hm => hxc ?_) (fun e => hxc (e ▸ hca)) fun y hy hya hm => ?_
        · obtain ⟨j, hj⟩ := mem_ownList hm; exact isCell_top ⟨_, hfr⟩ hj
        · have hyc : IsCell s y := by
            obtain ⟨j, hj⟩ := mem_ownList hy; exact isCell_top ⟨_, hfr⟩ hj
          rcases hx with hx | ⟨w, hw, l', z, hz, hxz⟩
          · exact hown0.disj a y hca hyc (Ne.symm hya) x (hbA ▸ hx) hm
          · have hzc : IsCell s z := (hcsR w hw l' z hz)
            have hzy : z ≠ y := fun e => (hnfR w hw l' z hz).1 (e ▸ hy)
            exact hown0.disj z y hzc hyc hzy x hxz hm
      have hx : treeBufs T.heap treeDepth (.vec b0 (some e)) = some bx :=
        treeBufs_congr _ _ _ _ _ hbx fun y hy => hkeep y (hout y hy).1 (Or.inl hy)
      refine store_vec_inv h1 l b hbc e hel hlsz hit b0 bx hx (hbA ▸ hown0.nodup a hca) ?_ ?_
        (fun y hy => by rw [eTc', hPc]; exact hown0.capB a y hca (hbA ▸ hy))
        (fun y hy _ xs hxs => hown0.elemF hca (hbA ▸ hy) (hown0.tagsFlat_vec hca hv (vecOf_flat hel))
          (by rw [hkeep y (hout y hy).1 (Or.inl hy)] at hxs; exact hxs))
      · -- No cell of `P` owns a buffer of `bx`.
        intro z hz y hy hm
        obtain ⟨w, hw, l', hl'⟩ := frT _ hz
        have hzc : IsCell s z := hcsR w hw l' z hl'
        have hza : z ≠ a := (hnfR w hw l' z hl').2
        have hzP : T.heap[z]? = s.heap[z]? :=
          hQh z (.inl hz) (hnfR w hw l' z hl').1 hza (hcb z (hcsR w hw l' z hl'))
        have hBz : bufsAt T.heap z = bufsAt s.heap z := by
          unfold bufsAt
          rw [hzP]
          split
          · rename_i u hu
            rcases hown0.treeC z hzc u hu with ⟨cs, hcs'⟩ | ⟨tk, htk⟩
            rotate_left
            · subst htk; simp [treeBufs, treeDepth]
            rw [hcs', treeBufs_congr _ _ _ _ _ hcs' fun x hx => hkeep x
              (hown0.out z x hzc (bufsAt_some hu hcs' ▸ hx)).1
              (Or.inr ⟨w, hw, l', z, hl', bufsAt_some hu hcs' ▸ hx⟩)]
          · rfl
        rw [hBz] at hm
        exact hown0.disj a z hca hzc (Ne.symm hza) y (hbA ▸ hy) hm
      · intro y hy
        obtain ⟨o1, o2, o3⟩ := hout y hy
        refine ⟨fun hy' => ?_, (eTsz.trans hPs) ▸ o2, by rw [eTk', hPk]; exact o3⟩
        obtain ⟨w, hw, l', hl'⟩ := frT _ hy'
        exact o1 (hcsR w hw l' y hl')
  have h3 := inv_move (s' := s')
    (g := { g with pending := none, chain := false, block := n, stmt := 0 })
    (hfh := fun _ x h => hcm.forkHeld x (forkHeld_dropBufs.mp (forkHeld_storeCell.mp h)))
    h2 ⟨xs, hxs⟩ rfl rfl rfl hheap (by rw [hkept, ← hPk, ← eTk']; show _ = (dropBufs T.heap T b).kept; rw [hfrP.1])
    (by rw [hcapt, ← hPc, ← eTc']; show _ = (dropBufs T.heap T b).capture; rw [hfrP.1]) (by rw [hxs]; show _ = (dropBufs T.heap T b).frames.tail; rw [hfrP.1]; show _ = T.frames.tail; rw [eTf] <;> rfl)
    (by rw [hli, ← hPl, ← eTl']; show _ = (dropBufs T.heap T b).lins; rw [hfrP.1])
    (by
      refine ContsSame.trans (contsSame_of_eq ?_
        (by rw [taskFrames_storeCell, taskFrames_dropBufs])) hcmC
      simp only [storeCell, conts_dropBufs])
    (hsc := ScopesKeep.trans (ScopesKeep.of_eq (by simp [storeCell, scopes_dropBufs])
      (by simp [storeCell, cur_dropBufs]) (.of_eq (by simp [storeCell, tasks_dropBufs])))
      hcm.scopesLe)
  have htc := hfragg.tedges g.block blkg c0g hblkg hc0g n hn1 t ht
  rw [Body.blockOps, run_append, run_usesOnly _ _ hug, ← stmtsOps_all] at htc
  have h4 := inv_sub h3 hsub hsub' (hfragg.closed n t' ht') htc
  -- A cell of a frame below the caller keeps its value.
  have hkx : ∀ w ∈ xs, ∀ (l' : LocalId) (x : Addr), w.cellOf l' = some x →
      Keeps s s' x ∧ s'.kept.getD x false = s.kept.getD x false := by
    intro w hw l' x hx
    have hn := hnf w (List.mem_cons_of_mem _ hw) l' x hx
    have hxb : x ≠ b := fun e => hdg' w hw l l' x (ownCell_code hulg (e ▸ hbc)) hx
    exact ⟨keeps_of_eq (hsh x hxb (.inl ⟨w, by rw [eTf]; exact List.mem_cons_of_mem _ hw, l', hx⟩) hn.1 hn.2
      (hcb x (hcs w (List.mem_cons_of_mem _ hw) l' x hx))), by rw [hkept]⟩
  -- A capture cell keeps its value and its flag: it is not a cell, nor a buffer of a cell.
  have hkc : ∀ x : Addr, s.capture.getD x false = true →
      Keeps s s' x ∧ s'.capture.getD x false = true := by
    intro x hx
    have hnc : ¬ IsCell s x := fun h => by rw [hinv.own.capC x h] at hx; cases hx
    have hxb : x ≠ b := fun e =>
      hnc (e ▸ hcs _ (List.mem_cons_self ..) l b ((cellOf_code g l b).mpr hbc))
    have hxB : x ∉ bufsAt T.heap b := fun hm => by
      have h0 := hownT.capB b x hcbT hm
      rw [eTc', hPc, hx] at h0; cases h0
    refine ⟨keeps_of_eq ?_, by rw [hcapt]; exact hx⟩
    rw [hheap, storeCell_heap, hfrP.2.2 x]
    have hne : ¬ b = x := fun h => hxb h.symm
    simp only [hne, not_mem_dropAt hxB, ↓reduceIte]
    refine hQh' x hnc (fun hm => hnc ?_) (fun e => hnc (e ▸ hca)) fun y hy _ hm => ?_
    · obtain ⟨j, hj⟩ := mem_ownList hm; exact isCell_top ⟨_, hfr⟩ hj
    · have hyc : IsCell s y := by
        obtain ⟨j, hj⟩ := mem_ownList hy; exact isCell_top ⟨_, hfr⟩ hj
      have h0 := hinv.own.capB y x hyc hm
      rw [hx] at h0; cases h0
  have hmf : MarkFrom s s' := by
    refine markFrom_sub (fun w hw => ?_) (fun x hx => ?_)
    · rw [hxs, hcmD.frames] at hw
      rcases List.mem_append.mp hw with hw | hw
      · rcases List.mem_cons.mp hw with rfl | hw
        · exact .inl rfl
        · refine .inr (List.mem_append_left _ ?_)
          rw [hfr]
          exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw))
      · exact .inr (List.mem_append_right _ hw)
    · exact .inl (by rw [hexp]; exact hx)
  have hOS : OthersKept s s' ∧ CellsFrom s s' ∧ BgKeepS s s' ∧ MarkFrom s s' := by
    refine ⟨fun w hw hw' l' x hx => ?_, fun w hw l' x hx => ?_, ⟨hkc, Nat.le_of_eq hcmD.1.symm, hcmN,
      fun _ _ h => h.keepD hcmD, hcmS, hcmZ, hcmD.templS, hcmD.kmineA⟩, hmf⟩
    · have hn := hnfR w (List.mem_append_right _ hw) l' x hx
      have hxb : x ≠ b := fun e => hO.not_frame hw hx (hsubm _ (List.mem_cons_self ..)) l
        ((cellOf_code g l x).mpr (e ▸ hbc))
      have hwT : w ∈ taskFrames T := by rw [← hcmC.2.2.1]; exact hw'
      refine ⟨keeps_of_eq (hsh x hxb (.inr ⟨w, List.mem_append_right _ hwT, l', hx⟩) hn.1 hn.2
        (hcb x (hcsR w (List.mem_append_right _ hw) l' x hx))), by rw [hkept],
        linKeepAt_of_eq hli, fun y hy => ?_⟩
      -- A buffer of a cell of another task is not freed and not written.
      have hxc : IsCell s x := .inr ⟨w, List.mem_append_right _ hw, l', hx⟩
      have hxT : IsCell T x := .inr ⟨w, List.mem_append_right _ hwT, l', hx⟩
      have hkB : ∀ y', y' ∈ bufsAt s.heap x → T.heap[y']? = s.heap[y']? := by
        intro y' hy'
        have hnc := (hinv.own.out x y' hxc hy').1
        refine hQh' y' hnc (fun hm => hnc ?_) (fun e => hnc (e ▸ hca)) fun z hz hza hm => ?_
        · obtain ⟨j, hj⟩ := mem_ownList hm; exact isCell_top ⟨_, hfr⟩ hj
        · have hzc : IsCell s z := by
            obtain ⟨j, hj⟩ := mem_ownList hz; exact isCell_top ⟨_, hfr⟩ hj
          exact hinv.own.disj x z hxc hzc (fun e => hn.1 (e ▸ hz)) y' hy' hm
      have hxs0 : T.heap[x]? = s.heap[x]? := hQh x (.inl hxT) hn.1 hn.2
        (hcb x (hcsR w (List.mem_append_right _ hw) l' x hx))
      have hBx : bufsAt T.heap x = bufsAt s.heap x := by
        unfold bufsAt
        rw [hxs0]
        split
        · rename_i u hu
          rcases hinv.own.treeC x hxc u hu with ⟨cs, hcs'⟩ | ⟨tk, htk⟩
          rotate_left
          · subst htk; simp [treeBufs, treeDepth]
          rw [hcs', treeBufs_congr _ _ _ _ _ hcs' fun y' hy' =>
            hkB y' (bufsAt_some hu hcs' ▸ hy')]
        · rfl
      have hyT : y ∈ bufsAt T.heap x := hBx ▸ hy
      have hyb : y ≠ b := fun e => (hownT.out x y hxT hyT).1 (e ▸ hcbT)
      have hyB : y ∉ bufsAt T.heap b := hownT.disj x b hxT hcbT hxb y hyT
      refine keeps_of_eq ?_
      rw [hheap, storeCell_heap, hfrP.2.2 y]
      have hne : ¬ b = y := fun h => hyb h.symm
      simp only [hne, not_mem_dropAt hyB, ↓reduceIte]
      exact hkB y hy
    · have hc' : contFrames s' = contFrames s := hcmD.frames
      rw [hxs, hc'] at hw
      rcases List.mem_append.mp hw with hw | hw
      · rcases List.mem_cons.mp hw with rfl | hw
        · exact .inl ⟨.code g, List.mem_append_left _ (hsubm _ (List.mem_cons_self ..)), l',
            (cellOf_code g l' x).mpr ((cellOf_code _ l' x).mp hx)⟩
        · exact .inl ⟨w, List.mem_append_left _ (hsubm _ (List.mem_cons_of_mem _ hw)), l', hx⟩
      · exact .inl ⟨w, List.mem_append_right _ hw, l', hx⟩
  have hne : n ≠ bdg.entry := fun e => hfragg.entry _ _ hblkg (by
    show bdg.entry ∈ blkg.term.kind.succs
    rw [← e]; exact hn1)
  -- The caller in its resume region keeps its continuation cell: the result goes to
  -- another cell.
  have htk' : TopKont env s' { g with pending := none, chain := false, block := n, stmt := 0 } xs := by
    refine ⟨htkg.1.body rfl, ?_⟩
    intro k rest' hxs' bd' hbd' hK hr
    rw [hbg] at hbd'; cases hbd'
    have hr0 : (waitTop g).block ∈ resumeRegion bdg := by
      show pendNext g ∈ _; simp only [pendNext, hpg]; exact hr
    obtain ⟨hf, kl, t0, x, h1, h2, h3⟩ := htkg.2 k rest' hxs' bdg hbg hK hr0
    have hlk := region_wterm_dest hK hblkg hwt h1
    have hx := (cellOf_code g kl x).mpr h2
    have hn := hnf (.code g) (List.mem_cons_self ..) kl x hx
    have hxb : x ≠ b := fun e => hlk (hinvg.distinct l kl x (e ▸ hbc) h2)
    refine ⟨by simpa [waitTop, pendNext, hpg] using hf, kl, t0, x, h1, h2, ?_⟩
    rw [hsh x hxb (.inl ⟨.code g, by rw [eTf]; exact List.mem_cons_self .., kl, hx⟩) hn.1 hn.2
      (hcb x (hcs (.code g) (List.mem_cons_self ..) kl x hx))]
    exact h3
  have hstdy : Steady s s' :=
    .mk' (sc := s.scopes) (ids := []) (xs := [])
      (by rw [hview]; simp [schedView, tmDels, tmKeep_nil, filter_all_true]) (.refl _) hflow
  have hobR : OthersHoldB s s' := othersHoldB_of_view hinv.own hOS.1 hview
    (heldFrames_of_otherTF hview hcmD.2.2.1)
  suffices h0 : StackInv0 env tys B ann s' from
    ⟨⟨h0, hstdy, hcmD⟩, hOS, .inr (preMoveS_top hxs hbg (.inl hne))⟩
  refine ⟨{ g with pending := none, chain := false, block := n, stmt := 0 }, xs, bdg, hxs, hBg,
    hbg, ⟨hbg, hrg, ⟨bdg.blocks[n], t, t', Array.getElem?_eq_getElem hnl, ht, ht', hncl,
      Nat.zero_le _, ?_⟩, htys, noGuard_start rfl⟩, rfl, ?_, ?_, ?_⟩
  · simp only [stmtsOps, stmtsInit, List.take_zero, List.flatMap_nil]
    exact h4
  · refine chain_keep (hob := hobR) (hkm := hcmD.kmine) xs g.body g.henv hcr hkx hkc hks h4.own
      (fun w hw => .inl (by rw [hxs]; exact List.mem_cons_of_mem _ hw)) (hlk := fun _ _ _ _ _ => linKeepAt_of_eq hli) (hct := Nat.le_of_eq hcmD.1.symm)
      (hnid := hcmN) (hcs := fun _ _ h => h.keepD hcmD) (hsco := hcmS)
      (hrf := fun h => RootFits.of_eq h (rootOf_of_view hview)) (hsz := hcmZ)
  · rw [hxs]
    exact List.pairwise_cons.mpr ⟨fun w hw => hdg' w hw,
      (List.pairwise_cons.mp (List.pairwise_cons.mp hd0).2).2⟩
  · refine ⟨views_keep (hot := fun _ => hobR) (hvg bdg hbg) rfl (fun l' x hx => .inl ⟨l', hx⟩)
      (fun w hw y x hy => (hkx w hw y x hy).1) hkc, .inl hne,
      fun p hp => Nat.lt_of_lt_of_le (hgid p hp) hcmN, hwog, htk'⟩

/-- A `Return` through a clause mark (stage MM) from the stack invariant: the facts of
`stack_returnT`. -/
theorem stack_clause_retT (env : Env) (tys : Tys) (B : BodyId → Prop)
    (ann : BodyId → CellAnn × CellAnn) (hP : ProgFrag env tys B ann) (s : State)
    (h0 : StackInv0 env tys B ann s) (hnf : NoFresh s) (hO : Others s) (hTF : TemplFacts env s)
    (hat : AtClauseRet env s) :
    Safe (step env) s fun _ s' =>
      (StackInv0 env tys B ann s' ∧ Steady s s' ∧ ContsSameD s s') ∧
      (OthersKept s s' ∧ CellsFrom s s' ∧ BgKeepS s s' ∧ MarkFrom s s') ∧
      FlowPM env tys s s' := by
  obtain ⟨f, k, g, rest, bd, blk, hfr, hb, hblk, hst, hkd⟩ := hat
  obtain ⟨f', ws, bd', hfr', hB, hb', hat, -, hc, hd, -, -, hid, -, -⟩ := h0
  rw [hfr] at hfr'; cases hfr'
  rw [hb] at hb'; cases hb'
  obtain ⟨hw, ⟨r, hr, hrs, -⟩, hhe, hc', -⟩ := hc
  exact stack_returnT env tys B ann hP s f g rest bd k r hr hrs hTF hfr hB hb hat ⟨hw, hc'⟩
    (fun p hp => hid p (hhe ▸ hp)) hd blk hblk hst hkd hnf.frames hO

end Weft.Safety
