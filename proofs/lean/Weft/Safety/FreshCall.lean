/-
Stage U5g.2: a plain callee above a clause frame with a fresh continuation
(`FreshCall`). `stack_returnC` is `stack_return` for a state whose records can hold
frames (`contFrames s = C`).
-/
import Weft.Safety.Stack

namespace Weft.Safety

open Weft.IR Weft.Sem

/-- A cell is a cell of a frame of the stack, of a record, or of another task. -/
theorem IsCell.frC {s : State} {a : Addr} (h : IsCell s a) :
    ∃ w ∈ s.frames ++ contFrames s ++ taskFrames s, ∃ l : LocalId, w.cellOf l = some a := by
  rcases h with ⟨w, hw, l, hl⟩ | ⟨w, hw, l, hl⟩
  · exact ⟨w, List.mem_append_left _ (List.mem_append_left _ hw), l, hl⟩
  · rcases List.mem_append.mp hw with hw | hw
    · exact ⟨w, List.mem_append_left _ (List.mem_append_right _ hw), l, hl⟩
    · exact ⟨w, List.mem_append_right _ hw, l, hl⟩

/-- The facts that `chain_keep` asks of a step from `s` to `s'` for the frames `ws`: their
cells and the capture cells keep their values, and the other parts of the state grow. -/
def KeepBelow (s s' : State) (ws : List SFrame) : Prop :=
  (∀ w ∈ ws, ∀ (l : LocalId) (a : Addr), w.cellOf l = some a →
      Keeps s s' a ∧ s'.kept.getD a false = s.kept.getD a false) ∧
    (∀ a : Addr, s.capture.getD a false = true →
      Keeps s s' a ∧ s'.capture.getD a false = true) ∧
    s'.kept.size ≤ s'.heap.size ∧ OwnInv s' ∧
    (∀ w ∈ ws, w ∈ s'.frames ∨ w ∈ contFrames s') ∧
    (∀ w ∈ ws, ∀ (l : LocalId) (a : Addr), w.cellOf l = some a → LinKeepAt s s' a) ∧
    s.conts.size ≤ s'.conts.size ∧ s.nextId ≤ s'.nextId ∧
    (∀ j h, ClauseDone s j h → ClauseDone s' j h) ∧ ScopesKeep s s' ∧
    (∀ b, RootFits s b → RootFits s' b) ∧ s.sims.size ≤ s'.sims.size ∧ OthersHoldB s s' ∧
    KMineUp s s'

/-- `return_drop` with no mark between the frames, to a cell that holds no task handle: the
flow stays when the caller goes on at a later block (U5g.2). -/
theorem return_dropF (env : Env) (bd : Body) (s : State) (f g : Frame)
    (rest : List SFrame) (a : Addr) (v : Val) (l : LocalId) (b : Addr) (old : Val)
    (n : BlockId)
    (hfr : s.frames = .code f :: .code g :: rest) (hb : env.prog.bodies[f.body]? = some bd)
    (hret : f.cells[bd.ret]? = some (some a)) (hv : s.heap[a]? = some (some v))
    (hown : OwnInv (storeCell s a .moved))
    (hcl : ∀ x ∈ ownList (storeCell s a .moved) bd f, IsCell (storeCell s a .moved) x)
    (hnd : (ownList (storeCell s a .moved) bd f).Nodup)
    (hnt : NoTaskIn (storeCell s a .moved) (ownList (storeCell s a .moved) bd f))
    (hch : g.chain = false) (hp : g.pending = some ⟨⟨l, #[]⟩, some n⟩)
    (hl : PlainLocal g l b)
    (ho2 : (popState (storeCell s a .moved) bd f (.code g :: rest)).heap[b]? = some (some old))
    (hownP : OwnInv (popState (storeCell s a .moved) bd f (.code g :: rest)))
    (hr : NoRegion env g.body) (hnot : ∀ t, old ≠ .task t) :
    Safe (execTerm env bd .Return) s fun _ s' =>
      TopIs s' { g with pending := none, chain := false, block := n, stmt := 0 } ∧
      s'.heap = (storeCell (dropBufs (popState (storeCell s a .moved) bd f (.code g :: rest)).heap
        (popState (storeCell s a .moved) bd f (.code g :: rest)) b) b v).heap ∧
      s'.kept = s.kept ∧ s'.capture = s.capture ∧ s'.frames.tail = rest ∧ s'.lins = s.lins ∧
      CalmP s s' ∧ (g.block < n → s'.flow = s.flow) := by
  let s1 := storeCell s a .moved
  let s2 := popState s1 bd f (.code g :: rest)
  have e0 : StateT.run (ExceptT.run (execTerm env bd .Return)) s =
      StateT.run (ExceptT.run (deliver env v)) { s2 with frames := [] ++ .code g :: rest } := by
    show StateT.run (ExceptT.run (top >>= fun f => match f.cells[bd.ret]? with
      | some (some a) => load ⟨a, []⟩ >>= fun v => store ⟨a, []⟩ .moved >>= fun _ =>
          endFrame env f >>= fun _ => pop >>= fun _ => deliver env v
      | _ => ub "the result has no cell")) s = _
    simp only [run_bind, run_top s f ⟨_, hfr⟩, hret, run_load s a v hv, run_store_cell s a v _ hv,
      run_endFrame env _ f bd hb hown hcl hnd hnt]
    rw [run_pop _ (.code f) ([] ++ .code g :: rest) (by rw [frames_endState]; exact hfr)]
    rfl
  obtain ⟨S, eS, hSc, hSh, hSk, hScp, hSl, hSf⟩ : ∃ S : State,
      StateT.run (ExceptT.run (deliver env v)) { s2 with frames := [] ++ .code g :: rest } =
        StateT.run (ExceptT.run (deliver env v)) S ∧ Calm s2 S ∧ S.heap = s2.heap ∧
      S.kept = s2.kept ∧ S.capture = s2.capture ∧ S.lins = s2.lins ∧ S.frames = .code g :: rest :=
    ⟨s2, rfl, calm_same rfl rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hownS : OwnInv S := own_eq hownP hSh hSk hScp (by rw [hSf]; rfl) (by first | (apply linsUp_of_eq; rw [hSl]; done) | (apply linsUp_of_eq; rw [hSl]; rfl) | (rw [hSl]; exact Nat.le_refl _))
    hSc.conts
  have h := deliver_dropN env S g rest v l b old n hSf hch hp hl (by rw [hSh]; exact ho2) hownS
    hr hnot
  unfold Safe at h ⊢
  rw [e0, eS]
  split at h
  · rename_i heq
    rw [heq]
    obtain ⟨ht, hh, hk, hcp, htl, hli, hcm, hfl⟩ := h
    refine ⟨ht, by rw [hh, heap_storeCell_congr (heap_dropBufs_congr _ _ _ _ hSh) b v, hSh], ?_, ?_,
      htl, ?_, (hcm.trans hSc).trans (calm_endState s1 _), fun hlt => ?_⟩
    · rw [hk, hSk]
      show (endState s1 (ownList s1 bd f)).kept = s.kept
      rw [kept_endState]; rfl
    · rw [hcp, hScp]
      show (endState s1 (ownList s1 bd f)).capture = s.capture
      rw [capture_endState]; rfl
    · rw [hli, hSl]
      show (endState s1 (ownList s1 bd f)).lins = s.lins
      rw [lins_endState]; rfl
    · rw [hfl hlt, hSc.2.1]
      show (endState s1 (ownList s1 bd f)).flow = s.flow
      rw [endState_eq]; rfl
  · rename_i heq; rw [heq]; exact h
  · rename_i heq; rw [heq]; split <;> simp_all

/-- `KeepBelow` with the default proofs of `chain_keep`. -/
theorem keepBelow_of {s s' : State} {ws : List SFrame}
    (hh : ∀ w ∈ ws, ∀ (l : LocalId) (a : Addr), w.cellOf l = some a →
      Keeps s s' a ∧ s'.kept.getD a false = s.kept.getD a false)
    (hkc : ∀ a : Addr, s.capture.getD a false = true →
      Keeps s s' a ∧ s'.capture.getD a false = true)
    (hks : s'.kept.size ≤ s'.heap.size) (hown : OwnInv s')
    (hsub : ∀ w ∈ ws, w ∈ s'.frames ∨ w ∈ contFrames s')
    (hlk : ∀ w ∈ ws, ∀ (l : LocalId) (a : Addr), w.cellOf l = some a → LinKeepAt s s' a := by
      lin_keep)
    (hct : s.conts.size ≤ s'.conts.size := by conts_le)
    (hnid : s.nextId ≤ s'.nextId := by nid_le)
    (hcs : ∀ j h, ClauseDone s j h → ClauseDone s' j h := by exact fun _ _ h => h.keep (by conts_same))
    (hsco : ScopesKeep s s' := by scopes_le)
    (hrf : ∀ b, RootFits s b → RootFits s' b)
    (hsz : s.sims.size ≤ s'.sims.size := by sims_le)
    (hob : OthersHoldB s s' := by others_heapB) (hkm : KMineUp s s' := by kmine) : KeepBelow s s' ws :=
  ⟨hh, hkc, hks, hown, hsub, hlk, hct, hnid, hcs, hsco, hrf, hsz, hob, hkm⟩

/-- `Chain` keeps under `KeepBelow`. -/
theorem chain_keepB {env : Env} {tys : Tys} {B : BodyId → Prop} {ann : BodyId → CellAnn × CellAnn}
    {s s' : State} {ws : List SFrame} {b : BodyId} {he : HEnv}
    (h : Chain env tys B ann s b he ws) (hk : KeepBelow s s' ws) :
    Chain env tys B ann s' b he ws := by
  obtain ⟨hh, hkc, hks, hown, hsub, hlk, hct, hnid, hcs, hsco, hrf, hsz, hob, hkm⟩ := hk
  exact chain_keep ws b he h hh hkc hks hown hsub hlk hct hnid hcs hsco (hrf _) hsz hob hkm

/-- `StackInv0` with the chain below the top frame left to `K` (U5g.2). -/
def TopInv (env : Env) (tys : Tys) (B : BodyId → Prop) (ann : BodyId → CellAnn × CellAnn)
    (K : State → Frame → List SFrame → Prop) (s : State) : Prop :=
  ∃ f ws bd, s.frames = .code f :: ws ∧ B f.body ∧ env.prog.bodies[f.body]? = some bd ∧
    At env tys bd (ann f.body).1 (ann f.body).2 s f ∧ f.chain = false ∧
    K s f ws ∧ List.Pairwise Disj s.frames ∧
    ViewsOk tys bd s f ws ∧ PreMove tys bd s f ∧ (∀ p ∈ f.henv, p.2 < s.nextId) ∧
    f.owned = []

theorem stack_returnC (env : Env) (tys : Tys) (B : BodyId → Prop)
    (ann : BodyId → CellAnn × CellAnn) (hP : ProgFrag env tys B ann) (s : State) (f g : Frame)
    (rest : List SFrame) (bd : Body)
    (hfr : s.frames = .code f :: .code g :: rest)
    (hB : B f.body) (hb : env.prog.bodies[f.body]? = some bd)
    (hat : At env tys bd (ann f.body).1 (ann f.body).2 s f)
    (K : State → Frame → List SFrame → Prop) (hc : WaitsN env tys B ann s g rest f.body)
    (hK : ∀ s' g', KeepBelow s s' rest → KeepBelow s s' (contFrames s) → ContsSame s s' →
      g'.body = g.body → g'.henv = g.henv → g'.block = pendNext g → g'.cells = g.cells →
      g'.lent = g.lent → g'.owned = g.owned →
      (∀ bd', env.prog.bodies[g.body]? = some bd' → g'.block ≠ bd'.entry) → K s' g' rest)
    (hgid : ∀ p ∈ g.henv, p.2 < s.nextId)
    (hd : List.Pairwise Disj s.frames) (blk : Block)
    (hblk : bd.blocks[f.block]? = some blk) (hend : f.stmt = blk.stmts.size)
    (hk : blk.term.kind = .Return)
    (hdC : ∀ w ∈ contFrames s, Disj (.code f) w)
    (hdgC : ∀ w ∈ contFrames s, Disj (.code g) w) (hO : Others s)
    (hnT : ∀ bdg, env.prog.bodies[g.body]? = some bdg → ∀ l n, g.pending = some ⟨⟨l, #[]⟩, some n⟩ →
      tskOf tys bdg l = false) :
    Safe (step env) s fun _ s' =>
      ((TopInv env tys B ann K s' ∧ CalmP s s') ∧ OthersStep s s') ∧
      (g.block < pendNext g → s'.flow = s.flow) := by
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
  obtain ⟨hvg, hBg, hwog, -, herg, bdg, blkg, c0g, i0g, args, l, n, cb, hbg, hblkg, hc0g,
    hi0g, hclg, hendg, hwt, hpg, hchg, he, hro, hinvg⟩ := hc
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
    rw [hfr]; exact List.mem_cons_of_mem _ (List.mem_append_right [] hw)
  have hd0 : List.Pairwise Disj (SFrame.code f :: SFrame.code g :: rest) :=
    (hfr ▸ hd).sublist (List.Sublist.cons_cons _ (List.sublist_append_right [] _))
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
  have hnfR : ∀ (w : SFrame), w ∈ (SFrame.code g :: rest) ++ (contFrames s ++ taskFrames s) → ∀ (l' : LocalId)
      (x : Addr), w.cellOf l' = some x → x ∉ ownList (storeCell s a .moved) bd f ∧ x ≠ a := by
    intro w hw l' x hx
    rcases List.mem_append.mp hw with hw | hw
    · exact hnf w hw l' x hx
    rcases List.mem_append.mp hw with hwc | hw
    · refine ⟨fun hm => ?_, fun he' => ?_⟩
      · obtain ⟨j, hjf, hj⟩ := mem_ownList_fg hm
        exact hdC w hwc j l' x (ownCell_code (hinv.notLent (upvarL_of_foreign hjf)) hj) hx
      · subst he'; exact hdC w hwc bd.ret l' x (ownCell_code (hinv.notLent hfrag.uret) ha) hx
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
  have hcsR : ∀ w ∈ (SFrame.code g :: rest) ++ (contFrames s ++ taskFrames s), ∀ (l' : LocalId) (x : Addr),
      w.cellOf l' = some x → IsCell (storeCell s a .moved) x := by
    intro w hw l' x hx
    rcases List.mem_append.mp hw with hw | hw
    · exact hcs w hw l' x hx
    · exact .inr ⟨w, hw, l', hx⟩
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
  have hncP : contFrames P = contFrames s := by
    have e := endState_eq (storeCell s a .moved) (ownList (storeCell s a .moved) bd f)
    exact contFrames_of_conts
      (by show (endState (storeCell s a .moved) (ownList (storeCell s a .moved) bd f)).conts = _
          rw [e]; rfl)
      (by show (endState (storeCell s a .moved) (ownList (storeCell s a .moved) bd f)).cur = _
          rw [e]; rfl)
  have htP : taskFrames P = taskFrames s := by
    show taskFrames (endState (storeCell s a .moved) (ownList (storeCell s a .moved) bd f)) = _
    rw [taskFrames_endState, taskFrames_storeCell]
  have frR : ∀ x, IsCell P x →
      ∃ w ∈ (SFrame.code g :: rest) ++ (contFrames s ++ taskFrames s), ∃ l' : LocalId, w.cellOf l' = some x := by
    intro x hx
    have h := hx.frC
    rwa [hPf, hncP, htP, List.append_assoc] at h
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
  refine (safe_congr _ _ s _ (run_step_code env s f _ bd blk hfr he hblk)).mpr ?_
  simp only [show ¬ f.stmt < blk.stmts.size by omega, ↓reduceDIte, hk]
  have hnot : ∀ t, old ≠ .task t := hcvo.notTask (hnT bdg hbg l n hpg)
  refine safe_mono _ s _ _ (return_dropF env bd s f g rest a v l b old n hfr he ha hv hown1 hcl1
    hnd1 (ownList_noTask hinv a hax ha (hfrag.noTskAtRet hblk hc0 hk)) hchg hpg (plain_of_inv hinvg hbc) ho2 hownP hrg hnot) ?_
  rintro _ s' ⟨htop, hheap, hkept, hcapt, htl, hli, hcm, hflw⟩
  have hcmC : ContsSame s s' := hcm.conts
  have hcmS : ScopesKeep s s' := hcm.scopesLe
  have hcmN : s.nextId ≤ s'.nextId := hcm.nextId
  have hcmZ : s.sims.size ≤ s'.sims.size := hcm.simsLe
  obtain ⟨xs, hxs⟩ := htop
  rw [hxs] at htl; simp only [List.tail_cons] at htl; subst htl
  have hfrP := freed_dropBufs P.heap P b
  have hsh : ∀ x : Addr, x ≠ b → IsCell P x → x ∉ ownList (storeCell s a .moved) bd f → x ≠ a →
      (∀ y ∈ ownList (storeCell s a .moved) bd f, x ∉ bufsAt (storeCell s a .moved).heap y) →
      s'.heap[x]? = s.heap[x]? := by
    intro x hxb hxc hx hxa hbx
    have hxB : x ∉ bufsAt P.heap b := fun hm => (hownP.out b x hcbP hm).1 hxc
    rw [hheap, storeCell_heap, hfrP.2.2 x]
    have hne : ¬ b = x := fun h => hxb h.symm
    simp only [hne, not_mem_dropAt hxB, ↓reduceIte]
    exact hPh x hx hxa hbx
  have hks : s'.kept.size ≤ s'.heap.size := by
    rw [hkept, hheap]
    show s.kept.size ≤ (storeCell (dropBufs P.heap P b) b v).heap.size
    rw [storeCell_size, hfrP.2.1]
    exact Nat.le_trans hinv.ksz (Nat.le_of_eq hPs.symm)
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
  have hobP : OthersHoldB s P := by
    intro b hb
    refine ⟨hb.congr hPcur hPtk (.of_eq hPsc), fun _ => ?_⟩
    have hbc : IsCell s b := hb.isCell
    have hmf : SFrame.code f ∈ s.frames ++ contFrames s := by
      rw [hfr]; exact List.mem_append_left _ (List.mem_cons_self ..)
    have hyc : ∀ y ∈ ownList (storeCell s a .moved) bd f, IsCell s y := fun y hy => by
      obtain ⟨j, hj⟩ := mem_ownList hy; exact isCell_top ⟨_, hfr⟩ hj
    have hnb : b ∉ ownList (storeCell s a .moved) bd f := fun hm => by
      obtain ⟨j, hj⟩ := mem_ownList hm
      exact ForkHeld.ne_run hO hmf ((cellOf_code f j b).mpr hj) hb rfl
    have hba : b ≠ a := ForkHeld.ne_run hO hmf ((cellOf_code f _ a).mpr ha) hb
    have e1 : P.heap[b]? = s.heap[b]? :=
      hPh' b hnb hba fun y hy _ hm => (hinv.own.out y b (hyc y hy) hm).1 hbc
    refine ⟨keeps_of_eq e1, bufKeep_of_same hinv.own hbc e1 fun x hx => hPh' x ?_ ?_ ?_⟩
    · exact fun hm => (hinv.own.out b x hbc hx).1 (hyc x hm)
    · exact fun e => (hinv.own.out b x hbc hx).1 (e ▸ hca)
    · intro y hy _ hm
      exact hinv.own.disj b y hbc (hyc y hy) (fun e => hnb (e ▸ hy)) x hx hm
  have h1 : FrameInv tys bdg P g (c0g.run (stmtsOps bdg blkg blkg.stmts.size))
      ((i0g.run (stmtsInit blkg blkg.stmts.size)).run (args.toList.flatMap Operand.initOps)) := by
    refine inv_keepB (s' := P) (hsc := ScopesKeep.of_eq hPsc hPcur (.of_eq hPtk))
      (hbs := fun he => absurd he (erefFreeL_none (erefFreeL_mono
        (herg bdg blkg c0g i0g hbg hblkg hc0g hi0g) fun x hx => has_of_initOps _ _ x hx)))
      (hot := fun _ => hobP) (hkm := KMineUp.of_eq hPct hPcur)
      hinvg ⟨xs, rfl⟩ ?_
      (by rw [hPk]; exact Nat.le_trans hinv.ksz (Nat.le_of_eq hPs.symm)) rfl ?_ hownP ?_
    rotate_left 2
    · -- A capture cell is not a cell, nor a buffer of a cell: it keeps its value.
      intro x hx
      have hnc : ¬ IsCell s x := fun h => by rw [hinv.own.capC x h] at hx; cases hx
      refine ⟨keeps_of_eq ?_, by rw [hPc]; exact hx⟩
      refine hPh' x (fun hm => hnc ?_) (fun e => hnc (e ▸ hca)) fun y hy _ hm => ?_
      · obtain ⟨j, hj⟩ := mem_ownList hm; exact isCell_top ⟨_, hfr⟩ hj
      · have hyc : IsCell s y := by
          obtain ⟨j, hj⟩ := mem_ownList hy; exact isCell_top ⟨_, hfr⟩ hj
        have h0 := hinv.own.capB y x hyc hm
        rw [hx] at h0; cases h0
    · intro l' x hx
      have := hnf (.code g) (List.mem_cons_self ..) l' x ((cellOf_code g l' x).mpr hx)
      exact ⟨keeps_of_eq (hPh x this.1 this.2
        (hcb x (hcs _ (List.mem_cons_self ..) l' x ((cellOf_code g l' x).mpr hx)))), by rw [hPk]⟩
    · intro w hw l' x hx
      have := hnf w (List.mem_cons_of_mem _ hw) l' x hx
      exact keeps_of_eq (hPh x this.1 this.2 (hcb x (hcs w (List.mem_cons_of_mem _ hw) l' x hx)))
  have hlsz : l < ((i0g.run (stmtsInit blkg blkg.stmts.size)).run
      (args.toList.flatMap Operand.initOps)).size := by
    rw [← hinvg.fsz]; exact lt_of_getElem? hbc
  have hit : itrFree tys bdg ((i0g.run (stmtsInit blkg blkg.stmts.size)).run
      (args.toList.flatMap Operand.initOps)) l = true :=
    itrFree_mono (hfragg.idests g.block blkg i0g hblkg hi0g l (wterm_termDest hwt))
      (has_of_initOps _ _)
  -- The store of the result to the caller's cell.
  have h2 : FrameInv tys bdg (storeCell (dropBufs P.heap P b) b v) g
      (c0g.run (stmtsOps bdg blkg blkg.stmts.size))
      (((i0g.run (stmtsInit blkg blkg.stmts.size)).run
        (args.toList.flatMap Operand.initOps)).run (setOps l)) := by
    rcases hV with ⟨k, hkl, hvk⟩ | ⟨e, b0, hel, rfl⟩ | ⟨k, hkl, hvk, hlv⟩ | ⟨t, htk, rfl, hrt⟩ |
      ⟨k, hkl, hvk, hwl⟩
    rotate_right 3
    · -- A linear struct (M8): the old value of the cell is data, so nothing is freed.
      obtain ⟨-, old', ho', hcv⟩ := h1.live l b hbc
      rw [ho2] at ho'; cases ho'
      have hown := (linOf_own hkl).1
      have hB : bufsAt P.heap b = [] :=
        bufsAt_some ho2 (flat_tree _ (hcv.flat' hkl))
      have hdrop : dropBufs P.heap P b = P := by simp [dropBufs, dropAt_nil hB]
      rw [hdrop]
      -- The id of the result was in the result cell `a` only, which the pop ended.
      refine storeOwn_inv h1 l b hbc k hown v hvk (flat_of_linOf hkl hvk) hlsz hit (fun m hm => ?_)
        (linLive_of_eq hPl hlv)
      have hma : cellId s.heap a = some m := by rw [cellId_some hv]; exact hm
      refine ⟨by rw [hPl]; exact hinv.own.lid a m hca hma, fun c hc _ hcm => ?_,
        (by rw [hPl]; exact hinv.own.lflag a m hca hma)⟩
      obtain ⟨w, hw, l', hl'⟩ := frR _ hc
      have hn := hnfR w hw l' c hl'
      have e : P.heap[c]? = s.heap[c]? := hPh c hn.1 hn.2 (hcb c (hcsR w hw l' c hl'))
      rw [cellId_congr e] at hcm
      exact hn.2 (hinv.own.luniq c a m (hcsR w hw l' c hl') hca hcm hma)
    · -- A task handle (step T): the old value of the cell is flat or a task handle, so
      -- nothing is freed.
      have hB : bufsAt P.heap b = [] := by
        rcases h1.tsks.3 l b old htk hbc ho2 with hf | ⟨t', rfl⟩
        · exact bufsAt_some ho2 (flat_tree _ hf)
        · exact bufsAt_task ho2
      have hdrop : dropBufs P.heap P b = P := by simp [dropBufs, dropAt_nil hB]
      rw [hdrop]
      exact store_tsk_inv h1 l b hbc htk hcl t hlsz
        (hrt.keep (ScopesKeep.of_eq hPsc hPcur (.of_eq hPtk)))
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
      have hkeep : ∀ x, ¬ IsCell s x → (x ∈ bx ∨ ∃ w ∈ (SFrame.code g :: xs) ++ (contFrames s ++ taskFrames s), ∃ (l' : LocalId)
          (z : Addr), w.cellOf l' = some z ∧ x ∈ bufsAt s.heap z) → P.heap[x]? = s.heap[x]? := by
        intro x hxc hx
        refine hPh' x (fun hm => hxc ?_) (fun e => hxc (e ▸ hca)) fun y hy hya hm => ?_
        · obtain ⟨j, hj⟩ := mem_ownList hm; exact isCell_top ⟨_, hfr⟩ hj
        · have hyc : IsCell s y := by
            obtain ⟨j, hj⟩ := mem_ownList hy; exact isCell_top ⟨_, hfr⟩ hj
          rcases hx with hx | ⟨w, hw, l', z, hz, hxz⟩
          · exact hown0.disj a y hca hyc (Ne.symm hya) x (hbA ▸ hx) hm
          · have hzc : IsCell s z := (hcsR w hw l' z hz)
            have hzy : z ≠ y := fun e => (hnfR w hw l' z hz).1 (e ▸ hy)
            exact hown0.disj z y hzc hyc hzy x hxz hm
      have hx : treeBufs P.heap treeDepth v = some bx :=
        treeBufs_congr _ _ _ _ _ hbx fun y hy => hkeep y (hout y hy).1 (Or.inl hy)
      refine store_own_inv h1 l b hbc k hkl hlsz hit v hvk hwl bx hx (hbA ▸ hown0.nodup a hca) ?_ ?_
        (fun y hy => by rw [hPc]; exact hown0.capB a y hca (hbA ▸ hy))
        (fun y hy _ xs hxs => hown0.elemF hca (hbA ▸ hy) (hown0.tagsFlat hca hv hvk (ownOf_spec hkl).2.2.2)
          (by rw [hkeep y (hout y hy).1 (Or.inl hy)] at hxs; exact hxs))
      · -- No cell of `P` owns a buffer of `bx`.
        intro z hz y hy hm
        obtain ⟨w, hw, l', hl'⟩ := frR _ hz
        have hzc : IsCell s z := hcsR w hw l' z hl'
        have hza : z ≠ a := (hnfR w hw l' z hl').2
        have hzP : P.heap[z]? = s.heap[z]? :=
          hPh z (hnfR w hw l' z hl').1 hza (hcb z (hcsR w hw l' z hl'))
        have hBz : bufsAt P.heap z = bufsAt s.heap z := by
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
        refine ⟨fun hy' => ?_, hPs ▸ o2, by rw [hPk]; exact o3⟩
        obtain ⟨w, hw, l', hl'⟩ := frR _ hy'
        exact o1 (hcsR w hw l' y hl')
    · -- A value of a kind: the old value of the cell is flat, so nothing is freed.
      obtain ⟨-, old', ho', hcv⟩ := h1.live l b hbc
      rw [ho2] at ho'; cases ho'
      have hB : bufsAt P.heap b = [] :=
        bufsAt_some ho2 (flat_tree _ (hcv.flat (vecOf_of_kind hkl) (ownOf_of_kind hkl) (fnOf_of_kind hkl) (tskOf_of_kind hkl)))
      have hdrop : dropBufs P.heap P b = P := by simp [dropBufs, dropAt_nil hB]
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
      have hkeep : ∀ x, ¬ IsCell s x → (x ∈ bx ∨ ∃ w ∈ (SFrame.code g :: xs) ++ (contFrames s ++ taskFrames s), ∃ (l' : LocalId)
          (z : Addr), w.cellOf l' = some z ∧ x ∈ bufsAt s.heap z) → P.heap[x]? = s.heap[x]? := by
        intro x hxc hx
        refine hPh' x (fun hm => hxc ?_) (fun e => hxc (e ▸ hca)) fun y hy hya hm => ?_
        · obtain ⟨j, hj⟩ := mem_ownList hm; exact isCell_top ⟨_, hfr⟩ hj
        · have hyc : IsCell s y := by
            obtain ⟨j, hj⟩ := mem_ownList hy; exact isCell_top ⟨_, hfr⟩ hj
          rcases hx with hx | ⟨w, hw, l', z, hz, hxz⟩
          · exact hown0.disj a y hca hyc (Ne.symm hya) x (hbA ▸ hx) hm
          · have hzc : IsCell s z := (hcsR w hw l' z hz)
            have hzy : z ≠ y := fun e => (hnfR w hw l' z hz).1 (e ▸ hy)
            exact hown0.disj z y hzc hyc hzy x hxz hm
      have hx : treeBufs P.heap treeDepth (.vec b0 (some e)) = some bx :=
        treeBufs_congr _ _ _ _ _ hbx fun y hy => hkeep y (hout y hy).1 (Or.inl hy)
      refine store_vec_inv h1 l b hbc e hel hlsz hit b0 bx hx (hbA ▸ hown0.nodup a hca) ?_ ?_
        (fun y hy => by rw [hPc]; exact hown0.capB a y hca (hbA ▸ hy))
        (fun y hy _ xs hxs => hown0.elemF hca (hbA ▸ hy) (hown0.tagsFlat_vec hca hv (vecOf_flat hel))
          (by rw [hkeep y (hout y hy).1 (Or.inl hy)] at hxs; exact hxs))
      · -- No cell of `P` owns a buffer of `bx`.
        intro z hz y hy hm
        obtain ⟨w, hw, l', hl'⟩ := frR _ hz
        have hzc : IsCell s z := hcsR w hw l' z hl'
        have hza : z ≠ a := (hnfR w hw l' z hl').2
        have hzP : P.heap[z]? = s.heap[z]? :=
          hPh z (hnfR w hw l' z hl').1 hza (hcb z (hcsR w hw l' z hl'))
        have hBz : bufsAt P.heap z = bufsAt s.heap z := by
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
        refine ⟨fun hy' => ?_, hPs ▸ o2, by rw [hPk]; exact o3⟩
        obtain ⟨w, hw, l', hl'⟩ := frR _ hy'
        exact o1 (hcsR w hw l' y hl')
  have h3 := inv_move (s' := s')
    (g := { g with pending := none, chain := false, block := n, stmt := 0 })
    (hfh := fun _ x h => hcm.forkHeld x ((tmDelM_forkHeld [] s x).mpr
      ((forkHeld_dropBufs.mp (forkHeld_storeCell.mp h)).congr hPcur.symm hPtk.symm
        (.of_eq hPsc.symm))))
    h2 ⟨xs, hxs⟩ rfl rfl rfl hheap (by rw [hkept, ← hPk]; show _ = (dropBufs P.heap P b).kept; rw [hfrP.1])
    (by rw [hcapt, ← hPc]; show _ = (dropBufs P.heap P b).capture; rw [hfrP.1]) (by rw [hxs]; show _ = (dropBufs P.heap P b).frames.tail; rw [hfrP.1]; rfl)
    (by rw [hli, ← hPl]; show _ = (dropBufs P.heap P b).lins; rw [hfrP.1])
    (by
      refine ContsSame.trans (contsSame_of_eq ?_
        (by rw [taskFrames_storeCell, taskFrames_dropBufs, htP])
        (by simp [storeCell, cur_dropBufs, hPcur])) hcmC
      simp only [storeCell, conts_dropBufs]
      show s.conts = (endState (storeCell s a .moved) _).conts
      rw [endState_eq]; rfl)
    (hsc := ScopesKeep.trans (ScopesKeep.of_eq (by simp [storeCell, scopes_dropBufs, hPsc])
      (by simp [storeCell, cur_dropBufs, hPcur]) (.of_eq (by simp [storeCell, tasks_dropBufs, hPtk])))
      hcmS)
  have htc := hfragg.tedges g.block blkg c0g hblkg hc0g n hn1 t ht
  rw [Body.blockOps, run_append, run_usesOnly _ _ hug, ← stmtsOps_all] at htc
  have h4 := inv_sub h3 hsub hsub' (hfragg.closed n t' ht') htc
  -- A cell of a frame below the caller keeps its value.
  have hkx : ∀ w ∈ xs, ∀ (l' : LocalId) (x : Addr), w.cellOf l' = some x →
      Keeps s s' x ∧ s'.kept.getD x false = s.kept.getD x false := by
    intro w hw l' x hx
    have hn := hnf w (List.mem_cons_of_mem _ hw) l' x hx
    have hxb : x ≠ b := fun e => hdg' w hw l l' x (ownCell_code hulg (e ▸ hbc)) hx
    exact ⟨keeps_of_eq (hsh x hxb (.inl ⟨w, List.mem_cons_of_mem _ hw, l', hx⟩) hn.1 hn.2
      (hcb x (hcs w (List.mem_cons_of_mem _ hw) l' x hx))), by rw [hkept]⟩
  have hkC : ∀ w ∈ contFrames s, ∀ (l' : LocalId) (x : Addr), w.cellOf l' = some x →
      Keeps s s' x ∧ s'.kept.getD x false = s.kept.getD x false := by
    intro w hw l' x hx
    have hwR : w ∈ (SFrame.code g :: xs) ++ (contFrames s ++ taskFrames s) :=
      List.mem_append_right _ (List.mem_append_left _ hw)
    have hn := hnfR w hwR l' x hx
    have hxb : x ≠ b := fun e => hdgC w hw l l' x (ownCell_code hulg (e ▸ hbc)) hx
    exact ⟨keeps_of_eq (hsh x hxb (.inr ⟨w, List.mem_append_left _ (hncP ▸ hw), l', hx⟩) hn.1 hn.2
      (hcb x (hcsR w hwR l' x hx))), by rw [hkept]⟩
  -- A capture cell keeps its value and its flag: it is not a cell, nor a buffer of a cell.
  have hkc : ∀ x : Addr, s.capture.getD x false = true →
      Keeps s s' x ∧ s'.capture.getD x false = true := by
    intro x hx
    have hnc : ¬ IsCell s x := fun h => by rw [hinv.own.capC x h] at hx; cases hx
    have hxb : x ≠ b := fun e =>
      hnc (e ▸ hcs _ (List.mem_cons_self ..) l b ((cellOf_code g l b).mpr hbc))
    have hxB : x ∉ bufsAt P.heap b := fun hm => by
      have h0 := hownP.capB b x hcbP hm
      rw [hPc, hx] at h0; cases h0
    refine ⟨keeps_of_eq ?_, by rw [hcapt]; exact hx⟩
    rw [hheap, storeCell_heap, hfrP.2.2 x]
    have hne : ¬ b = x := fun h => hxb h.symm
    simp only [hne, not_mem_dropAt hxB, ↓reduceIte]
    refine hPh' x (fun hm => hnc ?_) (fun e => hnc (e ▸ hca)) fun y hy _ hm => ?_
    · obtain ⟨j, hj⟩ := mem_ownList hm; exact isCell_top ⟨_, hfr⟩ hj
    · have hyc : IsCell s y := by
        obtain ⟨j, hj⟩ := mem_ownList hy; exact isCell_top ⟨_, hfr⟩ hj
      have h0 := hinv.own.capB y x hyc hm
      rw [hx] at h0; cases h0
  have hmf : MarkFrom s s' := by
    refine markFrom_sub (fun w hw => ?_) (fun x hx => ?_)
    · rw [hxs, hcmC.frames] at hw
      rcases List.mem_append.mp hw with hw | hw
      · rcases List.mem_cons.mp hw with rfl | hw
        · exact .inl rfl
        · refine .inr (List.mem_append_left _ ?_)
          rw [hfr]
          exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw)
      · exact .inr (List.mem_append_right _ hw)
    · by_cases hx' : x ∈ s'.expired
      · exact .inl hx'
      · refine .inr ?_
        obtain ⟨th, hth⟩ := tmDelM_exp [] s x hx (by rw [show tmDelM [] s = s from rfl, ← hcm.expired]; exact hx')
        refine ⟨th, mem_flatU.mpr (.inl (List.mem_append_left _ ?_))⟩
        rw [hfr]
        exact List.mem_cons_of_mem _ (List.mem_append_left _ hth)
  have hOS : OthersStep s s' := by
    refine ⟨fun w hw _ l' x hx => ?_, fun w hw l' x hx => ?_, ⟨hkc, Nat.le_of_eq hcmC.1.symm, hcmN, fun _ _ h => h.keep hcmC, hcmS, hcmZ, hcmC.templEq, hcmC.kmineA⟩, hmf⟩
    · have hn := hnfR w (List.mem_append_right _ (List.mem_append_right _ hw)) l' x hx
      have hxb : x ≠ b := fun e => hO.not_frame hw hx (hsubm _ (List.mem_cons_self ..)) l
        ((cellOf_code g l x).mpr (e ▸ hbc))
      refine ⟨keeps_of_eq (hsh x hxb (.inr ⟨w, List.mem_append_right _ (htP ▸ hw), l', hx⟩) hn.1 hn.2
        (hcb x (hcsR w (List.mem_append_right _ (List.mem_append_right _ hw)) l' x hx))), by rw [hkept],
        linKeepAt_of_eq (by rw [hli, ← hPl]), fun y hy => ?_⟩
      -- A buffer of a cell of another task is not freed and not written.
      have hxc : IsCell s x := .inr ⟨w, List.mem_append_right _ hw, l', hx⟩
      have hxP : IsCell P x := .inr ⟨w, List.mem_append_right _ (htP ▸ hw), l', hx⟩
      have hkB : ∀ y', y' ∈ bufsAt s.heap x → P.heap[y']? = s.heap[y']? := by
        intro y' hy'
        have hnc := (hinv.own.out x y' hxc hy').1
        refine hPh' y' (fun hm => hnc ?_) (fun e => hnc (e ▸ hca)) fun z hz hza hm => ?_
        · obtain ⟨j, hj⟩ := mem_ownList hm; exact isCell_top ⟨_, hfr⟩ hj
        · have hzc : IsCell s z := by
            obtain ⟨j, hj⟩ := mem_ownList hz; exact isCell_top ⟨_, hfr⟩ hj
          exact hinv.own.disj x z hxc hzc (fun e => hn.1 (e ▸ hz)) y' hy' hm
      have hxs0 : P.heap[x]? = s.heap[x]? := hPh x hn.1 hn.2
        (hcb x (hcsR w (List.mem_append_right _ (List.mem_append_right _ hw)) l' x hx))
      have hBx : bufsAt P.heap x = bufsAt s.heap x := by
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
      have hyP : y ∈ bufsAt P.heap x := hBx ▸ hy
      have hyb : y ≠ b := fun e => (hownP.out x y hxP hyP).1 (e ▸ hcbP)
      have hyB : y ∉ bufsAt P.heap b := hownP.disj x b hxP hcbP hxb y hyP
      refine keeps_of_eq ?_
      rw [hheap, storeCell_heap, hfrP.2.2 y]
      have hne : ¬ b = y := fun h => hyb h.symm
      simp only [hne, not_mem_dropAt hyB, ↓reduceIte]
      exact hkB y hy
    · have hc' : contFrames s' = contFrames s := by rw [hcmC.frames]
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
  suffices h0 : TopInv env tys B ann K s' from
    ⟨⟨⟨h0, hcm⟩, hOS⟩, fun hlt => hflw (by simpa [pendNext, hpg] using hlt)⟩
  refine ⟨{ g with pending := none, chain := false, block := n, stmt := 0 }, xs, bdg, hxs, hBg,
    hbg, ⟨hbg, hrg, ⟨bdg.blocks[n], t, t', Array.getElem?_eq_getElem hnl, ht, ht', hncl,
      Nat.zero_le _, ?_⟩, htys, noGuard_start rfl⟩, rfl, ?_, ?_, ?_⟩
  · simp only [stmtsOps, stmtsInit, List.take_zero, List.flatMap_nil]
    exact h4
  · have hobS := othersHoldB_of_kept hinv.own hOS.1 (fun w hw => List.mem_append_left _ (by rw [otherTF_of_view hcm.1]; exact hw)) fun x h => hcm.forkHeld x h
    have hrf0 : ∀ b, RootFits s b → RootFits s' b :=
      fun b h => RootFits.of_eq h hcm.rootOf
    have hkb1 : KeepBelow s s' xs := by
      exact keepBelow_of hkx hkc hks h4.own
        (fun w hw => .inl (by rw [hxs]; exact List.mem_cons_of_mem _ hw))
        (fun _ _ _ _ _ => linKeepAt_of_eq (by rw [hli, ← hPl])) (Nat.le_of_eq hcmC.1.symm) hcmN
        (fun _ _ h => h.keep hcmC) hcmS hrf0 hcmZ hobS hcmC.kmine
    have hkb2 : KeepBelow s s' (contFrames s) := by
      exact keepBelow_of hkC hkc hks h4.own (fun w hw => .inr (by rw [hcmC.frames]; exact hw))
        (fun _ _ _ _ _ => linKeepAt_of_eq (by rw [hli, ← hPl])) (Nat.le_of_eq hcmC.1.symm) hcmN
        (fun _ _ h => h.keep hcmC) hcmS hrf0 hcmZ hobS hcmC.kmine
    refine hK s' _ hkb1 hkb2 hcmC rfl rfl ?_ rfl rfl rfl ?_
    · simp only [pendNext, hpg]
    · intro bd' hb'; rw [hbg] at hb'; cases hb'; exact hne
  · rw [hxs]
    exact List.pairwise_cons.mpr ⟨fun w hw => hdg' w hw,
      (List.pairwise_cons.mp (List.pairwise_cons.mp hd0).2).2⟩
  · refine ⟨views_keep (hvg bdg hbg) rfl (fun l' x hx => .inl ⟨l', hx⟩)
      (fun w hw y x hy => (hkx w hw y x hy).1) hkc (fun _ => othersHoldB_of_kept hinv.own hOS.1
        (fun w hw => List.mem_append_left _ (by rw [otherTF_of_view hcm.1]; exact hw))
        fun x h => hcm.forkHeld x h), .inl hne,
      fun p hp => Nat.lt_of_lt_of_le (hgid p hp) hcmN, hwog⟩

/-- Two code frames with the same cells and lent locals are disjoint from the same frames. -/
theorem disj_code_congr {f f' : Frame} (hc : f'.cells = f.cells) (hl : f'.lent = f.lent)
    {w : SFrame} : (Disj (.code f) w → Disj (.code f') w) ∧ (Disj w (.code f) → Disj w (.code f')) := by
  have ho : ∀ l, (SFrame.code f').ownCell l = (SFrame.code f).ownCell l := by
    intro l; simp only [SFrame.ownCell, hc, hl]
  have hcl : ∀ l, (SFrame.code f').cellOf l = (SFrame.code f).cellOf l := by
    intro l; simp only [SFrame.cellOf, hc]
  refine ⟨fun h l1 l2 a h1 h2 => h l1 l2 a (by rw [← ho]; exact h1) h2,
    fun h l1 l2 a h1 h2 => h l1 l2 a h1 (by rw [← hcl]; exact h2)⟩

/-- `KeepBelow` for the frames of two lists holds for a list of their frames. -/
theorem KeepBelow.union {s s' : State} {A C W : List SFrame} (h1 : KeepBelow s s' A)
    (h2 : KeepBelow s s' C) (hs : ∀ w ∈ W, w ∈ A ∨ w ∈ C) : KeepBelow s s' W := by
  obtain ⟨hh, hkc, hks, hown, hsub, hlk, r⟩ := h1
  obtain ⟨hh', -, -, -, hsub', hlk', -⟩ := h2
  refine ⟨fun w hw => ?_, hkc, hks, hown, fun w hw => ?_, fun w hw => ?_, r⟩
  · rcases hs w hw with h | h
    · exact hh w h
    · exact hh' w h
  · rcases hs w hw with h | h
    · exact hsub w h
    · exact hsub' w h
  · rcases hs w hw with h | h
    · exact hlk w h
    · exact hlk' w h

/-- The `Return` of a plain callee above a fresh clause frame (U5g.2): the clause frame goes
on at the next block of its region before the `resume`, with the facts of `FreshInv`. -/
theorem fresh_call_return (env : Env) (tys : Tys) (B : BodyId → Prop)
    (ann : BodyId → CellAnn × CellAnn) (hP : ProgFrag env tys B ann) (s : State)
    (hs : FreshCall env tys B ann s) (hO : Others s)
    (hret : ∀ c ws, s.frames = .code c :: ws → ∃ bd blk, env.prog.bodies[c.body]? = some bd ∧
      bd.blocks[c.block]? = some blk ∧ c.stmt = blk.stmts.size ∧ blk.term.kind = .Return) :
    Safe (step env) s fun _ s' =>
      (FreshInv env tys B ann s' ∧ CalmP s s' ∧ s'.flow = s.flow) ∧ OthersStep s s' := by
  obtain ⟨c, cbd, f, ws, bd, k, r, f0, Q, i, cl, o, g, fs, vk, hfr, hws, hBc, hcb, hatc, hcch,
    hcow, hcvw, hcpm, hpl, hche, hcid, hBf, hbf, hwf, hfch, hpre, hd, hwg, hfg, hcg, hk, hrst,
    hrm, hrf, hcf, hoth, hpk, hf0id, hcF, hcl0, hQu, hQk, hnm, hflt, hnT, hkow⟩ := hs
  subst hws
  obtain ⟨cbd', blk, hcb', hblk, hend, hkr⟩ := hret c _ hfr
  rw [hcb] at hcb'; cases hcb'
  have hd0 : List.Pairwise Disj s.frames := by
    rw [hfr]
    exact hd.sublist (List.Sublist.cons_cons _ (List.Sublist.cons_cons _ (List.Sublist.cons_cons _
      (List.sublist_append_right _ _))))
  have hdc := (List.pairwise_cons.mp hd).1
  have hdf := (List.pairwise_cons.mp (List.pairwise_cons.mp hd).2).1
  have hdC : ∀ w ∈ contFrames s, Disj (.code c) w := fun w hw =>
    hdc w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ hw)))
  have hdgC : ∀ w ∈ contFrames s, Disj (.code f) w := fun w hw =>
    hdf w (List.mem_cons_of_mem _ (List.mem_append_left _ hw))
  let K : State → Frame → List SFrame → Prop := fun s' f' ws' =>
    ws' = (SFrame.clause k :: SFrame.code g :: fs) ∧ f'.body = f.body ∧ f'.henv = f.henv ∧ f'.block = pendNext f ∧ f'.cells = f.cells ∧
      f'.lent = f.lent ∧ f'.owned = f.owned ∧ f'.block ≠ bd.entry ∧ KeepBelow s s' (SFrame.clause k :: SFrame.code g :: fs) ∧
      KeepBelow s s' (contFrames s) ∧ ContsSame s s'
  refine safe_mono _ s _ _ (stack_returnC env tys B ann hP s c f _ cbd hfr hBc hcb hatc K hwf
    (fun s' g' h1 h2 h3 e1 e2 e3 e4 e5 e6 e7 => ⟨rfl, e1, e2, e3, e4, e5, e6, e7 bd hbf, h1, h2, h3⟩)
    (by rw [← hche]; exact hcid) hd0 blk hblk hend hkr hdC hdgC hO
    (fun bd' hb' l n hp => by rw [hbf] at hb'; cases hb'; exact hnT l n hp)) ?_
  rintro _ s' ⟨⟨⟨hti, hcm⟩, hos⟩, hflw⟩
  obtain ⟨f', ws', bd', hfr', hBf', hbf', hat', hch', hK', hd', hvw', hpm', hid', hfo'⟩ := hti
  obtain ⟨e0, eb, eh, ebl, ec, el, eo, hne, hkb, hkC, hcs⟩ := hK'
  subst e0
  rw [eb, hbf] at hbf'; cases hbf'
  -- The frames of the record and below keep their facts.
  have hL : ∀ w ∈ SFrame.code f0 :: (Q ++ .handle i cl o :: .code g :: fs),
      w ∈ (SFrame.clause k :: SFrame.code g :: fs) ∨ w ∈ contFrames s := by
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact .inr (by rw [hcf, hrf]; exact List.mem_cons_self ..)
    rcases List.mem_append.mp hw with hw | hw
    · exact .inr (by rw [hcf, hrf]; exact List.mem_cons_of_mem _ (List.mem_append_left _ hw))
    rcases List.mem_cons.mp hw with rfl | hw
    · exact .inr (by rw [hcf, hrf]; exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_singleton_self _)))
    · exact .inl (List.mem_cons_of_mem _ hw)
  obtain ⟨hh, hkc, hks, hown, hsub, hlk, hct, hnid, hcd, hsco, hrf0, hsz, hob, -⟩ :=
    KeepBelow.union hkb hkC hL
  obtain ⟨hwg', hcg', ⟨r', hk', hrst', hrm', hrf'⟩, hoth', hpk', hcq'⟩ :=
    fresh_below (ids := []) (X := False) (hob := hob) hwg hcg hk hrst
      (fun j r' h1 _ h2 => hoth j r' h1 h2) (.inl ⟨hpk, hf0id⟩) hcF hh hkc hks hown hsub hlk hcs hnid
      hsco (.inl hcm.rootOf) hsz
  have hcfe : contFrames s' = contFrames s := hcs.frames
  refine ⟨⟨⟨f', _, bd, k, r', f0, Q, i, cl, o, g, fs, vk, [], [], 0, hfr', rfl, hBf', eb ▸ hbf,
    hat', hch', hvw', hpm', hid', hfo', ?_, .inl (by rw [ebl, eb]; exact hpre), eb ▸ hwg',
    eh.trans hfg, hcg', hk', hrst', .inl (hrm'.trans hrm), hrf'.trans hrf,
    by rw [hcfe, hcf, hrf']; rfl, fun j r2 h1 _ h2 => hoth' j r2 h1 (by simp) h2,
    .inl (hpk'.resolve_right (fun h => h.2)), hcq', eb ▸ hcl0, hQu,
    fun hl => absurd hl.1 hne, fun hm => absurd hm hnm, ⟨rfl, rfl⟩, hQk, by simp,
    fun h => absurd rfl h, hcs.owner hk hk' hkow, OwnedIds.nil _⟩, hcm, hflw hflt⟩, hos⟩
  -- The frames are disjoint: the new clause frame has the cells of the old one.
  rw [hcfe]
  have hd1 := (List.pairwise_cons.mp hd).2
  refine List.pairwise_cons.mpr ⟨fun w hw => (disj_code_congr ec el).1
    ((List.pairwise_cons.mp hd1).1 w hw), (List.pairwise_cons.mp hd1).2⟩


/-- `waits_keep` for `WaitsN`. -/
theorem waitsN_keep {env : Env} {tys : Tys} {B : BodyId → Prop} {ann : BodyId → CellAnn × CellAnn}
    {s s' : State} (g : Frame) (ws : List SFrame) (b : BodyId) (h : WaitsN env tys B ann s g ws b)
    (hh : ∀ w ∈ (SFrame.code g :: ws), ∀ (l : LocalId) (a : Addr), w.cellOf l = some a →
      Keeps s s' a ∧ s'.kept.getD a false = s.kept.getD a false)
    (hkc : ∀ a : Addr, s.capture.getD a false = true →
      Keeps s s' a ∧ s'.capture.getD a false = true)
    (hks : s'.kept.size ≤ s'.heap.size) (hown : OwnInv s')
    (hsub : ∀ w ∈ (SFrame.code g :: ws), w ∈ s'.frames ∨ w ∈ contFrames s')
    (hlk : ∀ w ∈ (SFrame.code g :: ws), ∀ (l : LocalId) (a : Addr), w.cellOf l = some a →
      LinKeepAt s s' a)
    (hct : s.conts.size ≤ s'.conts.size := by conts_le)
    (hsc : ScopesKeep s s' := by scopes_le)
    (hob : OthersHoldB s s' := by others_heapB) (hkm : KMineUp s s' := by kmine) :
    WaitsN env tys B ann s' g ws b := by
  obtain ⟨hvw, hB, hwo, hed, her, bd, blk, c0, i0, args, l, n, cb, h1, h2, h3, h4, h0, h5, h6,
    h7, h8, h11, h12, hinv⟩ := h
  refine ⟨fun bd' hb' => views_keep (hvw bd' hb') rfl (fun l a h => .inl ⟨l, h⟩)
      (fun w hw y a hy => (hh w (List.mem_cons_of_mem _ hw) y a hy).1) hkc
      (hot := fun _ => hob),
    hB, hwo, hed, her, bd, blk, c0, i0, args, l, n, cb, h1, h2, h3, h4, h0, h5, h6,
    h7, h8, h11, h12, ?_⟩
  refine inv_keepB (s' := { s' with frames := .code g :: ws }) hinv ⟨ws, rfl⟩ ?_ hks rfl ?_
    (own_subC hown rfl rfl rfl fun a ⟨w, hw, l, hl⟩ =>
      ((hsub w hw).imp id park_of_cont).elim (fun h => .inl ⟨w, h, l, hl⟩)
        (fun h => .inr ⟨w, h, l, hl⟩))
    (fun a hc => hkc a hc)
    (fun l' a ha => hlk (.code g) (List.mem_cons_self ..) l' a ((cellOf_code g l' a).mpr ha)) hct hsc
    (fun he => absurd he (erefFreeL_none (erefFreeL_mono (her bd blk c0 i0 h1 h2 h3 h4)
      fun x hx => has_of_initOps _ _ x hx)))
    fun _ => OthersHoldB.frames hob
  · intro l' a ha
    exact hh (.code g) (List.mem_cons_self ..) l' a ((cellOf_code g l' a).mpr ha)
  · intro w hw l' b hb
    exact (hh w (List.mem_cons_of_mem _ hw) l' b hb).1

/-- The frames below the callee under `FreshCall`, in the order of its `Disj` fact. -/
theorem freshCall_mem {w f0 : SFrame} {Q : List SFrame} {i k : Nat} {cl : List Clause}
    {o : HEnv} {f g : Frame} {fs C : List SFrame}
    (hC : C = f0 :: (Q ++ [.handle i cl o]))
    (hw : w ∈ f0 :: (Q ++ .handle i cl o :: .code g :: fs)) :
    w ∈ SFrame.code f :: .clause k :: (C ++ .code g :: fs) := by
  subst hC
  simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hw ⊢
  grind

/-- A step of the callee under `FreshCall` that keeps it in its body, with the cells of
the callee and their buffers as its footprint, keeps `FreshCall` (U5g.2). -/
theorem freshCall_post (env : Env) (tys : Tys) (B : BodyId → Prop)
    (ann : BodyId → CellAnn × CellAnn) (s : State)
    (hs : FreshCall env tys B ann s) (hO : Others s) (s' : State)
    (hpost : ∀ c ws cbd, s.frames = .code c :: ws → env.prog.bodies[c.body]? = some cbd →
      (∃ g', At env tys cbd (ann c.body).1 (ann c.body).2 s' g' ∧ NewCells c g' s ∧
        g'.body = c.body ∧ g'.chain = c.chain ∧ Moved cbd c g' ∧ PreMove tys cbd s' g') ∧
      FootP c (fun b => ∃ a : Addr, IsCellS s a ∧ b ∈ bufsAt s.heap a) s s') :
    (FreshCall env tys B ann s' ∧ CalmP s s') ∧ OthersStep s s' := by
  obtain ⟨c, cbd, f, ws, bd, k, r, f0, Q, i, cl, o, g, fs, vk, hfr, hws, hBc, hcb, hatc, hcch,
    hcow, hcvw, hcpm, hpl, hche, hcid, hBf, hbf, hwf, hfch, hpre, hd, hwg, hfg, hcg, hk, hrst,
    hrm, hrf, hcf, hoth, hpk, hf0id, hcF, hcl0, hQu, hQk, hnm, hflt, hnT, hkow⟩ := hs
  subst hws
  obtain ⟨⟨c', hat', hnew, hgb, hgc, hgv, hpm'⟩, hft⟩ := hpost c _ cbd hfr hcb
  obtain ⟨-, -, ⟨blk, c0, i0, hblk, hc0, hi0, hcl, hle, hinv⟩, -⟩ := id hatc
  have hcm : CalmP s s' := hft.2.2.2.1
  have hcs : ContsSame s s' := hcm.conts
  have hcfe : contFrames s' = contFrames s := hcs.frames
  obtain ⟨-, -, ⟨blk1, c1, i1, hblk1, hc1, hi1, hcl1, hle1, hinv1⟩, -⟩ := id hat'
  obtain ⟨xs, hxs⟩ := hinv1.top
  have htl := hft.2.2.1
  rw [hxs, hfr] at htl
  simp only [List.tail_cons] at htl
  subst htl
  have hks : s'.kept.size ≤ s'.heap.size := hinv1.ksz
  have hown' := hinv1.own
  -- The frames below the callee and the parked frames.
  have hdis : ∀ w ∈ SFrame.code f :: .clause k :: (contFrames s ++ .code g :: fs),
      Disj (.code c) w := (List.pairwise_cons.mp hd).1
  have hWlt : ∀ w ∈ SFrame.code f :: .clause k :: (contFrames s ++ .code g :: fs),
      ∀ (l : LocalId) (a : Addr), w.cellOf l = some a → a < s.heap.size := by
    intro w hw l a ha
    simp only [List.mem_cons, List.mem_append] at hw
    rcases hw with rfl | rfl | hw | rfl | hw
    · obtain ⟨-, -, _, _, _, -, -, hinv0⟩ := hwf.dropT
      exact addr_lt hinv0 ((cellOf_code f l a).mp ha)
    · simp [SFrame.cellOf] at ha
    · rw [hcf, hrf] at hw
      rcases List.mem_cons.mp hw with rfl | hw
      · obtain ⟨-, -, _, _, _, -, hinv0⟩ := parkedT_inv (X := False) (.inl ⟨hpk, hf0id⟩)
        exact addr_lt hinv0 ((cellOf_code _ l a).mp ha)
      · refine hcF.lt w ?_ l a ha
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw ⊢
        rcases hw with hw | hw
        · exact .inl hw
        · exact .inr (.inl hw)
    · exact chain_lt (.code g :: fs) f.body (he := g.henv) ⟨hwg, rfl, hcg⟩ _
        (List.mem_cons_self ..) l a ha
    · exact chain_lt (.code g :: fs) f.body (he := g.henv) ⟨hwg, rfl, hcg⟩ w
        (List.mem_cons_of_mem _ hw) l a ha
  have hcell : ∀ w ∈ SFrame.code f :: .clause k :: (contFrames s ++ .code g :: fs),
      ∀ (l : LocalId) (a : Addr), w.cellOf l = some a → IsCell s a := by
    intro w hw l a ha
    simp only [List.mem_cons, List.mem_append] at hw
    rcases hw with rfl | rfl | hw | rfl | hw
    · exact .inl ⟨_, by rw [hfr]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..), l, ha⟩
    · simp [SFrame.cellOf] at ha
    · exact .inr ⟨w, park_of_cont hw, l, ha⟩
    · exact .inl ⟨_, by rw [hfr]; simp, l, ha⟩
    · exact .inl ⟨w, by rw [hfr]; simp [hw], l, ha⟩
  have hnotO : ∀ a, IsCell s a → ¬ ∃ a' : Addr, IsCellS s a' ∧ a ∈ bufsAt s.heap a' :=
    notBuf_of_own hinv.own
  have hOS : OthersStep s s' :=
    ⟨othersKept_of_footP hfr hO hnotO hft (fun _ _ _ => ⟨rfl, rfl⟩) rfl hinv.own
        (notTaskBuf_of_own hinv.own hO) (fun _ _ _ => rfl),
      cellsFrom_top hfr hxs hnew hcfe, bgKeep_of_footP hinv.own hfr
        (fun b ⟨a, ha, hm⟩ => hinv.own.capB a b ha.isCell hm) hft,
      markFrom_top hfr hxs hcfe hcm.expired⟩
  have hob : OthersHoldB s s' := othersHoldB_of_view hinv.own hOS.1 hcm.1
  have hbelow : ∀ w ∈ SFrame.code f :: .clause k :: (contFrames s ++ .code g :: fs),
      ∀ (l : LocalId) (a : Addr), w.cellOf l = some a →
      Keeps s s' a ∧ s'.kept.getD a false = s.kept.getD a false := by
    intro w hw l a ha
    refine (fun h => ⟨h.1, h.2.1⟩) (hft.2.1 a (hWlt w hw l a ha) ?_
      (hnotO a (hcell w hw l a ha)))
    intro l' hnl hl'
    exact hdis w hw l' l a (ownCell_code hnl hl') ha
  have hcap := foot_captureP hinv.own hfr
    (fun b ⟨a, ha, hm⟩ => hinv.own.capB a b ha.isCell hm) hft
  have hmemW : ∀ w ∈ SFrame.code f :: .clause k :: (contFrames s ++ .code g :: fs),
      w ∈ (SFrame.code f :: .clause k :: .code g :: fs) ++ contFrames s := by
    intro w hw
    simp only [List.mem_cons, List.mem_append] at hw ⊢
    rcases hw with h | h | h | h | h
    · exact .inl (.inl h)
    · exact .inl (.inr (.inl h))
    · exact .inr h
    · exact .inl (.inr (.inr (.inl h)))
    · exact .inl (.inr (.inr (.inr h)))
  have hlk : ∀ w ∈ SFrame.code f :: .clause k :: (contFrames s ++ .code g :: fs),
      ∀ (l : LocalId) (a : Addr), w.cellOf l = some a → LinKeepAt s s' a := fun w hw l a ha =>
    linKeep_below hfr hft.2.2.2.2 rfl (hmemW w hw) ha (hWlt w hw l a ha)
      (fun l' hnl hl' => hdis w hw l' l a (ownCell_code hnl hl') ha)
      (hnotO a (hcell w hw l a ha))
  have hsubW : ∀ w ∈ SFrame.code f :: .clause k :: (contFrames s ++ .code g :: fs),
      w ∈ s'.frames ∨ w ∈ contFrames s' := by
    intro w hw
    rcases List.mem_append.mp (hmemW w hw) with hw | hw
    · exact .inl (by rw [hxs]; exact List.mem_cons_of_mem _ hw)
    · exact .inr (by rw [hcfe]; exact hw)
  have hLW : ∀ w ∈ SFrame.code f0 :: (Q ++ .handle i cl o :: .code g :: fs),
      w ∈ SFrame.code f :: .clause k :: (contFrames s ++ .code g :: fs) := fun w hw =>
    freshCall_mem (hcf.trans hrf) hw
  have hfW : ∀ w ∈ SFrame.code f :: .clause k :: .code g :: fs,
      w ∈ SFrame.code f :: .clause k :: (contFrames s ++ .code g :: fs) := by
    intro w hw
    simp only [List.mem_cons, List.mem_append] at hw ⊢
    rcases hw with h | h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inr (.inl h)))
    · exact .inr (.inr (.inr (.inr h)))
  obtain ⟨hwg', hcg', ⟨r', hk', hrst', hrm', hrf'⟩, hoth', hpk', hcq'⟩ :=
    fresh_below (ids := []) (X := False) (hob := hob) hwg hcg hk hrst
      (fun j r' h1 _ h2 => hoth j r' h1 h2) (.inl ⟨hpk, hf0id⟩) hcF
      (fun w hw => hbelow w (hLW w hw)) hcap hks hown' (fun w hw => hsubW w (hLW w hw))
      (fun w hw => hlk w (hLW w hw)) hcs hcm.nextId hcm.scopesLe (.inl hcm.rootOf) hcm.simsLe
  have hwf' := waitsN_keep (hob := hob) (hsc := hcm.scopesLe) (hct := Nat.le_of_eq hcs.size.symm)
    f _ c.body hwf (fun w hw => hbelow w (hfW w hw)) hcap hks hown'
    (fun w hw => hsubW w (hfW w hw)) (fun w hw => hlk w (hfW w hw))
  obtain ⟨hpk2, hf0id'⟩ := hpk'.resolve_right (fun h => h.2)
  refine ⟨⟨⟨c', cbd, f, _, bd, k, r', f0, Q, i, cl, o, g, fs, vk, hxs, rfl, hgb ▸ hBc, hgb ▸ hcb,
    hgb ▸ hat', hgc ▸ hcch, hgv.2.1.trans hcow,
    views_keep hcvw hgv.1 hnew.raw (fun w hw y a hy => (hbelow w (hfW w hw) y a hy).1)
      hcap (fun _ => hob), hpm', hgb ▸ hpl, hgv.2.2.1.trans hche,
    fun p hp => Nat.lt_of_lt_of_le (hcid p (hgv.2.2.1 ▸ hp)) hcm.nextId,
    hBf, hbf, hgb ▸ hwf', hfch, hpre, ?_, hwg', hfg, hcg', hk', hrst', hrm'.trans hrm,
    hrf'.trans hrf, by rw [hcfe, hcf, hrf'], fun j r2 h1 h2 => hoth' j r2 h1 (by simp) h2,
    hpk2, hf0id', hcq', hcl0, hQu, hQk, hnm, hflt, hnT, hcs.owner hk hk' hkow⟩, hcm⟩, hOS⟩
  rw [hcfe]
  refine List.pairwise_cons.mpr ⟨?_, (List.pairwise_cons.mp hd).2⟩
  intro w hw l₁ l₂ a h₁ h₂
  rcases hnew.own h₁ with ⟨l', hl'⟩ | hge
  · exact hdis w hw l' l₂ a hl' h₂
  · exact absurd (hWlt w hw l₂ a h₂) (Nat.not_lt.mpr hge)

/-- Each cell of a state under `FreshCall` is an address of the heap. -/
theorem freshCall_lt {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} (hs : FreshCall env tys B ann s)
    (hO : Others s) : ∀ a, IsCell s a → a < s.heap.size := by
  obtain ⟨c, cbd, f, ws, bd, k, r, f0, Q, i, cl, o, g, fs, vk, hfr, hws, hBc, hcb, hatc, hcch,
    hcow, hcvw, hcpm, hpl, hche, hcid, hBf, hbf, hwf, hfch, hpre, hd, hwg, hfg, hcg, hk, hrst,
    hrm, hrf, hcf, hoth, hpk, hf0id, hcF, hcl0, hQu, hQk, hnm, hflt, hnT, hkow⟩ := hs
  subst hws
  obtain ⟨-, -, ⟨blk, c0, i0, hblk, hc0, hi0, hcl, hle, hinv⟩, -⟩ := id hatc
  have hgL := chain_lt (.code g :: fs) f.body (he := g.henv) ⟨hwg, rfl, hcg⟩
  have hC : ∀ w ∈ contFrames s, ∀ (l : LocalId) (a : Addr), w.cellOf l = some a →
      a < s.heap.size := by
    intro w hw l a ha
    rw [hcf, hrf] at hw
    rcases List.mem_cons.mp hw with rfl | hw
    · obtain ⟨-, -, _, _, _, -, hinv0⟩ := parkedT_inv (X := False) (.inl ⟨hpk, hf0id⟩)
      exact addr_lt hinv0 ((cellOf_code _ l a).mp ha)
    · refine hcF.lt w ?_ l a ha
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw ⊢
      rcases hw with hw | hw
      · exact .inl hw
      · exact .inr (.inl hw)
  rintro a (⟨w, hw, l, ha⟩ | ⟨w, hw, l, ha⟩)
  · rw [hfr] at hw
    simp only [List.mem_cons] at hw
    rcases hw with rfl | rfl | rfl | hw
    · exact addr_lt hinv ((cellOf_code _ l a).mp ha)
    · obtain ⟨-, -, _, _, _, -, -, hinv0⟩ := hwf.dropT
      exact addr_lt hinv0 ((cellOf_code f l a).mp ha)
    · simp [SFrame.cellOf] at ha
    · exact hgL w (List.mem_cons.mpr hw) l a ha
  · rcases List.mem_append.mp hw with hw | hw
    · exact hC w hw l a ha
    · exact (hO w hw l a ha).1

/-- A statement of the callee under `FreshCall` keeps `FreshCall` (U5g.2). -/
theorem stack_freshCall_stmt (env : Env) (tys : Tys) (B : BodyId → Prop)
    (ann : BodyId → CellAnn × CellAnn) (hP : ProgFrag env tys B ann) (s : State)
    (hs : FreshCall env tys B ann s) (hO : Others s)
    (hk0 : ∀ c ws, s.frames = .code c :: ws → ∀ bd blk, env.prog.bodies[c.body]? = some bd →
      bd.blocks[c.block]? = some blk → c.stmt < blk.stmts.size) :
    Safe (step env) s fun _ s' => (FreshCall env tys B ann s' ∧ Calm s s') ∧ OthersStep s s' := by
  have hs0 := hs
  have hlt0 := freshCall_lt hs hO
  obtain ⟨c, cbd, f, ws, bd, k, r, f0, Q, i, cl, o, g, fs, vk, hfr, hws, hBc, hcb, hatc, hcch,
    hcow, hcvw, hcpm, hpl, hche, hcid, hBf, hbf, hwf, hfch, hpre, hd, hwg, hfg, hcg, hk, hrst,
    hrm, hrf, hcf, hoth, hpk, hf0id, hcF, hcl0, hQu, hQk, hnm, hflt, hnT, hkow⟩ := hs
  obtain ⟨-, -, ⟨blk, c0, i0, hblk, hc0, hi0, hcl, hle, hinv⟩, -⟩ := id hatc
  have hlt0' := hk0 c _ hfr cbd blk hcb hblk
  have hstep := stmt_at (O := fun b => ∃ a : Addr, IsCellS s a ∧ b ∈ bufsAt s.heap a) env tys cbd
    _ _ s c (frag_unique hP c.body cbd hBc hcb).1 hatc hcvw.vals
    ⟨fun l caps hl j hj k b ps hek hrf hb' => by
      rw [hfr]; exact hcvw.refs l caps hl j hj k b ps hek hrf hb',
      fun b hb x hx => ForkHeld.ne_run hO (by rw [hfr]; exact List.mem_append_left _ (List.mem_cons_self ..))
        ((cellOf_code c x b).mpr hx) hb rfl⟩
    (fun l a h _ hb => ⟨a, (.inl ⟨_, by rw [hfr]; exact List.mem_cons_self .., l,
      (cellOf_code c l a).mpr h⟩), hb⟩)
    (hP.clo c.body cbd hBc hcb c.block) hlt0 (fun blk' h' => by
      rw [hblk] at h'; cases h'; exact hlt0')
  refine safe_mono _ s _ _ hstep ?_
  rintro _ s' ⟨⟨g', hat', hnew, hgb, hgc, hgv, hgbl, hgst⟩, hft⟩
  have hpm' : PreMove tys cbd s' g' := by
    rcases entry_lite hP hBc hcb hblk hle (fun h => absurd h (Nat.ne_of_lt hlt0')) with h | h
    · exact .inl (by rw [hgbl]; exact h)
    · exact .inr (entryLoose_noVec h)
  have h := freshCall_post env tys B ann s hs0 hO s' fun c1 ws1 cbd1 hfr1 hcb1 => by
    rw [hfr] at hfr1
    have e1 := List.cons.inj hfr1
    injection e1.1 with e3
    subst e3
    rw [hcb] at hcb1; cases hcb1
    exact ⟨⟨g', hat', hnew, hgb, hgc, hgv, hpm'⟩, hft.p⟩
  exact ⟨⟨h.1.1, hft.2.2.2.1⟩, h.2⟩

/-- A `Goto`, a `Switch` or an `Unreachable` of the callee under `FreshCall` keeps
`FreshCall`, and the flow stays (U5g.2). -/
theorem stack_freshCall_jump (env : Env) (tys : Tys) (B : BodyId → Prop)
    (ann : BodyId → CellAnn × CellAnn) (hP : ProgFrag env tys B ann) (s : State)
    (hs : FreshCall env tys B ann s) (hO : Others s)
    (hnr : ∀ c ws, s.frames = .code c :: ws → ∃ bd blk, env.prog.bodies[c.body]? = some bd ∧
      bd.blocks[c.block]? = some blk ∧ c.stmt = blk.stmts.size ∧ blk.term.kind ≠ .Return) :
    Safe (step env) s fun _ s' =>
      ((FreshCall env tys B ann s' ∧ CalmP s s') ∧ OthersStep s s') ∧ s'.flow = s.flow := by
  have hs0 := hs
  obtain ⟨c, cbd, f, ws, bd, k, r, f0, Q, i, cl, o, g, fs, vk, hfr, hws, hBc, hcb, hatc, hcch,
    hcow, hcvw, hcpm, hpl, hche, hcid, hBf, hbf, hwf, hfch, hpre, hd, hwg, hfg, hcg, hk, hrst,
    hrm, hrf, hcf, hoth, hpk, hf0id, hcF, hcl0, hQu, hQk, hnm, hflt, hnT, hkow⟩ := hs
  obtain ⟨cbd', blk, hcb', hblk, hend, hnR⟩ := hnr c _ hfr
  rw [hcb] at hcb'; cases hcb'
  obtain ⟨-, -, ⟨blk', c0, i0, hblk', hc0, hi0, hcl, hle, hinv⟩, -⟩ := id hatc
  rw [hblk] at hblk'; cases hblk'
  have hfrag := (frag_unique hP c.body cbd hBc hcb).1
  rcases hpl cbd hcb c.block blk hblk hcl with ⟨n, hkd, hlt⟩ | ⟨on, arms, d, hkd, hlt, harm⟩ |
    hkd | hkd
  rotate_left 2
  · exact absurd hkd hnR
  · refine (safe_congr _ _ s _ (run_step_code env s c _ cbd blk hfr hcb hblk)).mpr ?_
    simp only [show ¬ c.stmt < blk.stmts.size by omega, ↓reduceDIte, hkd]
    exact safe_fault _ _ _
  all_goals
    have hj : IsJump blk.term.kind := by
      first | exact .inl ⟨_, hkd⟩ | exact .inr ⟨_, _, _, hkd⟩
    have hfw : ∀ m ∈ blk.term.kind.normalSuccs, c.block < m := by
      intro m hm
      rw [hkd] at hm
      simp only [TermKind.normalSuccs, List.mem_singleton, List.mem_append, List.mem_map] at hm
      first
        | (subst hm; exact hlt)
        | (rcases hm with ⟨q, hq, rfl⟩ | rfl
           · exact harm q hq
           · exact hlt)
    refine safe_mono _ s _ _ (jump_at (O := fun b => ∃ a : Addr, IsCellS s a ∧ b ∈ bufsAt s.heap a)
      env tys cbd _ _ s c hfrag hatc blk hblk hend hj hfw) ?_
    rintro _ s' ⟨⟨⟨g', hat', hnew, hgb, hgc, hgv, hgs⟩, hft⟩, hfl⟩
    have hpm' : PreMove tys cbd s' g' := by
      rcases hgv.2.2.2.1 with ⟨h', -⟩ | ⟨blk2, hblk2, hs2, -⟩
      · exact absurd (h' ▸ hfw _ hgs) (Nat.lt_irrefl _)
      · exact .inl fun he => hfrag.entry _ _ hblk2 (he ▸ hs2)
    have h := freshCall_post env tys B ann s hs0 hO s' fun c1 ws1 cbd1 hfr1 hcb1 => by
      rw [hfr] at hfr1
      have e1 := List.cons.inj hfr1
      injection e1.1 with e3
      subst e3
      rw [hcb] at hcb1; cases hcb1
      exact ⟨⟨g', hat', hnew, hgb, hgc, hgv, hpm'⟩, hft⟩
    exact ⟨h, hfl⟩

/-- A call of a plain body by the clause frame under `FreshInv`, at a block before the
`resume`, gives `FreshCall` (U5g.2): the callee frame is on top at its entry, and the
clause frame waits with the facts of the fresh record below it. -/
theorem fresh_call_entry (env : Env) (tys : Tys) (B : BodyId → Prop)
    (ann : BodyId → CellAnn × CellAnn) (hP : ProgFrag env tys B ann) (s : State)
    (hs : FreshInv env tys B ann s) (hO : Others s)
    (hcall : ∀ f ws, s.frames = .code f :: ws → ∃ (bd : Body) (blk : Block) (fn : FnId)
      (ty : Array TyId) (args : Array Operand) (dest : Place) (caps : CapArgs) (nn : BlockId)
      (u : Option BlockId) (d : FnDecl) (cbi : BodyId),
      env.prog.bodies[f.body]? = some bd ∧ bd.blocks[f.block]? = some blk ∧
      f.stmt = blk.stmts.size ∧ blk.term.kind = .Call (.Fn fn ty) args dest caps (some nn) u ∧
      env.prog.fns[fn]? = some d ∧ d.body = some cbi ∧ PlainB env cbi ∧ f.block < nn ∧
      tskOf tys bd dest.local = false ∧ ¬ HasMulti env ∧ ¬ RetAbort env tys B (ann f.body).2 bd ∧
      ∀ P vk, P f.block → PreRes env tys bd (ann f.body).2 vk P → P nn) :
    Safe (step env) s fun _ s' => (FreshCall env tys B ann s' ∧ Calm s s') ∧ OthersStep s s' := by
  obtain ⟨f, ws, bd, k, r, f0, Q, i, cl, o, g, fs, vk, N, ids, n0, hfr, hws, hB, hb, hat, hch,
    hvw, hpm, hid, hfo, hd, hra, hwg, hhe, hcg, hk, hrst, hrm, hrf, hcf, hoth, hpk, hcq, hcl0,
    hQu, hkc, hmr, hW, hnk, hki, hnb, hkow⟩ := hs
  obtain ⟨bd', blk, fn, ty, args, dest, caps, nn, u, d0, cbi, hb', hblk, hend, hkd, hd0, hdb0,
    hpl, hflt, htd, hnm, hnra, hPn⟩ := hcall f ws hfr
  rw [hb] at hb'; cases hb'
  have htys := hat.tyEq
  have hat1 := hat
  obtain ⟨-, -, ⟨blk', c0, i0, hblk', hc0, hi0, hcl, -, hinv⟩, -⟩ := hat
  rw [hblk] at hblk'; cases hblk'
  -- No nested record: the clause body of a nested record calls no body before its `resume`.
  have hN : N = [] := by
    by_cases hNe : N = []
    · exact hNe
    · obtain ⟨-, ⟨-, -, -, hpre⟩, hfp, -, -⟩ := hnb hNe
      have h := (hpre f.block blk hfp hblk).2 fun ko arg dest' n' u' e => by rw [hkd] at e; cases e
      rw [hkd] at h
      exact h.2.elim
  subst hN
  have hids : ids = [] := hW.nil
  subst hids
  have hrm0 : r.multi = false := hrm.resolve_right fun h => hnm h.1
  obtain ⟨P, hPb, hPre⟩ := hra.resolve_right hnra
  obtain ⟨hpk0, hf0id⟩ := hpk.resolve_right fun h => hnra h.2
  have hcf0 : contFrames s = r.frames := by rw [hcf]; rfl
  -- The cells of the frames below the clause frame and of the parked frames.
  have hWlt : ∀ w ∈ ws ++ contFrames s, ∀ (l : LocalId) (a : Addr), w.cellOf l = some a →
      a < s.heap.size := by
    intro w hw l a ha
    rw [hws, hcf0, hrf] at hw
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with (rfl | rfl | hw) | (rfl | hw | rfl)
    · simp [SFrame.cellOf] at ha
    · exact chain_lt (.code g :: fs) f.body (he := g.henv) ⟨hwg, rfl, hcg⟩ _
        (List.mem_cons_self ..) l a ha
    · exact chain_lt (.code g :: fs) f.body (he := g.henv) ⟨hwg, rfl, hcg⟩ w
        (List.mem_cons_of_mem _ hw) l a ha
    · obtain ⟨-, -, _, _, _, -, hinv0⟩ := parkedT_inv (X := False) (.inl ⟨hpk0, hf0id⟩)
      exact addr_lt hinv0 ((cellOf_code _ l a).mp ha)
    · exact hcq.lt w (List.mem_append_left _ hw) l a ha
    · exact hcq.lt _ (List.mem_append_right _ (List.mem_cons_self ..)) l a ha
  have hlt0 : ∀ a, IsCell s a → a < s.heap.size := by
    rintro a (⟨w, hw, x, hx⟩ | ⟨w, hw, x, hx⟩)
    · rw [hfr] at hw
      rcases List.mem_cons.mp hw with rfl | hw'
      · exact addr_lt hinv ((cellOf_code f x a).mp hx)
      · exact hWlt w (List.mem_append_left _ hw') x a hx
    · rcases List.mem_append.mp hw with hw | hw
      · exact hWlt w (List.mem_append_right _ hw) x a hx
      · exact (hO w hw x a hx).1
  have hdis : ∀ w ∈ ws ++ contFrames s, Disj (.code f) w := fun w hw =>
    (List.pairwise_cons.mp hd).1 w ((fresh_rest_mem hws w).mp hw)
  have hcell : ∀ w ∈ ws ++ contFrames s, ∀ (l : LocalId) (a : Addr), w.cellOf l = some a →
      IsCell s a := by
    intro w hw l a ha
    rcases List.mem_append.mp hw with hw | hw
    · exact .inl ⟨w, by rw [hfr]; exact List.mem_cons_of_mem _ hw, l, ha⟩
    · exact .inr ⟨w, park_of_cont hw, l, ha⟩
  -- The call is a call of a body of the fragment.
  obtain ⟨d, cbj, cb, nn', hnn, hproj, hd', hdb, hBc, he, hty, hro, hz⟩ | hnat | htc :=
    hP.call f.body bd hB hb f.block blk c0 i0 hblk hc0 hi0 fn ty args dest caps (some nn) u hkd
  rotate_left
  · obtain ⟨d1, hd1, hb1⟩ := hnat.noBody
    rw [hd0] at hd1; cases hd1; rw [hdb0] at hb1; cases hb1
  · exfalso
    rcases htc with ⟨d1, -, -, -, -, -, -, -, -, hd1, hb1, -⟩ |
      ⟨d1, -, -, -, -, -, -, -, -, hd1, hb1, -⟩ | ⟨⟨d1, -, -, -, -, hd1, hb1, -⟩, -⟩ <;>
      (rw [hd0] at hd1; cases hd1; rw [hdb0] at hb1; cases hb1)
  cases hnn
  have e1 : d0 = d := Option.some.inj (hd0.symm.trans hd'); subst e1
  have e2 : cbi = cbj := Option.some.inj (hdb0.symm.trans hdb); subst e2
  obtain ⟨l, pj⟩ := dest
  simp only at hproj
  subst hproj
  have hat0 : At env tys bd (ann f.body).1 (ann f.body).2 s f :=
    ⟨hb, (frag_unique hP f.body bd hB hb).2, ⟨blk, c0, i0, hblk, hc0, hi0, hcl, by omega, hinv⟩,
      htys, (noGuard_term hblk hend).guard _ _⟩
  -- The arguments: of the fragment, or the move of a `Vec` field at the entry (M7 part 5).
  obtain ⟨O0, hO1, hO2, hOT, hrd⟩ : ∃ O0 : Addr → Prop, (∀ a, IsCell s a → ¬ O0 a) ∧
      (∀ a, O0 a → s.capture.getD a false = false) ∧ (∀ b, TaskBuf s b → ¬ O0 b) ∧
      Safe (args.toList.mapM readOperand) s fun vs s1 =>
        FrameInv tys bd s1 f (c0.run (stmtsOps bd blk blk.stmts.size))
          ((i0.run (stmtsInit blk blk.stmts.size)).run (args.toList.flatMap Operand.initOps)) ∧
        Foot f O0 s s1 ∧ (parsOf cb).length = vs.length ∧
        (∀ x ∈ (parsOf cb).zip vs, ArgV tys cb s1 f.henv x.1 x.2) ∧ Loose s1 vs := by
    have hinv' := hinv
    rw [hend] at hinv'
    rcases hty with hty | ⟨hent, x, j, e, rest, l0, ls, hargs, hpars, hxe, hxi, hje, hl0, hty⟩
    · exact ⟨fun _ => False, fun _ _ h => h, fun _ h => h.elim, fun _ _ h => h,
        safe_mono _ s _ _ (mapM_read (O := fun _ => False) _ _ _ _ s [] hinv'
          (hvw.envArg fun _ _ _ _ h => h) hty (loose_nil s))
          fun vs s1 h => ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2.1, by simpa using h.2.2.2.2.2.1⟩⟩
    · obtain ⟨caps', hcaps⟩ := Option.ne_none_iff_exists'.mp (hvw.vals.has x hxe)
      obtain ⟨hcsz, -⟩ := hvw.vals.vals x caps' hcaps
      have hj : j < caps'.size := by rw [hcsz]; exact envFieldB_lt hje
      have hL : VecLoose s e caps'[j] := by
        rcases hpm with h | h
        · exact absurd hent h
        · exact h x caps' hcaps j hj e hje
      obtain ⟨b0, -, hnc, hcp, hnb, -⟩ := id hL
      refine ⟨(· = caps'[j]), fun a ha e => hnc (e ▸ ha), fun a e => e ▸ hcp,
        fun b ⟨w, hw, l, c, hc, hb⟩ e => hnb c (isCell_task hw hc) (e ▸ hb), ?_⟩
      rw [hargs, hpars]
      exact safe_mono _ s _ _ (entryArgs_read hinv' x caps' j e hcaps hj hL hxi rest l0 ls hl0 hty
        (hvw.envArg fun a v hv hfl ha => by
          obtain ⟨b1, hb1, -⟩ := id hL
          rw [ha, hb1] at hv; cases hv; cases hfl))
        fun vs s1 h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩
  refine safe_mono _ s _ _ (call_step (O := O0) env tys bd _ _ s f hat0 blk c0 i0 hblk hc0 hi0 hend fn ty
    args ⟨l, #[]⟩ caps nn u hkd d0 cbi cb hd0 hdb0 he hrd hlt0) ?_
  rintro _ s' ⟨vs, s1, fs1, hfs, hfr1, hinv1, hft, hs', hG, hfr', hsz, hold, hnew⟩
  rw [hfr] at hfs; cases hfs
  have _hcm : Calm s s' := Calm.trans (hs' ▸ calm_callState _ _ _ _ _ _ _ _) hft.2.2.2.1
  have hcs : ContsSame s s' := _hcm.conts
  have hcfe : contFrames s' = contFrames s := hcs.frames
  have hs1 : s.heap.size ≤ s1.heap.size := hft.1
  have hks : s'.kept.size ≤ s'.heap.size := hG.ksz
  have hfl : ∀ (l' : LocalId) (a : Addr), f.cells[l']? = some (some a) → a < s1.heap.size :=
    fun l' a ha => addr_lt hinv1 ha
  -- A cell of a frame below or of a parked frame keeps its value or its shape.
  have hbelow : ∀ w ∈ ws ++ contFrames s, ∀ (l' : LocalId) (a : Addr), w.cellOf l' = some a →
      Keeps s s' a ∧ s'.kept.getD a false = s.kept.getD a false := by
    intro w hw l' a ha
    have hal := hWlt w hw l' a ha
    have hnf : ∀ j : LocalId, j ∉ f.lent → f.cells[j]? ≠ some (some a) :=
      fun j hnj hj => hdis w hw j l' a (ownCell_code hnj hj) ha
    obtain ⟨hk1, hk2, -⟩ := hft.2.1 a hal hnf (hO1 a (hcell w hw l' a ha))
    obtain ⟨hk3, hk4, -⟩ := hold a (Nat.lt_of_lt_of_le hal hs1)
    exact ⟨keeps_trans hk1 (keeps_of_eq hk3), hk4.trans hk2⟩
  -- A capture cell keeps its value and its flag.
  have hcapk : ∀ a : Addr, s.capture.getD a false = true →
      Keeps s s' a ∧ s'.capture.getD a false = true := by
    intro a hca
    obtain ⟨hk1, hc1⟩ := foot_capture hinv.own hfr hO2 hft a hca
    obtain ⟨hk3, -, hk5⟩ := hold a (Nat.lt_of_lt_of_le (lt_of_capture hinv.own hca) hs1)
    exact ⟨keeps_trans hk1 (keeps_of_eq hk3), hk5.trans hc1⟩
  generalize hGdef : entryFrame cbi cb f.henv
    (argCells cb vs (withTop s1 { f with pending := some ⟨⟨l, #[]⟩, some nn⟩ })) = G at hG hfr' hnew
  have hGb : G.body = cbi := by rw [← hGdef]; rfl
  have hOS : OthersStep s s' := by
    refine ⟨othersKept_of_foot hfr hO hO1 hft (fun a h _ => ⟨(hold a h).1, (hold a h).2.1⟩)
      (by rw [hs']; exact lins_callState _ _ _ _ _ _ _ _ _) hinv.own hOT (fun b h _ => (hold b h).1), ?_, bgKeep_of_calm hcapk _hcm,
      markFrom_push hfr hfr' _hcm.conts.frames _hcm.expired⟩
    intro w hw l' a ha
    rw [hfr', _hcm.conts.frames] at hw
    rcases List.mem_append.mp hw with hw | hw
    · rcases List.mem_cons.mp hw with rfl | hw
      · exact .inr (Nat.le_trans hs1 (hnew l' a ((cellOf_code G l' a).mp ha)))
      rcases List.mem_cons.mp hw with rfl | hw
      · exact .inl ⟨.code f, by rw [hfr]; exact List.mem_append_left _ (List.mem_cons_self ..), l',
          (cellOf_code f l' a).mpr ((cellOf_code _ l' a).mp ha)⟩
      · exact .inl ⟨w, by rw [hfr]; exact List.mem_append_left _ (List.mem_cons_of_mem _ hw), l',
          ha⟩
    · exact .inl ⟨w, List.mem_append_right _ hw, l', ha⟩
  have hob : OthersHoldB s s' := othersHoldB_of_view hinv.own hOS.1 _hcm.1
  have hlk : ∀ w ∈ ws ++ contFrames s, ∀ (l' : LocalId) (a : Addr), w.cellOf l' = some a →
      LinKeepAt s s' a := fun w hw l' a ha =>
    linKeep_below hfr hft.2.2.2.2 (by rw [hs']; exact lins_callState _ _ _ _ _ _ _ _ _) hw ha
      (hWlt w hw l' a ha) (fun j hnj hj => hdis w hw j l' a (ownCell_code hnj hj) ha)
      (hO1 a (hcell w hw l' a ha))
  have hsubW : ∀ w ∈ ws ++ contFrames s, w ∈ s'.frames ∨ w ∈ contFrames s' := by
    intro w hw
    rcases List.mem_append.mp hw with hw | hw
    · exact .inl (by rw [hfr']; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw))
    · exact .inr (by rw [hcfe]; exact hw)
  have hLW : ∀ w ∈ SFrame.code f0 :: (Q ++ .handle i cl o :: .code g :: fs), w ∈ ws ++ contFrames s :=
    fresh_mem hws (hcf0.trans hrf)
  obtain ⟨hwg', hcg', ⟨r', hk', hrst', hrm', hrf'⟩, hoth', hpk', hcq'⟩ :=
    fresh_below (ids := []) (X := False) (hob := hob) hwg hcg hk hrst
      (fun j r2 h1 h3 h2 => hoth j r2 h1 h3 h2) (.inl ⟨hpk0, hf0id⟩) hcq
      (fun w hw => hbelow w (hLW w hw)) hcapk hks hG.own (fun w hw => hsubW w (hLW w hw))
      (fun w hw => hlk w (hLW w hw)) hcs _hcm.nextId _hcm.scopesLe (.inl _hcm.rootOf)
  obtain ⟨hpk2, hf0id'⟩ := hpk'.resolve_right (fun h => h.2)
  have hws0 := hws
  subst hws0
  -- The clause frame waits for the callee; it has no fact about its continuation cell.
  have hwf : WaitsN env tys B ann s' { f with pending := some ⟨⟨l, #[]⟩, some nn⟩ }
      (.clause k :: .code g :: fs) G.body := by
    refine ⟨fun bd' hb' => ?_, hB, hfo,
      edge_of hb hblk (hkd ▸ .inl ⟨_, _, _, _, _, _, _, _, rfl, hd0,
        .inl (hGb ▸ hdb0)⟩),
        hP.erefWL hB hb hblk hc0 hi0 hcl (by rw [hkd]; rfl) (by
          rw [hkd]
          refine itemTerm_fn fun t px hargs => ?_
          rcases hty with hty | ⟨-, x, j, e, rest, l0, ls, hargs', -⟩
          · rw [hargs] at hty; exact .inr hty.noSref1
          · rw [hargs] at hargs'; cases hargs'; exact .inl rfl), bd, blk, c0, i0, args, l, nn, cb, hb,
      hblk, hc0, hi0, hcl, hend, .inl ⟨.Fn fn ty, caps, u, hkd, .inl ⟨fn, ty, rfl,
        fun d' hd'' hnb => by rw [hd0] at hd''; cases hd''; rw [hdb0] at hnb; cases hnb⟩,
        fun fn' ty' d' bb e hd'' hbb => by
          cases e; rw [hd0] at hd''; cases hd''; rw [hdb0] at hbb; cases hbb; exact hGb⟩, rfl, hch,
      hGb ▸ he.body, hro, ?_⟩
    · rw [hb] at hb'; cases hb'
      exact views_keep hvw rfl (fun l' a h => .inl ⟨l', h⟩)
        (fun w hw y a hy => (hbelow w (List.mem_append_left _ hw) y a hy).1)
        hcapk fun _ => hob
    · have hsc1 : ScopesKeep s1 s' := by
        rw [hs']; first
          | exact (calm_callState _ _ _ _ _ _ _ _ _).scopesLe
          | exact (calm_callState _ _ _ _ _ _ _ _).scopesLe
      have hkm1 : KMineUp s1 s' := by
        rw [hs']; first
          | exact (calm_callState _ _ _ _ _ _ _ _ _).conts.kmine
          | exact (calm_callState _ _ _ _ _ _ _ _).conts.kmine
      have h1 := inv_keep (s' := { s' with frames := .code f :: .clause k :: .code g :: fs })
        (hsc := hsc1) (hkm := hkm1) hinv1 ⟨_, rfl⟩
        (fun l' a ha => ⟨keeps_of_eq (hold a (hfl l' a ha)).1, (hold a (hfl l' a ha)).2.1⟩) hks
        (by rw [hfr1])
        (fun w hw l' b hb => keeps_of_eq (hold b (Nat.lt_of_lt_of_le
          (hWlt w (List.mem_append_left _ (by rw [hfr1] at hw; exact hw)) l' b hb) hs1)).1)
        (own_sub hG.own rfl rfl rfl fun a ⟨w, hw, l', hl⟩ => by
          rcases List.mem_cons.mp hw with rfl | hw
          · exact ⟨.code { f with pending := some ⟨⟨l, #[]⟩, some nn⟩ },
              by rw [hfr']; exact List.mem_cons_of_mem _ (List.mem_cons_self ..), l', hl⟩
          · exact ⟨w, by rw [hfr']; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw),
              l', hl⟩)
        (fun a hc => ⟨keeps_of_eq (hold a (lt_of_capture hinv1.own hc)).1, by
          show s'.capture.getD a false = true
          rw [(hold a (lt_of_capture hinv1.own hc)).2.2]; exact hc⟩)
        (fun _ _ _ => linKeepAt_of_eq (by show s'.lins = s1.lins; rw [hs']; exact lins_callState _ _ _ _ _ _ _ _ _))
        (by show s1.conts.size ≤ s'.conts.size; rw [hs']; exact Nat.le_of_eq (calm_callState _ _ _ _ _ _ _ _ _).conts.size.symm)
        (hbs := fun _ a y ha hy => (hold y (hinv1.own.out a y ha hy).2.1).1)
        (hot := fun _ b hb => ⟨by
          show ForkHeld s' b
          rw [hs']
          first
            | exact (calm_callState _ _ _ _ _ _ _ _ _).forkHeld b hb
            | exact (calm_callState _ _ _ _ _ _ _ _).forkHeld b hb,
          fun hlt => keeps_of_eq (hold b hlt).1⟩)
      exact inv_move h1 ⟨_, rfl⟩ rfl rfl rfl rfl rfl rfl rfl
  refine ⟨⟨⟨G, cb, { f with pending := some ⟨⟨l, #[]⟩, some nn⟩ }, _, bd, k, r', f0, Q, i, cl, o,
    g, fs, vk, hfr', rfl, hGb ▸ hBc, hGb ▸ he.body, ?_, by rw [← hGdef]; rfl,
    by rw [← hGdef]; rfl, ?_,
    .inr (fun l c hl j hj e he' => by
      rw [← hGdef] at hl
      have hc := envViews_caps _ _ _ _ hl
      subst hc
      exact absurd hj (by simp)), hGb ▸ hpl, by rw [← hGdef]; rfl,
    by rw [← hGdef]; exact fun p hp => Nat.lt_of_lt_of_le (hid p hp) _hcm.nextId,
    hB, hb, hwf, hch, ⟨P, by simpa [pendNext] using hPn P vk hPb hPre, hPre⟩, ?_, hwg', hhe,
    hcg', hk', hrst', hrm'.trans hrm0, hrf'.trans hrf, by rw [hcfe, hcf0, hrf'],
    fun j r2 h1 h2 => hoth' j r2 h1 (by simp) h2, hpk2, hf0id', hcq', hcl0, hQu, hnk,
    hnm, by simpa [pendNext] using hflt, fun l' n' hp => by
      simp only [Option.some.injEq] at hp
      injection hp with h1 h2
      injection h1 with h3
      subst h3; exact htd, hcs.owner hk hk' hkow.1⟩, _hcm⟩, hOS⟩
  · have hfc := (frag_unique hP cbi cb hBc he.body).1
    exact at_entry env tys cb _ _ s' G (hGb ▸ he.body) (hGb ▸ he.reg) htys (hGb ▸ hfc)
      (by rw [← hGdef]; rfl) (by rw [← hGdef]; rfl) he.entry
      (hGb ▸ fun t ht => hP.envFree cbi cb hBc he.body _ t (.inl ht))
      (hGb ▸ fun t ht => hP.envFree cbi cb hBc he.body _ t (.inr ht)) he.noUp hG
  · rw [← hGdef]
    exact views_entry (by simp [hz]) (fun j hj => absurd hj (by simp))
      (fun a ha => by simp at ha) (fun j hj => absurd hj (by simp))
  · -- The frames are disjoint: the callee has new cells.
    rw [hcfe]
    have hd1 := List.pairwise_cons.mp hd
    refine List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨fun w hw =>
      (disj_code_congr rfl rfl).1 (hd1.1 w hw), hd1.2⟩⟩
    intro w hw l₁ l₂ a h₁ h₂
    have hge := hnew l₁ a ((cellOf_code G l₁ a).mp (ownCell_cellOf h₁))
    rcases List.mem_cons.mp hw with rfl | hw
    · exact absurd (hfl l₂ a ((cellOf_code _ l₂ a).mp h₂)) (Nat.not_lt.mpr hge)
    · exact absurd (Nat.lt_of_lt_of_le (hWlt w ((fresh_rest_mem rfl w).mpr hw) l₂ a h₂) hs1)
        (Nat.not_lt.mpr hge)

/-- The callee under `FreshCall` at the end of its block is at a `Return` or at another
terminator (U5g.2). -/
theorem freshCall_term {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} (hs : FreshCall env tys B ann s)
    (hk0 : ¬ ∀ c ws, s.frames = .code c :: ws → ∀ bd blk, env.prog.bodies[c.body]? = some bd →
      bd.blocks[c.block]? = some blk → c.stmt < blk.stmts.size) :
    (∀ c ws, s.frames = .code c :: ws → ∃ bd blk, env.prog.bodies[c.body]? = some bd ∧
      bd.blocks[c.block]? = some blk ∧ c.stmt = blk.stmts.size ∧ blk.term.kind = .Return) ∨
    (∀ c ws, s.frames = .code c :: ws → ∃ bd blk, env.prog.bodies[c.body]? = some bd ∧
      bd.blocks[c.block]? = some blk ∧ c.stmt = blk.stmts.size ∧ blk.term.kind ≠ .Return) := by
  obtain ⟨c, cbd, f, ws, -, -, -, -, -, -, -, -, -, -, -, hfr, -, -, hcb, hatc, -⟩ := hs
  obtain ⟨-, -, ⟨blk, c0, i0, hblk, -, -, -, hle, -⟩, -⟩ := id hatc
  have huniq : ∀ c' ws', s.frames = .code c' :: ws' → ∀ bd' blk',
      env.prog.bodies[c'.body]? = some bd' → bd'.blocks[c'.block]? = some blk' →
      c' = c ∧ bd' = cbd ∧ blk' = blk := by
    intro c' ws' hfr' bd' blk' hb' hblk'
    rw [hfr] at hfr'
    have e1 := List.cons.inj hfr'
    injection e1.1 with e3
    subst e3
    rw [hcb] at hb'; cases hb'
    rw [hblk] at hblk'; cases hblk'
    exact ⟨rfl, rfl, rfl⟩
  have hst : c.stmt = blk.stmts.size := Nat.le_antisymm hle (Nat.not_lt.mp fun hlt =>
    hk0 fun c' ws' hfr' bd' blk' hb' hblk' => by
      obtain ⟨rfl, rfl, rfl⟩ := huniq c' ws' hfr' bd' blk' hb' hblk'
      exact hlt)
  by_cases hR : blk.term.kind = .Return
  · refine .inl fun c' ws' hfr' => ?_
    rw [hfr] at hfr'
    have e1 := List.cons.inj hfr'
    injection e1.1 with e3
    subst e3
    exact ⟨cbd, blk, hcb, hblk, hst, hR⟩
  · refine .inr fun c' ws' hfr' => ?_
    rw [hfr] at hfr'
    have e1 := List.cons.inj hfr'
    injection e1.1 with e3
    subst e3
    exact ⟨cbd, blk, hcb, hblk, hst, hR⟩

/-- A state under `FreshCall` has the ownership invariant, and the `kept` table has no
more entries than the heap. -/
theorem freshCall_own {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} (h : FreshCall env tys B ann s) :
    OwnInv s ∧ s.kept.size ≤ s.heap.size := by
  obtain ⟨c, cbd, f, ws, -, -, -, -, -, -, -, -, -, -, -, hfr, -, -, hcb, hatc, -⟩ := h
  obtain ⟨_, _, _, _, _, _, _, _, hinv⟩ := hatc.pos
  exact ⟨hinv.own, hinv.ksz⟩

/-- The frames of a state under `FreshCall`. -/
theorem freshCall_frames {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} (h : FreshCall env tys B ann s) :
    ∃ (c f : Frame) (k : Nat) (g : Frame) (fs : List SFrame),
      s.frames = .code c :: .code f :: .clause k :: .code g :: fs := by
  obtain ⟨c, -, f, ws, -, k, -, -, -, -, -, -, g, fs, -, hfr, hws, -⟩ := h
  exact ⟨c, f, k, g, fs, by rw [hfr, hws]⟩

/-- The facts of `fresh_call_entry` at a call of an item with a body under `FreshInv`, at
the end of the block of the clause frame (U5g.2). -/
theorem fresh_callFacts {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} (hs : FreshInv env tys B ann s)
    (hk0 : ¬ ∀ f ws, s.frames = .code f :: ws → ∀ bd blk, env.prog.bodies[f.body]? = some bd →
      bd.blocks[f.block]? = some blk → f.stmt < blk.stmts.size)
    (hcu : ∃ f ws bd blk, s.frames = .code f :: ws ∧ env.prog.bodies[f.body]? = some bd ∧
      bd.blocks[f.block]? = some blk ∧ UserCallT env blk.term.kind) :
    ∀ f ws, s.frames = .code f :: ws → ∃ (bd : Body) (blk : Block) (fn : FnId)
      (ty : Array TyId) (args : Array Operand) (dest : Place) (caps : CapArgs) (nn : BlockId)
      (u : Option BlockId) (d : FnDecl) (cbi : BodyId),
      env.prog.bodies[f.body]? = some bd ∧ bd.blocks[f.block]? = some blk ∧
      f.stmt = blk.stmts.size ∧ blk.term.kind = .Call (.Fn fn ty) args dest caps (some nn) u ∧
      env.prog.fns[fn]? = some d ∧ d.body = some cbi ∧ PlainB env cbi ∧ f.block < nn ∧
      tskOf tys bd dest.local = false ∧ ¬ HasMulti env ∧ ¬ RetAbort env tys B (ann f.body).2 bd ∧
      ∀ P vk, P f.block → PreRes env tys bd (ann f.body).2 vk P → P nn := by
  obtain ⟨f, ws, bd, k, r, f0, Q, i, cl, o, g, fs, vk, N, ids, n0, hfr, hws, hB, hb, hat, hch,
    hvw, hpm, hid, hfo, hd, hra, -⟩ := hs
  obtain ⟨f1, ws1, bd1, blk, hfr1, hb1, hblk, hcu⟩ := hcu
  rw [hfr] at hfr1
  have e1 := List.cons.inj hfr1
  injection e1.1 with e3
  subst e3
  have e2 := e1.2; subst e2
  rw [hb] at hb1; cases hb1
  obtain ⟨-, -, ⟨blk', c0, i0, hblk', -, -, hcl, hle, -⟩, -⟩ := id hat
  rw [hblk] at hblk'; cases hblk'
  have hst : f.stmt = blk.stmts.size := Nat.le_antisymm hle (Nat.not_lt.mp fun hlt =>
    hk0 fun f' ws' hf' bd' blk' hb' hblk' => by
      rw [hfr] at hf'
      have e4 := List.cons.inj hf'
      injection e4.1 with e5
      subst e5
      rw [hb] at hb'; cases hb'
      rw [hblk] at hblk'; cases hblk'
      exact hlt)
  obtain ⟨fn, ty, args, dest, caps, nn, u, d, cbi, hk, hd, hdb⟩ := hcu
  have hnra : ¬ RetAbort env tys B (ann f.body).2 bd := fun hab => by
    have hns : ¬ SleepT env blk.term.kind := fun ⟨_, _, _, _, _, _, _, d', e, hd', hdb', _⟩ => by
      rw [hk] at e; cases e; rw [hd] at hd'; cases hd'; rw [hdb] at hdb'; cases hdb'
    rcases hab.1.not_sleep hblk hcl hns with h | ⟨⟨_, _, _, _, _, _, _, _, h, -⟩, -⟩ <;>
      rw [hk] at h <;> cases h
  obtain ⟨P, hPb, hPre⟩ := hra.resolve_right hnra
  obtain ⟨hpl, hlt, -, htd, hnm⟩ := preRes_callFwd hPre hPb hblk hk hd hdb
  intro f' ws' hfr'
  rw [hfr] at hfr'
  have e4 := List.cons.inj hfr'
  injection e4.1 with e5
  subst e5
  exact ⟨bd, blk, fn, ty, args, dest, caps, nn, u, d, cbi, hb, hblk, hst, hk, hd, hdb, hpl, hlt,
    htd, hnm, hnra, fun P' vk' hP' hPre' => (preRes_callFwd hPre' hP' hblk hk hd hdb).2.2.1⟩

end Weft.Safety
