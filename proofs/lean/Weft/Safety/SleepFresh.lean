import Weft.Safety.Sleep

/-!
# A clause that sleeps while its continuation is fresh (U5g.7 part 2)

A clause body can call `sleep` before its `resume` (`SleepPre`). The task then blocks with
a fresh continuation. `FreshTail` holds the facts of `FreshInv` for the clause mark, the
frame of the handler and the parked frames. `SleepF` is the stack of the task while it
sleeps in the clause.
-/

namespace Weft.Safety

open Weft.IR Weft.Sem

/-- The facts of `FreshInv` below the top frame `f` of body `bd` (U5g.7 part 2): the clause
mark of the fresh continuation `k`, the frame `g` of the handler that waits, the frames
below it, and the parked frames of `k`. -/
def FreshTail (env : Env) (tys : Tys) (B : BodyId → Prop) (ann : BodyId → CellAnn × CellAnn)
    (vk : VTy) (bd : Body) (s : State) (f : Frame) (ws : List SFrame) : Prop :=
  ∃ (k : Nat) (r : ContRec) (f0 : Frame) (Q : List SFrame) (i : Nat) (c : List Clause)
    (o : HEnv) (g : Frame) (fs : List SFrame),
    ws = .clause k :: .code g :: fs ∧
    List.Pairwise Disj (.code f :: .clause k :: (contFrames s ++ .code g :: fs)) ∧
    Waits env tys B ann s g fs f.body ∧ f.henv = g.henv ∧
    Chain env tys B ann s g.body g.henv fs ∧
    s.conts[k]? = some r ∧ r.st = .fresh ∧
    (r.multi = false ∨ FreshMulti env tys ann f.body vk r.frames) ∧
    r.frames = .code f0 :: (Q ++ [.handle i c o]) ∧ contFrames s = r.frames ∧
    (∀ (j : Nat) (r' : ContRec), j ≠ k → s.conts[j]? = some r' →
      (r'.st ≠ .fresh ∨ r'.owner = s.cur) → Settled r') ∧
    ((Parked env tys B ann s f0 (Q ++ .handle i c o :: .code g :: fs) vk ∧
        ∀ p ∈ f0.henv, p.2 < s.nextId) ∨
      (DropT env tys B s f0 (Q ++ .handle i c o :: .code g :: fs) ∧ RetAbort env tys B (ann f.body).2 bd)) ∧
    Chain env tys B ann s f0.body f0.henv (Q ++ .handle i c o :: .code g :: fs) ∧
    (∃ cl ∈ c, cl.body = f.body) ∧ (∀ w ∈ Q, isUnwind w = false) ∧
    Q.head? ≠ some (.clause k) ∧ r.owner = s.cur

/-- `FreshInv` is the facts of its top frame and `FreshTail`. -/
theorem fresh_tail {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} (h : FreshInv env tys B ann s)
    (hsl : AtSleepT env s) :
    ∃ f ws bd vk, s.frames = .code f :: ws ∧ B f.body ∧ env.prog.bodies[f.body]? = some bd ∧
      At env tys bd (ann f.body).1 (ann f.body).2 s f ∧ f.chain = false ∧
      ViewsOk tys bd s f ws ∧ PreMove tys bd s f ∧ (∀ p ∈ f.henv, p.2 < s.nextId) ∧
      f.owned = [] ∧
      ((∃ P, P f.block ∧ PreRes env tys bd (ann f.body).2 vk P) ∨ RetAbort env tys B (ann f.body).2 bd) ∧
      (LivePre bd f → KontFresh bd s f) ∧ (HasMulti env → RetT env bd ∨ KontFresh bd s f) ∧
      FreshTail env tys B ann vk bd s f ws := by
  obtain ⟨f, ws, bd, k, r, f0, Q, i, c, o, g, fs, vk, hfr, hws, hB, hb, hat, hch, hvw, hpm, hid, hfo,
    hd, hra, hwg, hhe, hcg, hk, hrst, hrm, hrf, hcf, hoth, hpk, hcq, hcl0, hQ, hkc, hmr, hnk⟩ :=
    h.toO_sleep hsl
  have hcv : KontCell bd s f k → KontFresh bd s f := fun ⟨kl, t, a, h1, h2, h3⟩ =>
    ⟨kl, t, a, h1, h2, fun j r' hj hf ho => by
      by_cases e : j = k
      · subst e; exact h3
      · exact absurd hf (hoth j r' e hj (.inr ho)).1⟩
  exact ⟨f, ws, bd, vk, hfr, hB, hb, hat, hch, hvw, hpm, hid, hfo, hra, fun hl => hcv (hkc hl),
    fun hm => (hmr hm).imp id hcv,
    k, r, f0, Q, i, c, o, g, fs, hws, hd, hwg, hhe, hcg, hk, hrst, hrm, hrf, hcf, hoth, hpk, hcq,
    hcl0, hQ, hnk⟩

/-- The converse of `fresh_tail`. -/
theorem fresh_of_tail {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} {f : Frame} {ws : List SFrame} {bd : Body}
    {vk : VTy} (hfr : s.frames = .code f :: ws) (hB : B f.body)
    (hb : env.prog.bodies[f.body]? = some bd) (hat : At env tys bd (ann f.body).1 (ann f.body).2 s f)
    (hch : f.chain = false) (hvw : ViewsOk tys bd s f ws) (hpm : PreMove tys bd s f)
    (hid : ∀ p ∈ f.henv, p.2 < s.nextId) (hfo : f.owned = [])
    (hra : (∃ P, P f.block ∧ PreRes env tys bd (ann f.body).2 vk P) ∨ RetAbort env tys B (ann f.body).2 bd)
    (hT : FreshTail env tys B ann vk bd s f ws) (hkc : ∀ k, LivePre bd f → KontCell bd s f k)
    (hmr : HasMulti env → RetT env bd ∨ KontFresh bd s f) :
    FreshInv env tys B ann s := by
  obtain ⟨k, r, f0, Q, i, c, o, g, fs, hws, hd, hwg, hhe, hcg, hk, hrst, hrm, hrf, hcf, hoth, hpk,
    hcq, hcl0, hQ, hnk⟩ := hT
  exact FreshInvO.toN ⟨f, ws, bd, k, r, f0, Q, i, c, o, g, fs, vk, hfr, hws, hB, hb, hat, hch, hvw,
    hpm, hid, hfo, hd, hra, hwg, hhe, hcg, hk, hrst, hrm, hrf, hcf, hoth, hpk, hcq, hcl0, hQ, hkc k,
    (fun hm => (hmr hm).imp id fun ⟨kl, t, a, h1, h2, h3⟩ => ⟨kl, t, a, h1, h2, h3 k r hk hrst hnk.2⟩), hnk⟩

/-- The cells of the frames of `FreshTail` and of its parked frames are addresses of the
heap. -/
theorem freshTail_lt {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {vk : VTy} {bd : Body} {s : State} {f : Frame}
    {ws : List SFrame} (hT : FreshTail env tys B ann vk bd s f ws) :
    ∀ w ∈ ws ++ contFrames s, ∀ (l : LocalId) (a : Addr), w.cellOf l = some a →
      a < s.heap.size := by
  obtain ⟨k, r, f0, Q, i, c, o, g, fs, hws, -, -, -, -, -, -, -, hrf, hcf, -, hpk, hcq, -⟩ := hT
  intro w hw l a ha
  rw [hws, hcf, hrf] at hw
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
  have hL : ∀ w ∈ SFrame.code f0 :: (Q ++ .handle i c o :: .code g :: fs), ∀ (l : LocalId)
      (a : Addr), w.cellOf l = some a → a < s.heap.size := by
    intro w hw l a ha
    rcases List.mem_cons.mp hw with rfl | hw
    · obtain ⟨-, -, _, _, _, -, hinv0⟩ := parkedT_inv hpk
      exact addr_lt hinv0 ((cellOf_code _ l a).mp ha)
    · exact chain_lt _ f0.body hcq w hw l a ha
  rcases hw with (rfl | rfl | h) | (rfl | h | rfl)
  · simp [SFrame.cellOf] at ha
  · exact hL _ (by simp) l a ha
  · exact hL w (by simp [h]) l a ha
  · exact hL _ (by simp) l a ha
  · exact hL w (by simp [h]) l a ha
  · exact hL _ (by simp) l a ha

/-- A step of the top frame (`FootP`) keeps `FreshTail`: the new top frame `g'` has the
cells of `f` or new cells, and the same handlers. -/
theorem freshTail_keepP {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {vk : VTy} {bd : Body} {s s' : State} {f g' : Frame}
    {ws : List SFrame} (hfr : s.frames = .code f :: ws) (hT : FreshTail env tys B ann vk bd s f ws)
    (hown : OwnInv s)
    (hft : FootP f (fun b => ∃ a : Addr, IsCellS s a ∧ b ∈ bufsAt s.heap a) s s')
    (hxs : s'.frames = .code g' :: ws) (hnew : NewCells f g' s) (hhe : g'.henv = f.henv)
    (hgb : g'.body = f.body) (hks : s'.kept.size ≤ s'.heap.size) (hown' : OwnInv s')
    (hob : OthersHoldB s s') :
    FreshTail env tys B ann vk bd s' g' ws := by
  have hWlt := freshTail_lt hT
  obtain ⟨k, r, f0, Q, i, c, o, g, fs, hws, hd, hwg, hhe0, hcg, hk, hrst, hrm, hrf, hcf, hoth, hpk,
    hcq, hcl0, hQ⟩ := hT
  have hLW := fresh_mem (f0 := f0) (Q := Q) (i := i) (c := c) (o := o) hws (hcf.trans hrf)
  have hcell : ∀ w ∈ ws ++ contFrames s, ∀ (l : LocalId) (a : Addr), w.cellOf l = some a →
      IsCell s a := by
    intro w hw l a ha
    rcases List.mem_append.mp hw with hw | hw
    · exact .inl ⟨w, by rw [hfr]; exact List.mem_cons_of_mem _ hw, l, ha⟩
    · exact .inr ⟨w, park_of_cont hw, l, ha⟩
  have hdis : ∀ w ∈ ws ++ contFrames s, Disj (.code f) w := fun w hw =>
    (List.pairwise_cons.mp hd).1 w ((fresh_rest_mem hws w).mp hw)
  have _hcm : CalmP s s' := hft.2.2.2.1
  have hcs : ContsSame s s' := _hcm.conts
  have hcfe : contFrames s' = contFrames s := hcs.frames
  have hnotO : ∀ a, IsCell s a → ¬ ∃ a' : Addr, IsCellS s a' ∧ a ∈ bufsAt s.heap a' := by
    rintro a hca ⟨a', ha', hm⟩
    exact (hown.out a' a ha'.isCell hm).1 hca
  have hbelow : ∀ w ∈ ws ++ contFrames s, ∀ (l : LocalId) (a : Addr), w.cellOf l = some a →
      Keeps s s' a ∧ s'.kept.getD a false = s.kept.getD a false := by
    intro w hw l a ha
    refine (fun h => ⟨h.1, h.2.1⟩) (hft.2.1 a (hWlt w hw l a ha) ?_
      (hnotO a (hcell w hw l a ha)))
    intro l' hnl hl'
    exact hdis w hw l' l a (ownCell_code hnl hl') ha
  have hcap := foot_captureP hown hfr (fun b ⟨a, ha, hm⟩ => hown.capB a b ha.isCell hm) hft
  have hlk : ∀ w ∈ ws ++ contFrames s, ∀ (l : LocalId) (a : Addr), w.cellOf l = some a →
      LinKeepAt s s' a := fun w hw l a ha =>
    linKeep_below hfr hft.2.2.2.2 rfl hw ha (hWlt w hw l a ha)
      (fun l' hnl hl' => hdis w hw l' l a (ownCell_code hnl hl') ha)
      (hnotO a (hcell w hw l a ha))
  have hsubW : ∀ w ∈ ws ++ contFrames s, w ∈ s'.frames ∨ w ∈ contFrames s' := by
    intro w hw
    rcases List.mem_append.mp hw with hw | hw
    · exact .inl (by rw [hxs]; exact List.mem_cons_of_mem _ hw)
    · exact .inr (by rw [hcfe]; exact hw)
  obtain ⟨hwg', hcg', ⟨r', hk', hrst', hrm', hrf'⟩, hoth', hpk', hcq'⟩ :=
    fresh_belowO (hob := hob) hwg hcg hk hrst hoth hpk hcq (fun w hw => hbelow w (hLW w hw)) hcap hks hown'
      (fun w hw => hsubW w (hLW w hw)) (fun w hw => hlk w (hLW w hw)) hcs _hcm.nextId
      _hcm.scopesLe (.inl _hcm.rootOf)
  refine ⟨k, r', f0, Q, i, c, o, g, fs, hws, ?_, hgb ▸ hwg', hhe.trans hhe0, hcg', hk', hrst',
    (by rw [hrm', hrf']; first | exact hrm | (rw [hgb]; exact hrm) | (rw [← hgb]; exact hrm)), hrf'.trans hrf, hcfe.trans (hcf.trans hrf'.symm), hoth', (by rw [hgb]; exact hpk'), hcq',
    hgb ▸ hcl0, ⟨hQ.1, hQ.2.1, hcs.owner hk hk' hQ.2.2⟩⟩
  rw [hcfe]
  refine List.pairwise_cons.mpr ⟨?_, (List.pairwise_cons.mp hd).2⟩
  intro w hw l₁ l₂ a h₁ h₂
  have hw := (fresh_rest_mem hws w).mpr hw
  rcases hnew.own h₁ with ⟨l', hl'⟩ | hge
  · exact hdis w hw l' l₂ a hl' h₂
  · exact absurd (hWlt w hw l₂ a h₂) (Nat.not_lt.mpr hge)

/-- The top frame `f` waits at the terminator of block `blk`, whose pad starts with
`UnwindKont` of a local whose cell holds each fresh continuation (U5g.7 part 3). -/
def PadS (bd : Body) (s : State) (f : Frame) (blk : Block) : Prop :=
  f.stmt = blk.stmts.size ∧ ∃ (p : BlockId) (pblk : Block) (st : Stmt) (kl : LocalId) (a : Addr),
    blk.term.kind.unwindSucc = some p ∧ bd.blocks[p]? = some pblk ∧ pblk.stmts[0]? = some st ∧
    st.kind = .UnwindKont kl ∧ f.cells[kl]? = some (some a) ∧
    ∀ (k : Nat) (r : ContRec), s.conts[k]? = some r → r.st = .fresh → r.owner = s.cur →
      s.heap[a]? = some (some (.kont k))

/-- `PadS` does not depend on the parts of the state that the scheduler changes. -/
theorem padS_congr {bd : Body} {s s' : State} {f : Frame} {blk : Block} (h : PadS bd s f blk)
    (hh : s'.heap = s.heap) (hct : ContsSame s s') : PadS bd s' f blk := by
  obtain ⟨hst, p, pblk, st, kl, a, h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨hst, p, pblk, st, kl, a, h1, h2, h3, h4, h5, fun k r' hk hf ho => ?_⟩
  have hlt : k < s.conts.size := by rw [← hct.1]; exact lt_of_getElem? hk
  obtain ⟨r0, hr0, hr0'⟩ : ∃ r0, s.conts[k]? = some r0 ∧ s.conts[k] = r0 :=
    ⟨_, Array.getElem?_eq_getElem hlt, rfl⟩
  obtain ⟨r'', hr'', hsame⟩ := hct.2.1 k r0 hr0
  rw [hk] at hr''; cases hr''
  obtain ⟨-, -, he | ⟨-, he⟩, hso⟩ := hsame
  · rw [hh]; exact h6 k r0 hr0 (he ▸ hf) (by rw [← hso, ho, hct.2.2.2])
  · rw [hf] at he; cases he

/-- `KontFresh` holds in a new state where the frame has the same cells and the cell of
the continuation local keeps its value. -/
theorem kontFresh_keep {bd : Body} {s s' : State} {f g : Frame} (h : KontFresh bd s f)
    (hg : g.cells = f.cells) (hct : ContsSame s s')
    (hh : ∀ kl t a, bd.kont = some (kl, t) → f.cells[kl]? = some (some a) →
      s'.heap[a]? = s.heap[a]?) : KontFresh bd s' g := by
  obtain ⟨kl, t, a, h1, h2, h6⟩ := h
  refine ⟨kl, t, a, h1, by rw [hg]; exact h2, fun k r' hk hf ho => ?_⟩
  have hlt : k < s.conts.size := by rw [← hct.1]; exact lt_of_getElem? hk
  obtain ⟨r0, hr0, hr0'⟩ : ∃ r0, s.conts[k]? = some r0 ∧ s.conts[k] = r0 :=
    ⟨_, Array.getElem?_eq_getElem hlt, rfl⟩
  obtain ⟨r'', hr'', hsame⟩ := hct.2.1 k r0 hr0
  rw [hk] at hr''; cases hr''
  obtain ⟨-, -, he | ⟨-, he⟩, hso⟩ := hsame
  · rw [hh kl t a h1 h2]; exact h6 k r0 hr0 (he ▸ hf) (by rw [← hso, ho, hct.2.2.2])
  · rw [hf] at he; cases he

/-- `KontFresh` does not depend on the parts of the state that the scheduler changes. -/
theorem kontFresh_congr {bd : Body} {s s' : State} {f : Frame} (h : KontFresh bd s f)
    (hh : s'.heap = s.heap) (hct : ContsSame s s') : KontFresh bd s' f := by
  obtain ⟨kl, t, a, h1, h2, h6⟩ := h
  refine ⟨kl, t, a, h1, h2, fun k r' hk hf ho => ?_⟩
  have hlt : k < s.conts.size := by rw [← hct.1]; exact lt_of_getElem? hk
  obtain ⟨r0, hr0, hr0'⟩ : ∃ r0, s.conts[k]? = some r0 ∧ s.conts[k] = r0 :=
    ⟨_, Array.getElem?_eq_getElem hlt, rfl⟩
  obtain ⟨r'', hr'', hsame⟩ := hct.2.1 k r0 hr0
  rw [hk] at hr''; cases hr''
  obtain ⟨-, -, he | ⟨-, he⟩, hso⟩ := hsame
  · rw [hh]; exact h6 k r0 hr0 (he ▸ hf) (by rw [← hso, ho, hct.2.2.2])
  · rw [hf] at he; cases he

/-- `readOperand` of constants does not change the state. -/
theorem safe_mapM_const (os : List Operand) (h : ∀ o ∈ os, ∃ c, o = .Const c) (s : State) :
    Safe (os.mapM readOperand) s fun _ s' => s' = s := by
  induction os with
  | nil => exact safe_pure _ _ _ rfl
  | cons o os ih =>
    obtain ⟨c, rfl⟩ := h o (List.mem_cons_self ..)
    rw [List.mapM_cons]
    have hc : Safe (readOperand (.Const c)) s fun _ s' => s' = s := by
      unfold Safe; cases c <;> rfl
    refine safe_bind _ _ s _ _ hc ?_
    rintro _ s1 e1
    rw [e1]
    refine safe_bind _ _ s _ _ (ih fun o' ho => h o' (List.mem_cons_of_mem _ ho)) ?_
    rintro _ s2 e2
    rw [e2]
    exact safe_pure _ _ _ rfl

/-- The stack of a task that sleeps in a clause whose continuation is fresh (U5g.7 part 2):
the top frame waits at a call of `sleep` with the facts of `SleepInv0`, its next block `n`
is in a set `P` of `PreRes`, and the frames below have `FreshTail`. The call has no pad
and each local is `unwL`, or the pad starts with `UnwindKont` (`PadS`, part 3). -/
def SleepF (env : Env) (tys : Tys) (B : BodyId → Prop) (ann : BodyId → CellAnn × CellAnn)
    (s : State) : Prop :=
  ∃ (f : Frame) (ws : List SFrame) (bd : Body) (blk : Block) (c0 i0 : Cells) (fn : FnId)
    (ty : Array TyId) (args : Array Operand) (l : LocalId) (caps : CapArgs) (n : BlockId)
    (u : Option BlockId) (vk : VTy) (P : BlockId → Prop),
    s.frames = .code f :: ws ∧ B f.body ∧ env.prog.bodies[f.body]? = some bd ∧
    NoRegion env f.body ∧ env.tys = tys ∧ bd.blocks[f.block]? = some blk ∧
    (ann f.body).1[f.block]? = some (some c0) ∧ (ann f.body).2[f.block]? = some (some i0) ∧
    blk.cleanup = false ∧ blk.term.kind = .Call (.Fn fn ty) args ⟨l, #[]⟩ caps (some n) u ∧
    f.pending = some ⟨⟨l, #[]⟩, some n⟩ ∧ f.chain = false ∧ kindOf tys bd l = some .unit ∧
    FrameInv tys bd s f (c0.run (stmtsOps bd blk blk.stmts.size))
      ((i0.run (stmtsInit blk blk.stmts.size)).run (operandsInit args)) ∧
    ViewsOk tys bd s f ws ∧
    (f.block ≠ bd.entry ∨ ∀ (j : Nat) (e : VTy), envFieldB tys bd j ≠ some (.vec e)) ∧
    (∀ p ∈ f.henv, p.2 < s.nextId) ∧ f.owned = [] ∧
    f.block < n ∧ P n ∧
    (PreRes env tys bd (ann f.body).2 vk P ∨ RetAbort env tys B (ann f.body).2 bd) ∧
    ((blk.term.kind.unwindSucc = none ∧ ∀ l, unwL tys bd l = true) ∨ PadS bd s f blk) ∧
    (HasMulti env → RetT env bd ∨ (KontFresh bd s f ∧ ∀ t, bd.kont ≠ some (l, t))) ∧
    FreshTail env tys B ann vk bd s f ws ∧
    /- No element reference has a value at the call (stage EL, `BlockFrag`). -/
    erefFree tys bd (i0.run (stmtsInit blk blk.stmts.size)) = true

/-- The step at a call of `sleep` in a clause whose continuation is fresh (U5g.7 part 2):
the top frame waits for a unit with `SleepF`, and the task then blocks with one timer, or
an expired timeout fires. The program has no `spawn`, so the task is not cancelled. -/
theorem sleep_fresh_pre (env : Env) (tys : Tys) (B : BodyId → Prop)
    (ann : BodyId → CellAnn × CellAnn) (hP : ProgFrag env tys B ann) (s : State)
    (hf : FreshInv env tys B ann s) (hsl : AtSleepT env s)
    (hk0 : ¬ ∀ f ws, s.frames = .code f :: ws → ∀ bd blk, env.prog.bodies[f.body]? = some bd →
      bd.blocks[f.block]? = some blk → f.stmt < blk.stmts.size)
    (t : Weft.Sem.Task) (ht : s.tasks[s.cur]? = some t) (hO : Others s) :
    Safe (step env) s fun _ s' => ∃ W, SleepF env tys B ann W ∧ Still s W ∧
      OthersStep s W ∧ ((∃ ms, s' = sleptState W t.waitSeq ms) ∨ IntFire W s' ∨
        (t.cancel = true ∧ s' = abortedState W .cancelled)) := by
  obtain ⟨f, ws, bd, vk, hfr, hB, hb, hat, hch, hvw, _hpm, hid, hfo, hra, hkf, hmr, hT⟩ := fresh_tail hf hsl
  obtain ⟨f', ws', bd', blk, hfr', hb', hblk, hsT⟩ := hsl
  rw [hfr] at hfr'
  have e1 := List.cons.inj hfr'
  injection e1.1 with e3
  subst e3; have e2 := e1.2; subst e2
  rw [hb] at hb'; cases hb'
  have htys := hat.tyEq
  obtain ⟨hb2, hr, ⟨blk', c0, i0, hblk', hc0, hi0, hcl, hle, hinv⟩, -⟩ := id hat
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
  rw [hst] at hinv
  -- The block is a block of `SleepPre`: of the pre-region of a clause that can `resume`, or
  -- of a clause of `RetAbort` (U5g.3 part B1).
  obtain ⟨P, hPre, hSP⟩ : ∃ P : BlockId → Prop,
      (PreRes env tys bd (ann f.body).2 vk P ∨ RetAbort env tys B (ann f.body).2 bd) ∧
        SleepPre env tys bd (ann f.body).2 P f.block blk := by
    rcases hra with ⟨P, hPb, hPre⟩ | hab
    rotate_left
    · refine ⟨fun _ => True, .inr hab, ?_⟩
      obtain ⟨fn, ty, args, dest, caps, n, u, d, hk, -⟩ := hsT
      rcases hab.1.1 f.block blk hblk hcl with h | ⟨⟨_, _, _, _, _, _, _, _, h, -⟩, -⟩ | ⟨-, h⟩
      · rw [hk] at h; cases h
      · rw [hk] at h; cases h
      · exact h
    refine ⟨P, .inl hPre, ?_⟩
    obtain ⟨fn, ty, args, dest, caps, n, u, d, hk, hdd, hdbn, -⟩ := hsT
    rcases hPre.1 f.block blk hPb hblk with ⟨blk2, _, _, _, _, _, _, hblk2, -, hterm, -⟩ |
      ⟨-, ⟨_, hk', -⟩ | ⟨_, _, _, hk', -⟩ | ⟨⟨⟨_, _, _, _, _, _, _, _, hk', -⟩, -⟩, -⟩ | h |
        ⟨_, _, _, _, _, _, hk', -⟩ | ⟨_, _, _, _, _, _, _, d', _, hkc, hd', hdb', -⟩⟩
    · rw [hblk] at hblk2; cases hblk2; rw [hk] at hterm; cases hterm
    rotate_right
    · rw [hk] at hkc; cases hkc
      rw [hdd] at hd'; cases hd'
      rw [hdbn] at hdb'; cases hdb'
    all_goals first
      | exact h
      | (rw [hk] at hk'; cases hk')
  obtain ⟨fn, ty, args, dest, caps, nn, u, i0', hkd, hus, hi0', hsc, hlt, hPn⟩ := hSP
  rw [hi0] at hi0'
  have hii : i0 = i0' := by injection hi0' with h; injection h
  subst hii
  obtain ⟨d, nn', k, hnn, hproj, hd', hdb, hi, hnm, hsz, hks, hk, hkl, hse⟩ := hsc
  cases hnn
  obtain ⟨l, pj⟩ := dest
  simp only at hproj
  subst hproj
  have hpm' : f.block ≠ bd.entry ∨ ∀ (j : Nat) (e : VTy), envFieldB tys bd j ≠ some (.vec e) :=
    entry_lite hP hB hb hblk (by omega) fun _ fn' ty' args' dest' caps' n' u' d' cb hk' hd'' hdb' => by
      rw [hkd] at hk'; cases hk'; rw [hd'] at hd''; cases hd''; rw [hdb] at hdb'; cases hdb'
  refine (safe_congr _ _ s _ (run_step_code env s f ws bd blk hfr hb hblk)).mpr ?_
  simp only [show ¬ f.stmt < blk.stmts.size by omega, ↓reduceDIte, hkd]
  show Safe (args.toList.mapM readOperand >>= fun vs =>
    callFn env fn vs ⟨l, #[]⟩ (some nn)) s _
  have hops := opsKindM_step
    (O := fun b => ∃ a : Addr, IsCellS s a ∧ b ∈ bufsAt s.heap a) args.toList _ s _ hinv hks
  have hq : Safe (args.toList.mapM readOperand) s fun _ s1 =>
      (∀ o ∈ args.toList, ∃ c, o = .Const c) → s1 = s := by
    by_cases hc : ∀ o ∈ args.toList, ∃ c, o = .Const c
    · exact safe_mono _ _ _ _ (safe_mapM_const _ hc s) fun _ _ h _ => h
    · exact safe_mono _ _ _ _ hops fun _ _ _ h' => absurd h' hc
  refine safe_bind _ _ s _ _ (safe_and _ _ _ _ hops hq) ?_
  rintro vs s1 ⟨⟨hvs, hinv1, hft⟩, hs1c⟩
  obtain ⟨dv, rfl⟩ : ∃ dv, vs = [dv] := by
    cases vs with
    | nil => exact absurd hvs (by simp [ValOks])
    | cons a tl => cases tl with
      | nil => exact ⟨a, rfl⟩
      | cons => exact absurd hvs (by simp [ValOks])
  have hdv : DurV dv := by
    have hv1 : ValOk k dv := hvs.1
    rcases hk with rfl | rfl <;> cases dv <;> simp [ValOk] at hv1
    · exact .inl ⟨_, rfl⟩
    · exact .inr ⟨_, rfl⟩
  have hs1f : s1.frames = .code f :: ws := by
    obtain ⟨xs, hxs⟩ := hinv1.top
    have htl := hft.2.2.1
    rw [hxs, hfr] at htl
    simp only [List.tail_cons] at htl
    rw [hxs, htl]
  obtain ⟨k', r, f0, Q, i, c, o, g, fs, hws, -, hwg, hhe, hcg, -⟩ := id hT
  have hfsC : AllCode fs := chain_code_nl hcg fun hl => hwg.not_leaf hl
  unfold Safe
  rw [run_callFn_sleep env fn d dv ⟨l, #[]⟩ (some nn) s1 f ⟨ws, hs1f⟩ hd' hdb hi hnm]
  generalize hg1 : ({ f with pending := some ⟨⟨l, #[]⟩, some nn⟩ } : Frame) = g1
  generalize hW : withTop s1 g1 = W
  have hWf : W.frames = .code g1 :: ws := by rw [← hW]; unfold withTop; rw [hs1f]
  have hftW : Foot f (fun b => ∃ a : Addr, IsCellS s a ∧ b ∈ bufsAt s.heap a) s W := by
    rw [← hW]; exact foot_withTop f g1 s s1 hft
  have hcmW : Calm s W := hftW.2.2.2.1
  have hsvW := hcmW.1
  have hsv := hsvW
  simp only [schedView, Prod.mk.injEq] at hsv
  have hsafe := safe_sleepRest env dv f.henv W t (by rw [hsv.1, hsv.2.1]; exact ht)
    (by
      rw [hWf, hws]
      refine .inl fun w hw => ?_
      simp only [List.mem_cons] at hw
      rcases hw with rfl | rfl | rfl | hw
      · exact .inl ⟨g1, rfl⟩
      · exact .inr (.inr (.inl ⟨k', rfl⟩))
      · exact .inl ⟨g, rfl⟩
      · exact hfsC w hw)
    hdv hse
    (fun e op hnoh => by
      rw [hWf, hws, hhe]
      exact findH_cons_none (fun _ => rfl) _ (findH_cons_none (fun _ => rfl) _
        (findH_noHandler hcg e op g hnoh)))
  unfold Safe at hsafe
  revert hsafe
  generalize StateT.run (ExceptT.run (sleepRest env dv f.henv)) W = res
  rcases res with ⟨e | ⟨⟩, s'⟩
  · cases e <;> simp
  have hWe : W = { s1 with frames := .code { f with pending := some ⟨⟨l, #[]⟩, some nn⟩ } :: ws } := by
    rw [← hW, ← hg1]; unfold withTop; rw [hs1f]
  intro hres
  have hOS : OthersStep s W := ⟨othersKept_of_foot hfr hO (notBuf_of_own hinv.own) hftW
    (fun _ _ _ => ⟨rfl, rfl⟩) rfl hinv.own (notTaskBuf_of_own hinv.own hO) (fun _ _ _ => rfl),
    cellsFrom_top (g := g1) hfr hWf (fun l' a h => .inl ⟨l', by rw [← hg1] at h; exact h,
      fun h => by rw [← hg1]; exact h⟩)
      hcmW.conts.frames,
    bgKeep_of_footP hinv.own hfr (fun b ⟨a, ha, hm⟩ => hinv.own.capB a b ha.isCell hm) hftW.p,
    markFrom_top hfr hWf hcmW.conts.frames hcmW.expired⟩
  have hinvW : FrameInv tys bd W g1
      (c0.run (stmtsOps bd blk blk.stmts.size))
      ((i0.run (stmtsInit blk blk.stmts.size)).run (operandsInit args)) := by
    rw [← hW]
    exact inv_move hinv1 ⟨ws, by rw [hW]; exact hWf⟩ (by rw [← hg1]) (by rw [← hg1]) (by rw [← hg1])
      (heap_withTop _ _) (kept_withTop _ _) (capture_withTop _ _) (by rw [hW, hWf, hs1f]; rfl)
      (lins_withTop _ _) (hhv := by rw [← hg1]) (hle := by rw [← hg1])
  have hnew : NewCells f g1 s := fun l' a h => .inl ⟨l', by rw [← hg1] at h; exact h,
    fun h => by rw [← hg1]; exact h⟩
  have hobW : OthersHoldB s W := othersHoldB_of_view hinv.own
    (othersKept_of_foot hfr hO (notBuf_of_own hinv.own) hftW (fun _ _ _ => ⟨rfl, rfl⟩) rfl hinv.own
      (notTaskBuf_of_own hinv.own hO) (fun _ _ _ => rfl)) hftW.2.2.2.1.1
  have hTW : FreshTail env tys B ann vk bd W g1 ws :=
    freshTail_keepP hfr hT hinv.own hftW.p hWf hnew (by rw [← hg1]) (by rw [← hg1])
      hinvW.ksz hinvW.own hobW
  have hdis0 : ∀ w ∈ ws, Disj (.code f) w := by
    obtain ⟨_, _, _, _, _, _, _, _, _, hws', hd, -⟩ := hT
    exact fun w hw => (List.pairwise_cons.mp hd).1 w
      ((fresh_rest_mem hws' w).mp (List.mem_append_left _ hw))
  have hvwW : ViewsOk tys bd W g1 ws :=
    views_keep (hot := fun _ => hobW) hvw (by rw [← hg1]) hnew.raw
      (fun w hw y a hy => (hftW.2.1 a (freshTail_lt hT w (List.mem_append_left _ hw) y a hy)
        (fun l' hnl hl' => hdis0 w hw l' y a (ownCell_code hnl hl') hy)
        (notBuf_of_own hinv.own a (.inl ⟨w, by rw [hfr]; exact List.mem_cons_of_mem _ hw, y, hy⟩))).1)
      (foot_capture hinv.own hfr (fun b ⟨a, ha, hm⟩ => hinv.own.capB a b ha.isCell hm) hftW)
  have hpadW : (blk.term.kind.unwindSucc = none ∧ ∀ l, unwL tys bd l = true) ∨ PadS bd W g1 blk := by
    refine hus.imp id fun hpad => ?_
    obtain ⟨hbe, he0, hlive, hconst, p, pblk, st, kl, t, hp, hpb, hst0, hkd', hbk⟩ := hpad
    obtain ⟨kl', t', a, hbk', hcl', hall⟩ := hkf ⟨hbe, he0, fun blk' hblk' j hj _ => by
      rw [hblk] at hblk'; cases hblk'; exact hlive j hj⟩
    rw [hbk] at hbk'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbk')
    have hs1 := hs1c hconst
    have hWh : W.heap = s.heap := by rw [hWe, hs1]
    have hWc : W.conts = s.conts := by rw [hWe, hs1]
    have hWu : W.cur = s.cur := by rw [hWe, hs1]
    refine ⟨by rw [← hg1]; exact hst, p, pblk, st, kl, a, hp, hpb, hst0, hkd',
      by rw [← hg1]; exact hcl', fun k r hk hf ho => ?_⟩
    rw [hWh]; rw [hWc] at hk; rw [hWu] at ho; exact hall k r hk hf ho
  have hmrW : HasMulti env → RetT env bd ∨ (KontFresh bd W g1 ∧ ∀ t, bd.kont ≠ some (l, t)) := by
    intro hm
    rcases hmr hm with h | hkfm
    · exact .inl h
    rcases fresh_strict hra hblk hm with h | ⟨-, ⟨_, _, _, _, _, e⟩ | ⟨cal, args', dest', caps', n', u',
        e, hca, hdk⟩⟩
    · exact .inl h
    · rw [hkd] at e; cases e
    · rw [hkd] at e; cases e
      obtain ⟨kl, t, a, h1, h2, h3⟩ := hkfm
      have hs1 := hs1c hca
      have hWh : W.heap = s.heap := by rw [hWe, hs1]
      have hWc : W.conts = s.conts := by rw [hWe, hs1]
      have hWu : W.cur = s.cur := by rw [hWe, hs1]
      refine .inr ⟨⟨kl, t, a, h1, by rw [← hg1]; exact h2, fun k r hk hf ho => ?_⟩, hdk⟩
      rw [hWh]; rw [hWc] at hk; rw [hWu] at ho; exact h3 k r hk hf ho
  have hSF : SleepF env tys B ann W := by
    subst hg1
    exact ⟨_, ws, bd, blk, c0, i0, fn, ty, args, l, caps, nn, u, vk, P, hWf, hB, hb, hr, htys,
      hblk, hc0, hi0, hcl, hkd, rfl, hch, hkl, hinvW, hvwW, hpm',
      fun p hp => Nat.lt_of_lt_of_le (hid p hp) hcmW.2.2.2, hfo, hlt, hPn, hPre, hpadW,
      hmrW, hTW, hP.erefAt hB hb hblk hc0 hi0 hcl (by rw [hkd]; rfl) (by rw [hkd]; rfl) (by
        rw [hkd]; exact itemTerm_fn fun t px hargs => .inr (opsKindM_noSref1 (hargs ▸ hks)))⟩
  refine ⟨W, hSF, hcmW.still, hOS, ?_⟩
  rcases hres with ⟨ms, hms⟩ | ⟨⟨hc, hs'⟩ | ⟨-, hL⟩, -⟩
  · exact .inl ⟨ms, hms⟩
  · exact .inr (.inr ⟨hc, hs'⟩)
  · exact .inr (.inl hL)

/-- The wake of a task that sleeps in a clause whose continuation is fresh (U5g.7 part 2):
the unit goes to the clause frame, which goes on at its next block. The stack has
`FreshInv` again. -/
theorem sleep_wakeF (env : Env) (tys : Tys) (B : BodyId → Prop)
    (ann : BodyId → CellAnn × CellAnn) (hP : ProgFrag env tys B ann) (s : State)
    (h : SleepF env tys B ann s) (hO : Others s) :
    Safe (deliver env .unit) s fun _ s' =>
      ((FreshInv env tys B ann s' ∧ CalmP s s') ∧ OthersStep s s') ∧ PreMoveS env tys s' ∧
        s'.flow = s.flow := by
  obtain ⟨f, ws, bd, blk, c0, i0, fn, ty, args, l, caps, n, u, vk, P, hfr, hB, hb, hr, htys, hblk,
    hc0, hi0, hcl, hkd, hp, hch, hkl, hinv, hvw, hpm, hid, hfo, hfn, hPn, hPre, -, hmrS, hT, hef⟩ := h
  have hfrag := (frag_unique hP f.body bd hB hb).1
  refine safe_mono _ _ _ _ (call_wait_tail (O := fun b => ∃ a : Addr, IsCellS s a ∧ b ∈ bufsAt s.heap a)
    env tys bd _ _ s f ws hfrag hb hr htys blk c0 i0 hblk hc0 hi0 hcl fn ty args l caps n u hkd hfr
    hch hp hinv .unit hkl .unit trivial) ?_
  rintro _ s' ⟨⟨g, hat', hgc, hgb, hgch, hgv, hgn, hg0⟩, hft, hfl, hhx⟩
  have _hcm : CalmP s s' := hft.2.2.2.1
  have hinvg := hat'.pos.choose_spec.choose_spec.choose_spec.2.2.2.2.2
  obtain ⟨xs, hxs⟩ := hinvg.top
  have htl := hft.2.2.1
  rw [hxs, hfr] at htl
  simp only [List.tail_cons] at htl
  subst htl
  have hpmS : g.block ≠ bd.entry ∨ ∀ (j : Nat) (e : VTy), envFieldB tys bd j ≠ some (.vec e) := by
    rcases hgv.2.2.2.1 with ⟨h', -⟩ | ⟨blk', hblk', hs, -⟩
    · rcases hpm with h | h
      · exact .inl (by rw [h']; exact h)
      · exact .inr h
    · exact .inl fun he => hfrag.entry _ _ hblk' (he ▸ hs)
  have hnew : NewCells f g s := fun l' a h' =>
    .inl ⟨l', by rw [← hgc]; exact h', fun h => hgv.2.2.2.2 ▸ h⟩
  have hdis0 : ∀ w ∈ xs, Disj (.code f) w := by
    obtain ⟨_, _, _, _, _, _, _, _, _, hws', hd, -⟩ := hT
    exact fun w hw => (List.pairwise_cons.mp hd).1 w
      ((fresh_rest_mem hws' w).mp (List.mem_append_left _ hw))
  have hobS : OthersHoldB s s' := othersHoldB_of_view hinv.own
    (othersKept_of_footP hfr hO (notBuf_of_own hinv.own) hft (fun _ _ _ => ⟨rfl, rfl⟩) rfl hinv.own
      (notTaskBuf_of_own hinv.own hO) (fun _ _ _ => rfl)) _hcm.1
  have hvw' : ViewsOk tys bd s' g xs :=
    views_keep (hot := fun _ => hobS) hvw hgv.1 hnew.raw
      (fun w hw y a hy => (hft.2.1 a (freshTail_lt hT w (List.mem_append_left _ hw) y a hy)
        (fun l' hnl hl' => hdis0 w hw l' y a (ownCell_code hnl hl') hy)
        (notBuf_of_own hinv.own a (.inl ⟨w, by rw [hfr]; exact List.mem_cons_of_mem _ hw, y, hy⟩))).1)
      (foot_captureP hinv.own hfr (fun b ⟨a, ha, hm⟩ => hinv.own.capB a b ha.isCell hm) hft)
  have hT' : FreshTail env tys B ann vk bd s' g xs :=
    freshTail_keepP hfr hT hinv.own hft hxs hnew hgv.2.2.1 hgb hinvg.ksz hinvg.own hobS
  refine ⟨⟨⟨?_, _hcm⟩, othersKept_of_footP hfr hO (notBuf_of_own hinv.own) hft
    (fun _ _ _ => ⟨rfl, rfl⟩) rfl hinv.own (notTaskBuf_of_own hinv.own hO) (fun _ _ _ => rfl),
    cellsFrom_top hfr hxs hnew _hcm.conts.frames,
    bgKeep_of_footP hinv.own hfr (fun b ⟨a, ha, hm⟩ => hinv.own.capB a b ha.isCell hm) hft,
    markFrom_top hfr hxs _hcm.conts.frames _hcm.expired⟩,
    preMoveS_top hxs (hgb ▸ hb) hpmS (noGuard_zero hg0), hfl hfn⟩
  exact fresh_of_tail hxs (hgb ▸ hB) (hgb ▸ hb) (hgb ▸ hat') (hgch ▸ hch) hvw'
    (hpmS.imp id entryLoose_noVec) (fun p hp => Nat.lt_of_lt_of_le (hid p (hgv.2.2.1 ▸ hp)) _hcm.nextId)
    (hgv.2.1.trans hfo) (hPre.elim (fun hPre => .inl ⟨P, by rw [hgn]; exact hPn, by rw [hgb]; exact hPre⟩)
      fun hab => .inr (by rw [hgb]; exact hab)) hT'
    (fun _ hl => absurd (hgn.symm.trans (hl.1.trans hl.2.1))
      (Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) hfn)))
    (fun hm => (hmrS hm).imp id fun ⟨hkf, hlk⟩ => kontFresh_keep hkf hgc _hcm.conts
      fun kl t a h1 h2 => hhx a fun e => (fun hne : l ≠ kl => hne (hinv.distinct l kl a e h2))
        fun e' => hlk t (e' ▸ h1))

/-- `FreshTail` does not depend on the parts of the state that the scheduler changes. -/
theorem freshTail_congr {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {vk : VTy} {bd : Body} {s s' : State} {f : Frame}
    {ws : List SFrame} (hT : FreshTail env tys B ann vk bd s f ws) (hfr : s.frames = .code f :: ws)
    (hown' : OwnInv s') (hks : s'.kept.size ≤ s'.heap.size)
    (hh : s'.heap = s.heap) (hk : s'.kept = s.kept) (hcp : s'.capture = s.capture)
    (hf : s'.frames = s.frames) (hli : s'.lins = s.lins)
    (hct : ContsSame s s') (hn : s.nextId ≤ s'.nextId) (hsc : ScopesKeep s s')
    (hrt : RootOf s' = RootOf s ∨ RootOf s' = lastBody s.frames ∨ RootOf s' = none)
    (hsz : s.sims.size ≤ s'.sims.size := by sims_le)
    (hfh : ∀ b, ForkHeld s b → ForkHeld s' b := by fork_held) :
    FreshTail env tys B ann vk bd s' f ws := by
  obtain ⟨k, r, f0, Q, i, c, o, g, fs, hws, hd, hwg, hhe, hcg, hkk, hrst, hrm, hrf, hcf, hoth, hpk,
    hcq, hcl0, hQ⟩ := hT
  have hcfe := hct.frames
  have hLW := fresh_mem (f0 := f0) (Q := Q) (i := i) (c := c) (o := o) hws (hcf.trans hrf)
  obtain ⟨hwg', hcg', ⟨r', hk', hrst', hrm', hrf'⟩, hoth', hpk', hcq'⟩ :=
    fresh_belowO (hob := othersHoldB_of_eq hfh hh) hwg hcg hkk hrst hoth hpk hcq
      (fun _ _ _ _ _ => ⟨keeps_of_eq (by rw [hh]), by rw [hk]⟩)
      (fun _ hc => ⟨keeps_of_eq (by rw [hh]), by rw [hcp]; exact hc⟩)
      hks hown'
      (fun w hw => (List.mem_append.mp (hLW w hw)).elim
        (fun h => .inl (by rw [hf, hfr]; exact List.mem_cons_of_mem _ h))
        (fun h => .inr (by rw [hcfe]; exact h)))
      (fun _ _ _ _ _ => linKeepAt_of_eq hli) hct hn hsc (hrt.imp id (Or.imp (fun e => by
        rw [e, hfr, hws, show SFrame.code f :: .clause k :: .code g :: fs =
          [.code f, .clause k] ++ (.code g :: fs) from rfl, lastBody_suffix]) id))
  exact ⟨k, r', f0, Q, i, c, o, g, fs, hws, by rw [hcfe]; exact hd, hwg', hhe, hcg', hk', hrst',
    (by rw [hrm', hrf']; first | exact hrm | (rw [hgb]; exact hrm) | (rw [← hgb]; exact hrm)), hrf'.trans hrf, hcfe.trans (hcf.trans hrf'.symm), hoth', hpk', hcq', hcl0,
    ⟨hQ.1, hQ.2.1, hct.owner hkk hk' hQ.2.2⟩⟩

/-- `FreshTail` of a task that sleeps and does not run, after a step of the running task
(U5g.3): the fresh records of the task do not change, and no new record is of the task. -/
theorem freshTail_keepV {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {vk : VTy} {bd : Body} {s s' : State} {f : Frame}
    {ws : List SFrame} (hT : FreshTail env tys B ann vk bd s f ws) (hfr : s.frames = .code f :: ws)
    (hf' : s'.frames = s.frames) (hcur : s'.cur = s.cur)
    (hK : ∀ w ∈ ws ++ contFrames s, ∀ (l : LocalId) (a : Addr), w.cellOf l = some a →
      Keeps s s' a ∧ s'.kept.getD a false = s.kept.getD a false ∧ LinKeepAt s s' a)
    (hkc : ∀ a : Addr, s.capture.getD a false = true →
      Keeps s s' a ∧ s'.capture.getD a false = true)
    (hks : s'.kept.size ≤ s'.heap.size) (hown : OwnInv s')
    (hct : s.conts.size ≤ s'.conts.size)
    (hkr : ∀ (k : Nat) (r : ContRec), s.conts[k]? = some r → r.st = .fresh → r.owner = s.cur →
      s'.conts[k]? = some r)
    (hback : ∀ (k : Nat) (r' : ContRec), s'.conts[k]? = some r' → r'.st = .fresh →
      r'.owner = s.cur → s.conts[k]? = some r')
    (hNS : NFSettled s')
    (hcd : ∀ j h, ClauseDone s j h → ClauseDone s' j h) (hkm : KMineUp s s')
    (hnid : s.nextId ≤ s'.nextId) (hsco : ScopesKeep s s')
    (hrt : RootOf s' = RootOf s ∨ RootOf s' = lastBody s.frames)
    (hsz : s.sims.size ≤ s'.sims.size) (hob : OthersHoldB s s') :
    FreshTail env tys B ann vk bd s' f ws := by
  obtain ⟨k, r, f0, Q, i, c, o, g, fs, hws, hd, hwg, hhe, hcg, hkk, hrst, hrm, hrf, hcf, hoth, hpk,
    hcq, hcl0, hQ⟩ := hT
  have hk' := hkr k r hkk hrst hQ.2.2
  have hz : ∀ (j : Nat) (r' : ContRec), j ≠ k → s'.conts[j]? = some r' → r'.st = .fresh →
      r'.owner ≠ s'.cur := by
    intro j r' hj hr' hf ho
    have hr0 := hback j r' hr' hf (hcur ▸ ho)
    exact absurd hf (hoth j r' hj hr0 (.inr (hcur ▸ ho))).1
  have hcfe : contFrames s' = contFrames s := by
    rw [contFrames_single hk' hrst (by rw [hcur]; exact hQ.2.2) hz, hcf]
  have hLW := fresh_mem (f0 := f0) (Q := Q) (i := i) (c := c) (o := o) hws (hcf.trans hrf)
  have hfk : ∀ j, FreshK s j → FreshK s' j := fun j ⟨r0, h0, h1, h2⟩ =>
    ⟨r0, hkr j r0 h0 h1 h2, h1, by rw [hcur]; exact h2⟩
  obtain ⟨hwg', hcg', hpk', hcq'⟩ := fresh_belowG hwg hcg hpk hcq
    (fun w hw l a ha => ⟨(hK w (hLW w hw) l a ha).1, (hK w (hLW w hw) l a ha).2.1⟩) hkc hks hown
    (fun w hw => (List.mem_append.mp (hLW w hw)).elim
      (fun h => .inl (by rw [hf', hfr]; exact List.mem_cons_of_mem _ h))
      (fun h => .inr (by rw [hcfe]; exact h)))
    (fun w hw l a ha => (hK w (hLW w hw) l a ha).2.2) hct hcd hfk hkm hnid hsco
    (hrt.imp id fun e => by
      rw [e, hfr, hws, show SFrame.code f :: .clause k :: .code g :: fs =
        [.code f, .clause k] ++ (.code g :: fs) from rfl, lastBody_suffix]) hsz hob
  have hoth' : ∀ (j : Nat) (r' : ContRec), j ≠ k → s'.conts[j]? = some r' →
      (r'.st ≠ .fresh ∨ r'.owner = s'.cur) → Settled r' := by
    intro j r' hj hr' ho
    by_cases hf : r'.st = .fresh
    · rcases ho with ho | ho
      · exact absurd hf ho
      · exact absurd ho (hz j r' hj hr' hf)
    · exact hNS j r' hr' hf
  exact ⟨k, r, f0, Q, i, c, o, g, fs, hws, by rw [hcfe]; exact hd, hwg', hhe, hcg', hk', hrst, hrm,
    hrf, hcfe.trans hcf, hoth', hpk', hcq', hcl0, ⟨hQ.1, hQ.2.1, by rw [hcur]; exact hQ.2.2⟩⟩

/-- `SleepF` does not depend on the parts of the state that the scheduler changes. -/
theorem sleepF_congr {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s s' : State} (h : SleepF env tys B ann s)
    (hh : s'.heap = s.heap) (hk : s'.kept = s.kept) (hcp : s'.capture = s.capture)
    (hf : s'.frames = s.frames) (hli : s'.lins = s.lins) (hct : ContsSame s s')
    (hn : s.nextId ≤ s'.nextId) (hsc : ScopesKeep s s')
    (hrt : RootOf s' = RootOf s ∨ RootOf s' = lastBody s.frames ∨ RootOf s' = none)
    (hsz : s.sims.size ≤ s'.sims.size := by sims_le)
    (hfh : ∀ b, ForkHeld s b → ForkHeld s' b := by fork_held) :
    SleepF env tys B ann s' := by
  obtain ⟨f, ws, bd, blk, c0, i0, fn, ty, args, l, caps, n, u, vk, P, hfr, hB, hb, hr, htys, hblk,
    hc0, hi0, hcl, hkd, hp, hch, hkl, hinv, hvw, hpm, hid, hfo, hlt, hPn, hpr, hus, hmrS,
    hT, hef⟩ := h
  exact ⟨f, ws, bd, blk, c0, i0, fn, ty, args, l, caps, n, u, vk, P, hf.trans hfr, hB, hb, hr, htys,
    hblk, hc0, hi0, hcl, hkd, hp, hch, hkl,
    inv_move hinv ⟨ws, hf.trans hfr⟩ rfl rfl rfl hh hk hcp (by rw [hf]) hli (hsc := hsc)
      (hfh := fun he => absurd he (erefFree_none (erefFree_mono hef fun x hx => has_of_initOps args.toList _ x hx))),
    views_keep (hot := fun _ => othersHoldB_of_eq hfh hh) hvw rfl (fun l a h => .inl ⟨l, h⟩) (fun _ _ _ _ _ => keeps_of_eq (by rw [hh]))
      fun _ hc => ⟨keeps_of_eq (by rw [hh]), by rw [hcp]; exact hc⟩, hpm,
    fun p hp => Nat.lt_of_lt_of_le (hid p hp) hn, hfo, hlt, hPn, hpr,
    hus.imp id fun h => padS_congr h hh hct,
    fun hm => (hmrS hm).imp id fun ⟨hkf, hlk⟩ => ⟨kontFresh_congr hkf hh hct, hlk⟩,
    freshTail_congr hT hfr (own_eq hinv.own hh hk hcp hf (by apply linsUp_of_eq; rw [hli]))
      (by rw [hh, hk]; exact hinv.ksz) hh hk hcp hf hli hct hn hsc hrt hsz hfh, hef⟩

/-- The frame rule for `SleepF` (U5g.3): a step of another task keeps the cells of the
stack and of the fresh records of the task, keeps these records, and makes no new fresh
record of the task. -/
theorem sleepF_keep {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {S S' : State} (h : SleepF env tys B ann S)
    (hfr' : S'.frames = S.frames) (hcur : S'.cur = S.cur)
    (hK : ∀ w ∈ S.frames ++ contFrames S, ∀ (l : LocalId) (a : Addr), w.cellOf l = some a →
      Keeps S S' a ∧ S'.kept.getD a false = S.kept.getD a false ∧ LinKeepAt S S' a)
    (hkc : ∀ a : Addr, S.capture.getD a false = true →
      Keeps S S' a ∧ S'.capture.getD a false = true)
    (hown' : OwnInv S') (hks' : S'.kept.size ≤ S'.heap.size)
    (hct : S.conts.size ≤ S'.conts.size) (hnid : S.nextId ≤ S'.nextId)
    (hcd : ∀ j h, ClauseDone S j h → ClauseDone S' j h) (hsco : ScopesKeep S S')
    (hro : RootOf S' = RootOf S ∨ RootOf S' = lastBody S.frames)
    (hsz : S.sims.size ≤ S'.sims.size) (hot : OthersHoldB S S') (hkm : KMineUp S S')
    (hkr : ∀ (k : Nat) (r : ContRec), S.conts[k]? = some r → r.st = .fresh → r.owner = S.cur →
      S'.conts[k]? = some r)
    (hback : ∀ (k : Nat) (r' : ContRec), S'.conts[k]? = some r' → r'.st = .fresh →
      r'.owner = S.cur → S.conts[k]? = some r')
    (hNS : NFSettled S') :
    SleepF env tys B ann S' := by
  obtain ⟨f, ws, bd, blk, c0, i0, fn, ty, args, l, caps, n, u, vk, P, hfr, hB, hb, hr, htys, hblk,
    hc0, hi0, hcl, hkd, hp, hch, hkl, hinv, hvw, hpm, hid, hfo, hlt, hPn, hpr, hus, hmrS,
    hT, hef⟩ := h
  have hf : SFrame.code f ∈ S.frames ++ contFrames S := by
    rw [hfr]; exact List.mem_append_left _ (List.mem_cons_self ..)
  have hws : ∀ w ∈ ws, w ∈ S.frames ++ contFrames S := fun w hw => by
    rw [hfr]; exact List.mem_append_left _ (List.mem_cons_of_mem _ hw)
  have hfK : ∀ (l : LocalId) (a : Addr), f.cells[l]? = some (some a) → Keeps S S' a :=
    fun l a ha => (hK _ hf l a ((cellOf_code f l a).mpr ha)).1
  have hkont : ∀ (a : Addr) (kl : LocalId), f.cells[kl]? = some (some a) →
      (∀ (k : Nat) (r : ContRec), S.conts[k]? = some r → r.st = .fresh → r.owner = S.cur →
        S.heap[a]? = some (some (.kont k))) →
      ∀ (k : Nat) (r : ContRec), S'.conts[k]? = some r → r.st = .fresh → r.owner = S'.cur →
        S'.heap[a]? = some (some (.kont k)) := fun a kl ha h6 k r hk hst ho =>
    keeps_kont (hfK kl a ha) (h6 k r (hback k r hk hst (hcur ▸ ho)) hst (hcur ▸ ho))
  have hne' : ¬ ERefIn tys bd ((i0.run (stmtsInit blk blk.stmts.size)).run (operandsInit args)) :=
    erefFree_none (erefFree_mono hef fun x hx => has_of_initOps args.toList _ x hx)
  exact ⟨f, ws, bd, blk, c0, i0, fn, ty, args, l, caps, n, u, vk, P, hfr'.trans hfr, hB, hb, hr,
    htys, hblk, hc0, hi0, hcl, hkd, hp, hch, hkl,
    inv_keep (hbs := fun he => absurd he hne') (hot := fun he => absurd he hne') (hkm := hkm)
      hinv ⟨ws, hfr'.trans hfr⟩
      (fun l a ha => ⟨(hK _ hf l a ((cellOf_code f l a).mpr ha)).1,
        (hK _ hf l a ((cellOf_code f l a).mpr ha)).2.1⟩) hks' (by rw [hfr', hfr])
      (fun w hw l a ha => (hK w (by rw [hfr] at hw; exact hws w hw) l a ha).1) hown' hkc
      (fun l a ha => (hK _ hf l a ((cellOf_code f l a).mpr ha)).2.2) hct hsco,
    views_keep (hot := fun _ => hot) hvw rfl (fun l a h => .inl ⟨l, h⟩)
      (fun w hw y a hy => (hK w (hws w hw) y a hy).1) hkc, hpm,
    fun p hp => Nat.lt_of_lt_of_le (hid p hp) hnid, hfo, hlt, hPn, hpr,
    hus.imp id fun ⟨hst, p, pblk, st, kl, a, h1, h2, h3, h4, h5, h6⟩ =>
      ⟨hst, p, pblk, st, kl, a, h1, h2, h3, h4, h5, hkont a kl h5 h6⟩,
    fun hm => (hmrS hm).imp id fun ⟨⟨kl, t, a, h1, h2, h6⟩, hlk⟩ =>
      ⟨⟨kl, t, a, h1, h2, hkont a kl h2 h6⟩, hlk⟩,
    freshTail_keepV hT hfr hfr' hcur
      (fun w hw l a ha => hK w ((List.mem_append.mp hw).elim (fun h => hws w h)
        (fun h => List.mem_append_right _ h)) l a ha)
      hkc hks' hown' hct hkr hback hNS hcd hkm hnid hsco hro hsz hot, hef⟩

/-- The cells of the fresh record of a stack with `SleepF` are addresses of the heap. -/
theorem sleepF_ltC {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} (h : SleepF env tys B ann s) :
    ∀ w ∈ contFrames s, ∀ (l : LocalId) (a : Addr), w.cellOf l = some a → a < s.heap.size := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, hT, -⟩ := h
  exact fun w hw => freshTail_lt hT w (List.mem_append_right _ hw)

/-- The frames of a stack with `SleepF` are code frames and marks. -/
theorem sleepF_code {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} (h : SleepF env tys B ann s) :
    AllCode s.frames := by
  obtain ⟨F, ws, bd, blk, c0, i0, fn, ty, args, l, caps, n, u, vk, P, hfr, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -, -, -, hT, hef⟩ := h
  obtain ⟨k, r, f0, Q, i, c, o, g, fs, hws, -, hwg, -, hcg, -⟩ := hT
  have hfsC : AllCode fs := chain_code_nl hcg fun hl => hwg.not_leaf hl
  rw [hfr, hws]
  intro w hw
  simp only [List.mem_cons] at hw
  rcases hw with rfl | rfl | rfl | hw
  · exact .inl ⟨F, rfl⟩
  · exact .inr (.inr (.inl ⟨k, rfl⟩))
  · exact .inl ⟨g, rfl⟩
  · exact hfsC w hw

/-- With no simulation, a stack with `SleepF` has no `sim` mark. -/
theorem sleepF_noSim {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State}
    (hz : s.sims.size = 0) (h : SleepF env tys B ann s) : NoSimD s.frames := by
  obtain ⟨F, ws, bd, blk, c0, i0, fn, ty, args, l, caps, n, u, vk, P, hfr, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -, -, -, hT, hef⟩ := h
  obtain ⟨k, r, f0, Q, i, c, o, g, fs, hws, -, -, -, hcg, -⟩ := hT
  rw [hfr, hws]
  refine noSimD_cons (fun _ _ e => by cases e) rfl (noSimD_cons (fun _ _ e => by cases e) rfl
    (noSimD_cons (fun _ _ e => by cases e) rfl (chain_noSim hz _ fs _ _ (Nat.le_refl _) hcg)))

/-- Each clause mark of a chain with no unwinding is the mark of a continuation that is
done. -/
theorem chain_clauseDone {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} : ∀ (n : Nat) (ws : List SFrame) (b : BodyId)
    (he : HEnv), ws.length ≤ n → Chain env tys B ann s b he ws →
    (∀ w ∈ ws, isUnwind w = false) → ∀ j, SFrame.clause j ∈ ws → ∃ h, ClauseDone s j h
  | 0, ws, _, _, hn, _, _, j, hj => by
    have : ws.length = 0 := Nat.le_zero.mp hn
    rw [List.length_eq_zero_iff.mp this] at hj; cases hj
  | n + 1, ws, b, he, hn, hc, hu, j, hj => by
    rcases chain_cases hc with rfl | ⟨g, fs, -, hcf, hcase⟩ | ⟨W, ab, af, p, k, rest', rfl, -⟩
    · cases hj
    · have hfs : fs.length + 1 ≤ ws.length := by
        rcases hcase with ⟨rfl, -⟩ | ⟨_, _, _, rfl, -⟩ | ⟨_, rfl, -⟩ | ⟨_, rfl, -⟩ |
          ⟨_, _, rfl, -⟩ | ⟨_, _, rfl, -⟩ <;> simp
      have hfm : ∀ w ∈ fs, w ∈ ws := by
        intro w hw
        rcases hcase with ⟨rfl, -⟩ | ⟨_, _, _, rfl, -⟩ | ⟨_, rfl, -⟩ | ⟨_, rfl, -⟩ |
          ⟨_, _, rfl, -⟩ | ⟨_, _, rfl, -⟩ <;> simp [hw]
      have ih := chain_clauseDone n fs g.body g.henv (by omega) hcf
        (fun w hw => hu w (hfm w hw)) j
      rcases hcase with ⟨rfl, -⟩ | ⟨_, _, _, rfl, -⟩ | ⟨k, rfl, hcd, -⟩ | ⟨_, rfl, -⟩ |
          ⟨_, _, rfl, -⟩ | ⟨_, _, rfl, -⟩
      · rcases List.mem_cons.mp hj with e | hj
        · cases e
        · exact ih hj
      · simp only [List.mem_cons] at hj
        rcases hj with e | e | hj
        · cases e
        · cases e
        · exact ih hj
      · simp only [List.mem_cons] at hj
        rcases hj with e | e | hj
        · cases e; exact ⟨_, hcd⟩
        · cases e
        · exact ih hj
      · simp only [List.mem_cons] at hj
        rcases hj with e | e | hj
        · cases e
        · cases e
        · exact ih hj
      · simp only [List.mem_cons] at hj
        rcases hj with e | e | hj
        · cases e
        · cases e
        · exact ih hj
      · simp only [List.mem_cons] at hj
        rcases hj with e | e | hj
        · cases e
        · cases e
        · exact ih hj
    · exact absurd (hu _ (List.mem_cons_self ..)) (by simp [isUnwind])

/-- The common part of an interrupt of a task that sleeps in a clause whose continuation
is fresh (U5g.3 part A4): a fire of a timeout or a cancel. The new unwinding `A` holds the
clause frame `F`, the clause mark of `k` and frames below it. The virtual state has
`UnwInvR`, and each invariant `UnwV` of the virtual state gives `UnwTF0`. -/
theorem sleepF_unw {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} (hP : ProgFrag env tys B ann) (hab : AllAbort env tys B)
    {W S' : State} (hS : SleepF env tys B ann W) (hO : Others W)
    {A rest : List SFrame} {af : After} (hnd : ∀ v, af ≠ .deliver v)
    (hWf : W.frames = A ++ rest) (hlen : 3 ≤ A.length)
    (hS'e : ∃ E SC, S' =
      { W with expired := E, scopes := SC, frames := .unwind A [] af false [] :: rest })
    (hsk : ScopesKeep W S') :
    ∃ (F : Frame) (k : Nat) (r : ContRec) (W1 : List SFrame),
      A = .code F :: .clause k :: W1 ∧ W.conts[k]? = some r ∧ r.st = .fresh ∧
      UnwInvR env af rest (vOf S' [.code F] W1 rest af true k r) ∧
      (vOf S' [.code F] W1 rest af true k r).kept.size ≤
        (vOf S' [.code F] W1 rest af true k r).heap.size ∧
      KMineUp W (vOf S' [.code F] W1 rest af true k r) ∧
      S'.conts[k]? = some r ∧ r.owner = S'.cur ∧ SFrame.clause k ∉ r.frames ∧ SFrame.clause k ∉ W1 ∧
      (DropG env S' F ∨ PadG env S' F k r (W1 ++ rest)) ∧
      (UnwV env tys B ann (vOf S' [.code F] W1 rest af true k r) →
        UnwTF0G (fun _ _ _ _ _ _ => True) env tys B ann S') ∧
      OthersKept W S' ∧ CellsFrom W S' ∧ BgKeep W S' := by
  obtain ⟨F, ws, bd, blk, c0, i0, fn, ty, args, l, caps, n, u, vk, P0, hfr, hB, hb, hr, htys, hblk,
    hc0, hi0, hcl, hkd, hp, hch, hkl, hinv, hvw, hpm, hid, hfo, -, -, -, hpad, -, hT, -⟩ := hS
  have hWlt := freshTail_lt hT
  obtain ⟨k, r, f0, Q, i, c, o, g, fs, hws, hd, hwg, hhe, hcg, hk, hrst, hrm, hrf, hcf, hoth, hpk,
    hcq, hcl0, hQ⟩ := hT
  have hfsC : AllCode fs := chain_code_nl hcg fun hl => hwg.not_leaf hl
  obtain ⟨E, SC, hS'⟩ := hS'e
  have hLn : S'.nextId = W.nextId := by rw [hS']
  have hsplit : ∃ P, A = .code F :: .clause k :: .code g :: P ∧ fs = P ++ rest := by
    rw [hfr, hws] at hWf
    rcases A with _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, P⟩⟩⟩
    · simp at hlen
    · simp at hlen
    · simp at hlen
    · simp only [List.cons_append, List.cons.injEq] at hWf
      obtain ⟨rfl, rfl, rfl, e⟩ := hWf
      exact ⟨P, rfl, e⟩
  obtain ⟨P, rfl, rfl⟩ := hsplit
  -- The parts of `S'`.
  have hSf : S'.frames = .unwind ([.code F] ++ .clause k ::
      (.code g :: P)) [] (af) false [] :: rest := by
    rw [hS']; simp
  have hSc : S'.conts = W.conts := by rw [hS']
  have hSh : S'.heap = W.heap := by rw [hS']
  have hSk : S'.kept = W.kept := by rw [hS']
  have hScp : S'.capture = W.capture := by rw [hS']
  have hSl : S'.lins = W.lins := by rw [hS']
  have hk' : S'.conts[k]? = some r := by rw [hSc]; exact hk
  have hkowS : r.owner = S'.cur := by rw [hS']; exact hQ.2.2
  let V0 := vOf S' [.code F] (.code g :: P) rest (af) true k r
  have hVf : V0.frames = .unwind ([.code F] ++ r.frames ++ (.code g :: P)) []
      (af) true [] :: rest := rfl
  have hV0h : V0.heap = W.heap := hSh
  have hV0k : V0.kept = W.kept := hSk
  have hV0cp : V0.capture = W.capture := hScp
  have hV0l : V0.lins = W.lins := hSl
  have hV0t : taskFrames V0 = taskFrames W := by
    show taskFrames (inlK S' k r _) = _
    rw [taskFrames_inlK hk' hrst]
    subst hS'; rfl
  have hV0c : ∀ j, j ≠ k → V0.conts[j]? = W.conts[j]? := fun j e => by
    show (inlK S' k r _).conts[j]? = _
    rw [inlK_ne e, hSc]
  have hV0k' : V0.conts[k]? = some { r with st := .dropped, frames := [] } := by
    show (inlK S' k r _).conts[k]? = _
    rw [inlK_conts]; simp [hk']
  have hV0z : V0.conts.size = W.conts.size := by
    show (inlK S' k r _).conts.size = _
    rw [inlK_size, hSc]
  have hcV : ∀ w ∈ contFrames V0, w ∈ contFrames W := by
    intro w hw
    have hw' : w ∈ contFrames S' := (contFrames_inlK hk').mpr (.inr hw)
    rw [← contFrames_of_conts hSc (by rw [hS'])]; exact hw'
  -- The frames of the virtual stack.
  let Wl : List SFrame := .code F :: (r.frames ++ (.code g :: (P ++ rest)))
  have hWl : ([.code F] ++ r.frames ++ (.code g :: P)) ++ rest = Wl := by
    simp [Wl]
  have hWlW : ∀ w ∈ Wl, w ∈ W.frames ∨ w ∈ contFrames W := by
    intro w hw
    simp only [Wl, List.mem_cons, List.mem_append] at hw
    rcases hw with rfl | hw | hw
    · exact .inl (by rw [hfr]; exact List.mem_cons_self ..)
    · exact .inr (by rw [hcf]; exact hw)
    · refine .inl ?_
      rw [hfr, hws]
      simp only [List.mem_cons, List.mem_append] at hw ⊢
      exact .inr (.inr hw)
  -- The code frames have `FrameU`, the other frames are marks.
  have hacQ : ∀ w ∈ Q ++ .handle i c o :: .code g :: (P ++ rest),
      isUnwind w = false := by
    intro w hw
    rcases List.mem_append.mp hw with hw | hw
    · exact hQ.1 w hw
    simp only [List.mem_cons] at hw
    rcases hw with rfl | rfl | hw
    · rfl
    · rfl
    · exact hfsC.noU w hw
  have hFUW : ∀ w ∈ Wl, (∃ f, w = .code f ∧ FrameU env W f) ∨ MarkU W w := by
    intro w hw
    simp only [Wl, List.mem_cons, List.mem_append] at hw
    rcases hw with rfl | hw | hw
    · exact .inl ⟨F, rfl, frameInv_U hinv hb (hab.1 _ _ hB hb) hr hfo⟩
    · rw [hrf] at hw
      rcases List.mem_cons.mp hw with rfl | hw
      · obtain ⟨hB0, hfo0, bd0, c', i', hb0, hinv0⟩ := parkedT_inv hpk
        refine .inl ⟨f0, rfl, frameU_keep (frameInv_U hinv0 hb0 (hab.1 _ _ hB0 hb0)
          (hP.body _ hB0).choose_spec.2.2 hfo0) (fun _ _ _ => keeps_of_eq rfl)
          (fun _ _ _ => linKeepAt_of_eq rfl)⟩
      · exact chain_U hP hab _ f0.body f0.henv hcq hacQ w (by
          rcases List.mem_append.mp hw with hw | hw
          · exact List.mem_append_left _ hw
          · simp only [List.mem_singleton] at hw; subst hw; simp)
    · exact chain_U hP hab _ f0.body f0.henv hcq hacQ w (by
        rcases hw with rfl | hw
        · simp
        · simp [hw])
  have hVsm : V0.sims = W.sims := by
    show S'.sims = _; rw [hS']
  have hSu : S'.cur = W.cur := by rw [hS']
  have hV0u : V0.cur = W.cur := hSu
  have hkmV : KMineUp W V0 :=
    KMineUp.trans (KMineUp.of_eq hSc hSu) kmineUp_inlK (Nat.le_of_eq (congrArg Array.size hSc).symm)
  have hFV : FramesU env V0 Wl := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine own_cells hinv.own hV0h hV0k hV0cp (fun a ha => .inl ?_) (linsUp_of_eq hV0l)
        (Nat.le_of_eq (by simp [hV0z]))
      rcases ha with ⟨w, hw, x, hx⟩ | ⟨w, hw, x, hx⟩
      · rcases hWlW w hw with h1 | h1
        · exact .inl ⟨w, h1, x, hx⟩
        · exact .inr ⟨w, park_of_cont h1, x, hx⟩
      · rcases List.mem_append.mp hw with hw | hw
        · exact .inr ⟨w, park_of_cont (hcV w hw), x, hx⟩
        · exact .inr ⟨w, List.mem_append_right _ (hV0t ▸ hw), x, hx⟩
    · rw [hcf] at hd
      obtain ⟨h1, h2⟩ := List.pairwise_cons.mp hd
      exact List.pairwise_cons.mpr ⟨fun w hw => h1 w (List.mem_cons_of_mem _ hw),
        (List.pairwise_cons.mp h2).2⟩
    · intro w hw
      rcases hFUW w hw with ⟨f, rfl, hf⟩ | hm
      · exact .inl ⟨f, rfl, frameU_keep hf (fun _ _ _ => keeps_of_eq (by rw [hV0h]))
          (fun _ _ _ => linKeepAt_of_eq hV0l)
          (fun t ht => by show ResT S' t; exact ht.keep hsk) hkmV (Nat.le_of_eq hV0z.symm)⟩
      · refine .inr ?_
        rcases hm with hm | ⟨j, r', rfl, hj, hjk⟩ | hm | ⟨si, rfl, hsi⟩ | ⟨sid, sc, rfl, hsc, how⟩ |
          ⟨sid, ts, h0, sc, rfl, hsc, how⟩
        rotate_left 3
        · exact .inr (.inr (.inr (.inl ⟨si, rfl, by rw [hVsm]; exact hsi⟩)))
        · obtain ⟨sc', h1, h2, -⟩ := hsk.2.2.1 sid sc hsc
          exact .inr (.inr (.inr (.inr (.inl ⟨sid, sc', rfl, h1, by rw [h2, hV0u]; exact how⟩))))
        · obtain ⟨sc', h1, h2, -⟩ := hsk.2.2.1 sid sc hsc
          exact .inr (.inr (.inr (.inr (.inr ⟨sid, ts, h0, sc', rfl, h1, by rw [h2, hV0u]; exact how⟩))))
        · exact .inl hm
        · by_cases e : j = k
          · subst e; exact .inr (.inl ⟨j, _, rfl, hV0k', KMine.of_st hV0k' (by simp)⟩)
          · exact .inr (.inl ⟨j, r', rfl, by rw [hV0c j e]; exact hj, fun x hx hst =>
              (hjk x (by rw [← hV0c j e]; exact hx) hst).trans hV0u.symm⟩)
        · exact .inr (.inr (.inl hm))
    · intro j r' hj ho
      by_cases e : j = k
      · subst e
        rw [hV0k'] at hj; cases hj
        exact settled_dropped rfl rfl
      · rw [hV0c j e] at hj
        exact hoth j r' e hj (by rw [hV0u] at ho; exact ho)
    · refine others_of_clW hO hV0t (by rw [hV0h]) fun a ⟨w, hw, x, hx⟩ => ?_
      rcases List.mem_append.mp hw with hw | hw
      · rcases hWlW w hw with h1 | h1
        · exact ⟨w, List.mem_append_left _ h1, x, hx⟩
        · exact ⟨w, List.mem_append_right _ h1, x, hx⟩
      · exact ⟨w, List.mem_append_right _ (hcV w hw), x, hx⟩
    · -- The lent cells of a frame are cells of a frame below it (stage UL, P6 part 2).
      have hLc : LentIn (r.frames ++ (.code g :: (P ++ rest))) := by
        obtain ⟨-, -, bd0, c0', i0', -, hinv0⟩ := parkedT_inv hpk
        rw [hrf]
        simp only [List.cons_append, List.append_assoc, List.nil_append]
        exact lentIn_code (lentIn_head hinv0 rfl) (chain_lentIn _ _ _ _ (Nat.le_refl _) hcq)
      refine lentIn_code (fun l' hl' => ?_) hLc
      obtain ⟨x, hx, w, hw, l'', hl''⟩ := lentIn_head hinv hfr l' hl'
      refine ⟨x, hx, w, ?_, l'', hl''⟩
      rw [hws] at hw
      rcases List.mem_cons.mp hw with rfl | hw
      · simp [SFrame.cellOf] at hl''
      · exact List.mem_append_right _ hw
  have hU : UnwInvR env (af) rest V0 :=
    unwInvR_one (fs := [.code F] ++ r.frames ++ (.code g :: P)) (ab := [])
      (pre := true) hVf abVs_nil (.inr rfl) (by rw [hWl]; exact hFV)
  have hks' : V0.kept.size ≤ V0.heap.size := by rw [hV0k, hV0h]; exact hinv.ksz
  -- The clause mark `k` is not in the chain below the handler.
  have hnotk : SFrame.clause k ∉ Q ++ .handle i c o :: .code g :: (P ++ rest) :=
    fun hm => by
      obtain ⟨_, r', hr', h1, -⟩ := chain_clauseDone _ _ f0.body f0.henv (Nat.le_refl _) hcq hacQ k hm
      rw [hk] at hr'; cases hr'; exact h1 hrst
  have hnk : SFrame.clause k ∉ r.frames := by
    intro hm
    rw [hrf] at hm
    rcases List.mem_cons.mp hm with e | hm
    · cases e
    rcases List.mem_append.mp hm with hm | hm
    · exact hnotk (List.mem_append_left _ hm)
    · simp only [List.mem_singleton] at hm; cases hm
  have hnw : SFrame.clause k ∉ (SFrame.code g :: P) := by
    intro hm
    refine hnotk (List.mem_append_right _ (List.mem_cons_of_mem _ ?_))
    rcases List.mem_cons.mp hm with e | hm
    · cases e
    · exact List.mem_cons_of_mem _ (List.mem_append_left _ hm)
  have hGd : DropG env S' F ∨ PadG env S' F k r (.code g :: (P ++ rest)) := by
    rcases hpad with ⟨hus, hunw⟩ | ⟨hst, p, pblk, st, kl, a, hp, hpb, hst0, hkd', hcl', hall⟩
    · refine .inl ⟨bd, hb, .inr fun blk' hb' _ => ?_, hfo, fun a ha => ?_⟩
      · rw [hblk] at hb'; cases hb'; exact hus
      · obtain ⟨l', hl'⟩ := mem_ownList ha
        obtain ⟨-, v, hv, hcv⟩ := hinv.live l' a hl'
        exact ⟨v, by rw [hSh]; exact hv, cellVal_unw hcv (hunw l')⟩
    · refine .inr ⟨bd, blk, p, pblk, st, kl, a, hb, hch, hblk, Nat.le_of_eq hst.symm, hp, hpb, hst0,
        hkd', hcl', by rw [hSh]; exact hall k r hk hrst hQ.2.2, ?_⟩
      refine ⟨by rw [hrf]; exact List.cons_ne_nil _ _, fun l' hl' => ?_⟩
      obtain ⟨x, hx, w, hw, l'', hl''⟩ := lentIn_head hinv hfr l' hl'
      refine ⟨x, hx, w, ?_, l'', hl''⟩
      rw [hws] at hw
      rcases List.mem_cons.mp hw with rfl | hw
      · simp [SFrame.cellOf] at hl''
      · exact hw
  refine ⟨F, k, r, .code g :: P, rfl, hk, hrst, hU, hks', hkmV, hk', hkowS, hnk, hnw,
    hGd, fun hV => ⟨[.code F], .code g :: P, rest, af,
    false, k, r, hSf, hnd, hk', hrst, hkowS, hnk, hnw, trivial, .inr ⟨F, rfl, hGd⟩, hV⟩, ?_, ?_, ?_⟩
  · exact othersKept_of_eq hSh hSk hSl
  · intro w hw l' a ha
    refine .inl ?_
    have hcS : contFrames S' = contFrames W := contFrames_of_conts hSc (by rw [hS'])
    rw [hSf, hcS] at hw
    rcases List.mem_append.mp hw with hw | hw
    · rcases List.mem_cons.mp hw with rfl | hw
      · obtain ⟨w', hw', l'', hl''⟩ := cellOf_unwind_mem ha
        refine ⟨w', List.mem_append_left _ ?_, l'', hl''⟩
        rw [hfr, hws]
        simp only [List.cons_append, List.mem_cons, List.mem_append, List.nil_append] at hw' ⊢
        rcases hw' with e | e | e | e
        · exact .inl e
        · exact .inr (.inl e)
        · exact .inr (.inr (.inl e))
        · exact .inr (.inr (.inr (.inl e)))
      · refine ⟨w, List.mem_append_left _ ?_, l', ha⟩
        rw [hfr, hws]
        simp [hw]
    · exact ⟨w, List.mem_append_right _ hw, l', ha⟩
  · refine ⟨fun a hca => ⟨keeps_of_eq (by rw [hSh]), by rw [hScp]; exact hca⟩,
      Nat.le_of_eq (by rw [hSc]), Nat.le_of_eq hLn.symm, fun j _ hj => ?_, hsk,
      Nat.le_of_eq (by rw [hS']), templEq_of_conts hSc (by rw [hS']), KMineAll.of_eq hSc⟩
    obtain ⟨r', hr', h1, h2⟩ := hj
    exact ⟨r', by rw [hSc]; exact hr', h1, h2⟩

/-- The unwinding of a fire of a mark below a task that sleeps in a clause whose
continuation is fresh (U5g.3 part A4): the frames of `W` are `P ++ mk :: rest`, and the
state `S'` has the unwinding of `P ++ [mk]` with the failure of the mark on top of `rest`.
Then `S'` has `UnwTF0`. The scheduler uses this lemma at the fire, and again when the
unwinding waited for children (`FreshW`). -/
theorem sleepF_fire {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} (hP : ProgFrag env tys B ann) {W S' : State}
    (hS : SleepF env tys B ann W) (hO : Others W) {P rest : List SFrame} {mk : SFrame}
    {m : String} {h : HEnv} (hWf : W.frames = P ++ mk :: rest) (hmkI : IntMark mk)
    (hpre : ∀ x ∈ P, isUnwind x = false) (htm : TmOk env tys B)
    (hg : ∀ g fs, rest = .code g :: fs → h = g.henv ∧ AtMark env g)
    (hS'e : ∃ E SC, S' = { W with expired := E, scopes := SC, frames := .unwind (P ++ [mk]) [] (.fail m h) false [] :: rest })
    (hsk : ScopesKeep W S') (hfh : ∀ b, ForkHeld W b → ForkHeld S' b) :
    UnwTF0G (fun _ _ _ _ _ _ => True) env tys B ann S' ∧ OthersKept W S' ∧ CellsFrom W S' ∧ BgKeep W S' := by
  obtain ⟨E0, SC0, hS'⟩ := hS'e
  have hS0 := hS
  obtain ⟨F, ws, bd, blk, c0, i0, fn, ty, args, l, caps, n, u, vk, P0, hfr, hB, hb, hr, htys, hblk,
    hc0, hi0, hcl, hkd, hp, hch, hkl, hinv, hvw, hpm, hid, hfo, -, -, -, hpad, -, hT, -⟩ := hS0
  obtain ⟨k, r, f0, Q, i, c, o, g, fs, hws, hd, hwg, hhe, hcg, hk, hrst, hrm, hrf, hcf, hoth, hpk,
    hcq, hcl0, hQ⟩ := hT
  have hfsC : AllCode fs := chain_code_nl hcg fun hl => hwg.not_leaf hl
  have hsplit : ∃ P1, P = .code F :: .clause k :: .code g :: P1 ∧
      fs = P1 ++ mk :: rest := by
    rw [hfr, hws] at hWf
    rcases P with _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, P1⟩⟩⟩
    · rcases hmkI with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> simp at hWf
    · rcases hmkI with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> simp at hWf
    · rcases hmkI with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> simp at hWf
    · simp only [List.cons_append, List.cons.injEq] at hWf
      obtain ⟨rfl, rfl, rfl, e⟩ := hWf
      exact ⟨P1, rfl, e⟩
  obtain ⟨P, rfl, rfl⟩ := hsplit
  have hpreP : ∀ x ∈ P, isUnwind x = false := fun x hx => hpre x (by simp [hx])
  obtain ⟨g2, fs2, hrest, hcf2, ⟨b', hwg2⟩, -⟩ :=
    chain_mark (P ++ mk :: rest).length (P ++ mk :: rest) g.body g.henv (Nat.le_refl _) hcg P mk rest
      hmkI rfl hpreP
  obtain ⟨hhg, hat2⟩ := hg g2 fs2 hrest
  have hab : AllAbort env tys B := htm.1
  obtain ⟨F', k', r', W1, hA, hk', -, hU, hks', hkmV, -, -, -, -, -, hmk, hOK, hCF, hBG⟩ :=
    sleepF_unw hP hab hS hO (A := .code F :: .clause k :: .code g :: (P ++ [mk]))
      (fun _ e => by cases e) (by rw [hWf]; simp) (by simp) ⟨_, _, hS'⟩ hsk
  simp only [List.cons.injEq, SFrame.code.injEq, SFrame.clause.injEq] at hA
  obtain ⟨rfl, rfl, rfl⟩ := hA
  rw [hk] at hk'; cases hk'
  let V0 := vOf S' [.code F] (.code g :: (P ++ [mk])) rest (.fail m h) true k r
  have hV0h : V0.heap = W.heap := by show S'.heap = _; rw [hS']
  have hV0k : V0.kept = W.kept := by show S'.kept = _; rw [hS']
  have hV0cp : V0.capture = W.capture := by show S'.capture = _; rw [hS']
  have hV0l : V0.lins = W.lins := by show S'.lins = _; rw [hS']
  have hV0z : V0.conts.size = W.conts.size := by
    show (inlK S' k r _).conts.size = _
    rw [inlK_size, hS']
  have hV0c : ∀ j, j ≠ k → V0.conts[j]? = W.conts[j]? := fun j e => by
    show (inlK S' k r _).conts[j]? = _
    rw [inlK_ne e, hS']
  have hV : UnwT env tys B V0 ∨ UnwTH env tys B ann V0 := by
    by_cases hno : ∀ e, failEff env = some e → findH rest e (failOp env e) h = none
    · exact .inl ⟨_, h, rest, hU, hks', htm, hno, by rw [hrest]; simp,
        by rw [hrest]; exact botFits_code hcf2⟩
    have hU2 : UnwInvR env (.fail m g2.henv) (.code g2 :: fs2) V0 := hhg ▸ hrest ▸ hU
    have hown' := unwInvR_own hU2
    have hh : ∀ w ∈ (SFrame.code g2 :: fs2), ∀ (l : LocalId) (a : Addr), w.cellOf l = some a →
        Keeps W V0 a ∧ V0.kept.getD a false = W.kept.getD a false := fun _ _ _ a _ =>
      ⟨keeps_of_eq (by rw [hV0h]), by rw [hV0k]⟩
    have hkc : ∀ a : Addr, W.capture.getD a false = true →
        Keeps W V0 a ∧ V0.capture.getD a false = true := fun a hca =>
      ⟨keeps_of_eq (by rw [hV0h]), by rw [hV0cp]; exact hca⟩
    have hsub : ∀ w ∈ (SFrame.code g2 :: fs2), w ∈ V0.frames ∨ w ∈ contFrames V0 :=
      fun w hw => .inl (unwInvR_rest hU2 w hw)
    have hct : W.conts.size ≤ V0.conts.size := Nat.le_of_eq hV0z.symm
    have hsc : ScopesKeep W V0 := hsk
    have hrt : RootOf V0 = RootOf W := by
      show RootOf S' = _; rw [hS']; rfl
    have hcs : ∀ j h, ClauseDone W j h → ClauseDone V0 j h := by
      rintro j h0 ⟨r', hr', h1, h2⟩
      by_cases e : j = k
      · subst e; rw [hk] at hr'; cases hr'; exact absurd hrst h1
      · exact ⟨r', by rw [hV0c j e]; exact hr', h1, h2⟩
    have hnid : W.nextId ≤ V0.nextId := by
      show W.nextId ≤ S'.nextId; subst hS'; exact Nat.le_refl _
    have hsms : W.sims.size = V0.sims.size := by
      show _ = S'.sims.size; subst hS'; rfl
    have hobV : OthersHoldB W V0 :=
      othersHoldB_of_eq (fun b hb => (hfh b hb).congr rfl rfl (.of_eq rfl)) hV0h
    exact .inr ⟨_, g2, fs2, b', hU2,
      .inl (waits_keep (hob := hobV) (hkm := hkmV) g2 fs2 b' hwg2 hh hkc hks' hown' hsub
        (fun _ _ _ _ _ => linKeepAt_of_eq hV0l) hct hsc), hat2,
      chain_keep (hob := hobV) (hkm := hkmV) fs2 g2.body g2.henv hcf2 (fun w hw => hh w (List.mem_cons_of_mem _ hw)) hkc hks'
        hown' (fun w hw => hsub w (List.mem_cons_of_mem _ hw))
        (fun _ _ _ _ _ => linKeepAt_of_eq hV0l) hct hnid hcs hsc
        (fun h => h.of_eq hrt), hks', htm, htys⟩
  exact ⟨hmk (.ofTX hV), hOK, hCF, hBG⟩


/-- The end of an unwinding that starts at a task that sleeps in a clause whose
continuation is fresh (U5g.3 part A4): the unwinding ends the task (a cancel), or it
fails at the handler of a mark `mk` below the clause (an interrupt). -/
def FreshAfter (env : Env) (tys : Tys) (B : BodyId → Prop) (A rest : List SFrame)
    (af : After) : Prop :=
  (∃ r, af = .finish r ∧ EndR r ∧ rest = []) ∨
    ∃ (m : String) (h : HEnv) (P : List SFrame) (mk : SFrame), af = .fail m h ∧ A = P ++ [mk] ∧
      IntMark mk ∧ (∀ x ∈ P, isUnwind x = false) ∧ TmOk env tys B ∧
      ∀ g fs, rest = .code g :: fs → h = g.henv ∧ AtMark env g

/-- A task whose top frame is the first unwinding of a task that slept in a clause whose
continuation is fresh (U5g.3 part A4). The unwinding has not made its first step: it can
wait for the children of its scopes. The stack before the unwinding has `SleepF`, so the
frame rule of `SleepF` keeps the fact while other tasks run. -/
def FreshW (env : Env) (tys : Tys) (B : BodyId → Prop) (ann : BodyId → CellAnn × CellAnn)
    (S : State) : Prop :=
  ∃ (A rest : List SFrame) (af : After), S.frames = .unwind A [] af false [] :: rest ∧
    3 ≤ A.length ∧ SleepF env tys B ann { S with frames := A ++ rest } ∧ AllAbort env tys B ∧
    FreshAfter env tys B A rest af

/-- An interrupt or a cancel of a task with `SleepF` gives `FreshW`. -/
theorem FreshW.of_fire {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {W S' : State} (hS : SleepF env tys B ann W)
    {A rest : List SFrame} {af : After} (hWf : W.frames = A ++ rest) (hlen : 3 ≤ A.length)
    (hS'e : ∃ E SC, S' = { W with expired := E, scopes := SC, frames := .unwind A [] af false [] :: rest })
    (hsk : ScopesKeep W S') (hfh : ∀ b, ForkHeld W b → ForkHeld S' b)
    (hab : AllAbort env tys B) (haf : FreshAfter env tys B A rest af) :
    FreshW env tys B ann S' := by
  obtain ⟨E, SC, rfl⟩ := hS'e
  refine ⟨A, rest, af, rfl, hlen, ?_, hab, haf⟩
  exact sleepF_congr hS rfl rfl rfl hWf.symm rfl (contsSame_of_eq rfl) (Nat.le_refl _) hsk
    (.inl rfl) (Nat.le_refl _) fun b hb => (hfh b hb).congr rfl rfl

/-- A state of `FreshW` has `UnwTF0G` with no fact about the children. -/
theorem FreshW.unw {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} (hP : ProgFrag env tys B ann) {S : State}
    (h : FreshW env tys B ann S) (hO : Others S) : UnwTF0G (fun _ _ _ _ _ _ => True) env tys B ann S := by
  obtain ⟨A, rest, af, hfr, hlen, hS, hab, haf⟩ := h
  have hac : AllCode (A ++ rest) := sleepF_code hS
  have hAc : AllCode A := fun w hw => hac w (List.mem_append_left _ hw)
  have hOV : Others { S with frames := A ++ rest } :=
    others_of_clW hO rfl rfl fun a ha => by
      show ClW (S.frames ++ contFrames S) a
      rw [clW_app, hfr, clW_unwind_cons hAc]
      rw [clW_app] at ha
      change ClW (A ++ rest) a ∨ ClW (contFrames S) a at ha
      rw [clW_app] at ha
      rcases ha with (ha | ha) | ha
      · exact .inl (.inl ha)
      · exact .inl (.inr ha)
      · exact .inr ha
  have hSe : S = { { S with frames := A ++ rest } with expired := S.expired, scopes := S.scopes, frames := .unwind A [] af false [] :: rest } := by
    rw [← hfr]
  rcases haf with ⟨r, rfl, her, rfl⟩ | ⟨m, h, P, mk, rfl, rfl, hmk, hpre, htm, hg⟩
  · obtain ⟨F', k', r', W1, -, -, -, hU, hks', -, -, -, -, -, -, hmkU, -⟩ :=
      sleepF_unw hP hab hS hOV (A := A) (rest := []) (af := .finish r) (fun _ e => by cases e)
        (by simp) hlen ⟨_, _, hSe⟩ (ScopesKeep.refl _)
    exact hmkU (.inr (.inr ⟨⟨r, hU, hks', her⟩, hab⟩))
  · exact (sleepF_fire hP hS hOV (by simp) hmk hpre htm hg ⟨_, _, hSe⟩ (ScopesKeep.refl _)
      fun b hb => hb.congr rfl rfl).1

/-- A state of `FreshW` with no child to wait for has `UnwTF0` (P6 part 2). -/
theorem FreshW.unwN {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} (hP : ProgFrag env tys B ann) {S : State}
    (h : FreshW env tys B ann S) (hO : Others S) {A rest : List SFrame} {af : After}
    (hfr : S.frames = .unwind A [] af false [] :: rest) (hnp : NoPend S A) :
    UnwTF0 env tys B ann S := by
  refine (h.unw hP hO).mono fun X W1 k r pre h0 rest0 hf _ _ e => .inr ?_
  rw [hfr] at hf
  simp only [List.cons.injEq, SFrame.unwind.injEq] at hf
  obtain ⟨⟨rfl, -, -, -, -⟩, -⟩ := hf
  exact hnp

/-- A timeout that fires while a task sleeps in a clause whose continuation is fresh
(U5g.7 part 2): the outer mark is below the frame `g` of the handler. The fire unwinds the
clause frame `F`, which has no pad and no linear value (`DropG`), the clause mark and the
frames below it: the stack has `UnwTF`. -/
theorem int_sleepFW {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} (hP : ProgFrag env tys B ann) {W S' : State}
    (hS : SleepF env tys B ann W) (hO : Others W) (hso : ScopesOk env tys B W)
    (hL : IntFire W S') :
    ((UnwTF0G (fun _ _ _ _ _ _ => True) env tys B ann S' ∧ FreshW env tys B ann S') ∧ StillD W S') ∧ OthersStep W S' := by
  have hmL := markFrom_int hL
  have hLn := hL.nextId
  have hS0 := hS
  obtain ⟨F, ws, bd, blk, c0, i0, fn, ty, args, l, caps, n, u, vk, P0, hfr, hB, hb, hr, htys, hblk,
    hc0, hi0, hcl, hkd, hp, hch, hkl, hinv, hvw, hpm, hid, hfo, -, -, -, hpad, -, hT, -⟩ := hS0
  obtain ⟨k, r, f0, Q, i, c, o, g, fs, hws, hd, hwg, hhe, hcg, hk, hrst, hrm, hrf, hcf, hoth, hpk,
    hcq, hcl0, hQ⟩ := hT
  have hfsC : AllCode fs := chain_code_nl hcg fun hl => hwg.not_leaf hl
  obtain ⟨mk, m, h, xs, sc', pre, rest, hWf, hpre, hi, hS'⟩ := hL
  have hsplit : ∃ P, pre = .code F :: .clause k :: .code g :: P ∧
      fs = P ++ mk :: rest := by
    rw [hfr, hws] at hWf
    rcases pre with _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, P⟩⟩⟩
    · rcases hi with ⟨_, rfl, -⟩ | ⟨_, _, rfl | ⟨_, _, rfl⟩, -⟩ <;> simp at hWf
    · rcases hi with ⟨_, rfl, -⟩ | ⟨_, _, rfl | ⟨_, _, rfl⟩, -⟩ <;> simp at hWf
    · rcases hi with ⟨_, rfl, -⟩ | ⟨_, _, rfl | ⟨_, _, rfl⟩, -⟩ <;> simp at hWf
    · simp only [List.cons_append, List.cons.injEq] at hWf
      obtain ⟨rfl, rfl, rfl, e⟩ := hWf
      exact ⟨P, rfl, e⟩
  obtain ⟨P, rfl, rfl⟩ := hsplit
  have hpreP : ∀ x ∈ P, isUnwind x = false := fun x hx => hpre x (by simp [hx])
  obtain ⟨g2, fs2, hrest, hcf2, ⟨b', hwg2⟩, hmk2⟩ :=
    chain_mark (P ++ mk :: rest).length (P ++ mk :: rest) g.body g.henv (Nat.le_refl _) hcg P mk rest
      (hi.mark fun sid ts h' e => chain_noFork (P ++ mk :: rest) g.body g.henv hcg hfsC.noU mk
        (List.mem_append_right _ (List.mem_cons_self ..)) sid ts h' e) rfl hpreP
  obtain ⟨hhg, htm, hat2⟩ : h = g2.henv ∧ TmOk env tys B ∧ AtMark env g2 := by
    rcases hmk2 with ⟨id, rfl, h1, h2⟩ | ⟨sid, rfl, h1, sc0, h2, -, h3⟩
    · rcases hi with ⟨_, e, -⟩ | ⟨_, _, e | ⟨_, _, e⟩, -⟩
      · cases e; exact ⟨rfl, h2, .inl h1⟩
      · cases e
      · cases e
    · rcases hi with ⟨_, e, -⟩ | ⟨_, sc, e | ⟨_, _, e⟩, h4, h5, -, -, h6, -⟩
      · cases e
      · cases e
        rw [h2] at h4; cases h4
        obtain ⟨h7, h8, -⟩ := (hso sid _ h2).1 (by rw [h5]; simp)
        exact ⟨h6.symm.trans h3, h7.tmOk h8, .inr (.inl h1)⟩
      · cases e
  have hab : AllAbort env tys B := htm.1
  have hStill : StillD W S' := by
    subst hS'
    refine ⟨[], xs, ⟨?_, rfl⟩, .of_eq rfl, hi.up⟩
    simp [schedView, tmDels, tmKeep_nil, filter_all_true]
  obtain ⟨hU, hOK, hCF, hBG⟩ := sleepF_fire hP hS hO hWf (hi.mark fun sid ts h' e => chain_noFork
      (P ++ mk :: rest) g.body g.henv hcg hfsC.noU mk (List.mem_append_right _ (List.mem_cons_self ..))
      sid ts h' e) (fun x hx => hpre x hx) htm (fun g' fs' e => by rw [hrest] at e; cases e; exact ⟨hhg, hat2⟩)
    ⟨_, _, hS'⟩ hStill.scopesLe hStill.forkHeld
  have hW : FreshW env tys B ann S' :=
    FreshW.of_fire hS (A := (.code F :: .clause k :: .code g :: P) ++ [mk]) (rest := rest)
      (by rw [hWf]; simp) (by simp) ⟨_, _, hS'⟩ hStill.scopesLe hStill.forkHeld hab
      (.inr ⟨m, h, _, mk, rfl, rfl, hi.mark fun sid ts h' e => chain_noFork
        (P ++ mk :: rest) g.body g.henv hcg hfsC.noU mk (List.mem_append_right _ (List.mem_cons_self ..))
        sid ts h' e, fun x hx => hpre x hx, htm,
        fun g' fs' e => by rw [hrest] at e; cases e; exact ⟨hhg, hat2⟩⟩)
  exact ⟨⟨⟨hU, hW⟩, hStill⟩, hOK, hCF, hBG, hmL⟩

theorem int_sleepF {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} (hP : ProgFrag env tys B ann) {W S' : State}
    (hS : SleepF env tys B ann W) (hO : Others W) (hso : ScopesOk env tys B W)
    (hL : IntFire W S') :
    (UnwTF0G (fun _ _ _ _ _ _ => True) env tys B ann S' ∧ StillD W S') ∧ OthersStep W S' :=
  let h := int_sleepFW hP hS hO hso hL
  ⟨⟨h.1.1.1, h.1.2⟩, h.2⟩

/-- A timeout that fires while a task sleeps in a clause whose continuation is fresh
(U5g.7 part 2): `int_sleepF` for a fire of a timeout. -/
theorem late_sleepF {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} (hP : ProgFrag env tys B ann) {W S' : State}
    (hS : SleepF env tys B ann W) (hO : Others W) (hso : ScopesOk env tys B W)
    (hL : LateFire W S') :
    (UnwTF0G (fun _ _ _ _ _ _ => True) env tys B ann S' ∧ StillD W S') ∧ OthersStep W S' :=
  int_sleepF hP hS hO hso hL.int

/-- The marks of an abort are marks of the state before it. -/
theorem markFrom_aborted (W : State) (r : TaskRes) : MarkFrom W (abortedState W r) := by
  refine markFrom_flat (fun w hw => ?_) (fun x hx => .inl hx)
  change w ∈ flatU ([SFrame.unwind W.frames [] (.finish r) false []] ++ contFrames W) at hw
  rcases mem_flatU.mp hw with hw | ⟨fs1, ds, a1, p1, xs1, hu, hm⟩
  · rcases List.mem_append.mp hw with hw | hw
    · rw [List.mem_singleton.mp hw]; exact .inr (.inl rfl)
    · exact .inr (.inr (mem_flatU.mpr (.inl (List.mem_append_right _ hw))))
  · rcases List.mem_append.mp hu with hu | hu
    · simp only [List.mem_singleton, SFrame.unwind.injEq] at hu
      rw [hu.1] at hm
      exact .inr (.inr (mem_flatU.mpr (.inl (List.mem_append_left _ hm))))
    · exact .inr (.inr (mem_flatU.mpr (.inr ⟨fs1, ds, a1, p1, xs1, List.mem_append_right _ hu, hm⟩)))

/-- A cancel aborts a task that sleeps in a clause whose continuation is fresh, at the
start of its quantum (U5g.3 part A4): the unwinding to the end of the task holds the clause
frame, and the stack has `UnwTF`. -/
theorem abort_sleepF {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} (hP : ProgFrag env tys B ann) (haa : AllAbort env tys B)
    {W : State} (hS : SleepF env tys B ann W) (hO : Others W) (r : TaskRes)
    (her : EndR r := by end_r) :
    (UnwTF0G (fun _ _ _ _ _ _ => True) env tys B ann (abortedState W r) ∧ Still W (abortedState W r)) ∧
      OthersStep W (abortedState W r) := by
  have hS0 := hS
  obtain ⟨F, ws, bd, blk, c0, i0, fn, ty, args, l, caps, n, u, vk, P0, hfr, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hT, -⟩ := hS0
  obtain ⟨k, r0, f0, Q, i, c, o, g, fs, hws, -⟩ := hT
  obtain ⟨F', k', r', W1, -, -, -, hU, hks', -, -, -, -, -, -, hmk, hOK, hCF, hBG⟩ :=
    sleepF_unw hP haa hS hO (A := W.frames) (rest := []) (af := .finish r) (fun _ e => by cases e)
      (by simp) (by rw [hfr, hws]; simp) ⟨W.expired, W.scopes, rfl⟩ (ScopesKeep.refl _)
  exact ⟨⟨hmk (.inr (.inr ⟨⟨r, hU, hks', her⟩, haa⟩)), ⟨rfl, rfl⟩⟩, hOK, hCF, hBG,
    markFrom_aborted W r⟩

/-- A cancel of a task with `SleepF` gives `FreshW` (U5g.3 part A4). -/
theorem abort_freshW {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} (haa : AllAbort env tys B)
    {W : State} (hS : SleepF env tys B ann W) (r : TaskRes) (her : EndR r := by end_r) :
    FreshW env tys B ann (abortedState W r) := by
  have hS0 := hS
  obtain ⟨F, ws, bd, blk, c0, i0, fn, ty, args, l, caps, n, u, vk, P0, hfr, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hT, -⟩ := hS0
  obtain ⟨k, r0, f0, Q, i, c, o, g, fs, hws, -⟩ := hT
  exact FreshW.of_fire hS (List.append_nil _).symm (by rw [hfr, hws]; simp)
    ⟨W.expired, W.scopes, rfl⟩ (ScopesKeep.refl _) (fun _ hb => hb) haa (.inl ⟨r, rfl, her, rfl⟩)

/-- A fire of a timeout after a step keeps `OthersStep` of the step: the fire changes only
the frames and the expired ids, and the cells of the new unwinding are cells of the frames
before it. -/
theorem othersStep_late {s W S' : State} (h1 : OthersStep s W) (hL : LateFire W S') :
    OthersStep s S' := by
  have hmL := markFrom_late hL
  have hLn := hL.nextId
  obtain ⟨id, h, pre, rest, hWf, -, -, hS'⟩ := hL
  refine ⟨?_, ?_, ?_, MarkFrom.trans h1.2.2.2 hmL h1.2.2.1.2.2.1 (Nat.le_of_eq hLn.symm)⟩
  · rw [hS']; exact h1.1
  · intro w hw l a ha
    have hcS : contFrames S' = contFrames W := by rw [hS']; rfl
    have hSf : S'.frames = .unwind (pre ++ [.timeout id h]) [] (.fail "timeout" h) false [] ::
        rest := by rw [hS']
    rw [hSf, hcS] at hw
    rcases List.mem_append.mp hw with hw | hw
    · rcases List.mem_cons.mp hw with rfl | hw
      · obtain ⟨w', hw', l', hl'⟩ := cellOf_unwind_mem ha
        refine h1.2.1 w' (List.mem_append_left _ ?_) l' a hl'
        rw [hWf]
        rcases List.mem_append.mp hw' with hw' | hw'
        · exact List.mem_append_left _ hw'
        · simp only [List.mem_singleton] at hw'; subst hw'; simp
      · exact h1.2.1 w (List.mem_append_left _ (by rw [hWf]; simp [hw])) l a ha
    · exact h1.2.1 w (List.mem_append_right _ hw) l a ha
  · rw [hS']; exact h1.2.2.1

/-- A change of the frames into an unwinding of their top part, of the expired ids and of
the scopes after a step keeps `OthersStep` of the step: the cells of the new unwinding are
cells of the frames before it (U5g.3, P6). -/
theorem othersStep_wrap {s W S' : State} (h1 : OthersStep s W) {A rest : List SFrame}
    {af : After} (hWf : W.frames = A ++ rest)
    (hS' : ∃ E SC, S' = { W with expired := E, scopes := SC, frames := .unwind A [] af false [] :: rest })
    (hmL : MarkFrom W S') (hLn : S'.nextId = W.nextId) (hsk : ScopesKeep W S') :
    OthersStep s S' := by
  obtain ⟨E, SC, hS'⟩ := hS'
  refine ⟨?_, ?_, ?_, MarkFrom.trans h1.2.2.2 hmL h1.2.2.1.2.2.1 (Nat.le_of_eq hLn.symm)⟩
  · rw [hS']; exact h1.1
  · intro w hw l a ha
    have hcS : contFrames S' = contFrames W := by rw [hS']; rfl
    have hSf : S'.frames = .unwind A [] af false [] :: rest := by rw [hS']
    rw [hSf, hcS] at hw
    rcases List.mem_append.mp hw with hw | hw
    · rcases List.mem_cons.mp hw with rfl | hw
      · obtain ⟨w', hw', l', hl'⟩ := cellOf_unwind_mem ha
        exact h1.2.1 w' (List.mem_append_left _ (by rw [hWf]; exact List.mem_append_left _ hw')) l' a hl'
      · exact h1.2.1 w (List.mem_append_left _ (by rw [hWf]; exact List.mem_append_right _ hw)) l a ha
    · exact h1.2.1 w (List.mem_append_right _ hw) l a ha
  · obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := h1.2.2.1
    refine ⟨?_, ?_, ?_, ?_, b5.trans hsk, ?_, ?_, ?_⟩ <;> rw [hS'] <;> assumption

/-- A fire at an interrupt point after a step keeps `OthersStep` of the step. -/
theorem othersStep_int {s W S' : State} (h1 : OthersStep s W) (hL : IntFire W S')
    (hsk : ScopesKeep W S') : OthersStep s S' := by
  have hmL := markFrom_int hL
  have hLn := hL.nextId
  obtain ⟨mk, m, th, xs, sc', pre, rest, hWf, -, -, hS'⟩ := hL
  exact othersStep_wrap h1 (A := pre ++ [mk]) (rest := rest) (by rw [hWf]; simp) ⟨_, _, hS'⟩ hmL hLn hsk

/-- An abort after a step keeps `OthersStep` of the step. -/
theorem othersStep_aborted {s W : State} (h1 : OthersStep s W) (r : TaskRes)
    (hmL : MarkFrom W (abortedState W r)) : OthersStep s (abortedState W r) :=
  othersStep_wrap h1 (A := W.frames) (rest := []) (List.append_nil _).symm
    ⟨W.expired, W.scopes, rfl⟩ hmL rfl (ScopesKeep.refl _)

/-- The step at a call of `sleep` in a clause whose continuation is fresh (U5g.7 part 2):
the task blocks with `SleepF`, or a mark fires or a cancel aborts the task, and the stack
has `FreshW`. -/
theorem sleep_fresh_step (env : Env) (tys : Tys) (B : BodyId → Prop)
    (ann : BodyId → CellAnn × CellAnn) (hP : ProgFrag env tys B ann) (s : State)
    (hf : FreshInv env tys B ann s) (hsl : AtSleepT env s)
    (hk0 : ¬ ∀ f ws, s.frames = .code f :: ws → ∀ bd blk, env.prog.bodies[f.body]? = some bd →
      bd.blocks[f.block]? = some blk → f.stmt < blk.stmts.size)
    (t : Weft.Sem.Task) (ht : s.tasks[s.cur]? = some t)
    (hca : t.cancel = true → AllAbort env tys B)
    (hso : ScopesOk env tys B s) (hO : Others s) :
    Safe (step env) s fun _ s' => (∃ W ms, SleepF env tys B ann W ∧
      s' = sleptState W t.waitSeq ms ∧ schedView W = schedView s ∧ OthersStep s W) ∨
      ((FreshW env tys B ann s' ∧ StillD s s') ∧ OthersStep s s') := by
  refine safe_mono _ _ _ _ (sleep_fresh_pre env tys B ann hP s hf hsl hk0 t ht hO) ?_
  rintro _ s' ⟨W, hSF, hst, hOS, ⟨ms, rfl⟩ | hL | ⟨hc, rfl⟩⟩
  · exact .inl ⟨W, ms, hSF, rfl, hst.1, hOS⟩
  · have hOW := (others_ok hO hOS hst.steady).2.1
    obtain ⟨⟨⟨-, hW⟩, hSd⟩, -⟩ := int_sleepFW hP hSF hOW (hso.of_view hst.1) hL
    exact .inr ⟨⟨hW, StillD.of_still hst hSd⟩, othersStep_int hOS hL hSd.scopesLe⟩
  · exact .inr ⟨⟨abort_freshW (hca hc) hSF .cancelled, StillD.of_still hst (Still.d ⟨rfl, rfl⟩)⟩,
      othersStep_aborted hOS .cancelled (markFrom_aborted W _)⟩

end Weft.Safety
