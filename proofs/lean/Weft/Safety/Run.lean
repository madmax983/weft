/-
Lemmas for the scheduler proof (Track M, stage M5 and stage M10): the parts of the state
that the scheduler changes do not change the stack invariants (`stackInv_congr`), the
simulation that `simIn` finds in a stack (`simIn_lt`), the frames of an unwinding in
`StackInv` (`stackInv_ownF`), the candidates of a pick, and the frame of `main`
(`start_inv`). The proof of the scheduler itself is in `RunN.lean`.
-/
import Weft.Safety.Task

namespace Weft.Safety

open Weft.Sem Weft.IR

/-- `FreshInv` does not depend on the parts of the state that the scheduler changes
(M9 step B.2). -/
theorem freshInv_congr {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s s' : State} (h : FreshInv env tys B ann s)
    (hh : s'.heap = s.heap) (hk : s'.kept = s.kept) (hcp : s'.capture = s.capture)
    (hf : s'.frames = s.frames) (hli : s'.lins = s.lins)
    (hct : ContsSame s s') (hn : s.nextId ≤ s'.nextId) (hsc : ScopesKeep s s')
    (hrt : RootOf s' = RootOf s) (hsz : s.sims.size ≤ s'.sims.size := by sims_le)
    (hfh : ∀ b, ForkHeld s b → ForkHeld s' b := by fork_held) :
    FreshInv env tys B ann s' := by
  obtain ⟨f, ws, bd, k, r, f0, Q, i, c, o, g, fs, vk, N, ids, n, hfr, hws, hB, hb, hat, hch, hvw,
    hpm, hid, hfo, hd, hra, hwg, hhe, hcg, hkk, hrst, hrm, hrf, hcf, hoth, hpk, hcq, hcl0, hQu, hkc,
    hmr, hNW, hnk, hki, hnb, hkow, hoids⟩ := h
  obtain ⟨hb', hr, ⟨blk, c0, i0, hblk, hc0, hi0, hcl, hle, hinv⟩, htys, hgd⟩ := hat
  have hown' := own_eq hinv.own hh hk hcp hf (by apply linsUp_of_eq; rw [hli])
  have hcfe := hct.frames
  have hLW : ∀ w ∈ SFrame.code f0 :: (Q ++ .handle i c o :: .code g :: fs),
      w ∈ ws ++ contFrames s := fun w hw => by
    rcases List.mem_append.mp (fresh_mem (f0 := f0) (Q := Q) (i := i) (c := c) (o := o) hws hrf
      w hw) with h | h
    · exact List.mem_append_left _ h
    · rw [hcf]; exact List.mem_append_right _ (List.mem_append_right _ h)
  have hsub : ∀ w ∈ ws ++ contFrames s, w ∈ s'.frames ∨ w ∈ contFrames s' := fun w hw =>
    (List.mem_append.mp hw).elim (fun h => .inl (by rw [hf, hfr]; exact List.mem_cons_of_mem _ h))
      (fun h => .inr (by rw [hcfe]; exact h))
  obtain ⟨hwg', hcg', ⟨r', hk', hrst', hrm', hrf'⟩, hoth', hpk', hcq'⟩ :=
    fresh_below (hob := othersHoldB_of_eq hfh hh) hwg hcg hkk hrst hoth hpk hcq
      (fun _ _ _ _ _ => ⟨keeps_of_eq (by rw [hh]), by rw [hk]⟩)
      (fun _ hc => ⟨keeps_of_eq (by rw [hh]), by rw [hcp]; exact hc⟩)
      (by rw [hh, hk]; exact hinv.ksz) hown'
      (fun w hw => hsub w (hLW w hw))
      (fun _ _ _ _ _ => linKeepAt_of_eq hli) hct hn hsc (.inl hrt)
  have hNs : ∀ w ∈ N ++ r.frames ++ SFrame.code g :: fs, w ∈ ws ++ contFrames s := by
    intro w hw
    rcases List.mem_append.mp hw with hw | hw
    · rw [hcf]; exact List.mem_append_right _ hw
    · rw [hws]; exact List.mem_append_left _ (List.mem_cons_of_mem _ hw)
  have hNW' := NestW.keep (hob := othersHoldB_of_eq hfh hh) n hNW (fun _ _ _ _ _ => ⟨keeps_of_eq (by rw [hh]), by rw [hk]⟩)
    (fun _ hc => ⟨keeps_of_eq (by rw [hh]), by rw [hcp]; exact hc⟩)
    (by rw [hh, hk]; exact hinv.ksz) hown' (fun w hw => hsub w (hNs w hw))
    (fun _ _ _ _ _ => linKeepAt_of_eq hli) hct.grow hn hsc (.inl hrt) hsz
  refine ⟨f, ws, bd, k, r', f0, Q, i, c, o, g, fs, vk, N, ids, n, hf.trans hfr, hws, hB, hb,
    ⟨hb', hr, ⟨blk, c0, i0, hblk, hc0, hi0, hcl, hle,
      inv_move hinv ⟨ws, hf.trans hfr⟩ rfl rfl rfl hh hk hcp (by rw [hf]) hli (hsc := hsc)
        (hfh := fun _ => hfh)⟩, htys,
    fun blk' h' g hg => by rw [hh]; exact hgd blk' h' g hg⟩, hch,
    views_keep (hot := fun _ => othersHoldB_of_eq hfh hh) hvw rfl (fun l a h => .inl ⟨l, h⟩) (fun _ _ _ _ _ => keeps_of_eq (by rw [hh]))
      fun _ hc => ⟨keeps_of_eq (by rw [hh]), by rw [hcp]; exact hc⟩,
    hpm.imp id (fun h l c hl j hj e he => vecLoose_congr (h l c hl j hj e he) hh hk hcp hf),
    fun p hp => Nat.lt_of_lt_of_le (hid p hp) hn, hfo, by rw [hcfe]; exact hd, hra, hwg',
    hhe, hcg', hk', hrst', (by rw [hrm', hrf']; exact hrm), hrf'.trans hrf,
    hcfe.trans (hcf.trans (by rw [hrf'])), hoth', hpk', hcq', hcl0, hQu, fun hl => by
      obtain ⟨kl, t, a, h1, h2, h3⟩ := hkc hl
      exact ⟨kl, t, a, h1, h2, by rw [hh]; exact h3⟩,
    fun hm => (hmr hm).imp id (fun ⟨kl, t, a, h1, h2, h3⟩ => ⟨kl, t, a, h1, h2, by rw [hh]; exact h3⟩),
    by rw [hrf']; exact hNW', hnk, hki, fun hne => by
      obtain ⟨⟨kl, t, a, h1, h2, h3⟩, h4⟩ := hnb hne
      exact ⟨⟨kl, t, a, h1, h2, by rw [hh]; exact h3⟩, h4⟩, hct.owner hkk hk' hkow, hoids.keep hct⟩

/-- `FreshCall` does not depend on the parts of the state that the scheduler changes
(U5g.2). -/
theorem freshCall_congr {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s s' : State} (h : FreshCall env tys B ann s)
    (hh : s'.heap = s.heap) (hk : s'.kept = s.kept) (hcp : s'.capture = s.capture)
    (hf : s'.frames = s.frames) (hli : s'.lins = s.lins)
    (hct : ContsSame s s') (hn : s.nextId ≤ s'.nextId) (hsc : ScopesKeep s s')
    (hrt : RootOf s' = RootOf s) (hsz : s.sims.size ≤ s'.sims.size := by sims_le)
    (hfh : ∀ b, ForkHeld s b → ForkHeld s' b := by fork_held) :
    FreshCall env tys B ann s' := by
  obtain ⟨c, cbd, f, ws, bd, k, r, f0, Q, i, cl, o, g, fs, vk, hfr, hws, hBc, hcb, hatc, hcch,
    hcow, hcvw, hcpm, hpl, hche, hcid, hBf, hbf, hwf, hfch, hpre, hd, hwg, hfg, hcg, hkk, hrst,
    hrm, hrf, hcf, hoth, hpk, hf0id, hcF, hcl0, hQu, hQk, hnm, hflt, hnT, hkow⟩ := h
  subst hws
  obtain ⟨hb', hr, ⟨blk, c0, i0, hblk, hc0, hi0, hcl, hle, hinv⟩, htys, hgd⟩ := hatc
  have hown' := own_eq hinv.own hh hk hcp hf (by apply linsUp_of_eq; rw [hli])
  have hcfe := hct.frames
  have hob := othersHoldB_of_eq hfh hh
  have hsub : ∀ w ∈ (SFrame.code f :: .clause k :: .code g :: fs) ++ contFrames s,
      w ∈ s'.frames ∨ w ∈ contFrames s' := fun w hw =>
    (List.mem_append.mp hw).elim (fun h => .inl (by rw [hf, hfr]; exact List.mem_cons_of_mem _ h))
      (fun h => .inr (by rw [hcfe]; exact h))
  have hLW : ∀ w ∈ SFrame.code f0 :: (Q ++ .handle i cl o :: .code g :: fs),
      w ∈ (SFrame.code f :: .clause k :: .code g :: fs) ++ contFrames s := fun w hw =>
    List.mem_append.mpr ((List.mem_append.mp (fresh_mem (f0 := f0) (Q := Q) (i := i) (c := cl)
      (o := o) rfl (hcf.trans hrf) w hw)).imp (List.mem_cons_of_mem _) id)
  obtain ⟨hwg', hcg', ⟨r', hk', hrst', hrm', hrf'⟩, hoth', hpk', hcq'⟩ :=
    fresh_below (ids := []) (X := False) (hob := hob) hwg hcg hkk hrst
      (fun j r2 h1 _ h2 => hoth j r2 h1 h2) (.inl ⟨hpk, hf0id⟩) hcF
      (fun _ _ _ _ _ => ⟨keeps_of_eq (by rw [hh]), by rw [hk]⟩)
      (fun _ hc => ⟨keeps_of_eq (by rw [hh]), by rw [hcp]; exact hc⟩)
      (by rw [hh, hk]; exact hinv.ksz) hown'
      (fun w hw => hsub w (hLW w hw))
      (fun _ _ _ _ _ => linKeepAt_of_eq hli) hct hn hsc (.inl hrt)
  obtain ⟨hpk2, hf0id'⟩ := hpk'.resolve_right (fun h => h.2)
  refine ⟨c, cbd, f, _, bd, k, r', f0, Q, i, cl, o, g, fs, vk, hf.trans hfr, rfl, hBc, hcb,
    ⟨hb', hr, ⟨blk, c0, i0, hblk, hc0, hi0, hcl, hle,
      inv_move hinv ⟨_, hf.trans hfr⟩ rfl rfl rfl hh hk hcp (by rw [hf]) hli (hsc := hsc)
        (hfh := fun _ => hfh)⟩, htys,
    fun blk' h' g hg => by rw [hh]; exact hgd blk' h' g hg⟩, hcch, hcow,
    views_keep (hot := fun _ => hob) hcvw rfl (fun l a h => .inl ⟨l, h⟩)
      (fun _ _ _ _ _ => keeps_of_eq (by rw [hh]))
      fun _ hc => ⟨keeps_of_eq (by rw [hh]), by rw [hcp]; exact hc⟩,
    hcpm.imp id (fun h l c hl j hj e he => vecLoose_congr (h l c hl j hj e he) hh hk hcp hf),
    hpl, hche, fun p hp => Nat.lt_of_lt_of_le (hcid p hp) hn, hBf, hbf,
    waitsN_keep (hob := hob) (hsc := hsc) (hct := Nat.le_of_eq hct.size.symm) f _ c.body hwf
      (fun _ _ _ _ _ => ⟨keeps_of_eq (by rw [hh]), by rw [hk]⟩)
      (fun _ hc => ⟨keeps_of_eq (by rw [hh]), by rw [hcp]; exact hc⟩)
      (by rw [hh, hk]; exact hinv.ksz) hown'
      (fun w hw => hsub w (List.mem_append_left _ hw)) (fun _ _ _ _ _ => linKeepAt_of_eq hli),
    hfch, hpre, by rw [hcfe]; exact hd, hwg', hfg, hcg', hk', hrst', hrm'.trans hrm,
    hrf'.trans hrf, by rw [hcfe, hcf, hrf'], fun j r2 h1 h2 => hoth' j r2 h1 (by simp) h2,
    hpk2, hf0id', hcq', hcl0, hQu, hQk, hnm, hflt, hnT, hct.owner hkk hk' hkow⟩

/-- `StackInv0` does not depend on the parts of the state that the scheduler changes. -/
theorem stackInv0_congr {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s s' : State} (h : StackInv0 env tys B ann s)
    (hh : s'.heap = s.heap) (hk : s'.kept = s.kept) (hcp : s'.capture = s.capture)
    (hf : s'.frames = s.frames) (hli : s'.lins = s.lins := by lins_eq)
    (hct : ContsSame s s' := by conts_same) (hn : s.nextId ≤ s'.nextId := by nid_le)
    (hsc : ScopesKeep s s' := by scopes_le)
    (hro : RootOf s' = RootOf s ∨ RootOf s' = lastBody s.frames := by exact .inl (by root_eq))
    (hsz : s.sims.size ≤ s'.sims.size := by sims_le)
    (hfh : ∀ b, ForkHeld s b → ForkHeld s' b := by fork_held) :
    StackInv0 env tys B ann s' := by
  obtain ⟨f, ws, bd, hfr, hB, hb, hat, hch, hc, hd, hvw, hpm, hid, hfo, htk⟩ := h
  obtain ⟨hb', hr, ⟨blk, c0, i0, hblk, hc0, hi0, hcl, hle, hinv⟩, htys, hgd⟩ := hat
  refine ⟨f, ws, bd, hf.trans hfr, hB, hb, ⟨hb', hr, ⟨blk, c0, i0, hblk, hc0, hi0, hcl, hle,
    inv_move hinv ⟨ws, hf.trans hfr⟩ rfl rfl rfl hh hk hcp (by rw [hf]) hli (hsc := hsc)
        (hfh := fun _ => hfh)⟩, htys,
    fun blk' h' g hg => by rw [hh]; exact hgd blk' h' g hg⟩, hch, ?_, hf ▸ hd,
    views_keep (hot := fun _ => othersHoldB_of_eq hfh hh) hvw rfl (fun l a h => .inl ⟨l, h⟩) (fun _ _ _ _ _ => keeps_of_eq (by rw [hh]))
      fun _ hc => ⟨keeps_of_eq (by rw [hh]), by rw [hcp]; exact hc⟩,
    hpm.imp id (fun h l c hl j hj e he => vecLoose_congr (h l c hl j hj e he) hh hk hcp hf),
    fun p hp => Nat.lt_of_lt_of_le (hid p hp) hn, hfo,
    topKont_keep htk fun _ _ _ => keeps_of_eq (by rw [hh])⟩
  exact chain_keep ws f.body f.henv hc (fun _ _ _ _ _ => ⟨keeps_of_eq (by rw [hh]), by rw [hk]⟩)
    (fun _ hc => ⟨keeps_of_eq (by rw [hh]), by rw [hcp]; exact hc⟩)
    (by rw [hh, hk]; exact hinv.ksz) (own_eq hinv.own hh hk hcp hf (by apply linsUp_of_eq; rw [hli]))
    (fun w hw => .inl (by rw [hf, hfr]; exact List.mem_cons_of_mem _ hw))
    (hsco := hsc) (hrf := rootFits_re hc (hfr ▸ hro)) (hob := othersHoldB_of_eq hfh hh)

/-- `ForkTop` does not depend on the parts of the state that the scheduler changes
(stage FK). -/
theorem forkTop_congr {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s s' : State} (h : ForkTop env tys B ann s)
    (hh : s'.heap = s.heap) (hk : s'.kept = s.kept) (hcp : s'.capture = s.capture)
    (hf : s'.frames = s.frames) (hli : s'.lins = s.lins) (hct : ContsSame s s')
    (hn : s.nextId ≤ s'.nextId) (hsc : ScopesKeep s s')
    (hrt : RootOf s' = RootOf s ∨ RootOf s' = lastBody s.frames)
    (hsz : s.sims.size ≤ s'.sims.size) (hsp : ScopesKeepP s s')
    (hfh : ∀ b, ForkHeld s b → ForkHeld s' b := by fork_held) :
    ForkTop env tys B ann s' := by
  have ho := forkTop_own h
  exact forkTop_keep h hf
    (fun _ _ _ _ _ => ⟨keeps_of_eq (by rw [hh]), by rw [hk], linKeepAt_of_eq hli⟩)
    (fun _ hc => ⟨keeps_of_eq (by rw [hh]), by rw [hcp]; exact hc⟩)
    (own_eq ho.1 hh hk hcp hf (by apply linsUp_of_eq; rw [hli]) hct)
    (by rw [hh, hk]; exact ho.2) hct.le hn (fun _ _ hd => hd.keep hct) hsc hrt hsz hsp
    (hob := othersHoldB_of_eq hfh hh)

/-- The stack invariant does not depend on the parts of the state that the scheduler
changes. -/
theorem stackInv_congr {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s s' : State} (h : StackInv env tys B ann s)
    (hh : s'.heap = s.heap) (hk : s'.kept = s.kept) (hcp : s'.capture = s.capture)
    (hf : s'.frames = s.frames) (hli : s'.lins = s.lins := by lins_eq)
    (hct : ContsSame s s' := by conts_same) (hn : s.nextId ≤ s'.nextId := by nid_le)
    (hsc : ScopesKeep s s' := by scopes_le) (hrt : RootOf s' = RootOf s := by root_eq)
    (hsz : s.sims.size ≤ s'.sims.size := by sims_le)
    (hsp : ScopesKeepP s s' := by intro _ sc h _; exact ⟨sc, h, rfl, rfl, rfl, rfl, rfl⟩)
    (hfh : ∀ b, ForkHeld s b → ForkHeld s' b := by fork_held)
    (hpd : ∀ fs, NoPend s fs → NoPend s' fs := by pend_keep) :
    StackInv env tys B ann s' := by
  rcases h with ⟨h0, hnc⟩ | h | h | h | h | h | h | ⟨h, hnf⟩ | h
  rotate_right
  · exact .ofCall (freshCall_congr h hh hk hcp hf hli hct hn hsc hrt (hfh := hfh))
  · exact .inl ⟨stackInv0_congr h0 hh hk hcp hf hli hct hn hsc (.inl hrt) (hfh := hfh), hnc.keep hct⟩
  · exact .inr (.inl (freshInv_congr h hh hk hcp hf hli hct hn hsc hrt (hfh := hfh)))
  · exact .inr (.inr (.inl ⟨unwF_congr h.1 hh hk hcp hf hli hct (.of hsc hsz), h.2⟩))
  · exact .inr (.inr (.inr (.inl (unwD_congr h hh hk hcp hf hli hct hn hsc hrt (hfh := hfh)))))
  · exact .inr (.inr (.inr (.inr (.inl (unwT_congr h hh hk hcp hf hli hct (.of hsc hsz))))))
  · exact .ofT (.inr (unwTH_congr h hh hk hcp hf hli hct hn hsc hrt (hfh := hfh)))
  · exact .ofTF (unwTF_congr h hh hk hcp hf hli hct hn hsc hrt (hfh := hfh) (hpd := hpd))
  · exact .ofFork (forkTop_congr h hh hk hcp hf hli hct hn hsc (.inl hrt) hsz hsp hfh) (hnf.keep hct)

/-- A loop: each round from a state of `I` has no UB; a round that goes on gives a
state of `I`, a round that stops gives a state of `Q`. -/
theorem safe_forIn_loop {α β} (xs : List α) (b : β) (I Q : β → State → Prop)
    (F : α → β → M (ForInStep β)) (s : State) (hb : I b s)
    (hF : ∀ x ∈ xs, ∀ b s, I b s → Safe (F x b) s fun r s' => match r with
      | .yield b' => I b' s'
      | .done b' => Q b' s') :
    Safe (forIn xs b F) s fun b' s' => I b' s' ∨ Q b' s' := by
  induction xs generalizing b s with
  | nil => exact safe_pure _ _ _ (Or.inl hb)
  | cons x xs ih =>
    rw [List.forIn_cons]
    refine safe_bind _ _ s _ _ (hF x (List.mem_cons_self ..) b s hb) ?_
    rintro r s1 hr
    cases r with
    | done b' => exact safe_pure _ _ _ (Or.inr hr)
    | yield b' => exact ih b' s1 hr fun y hy => hF y (List.mem_cons_of_mem _ hy)

/-- The fields of the task that the scheduler of one task needs. -/
def TaskOk (t : Weft.Sem.Task) : Prop :=
  t.handle = .live ∧ t.cancel = false ∧ t.wake = none ∧ (t.sim = none ∧ t.simWorker = 0) ∧ t.scope = none

/-- Each run queue is empty (M10: the task runs, or it waits). -/
def QEmpty (s : State) : Prop :=
  ∀ (w : Nat) (q : List Nat), s.queues[w]? = some q → q = []

/-- The state change of a round of a quantum before its step. -/
def tick (s : State) : State :=
  { s with steps := s.steps + 1, quantumUsed := s.quantumUsed + 1, flow := .cont }

theorem simIn_code (n : Nat) (fs : List SFrame) (h : AllCode fs)
    (hn : ∀ w ∈ fs, ∀ si o, w ≠ .sim si o) : simIn.go n fs = none := by
  induction fs generalizing n with
  | nil => cases n <;> rfl
  | cons w fs ih =>
    cases n with
    | zero => rfl
    | succ n =>
      have ih' := ih n (fun w hw => h w (List.mem_cons_of_mem _ hw))
        (fun w hw => hn w (List.mem_cons_of_mem _ hw))
      rcases h w (List.mem_cons_self ..) with ⟨g, rfl⟩ | ⟨i, c, o, rfl⟩ | ⟨k, rfl⟩ | ⟨sid, rfl⟩ |
          ⟨id, th, rfl⟩ | ⟨si, so, rfl⟩ | ⟨sid, ts, h0, rfl⟩
      · exact ih'
      · exact ih'
      · exact ih'
      · exact ih'
      · exact ih'
      · exact absurd rfl (hn _ (List.mem_cons_self ..) si so)
      · exact ih'

theorem stack_code {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State}
    (h : (StackInv0 env tys B ann s ∧ NoFresh s) ∨ FreshInv env tys B ann s) :
    AllCode s.frames ∨ OnAbShape env s.frames := by
  rcases h with ⟨h, -⟩ | h
  · exact stackInv0_code h
  · obtain ⟨f, ws, _, k, _, _, _, _, _, _, g, fs, _, _, _, _, hfr, hws, -, -, -, -, -, -, -, -, -, -,
      hwg, -, hcg, -⟩ := h
    refine .inl ?_
    rw [hfr, hws]
    intro w hw
    simp only [List.mem_cons] at hw
    rcases hw with rfl | rfl | rfl | hw
    · exact .inl ⟨f, rfl⟩
    · exact .inr (.inr (.inl ⟨k, rfl⟩))
    · exact .inl ⟨g, rfl⟩
    · exact chain_code_nl hcg (fun hl => hwg.not_leaf hl) w hw

/-- The simulation that `simIn` finds in frames with no unwinding is a mark of them. -/
theorem simIn_code_mem (m : Nat) (fs : List SFrame) (h : AllCode fs) (si : Nat)
    (hs : simIn.go m fs = some si) : ∃ o, SFrame.sim si o ∈ fs := by
  induction fs generalizing m with
  | nil => cases m <;> simp [simIn.go] at hs
  | cons w fs ih =>
    cases m with
    | zero => simp [simIn.go] at hs
    | succ m =>
      have ih' := ih m (fun w hw => h w (List.mem_cons_of_mem _ hw))
      rcases h w (List.mem_cons_self ..) with ⟨g, rfl⟩ | ⟨i, c, o, rfl⟩ | ⟨k, rfl⟩ | ⟨sid, rfl⟩ |
          ⟨id, th, rfl⟩ | ⟨si', so, rfl⟩ | ⟨sid, ts, h0, rfl⟩
      rotate_right 2
      · simp only [simIn.go] at hs; cases hs; exact ⟨so, List.mem_cons_self ..⟩
      all_goals
        simp only [simIn.go] at hs
        obtain ⟨o, ho⟩ := ih' hs
        exact ⟨o, List.mem_cons_of_mem _ ho⟩

/-- The simulation that `simIn` finds in frames whose unwindings hold code frames and marks
is a mark of the frames or of an unwinding of them. -/
theorem simIn_flat_mem (m : Nat) (fs : List SFrame) (h : UnwFlat fs) (si : Nat)
    (hs : simIn.go m fs = some si) : ∃ o, SFrame.sim si o ∈ flatU fs := by
  induction fs generalizing m with
  | nil => cases m <;> simp [simIn.go] at hs
  | cons w fs ih =>
    cases m with
    | zero => simp [simIn.go] at hs
    | succ m =>
      have hf : UnwFlat fs := fun W ab af p k hu => h W ab af p k (List.mem_cons_of_mem _ hu)
      have up : ∀ {x}, x ∈ flatU fs → x ∈ flatU (w :: fs) := fun hx => by
        rcases mem_flatU.mp hx with hx | ⟨a, b, c, d, e, hu, hx⟩
        · exact mem_flatU_self (List.mem_cons_of_mem _ hx)
        · exact mem_flatU.mpr (.inr ⟨a, b, c, d, e, List.mem_cons_of_mem _ hu, hx⟩)
      cases w
      case sim si' so =>
        simp only [simIn.go] at hs; cases hs
        exact ⟨so, mem_flatU_self (List.mem_cons_self ..)⟩
      case unwind W ab af p k =>
        simp only [simIn.go] at hs
        cases hW : simIn.go m W with
        | some x =>
          rw [hW] at hs; simp only [Option.orElse] at hs; cases hs
          obtain ⟨o, ho⟩ := simIn_code_mem m W (h W ab af p k (List.mem_cons_self ..)) _ hW
          exact ⟨o, mem_flatU.mpr (.inr ⟨W, ab, af, p, k, List.mem_cons_self .., ho⟩)⟩
        | none =>
          rw [hW] at hs; simp only [Option.orElse] at hs
          obtain ⟨o, ho⟩ := ih m hf hs
          exact ⟨o, up ho⟩
      all_goals
        simp only [simIn.go] at hs
        obtain ⟨o, ho⟩ := ih m hf hs
        exact ⟨o, up ho⟩

/-- `simIn` of frames with a bound on their marks finds a simulation below the bound. -/
theorem simIn_lt {n m : Nat} {fs : List SFrame} (h : UnwFlat fs) (hb : SimBD n fs) {si : Nat}
    (hs : simIn.go m fs = some si) : si < n := by
  obtain ⟨o, ho⟩ := simIn_flat_mem m fs h si hs
  exact hb _ ho si o rfl

theorem stack_flat {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State}
    (h : (StackInv0 env tys B ann s ∧ NoFresh s) ∨ FreshInv env tys B ann s) :
    UnwFlat s.frames :=
  (stack_code h).elim AllCode.flat OnAbShape.flat

/-- The frames of a state under `FreshCall` are code frames and marks (U5g.2). -/
theorem freshCall_code {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} (h : FreshCall env tys B ann s) :
    AllCode s.frames := by
  obtain ⟨c, cbd, f, ws, bd, k, r, f0, Q, i, cl, o, g, fs, vk, hfr, hws, hBc, hcb, hatc, hcch,
    hcow, hcvw, hcpm, hpl, hche, hcid, hBf, hbf, hwf, hfch, hpre, hd, hwg, hfg, hcg, hk, hrst,
    hrm, hrf, hcf, hoth, hpk, hf0id, hcF, hcl0, hQu, hQk, hnm, hflt, hnT, hkow⟩ := h
  rw [hfr, hws]
  intro w hw
  simp only [List.mem_cons] at hw
  rcases hw with rfl | rfl | rfl | rfl | hw
  · exact .inl ⟨c, rfl⟩
  · exact .inl ⟨f, rfl⟩
  · exact .inr (.inr (.inl ⟨k, rfl⟩))
  · exact .inl ⟨g, rfl⟩
  · exact chain_code_nl hcg (fun hl => hwg.not_leaf hl) w hw

/-- A stack whose unwindings are flat (their frames are code frames and marks), with no
`sim` frame in it or in an unwinding in it, has no simulation frame. -/
theorem simIn_flat (n : Nat) (fs : List SFrame) (hf : UnwFlat fs)
    (hn : NoSimD fs) : simIn.go n fs = none := by
  induction fs generalizing n with
  | nil => cases n <;> rfl
  | cons w fs ih =>
    cases n with
    | zero => rfl
    | succ n =>
      have ih' := ih n (fun W ab af p k hw => hf W ab af p k (List.mem_cons_of_mem _ hw))
        (fun x hx => hn x (by
          rcases mem_flatU.mp hx with hx | ⟨fs1, ds, a1, p1, xs1, hu, hm⟩
          · exact mem_flatU_self (List.mem_cons_of_mem _ hx)
          · exact mem_flatU.mpr (.inr ⟨fs1, ds, a1, p1, xs1, List.mem_cons_of_mem _ hu, hm⟩)))
      cases w with
      | sim si o => exact absurd rfl (hn _ (mem_flatU_self (List.mem_cons_self ..)) si o)
      | unwind W ab af p k =>
        have hW := hf W ab af p k (List.mem_cons_self ..)
        simp only [simIn.go, simIn_code n W hW (fun x hx => hn x
          (mem_flatU.mpr (.inr ⟨_, _, _, _, _, List.mem_cons_self .., hx⟩))), ih', Option.orElse]
      | _ => simpa only [simIn.go] using ih'

/-- A stack of code frames and marks, or of the frame of an `on abort` function on its
unwinding, has no simulation frame. -/
theorem simIn_shape {env : Env} {fs : List SFrame} (h : AllCode fs ∨ OnAbShape env fs)
    (hn : NoSimD fs) : simIn.go deepFuel fs = none :=
  simIn_flat _ fs (h.elim AllCode.flat OnAbShape.flat) hn

/-- An unwinding has unwindings of code frames and marks, and its `sim` marks name
simulations of the state (stage X1). -/
theorem unwInvR_simB {env : Env} {after : After} {rest : List SFrame} {s : State}
    (h : UnwInvR env after rest s) : UnwFlat s.frames ∧ SimBD s.sims.size s.frames := by
  obtain ⟨W, hA, hU⟩ := h
  exact ⟨unwAt_flat hA (FramesU.code hU), unwAt_simB hA (FramesU.code hU) (FramesU.simLt hU)⟩

/-- The cases of `StackInv` with the two unwindings after a timeout in one case: only
the unwinding is used (U5e). -/
def StackInvU (env : Env) (tys : Tys) (B : BodyId → Prop) (ann : BodyId → CellAnn × CellAnn)
    (s : State) : Prop :=
  (StackInv0 env tys B ann s ∧ NoFresh s) ∨ FreshInv env tys B ann s ∨
    (UnwF env s ∧ AllAbort env tys B) ∨ UnwD env tys B ann s ∨
    (∃ (m : String) (h : HEnv) (rest : List SFrame), UnwInvR env (.fail m h) rest s ∧
      s.kept.size ≤ s.heap.size) ∨ UnwTF env tys B ann s ∨ ForkTop env tys B ann s ∨
    FreshCall env tys B ann s

theorem StackInv.u {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} (h : StackInv env tys B ann s) :
    StackInvU env tys B ann s := by
  rcases h with h | h | h | h | ⟨m, hh, rest, hU, hks, -⟩ | ⟨m, g, fs, -, hU, -, -, -, hks, -⟩ | h |
    ⟨h, -⟩ | h
  rotate_right
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr h))))))
  rotate_right
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl h))))))
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr (.inl h)))
  · exact .inr (.inr (.inr (.inr (.inl ⟨m, hh, rest, hU, hks⟩))))
  · exact .inr (.inr (.inr (.inr (.inl ⟨m, _, _, hU, hks⟩))))
  · exact .inr (.inr (.inr (.inr (.inr (.inl h)))))

theorem unwTF_ownF {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} (h : UnwTF env tys B ann s) : OwnInvF s := by
  rcases h with h | h
  rotate_left
  · obtain ⟨G1, W1, rest, hh, k, r, hfr, hk, hst, hkow, hac, hr, -, ⟨_, _, hU⟩, -⟩ := unwTP_parts h
    refine own_cells (unwInvR_ownF hU) rfl rfl rfl (fun a ha => .inl ?_) (linsUp_of_eq rfl)
      (Nat.le_of_eq (by simp [vP, inlK]))
    rcases isCell_clW.mp ha with hc | hc
    · exact isCell_clW.mpr (.inl (((clW_vP hfr hk hst hac hr a).2).mp hc))
    · exact isCell_clW.mpr (.inr ((congrArg (fun L => ClW L a) (taskFrames_inlK (fr := .code G1 :: .unwind (r.frames ++ W1) [] hh true [] :: rest) hk hst)).mpr hc))
  obtain ⟨X, W1, rest, hh, pre, k, r, hfr, hk, hst, hkow, hac, hr, -, ⟨_, _, hU⟩, -⟩ := unwTF0_parts h
  refine own_cells (unwInvR_ownF hU) rfl rfl rfl (fun a ha => .inl ?_) (linsUp_of_eq rfl)
    (Nat.le_of_eq (by simp [vOf, inlK]))
  rcases isCell_clW.mp ha with hc | hc
  · exact isCell_clW.mpr (.inl (((clW_vOf hfr hk hst hac hr a).2).mp hc))
  · exact isCell_clW.mpr (.inr ((congrArg (fun L => ClW L a) (taskFrames_inlK (fr := .unwind (X ++ r.frames ++ W1) [] hh pre [] :: rest) hk hst)).mpr hc))

theorem unwTF_othersF {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} (h : UnwTF env tys B ann s) : OthersF s := by
  rcases h with h | h
  rotate_left
  · obtain ⟨G1, W1, rest, hh, k, r, hfr, hk, hst, hkow, hac, hr, -, ⟨_, _, hU⟩, -⟩ := unwTP_parts h
    exact others_of_clW (unwInvR_othersF hU) (taskFrames_inlK hk hst).symm rfl fun a hc => ((clW_vP hfr hk hst hac hr a).2).mp hc
  obtain ⟨X, W1, rest, hh, pre, k, r, hfr, hk, hst, hkow, hac, hr, -, ⟨_, _, hU⟩, -⟩ := unwTF0_parts h
  exact others_of_clW (unwInvR_othersF hU) (taskFrames_inlK hk hst).symm rfl fun a hc => ((clW_vOf hfr hk hst hac hr a).2).mp hc

/-- `OwnInv` of a stack of the fragment, with the frames of its unwinding (U5b.2a). -/
theorem stackInv_ownF {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} (h : StackInv env tys B ann s) :
    OwnInvF s := by
  rcases h.u with h | h | ⟨⟨r, hu, -⟩, -⟩ | ⟨_, _, _, _, _, _, _, _, hU, -⟩ | ⟨_, _, _, hU, -⟩ | h | h |
    h
  rotate_right
  · exact OwnInvF.of_own' (freshCall_own h).1 (freshCall_code h).flat
  rotate_right
  · exact OwnInvF.of_own' (forkTop_own h).1 (forkTop_allCode h).flat
  · exact OwnInvF.of_own' (stackInv_own (.inl h)).1 (stack_flat (.inl h))
  · exact OwnInvF.of_own' (stackInv_own (.inr (.inl h))).1 (stack_flat (.inr h))
  · exact unwInvR_ownF hu
  · exact unwInvR_ownF hU
  · exact unwInvR_ownF hU
  · exact unwTF_ownF h

/-- `Others` of a stack of the fragment, with the frames of its unwinding (U5b.2a). -/
theorem stackInv_othersF {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} (h : StackInv env tys B ann s)
    (hO : Others s) : OthersF s := by
  rcases h.u with h | h | ⟨⟨r, hu, -⟩, -⟩ | ⟨_, _, _, _, _, _, _, _, hU, -⟩ | ⟨_, _, _, hU, -⟩ | h | h |
    h
  rotate_right
  · exact hO.toF' (freshCall_code h).flat
  rotate_right
  · exact hO.toF' (forkTop_allCode h).flat
  · exact hO.toF' (stack_flat (.inl h))
  · exact hO.toF' (stack_flat (.inr h))
  · exact unwInvR_othersF hu
  · exact unwInvR_othersF hU
  · exact unwInvR_othersF hU
  · exact unwTF_othersF h

theorem below_lt (st : UInt64) (n : Nat) (h : 0 < n) : (below st n).2 < n := by
  unfold below
  have : (n == 0) = false := by simp; omega
  simp only [this, Bool.false_eq_true, ↓reduceIte]
  exact Nat.mod_lt _ h

theorem mem_candidates (qs : Array (List Nat)) (p : Nat × Nat) (h : p ∈ candidates qs) :
    ∃ q, qs[p.1]? = some q ∧ p.2 ∈ q := by
  simp only [candidates, List.mem_flatMap, List.mem_map, List.mem_range] at h
  obtain ⟨w, hw, x, hx, rfl⟩ := h
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hw] at hx
  exact ⟨_, Array.getElem?_eq_getElem hw, hx⟩

theorem candidates_ne (qs : Array (List Nat)) (w : Nat) (q : List Nat) (hq : qs[w]? = some q)
    (x : Nat) (hx : x ∈ q) : candidates qs ≠ [] := by
  intro he
  have : (w, x) ∈ candidates qs := by
    simp only [candidates, List.mem_flatMap, List.mem_map, List.mem_range]
    exact ⟨w, lt_of_getElem? hq, x, by rw [Array.getD_eq_getD_getElem?, hq]; exact hx, rfl⟩
  rw [he] at this; cases this

/-- The state after the push of the frame of `main` (body `b`, no arguments). -/
def mainState (b : BodyId) (cb : Body) (henv : HEnv) (s : State) (caps : Array Addr := #[]) :
    State :=
  { allocState (argCells cb [] s).2 .moved with
    frames := .code (entryFrame b cb henv (argCells cb [] s) caps) ::
      (allocState (argCells cb [] s).2 .moved).frames }

/-- The frame of `main` at its entry keeps the frame invariant (`entry_inv` with no
caller). -/
theorem start_inv (env : Env) (tys : Tys) (b : BodyId) (cb : Body) (henv : HEnv) (s : State)
    (he : EntryOk env b cb) (hks : s.kept.size ≤ s.heap.size) (hlen : (parsOf cb).length = 0)
    (hown : OwnInv s) (caps : Array Addr := #[]) :
    FrameInv tys cb (mainState b cb henv s caps) (entryFrame b cb henv (argCells cb [] s) caps)
      (entryC cb) (entryI cb) :=
  (push_inv env tys b cb henv [] s he hks hlen (fun x hx => by simp at hx) hown caps).1

end Weft.Safety
