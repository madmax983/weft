/-
The pad of a clause frame with a fresh continuation in an unwinding after a timeout
(Track M, M10 stage U5g.7 part 3).

A clause can sleep while its continuation `k` is fresh. When an outer timeout fires in
the sleep, the unwinding holds the clause frame `G`, the clause mark of `k` and the
frames below it (`UnwTF0`). The terminator of `G` has a pad: `unwindFrame` puts `G` in
chain mode at the start of the pad (`UnwTP`). The first statement of the pad is
`UnwindKont` of the continuation local: it drops `k` and puts the frames of `k` in an
inner unwinding on `G`. After this step no continuation is fresh, and the stack is an
unwinding of `UnwT` or `UnwTH` with an inner level (`UnwCtx.inner`).
-/
import Weft.Safety.LateFresh

namespace Weft.Safety

open Weft.Sem Weft.IR

/-! ## Frames of an unwinding in another order -/

/-- A mark has no cell. -/
theorem cellOf_mark {w : SFrame} (h : ¬ ∃ f, w = .code f) (hu : isUnwind w = false)
    (l : LocalId) : w.cellOf l = none := by
  cases w with
  | code f => exact absurd ⟨f, rfl⟩ h
  | unwind => cases hu
  | _ => rfl

/-- Two frames of an unwinding have no cell in common in both orders: the code frames
have no lent local. -/
theorem disjR_of_disj {env : Env} {s : State} {x y : SFrame} (hk : NoUpE env)
    (hx : (∃ f, x = .code f ∧ FrameU env s f) ∨ MarkU s x) (h : Disj x y) : DisjR x y := by
  intro l₁ l₂ a h₁ h₂
  rcases hx with ⟨f, rfl, hf⟩ | hm
  · refine h l₁ l₂ a (ownCell_of_cellOf h₁ (fun g e => ?_) ⟨f, rfl⟩) h₂
    cases e; rw [hf.lent_nil hk]; exact List.not_mem_nil
  · have hn : ¬ ∃ f, x = .code f := fun ⟨f, e⟩ => by subst e; exact MarkU.not_code hm
    have hu : isUnwind x = false := by
      rcases hm with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl, _⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl, _⟩ | ⟨_, _, rfl, _⟩ |
        ⟨_, _, _, _, rfl, _⟩ <;> rfl
    rw [cellOf_mark hn hu] at h₁; cases h₁

theorem DisjR.symm {x y : SFrame} (h : DisjR x y) : DisjR y x :=
  fun l₁ l₂ a h₁ h₂ => h l₂ l₁ a h₂ h₁

/-- `LentIn` of frames whose code frames have no lent local. The other frames have no
cell. -/
theorem lentIn_of_nil {W : List SFrame} (h : ∀ g, SFrame.code g ∈ W → g.lent = [])
    (hc : ∀ w ∈ W, (∃ f, w = .code f) ∨ ∀ l, w.cellOf l = none) : LentIn W := by
  induction W with
  | nil => trivial
  | cons x xs ih =>
    refine ⟨⟨fun g e l hl => ?_, ?_⟩, ih (fun g hg => h g (List.mem_cons_of_mem _ hg))
      fun w hw => hc w (List.mem_cons_of_mem _ hw)⟩
    · subst e; rw [h g (List.mem_cons_self ..)] at hl; cases hl
    · rintro W ab af p k rfl l a ha
      rcases hc _ (List.mem_cons_self ..) with ⟨f, e⟩ | hn
      · cases e
      · rw [hn l] at ha; cases ha

/-- `FramesU` of the frames `W` and clause marks `M` in another order (U5g.7 part 3). -/
theorem framesU_perm {env : Env} {s : State} {W W' : List SFrame} (hk : NoUpE env)
    (h : FramesU env s W)
    (M : List SFrame) (hM : ∀ w ∈ M, ∃ j r, w = .clause j ∧ s.conts[j]? = some r ∧ KMine s j)
    (hp : W'.Perm (M ++ W)) : FramesU env s W' := by
  have hmem : ∀ w ∈ W', w ∈ M ∨ w ∈ W := fun w hw => List.mem_append.mp (hp.subset hw)
  have hMm : ∀ w ∈ M, MarkU s w := fun w hw => by
    obtain ⟨j, r, rfl, hr, hj⟩ := hM w hw
    exact .inr (.inl ⟨j, r, rfl, hr, hj⟩)
  have hMc : ∀ w ∈ M, ∀ l, w.cellOf l = none := fun w hw l => by
    obtain ⟨j, r, rfl, -⟩ := hM w hw; rfl
  have heach : ∀ w ∈ W', (∃ f, w = .code f ∧ FrameU env s f) ∨ MarkU s w := fun w hw =>
    (hmem w hw).elim (fun h' => .inr (hMm w h')) (h.each w)
  have hcells : ∀ w ∈ W', ∀ (l : LocalId) (a : Addr), w.cellOf l = some a →
      ∃ w0 ∈ W, ∃ l0 : LocalId, w0.cellOf l0 = some a := by
    intro w hw l a ha
    rcases hmem w hw with hw | hw
    · rw [hMc w hw l] at ha; cases ha
    · exact ⟨w, hw, l, ha⟩
  have hR : List.Pairwise DisjR (M ++ W) := by
    refine List.pairwise_append.mpr ⟨?_, ?_, ?_⟩
    · refine List.Pairwise.imp_of_mem (R := fun _ _ => True) (fun hx _ _ => ?_)
        (List.pairwise_of_forall fun _ _ => trivial)
      intro l₁ l₂ a h₁ _
      rw [hMc _ hx l₁] at h₁; cases h₁
    · exact List.Pairwise.imp_of_mem (fun hx _ hd => disjR_of_disj hk (h.each _ hx) hd) h.disj
    · intro x hx y _ l₁ l₂ a h₁ _
      rw [hMc x hx l₁] at h₁; cases h₁
  have hR' : List.Pairwise DisjR W' := (hp.symm.pairwise_iff fun h' => DisjR.symm h').mp hR
  refine ⟨own_cells h.own rfl rfl rfl (fun a ha => .inl ?_) (linsUp_of_eq rfl) (Nat.le_refl _),
    List.Pairwise.imp DisjR.disj hR', heach, h.nf,
    h.ot.virt (fun w hw l a ha => hcells w hw l a ha) rfl rfl (Nat.le_refl _),
    lentIn_of_nil (fun g hg => ?_) fun w hw =>
      (heach w hw).imp (fun ⟨f, e, _⟩ => ⟨f, e⟩) fun hm => hm.cellOf_none⟩
  · rcases ha with ⟨w, hw, l, hl⟩ | hc
    · obtain ⟨w0, hw0, l0, hl0⟩ := hcells w hw l a hl
      exact .inl ⟨w0, hw0, l0, hl0⟩
    · exact .inr hc
  · rcases heach _ hg with ⟨f, e, hf⟩ | hm
    · cases e; exact hf.lent_nil hk
    · exact absurd hm MarkU.not_code

/-- `LentIn` keeps when frames `Z` go between the frames `A` and `Y` (P6 part 2). -/
theorem lentIn_insert {Z Y : List SFrame} (hZ : LentIn (Z ++ Y)) :
    ∀ (A : List SFrame), LentIn (A ++ Y) → LentIn (A ++ Z ++ Y)
  | [], _ => hZ
  | x :: A, ⟨⟨hc, hu⟩, hA⟩ => by
    have hw : ∀ w, w ∈ A ++ Y → w ∈ A ++ Z ++ Y := fun w hw => by
      rcases List.mem_append.mp hw with hw | hw
      · exact List.mem_append_left _ (List.mem_append_left _ hw)
      · exact List.mem_append_right _ hw
    refine ⟨⟨fun g e l hl => ?_, fun W ab af p k e l a ha => ?_⟩, lentIn_insert hZ A hA⟩
    · obtain ⟨a, ha, w, hm, l', hl'⟩ := hc g e l hl
      exact ⟨a, ha, w, hw w hm, l', hl'⟩
    · rcases hu W ab af p k e l a ha with h | ⟨w, hm, l', hl'⟩
      · exact .inl h
      · exact .inr ⟨w, hw w hm, l', hl'⟩

/-- `FramesU` when the top frame `G` goes below the frames `A`, with the clause mark `k` under
it (the step of `UnwindKont`, P6 part 2). The lent cells of `G` are cells of the frames `Y`
below `A`, so the frames stay disjoint and each lent cell stays a cell of a lower frame. -/
theorem framesU_padMove {env : Env} {s : State} {G : Frame} {A Y : List SFrame} {k : Nat}
    {r : ContRec} (h : FramesU env s (.code G :: (A ++ Y))) (hGl : LentBelow G Y)
    (hk : s.conts[k]? = some r) (hkm : KMine s k) :
    FramesU env s (A ++ .code G :: (.clause k :: Y)) := by
  have hmem : ∀ w ∈ A ++ .code G :: (.clause k :: Y), w = .clause k ∨ w ∈ .code G :: (A ++ Y) :=
    fun w hw => by
      simp only [List.mem_append, List.mem_cons] at hw ⊢
      rcases hw with hw | rfl | rfl | hw
      · exact .inr (.inr (.inl hw))
      · exact .inr (.inl rfl)
      · exact .inl rfl
      · exact .inr (.inr (.inr hw))
  have heach : ∀ w ∈ A ++ .code G :: (.clause k :: Y),
      (∃ f, w = .code f ∧ FrameU env s f) ∨ MarkU s w := fun w hw =>
    (hmem w hw).elim (fun e => .inr (e ▸ .inr (.inl ⟨k, r, rfl, hk, hkm⟩))) (h.each w)
  have hcells : ∀ w ∈ A ++ .code G :: (.clause k :: Y), ∀ (l : LocalId) (a : Addr),
      w.cellOf l = some a → ∃ w0 ∈ .code G :: (A ++ Y), ∃ l0 : LocalId, w0.cellOf l0 = some a := by
    intro w hw l a ha
    rcases hmem w hw with rfl | hw
    · cases ha
    · exact ⟨w, hw, l, ha⟩
  have hd := h.disj
  obtain ⟨hGd, hAY⟩ := List.pairwise_cons.mp hd
  obtain ⟨hA, hY, hAYd⟩ := List.pairwise_append.mp hAY
  have hdisj : List.Pairwise Disj (A ++ .code G :: (.clause k :: Y)) := by
    refine List.pairwise_append.mpr ⟨hA, ?_, ?_⟩
    · refine List.pairwise_cons.mpr ⟨fun y hy => ?_, List.pairwise_cons.mpr
        ⟨fun y _ _ _ _ h₁ _ => (by cases h₁), hY⟩⟩
      rcases List.mem_cons.mp hy with rfl | hy
      · intro _ _ _ _ h₂; cases h₂
      · exact hGd y (List.mem_append_right _ hy)
    · intro x hx y hy l₁ l₂ a h₁ h₂
      rcases List.mem_cons.mp hy with rfl | hy
      · by_cases hl : l₂ ∈ G.lent
        · obtain ⟨a', ha', w, hw, l', hl'⟩ := hGl l₂ hl
          rw [cellOf_code] at h₂
          have e : a' = a := by rw [ha'] at h₂; cases h₂; rfl
          subst e
          exact hAYd x hx w hw l₁ l' a' h₁ hl'
        · rw [cellOf_code] at h₂
          exact hGd x (List.mem_append_left _ hx) l₂ l₁ a (ownCell_code hl h₂) (ownCell_cellOf h₁)
      rcases List.mem_cons.mp hy with rfl | hy
      · cases h₂
      · exact hAYd x hx y hy l₁ l₂ a h₁ h₂
  have hLY : LentIn (.code G :: (.clause k :: Y)) :=
    lentIn_code (fun l hl => by
      obtain ⟨a, ha, w, hw, l', hl'⟩ := hGl l hl
      exact ⟨a, ha, w, List.mem_cons_of_mem _ hw, l', hl'⟩)
      (lentIn_mark (fun _ e => by cases e) (fun _ _ _ _ _ e => by cases e) (LentIn.suffix A h.lentIn.2))
  refine ⟨own_cells h.own rfl rfl rfl (fun a ha => .inl ?_) (linsUp_of_eq rfl) (Nat.le_refl _),
    hdisj, heach, h.nf,
    h.ot.virt (fun w hw l a ha => hcells w hw l a ha) rfl rfl (Nat.le_refl _), ?_⟩
  · rcases ha with ⟨w, hw, l, hl⟩ | hc
    · obtain ⟨w0, hw0, l0, hl0⟩ := hcells w hw l a hl
      exact .inl ⟨w0, hw0, l0, hl0⟩
    · exact .inr hc
  · have e := lentIn_insert (Z := [.code G, .clause k]) hLY A h.lentIn.2
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using e

/-- The invariant of an unwinding whose top frame is a frame in chain mode on the
unwinding of a `fail`: the unwinding is the unwinding of the task (`UnwCtx.base`). -/
theorem unwInvR_padTop {env : Env} {after af : After} {rest0 rest fs : List SFrame} {s : State}
    {g : Frame} (h : UnwInvR env after rest0 s)
    (hfr : s.frames = .code g :: .unwind fs [] af true [] :: rest) (haf : ∀ v, af ≠ .deliver v) :
    FramesU env s (.code g :: (fs ++ rest)) ∧ ChainAt env g ∧ rest0 = rest ∧ after = af := by
  obtain ⟨W, hA, hU⟩ := h
  rcases hA with ⟨fs', ab, af1, pre, Y, R, hf, -⟩ | ⟨g', fs', af1, Y, R, hf, hY, hC, rfl⟩
  · rw [hfr] at hf; cases hf
  · rw [hfr] at hf
    simp only [List.cons.injEq, SFrame.code.injEq, SFrame.unwind.injEq] at hf
    obtain ⟨rfl, ⟨rfl, -, rfl, -, -⟩, rfl⟩ := hf
    cases hY with
    | base => exact ⟨hU, hC, rfl, rfl⟩
    | inner _ _ => exact absurd rfl (haf _)

/-! ## `UnwindKont` of a fresh continuation -/

/-- `UnwindKont l` of a cell that holds the fresh continuation `k` with frames: `k` is
dropped with no frames, and its frames unwind on top of the stack. -/
theorem run_unwindKont_fresh (env : Env) (bd : Body) (s : State) (g : Frame) (l : LocalId)
    (a : Addr) (k : Nat) (r : ContRec) (ht : TopIs s g) (hcl : g.cells[l]? = some (some a))
    (hv : s.heap[a]? = some (some (.kont k))) (hk : s.conts[k]? = some r) (hst : r.st = .fresh)
    (hne : r.frames ≠ []) :
    StateT.run (ExceptT.run (execStmt env bd (.UnwindKont l))) s =
      (.ok (), inlK s k r (.unwind r.frames [] (.deliver .unit) false [] :: s.frames)) := by
  have hlt : k < s.conts.size := lt_of_getElem? hk
  have hr : s.conts[k] = r := by
    rw [Array.getElem?_eq_getElem hlt] at hk; exact Option.some.inj hk
  simp only [execStmt, run_bind, run_top s g ht, hcl, Option.join, Option.bind_some, id_eq,
    run_get, hv]
  have h2 : (s.conts.set! k { r with st := .dropped })[k]? = some { r with st := .dropped } := by
    simp [Array.set!_eq_setIfInBounds, hlt]
  have hb : (r.st == .fresh) = true := by simp only [hst]; rfl
  unfold dropNow takeFrames
  simp only [run_bind, run_get, hk, hb, ↓reduceIte, run_modify, run_pure, h2]
  have hie : (r.frames.isEmpty) = false := by
    cases e : r.frames with
    | nil => exact absurd e hne
    | cons _ _ => rfl
  simp only [hie, ↓reduceIte, push, run_modify, Bool.false_eq_true]
  simp only [Array.set!_eq_setIfInBounds, Array.setIfInBounds_setIfInBounds, inlK]
  done

/-! ## The state at the pad -/

/-- The virtual state of `UnwTP`: the frames of `k` are in the unwinding below the frame
`G1` of the pad. -/
def vP (s : State) (G1 : Frame) (W1 rest : List SFrame) (h : After) (k : Nat) (r : ContRec) :
    State :=
  inlK s k r (.code G1 :: .unwind (r.frames ++ W1) [] h true [] :: rest)

/-- The next statement of frame `G1` is `UnwindKont` of a local whose cell holds the
continuation `k`, and the record `r` of `k` has frames. -/
def KontAt (env : Env) (s : State) (G1 : Frame) (k : Nat) (r : ContRec) : Prop :=
  ∃ (bd : Body) (blk : Block) (st : Stmt) (kl : LocalId) (a : Addr),
    env.prog.bodies[G1.body]? = some bd ∧ bd.blocks[G1.block]? = some blk ∧
    blk.stmts[G1.stmt]? = some st ∧ st.kind = .UnwindKont kl ∧ G1.cells[kl]? = some (some a) ∧
    s.heap[a]? = some (some (.kont k)) ∧ r.frames ≠ []

/-- The frame `G1` of a clause runs its pad on an unwinding after a timeout that holds the
clause mark of the fresh continuation `k` (U5g.7 part 3). The virtual state (`vP`) has
the invariant `UnwT` or `UnwTH`. -/
def UnwTP (env : Env) (tys : Tys) (B : BodyId → Prop) (ann : BodyId → CellAnn × CellAnn)
    (s : State) : Prop :=
  ∃ (G1 : Frame) (W1 rest : List SFrame) (h : After) (k : Nat) (r : ContRec),
    s.frames = .code G1 :: .unwind (.clause k :: W1) [] h true [] :: rest ∧ (∀ v, h ≠ .deliver v) ∧
    s.conts[k]? = some r ∧ r.st = .fresh ∧ r.owner = s.cur ∧ KontAt env s G1 k r ∧
    UnwV env tys B ann (vP s G1 W1 rest h k r) ∧
    LentBelow G1 (W1 ++ rest)

/-- `UnwTH` holds in a state whose unwinding has the same invariant, with the same heap
and records. -/
theorem unwTH_of_inv {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s s' : State} (h : UnwTH env tys B ann s)
    (hU' : ∀ after rest0, UnwInvR env after rest0 s → UnwInvR env after rest0 s')
    (hh : s'.heap = s.heap) (hk : s'.kept = s.kept) (hcp : s'.capture = s.capture)
    (hl : s'.lins = s.lins) (hct : ContsSame s s')
    (hn : s.nextId ≤ s'.nextId) (hsc : ScopesKeep s s') (hrt : RootOf s' = RootOf s)
    (hsz : s.sims.size ≤ s'.sims.size := by sims_le)
    (hfh : ∀ b, ForkHeld s b → ForkHeld s' b := by fork_held) :
    UnwTH env tys B ann s' := by
  obtain ⟨m, g, fs, b, hU, hW, hat, hC, hks, htm, hty⟩ := h
  have hU2 := hU' _ _ hU
  have hown' := unwInvR_own hU2
  have hsub : ∀ w ∈ (SFrame.code g :: fs), w ∈ s'.frames ∨ w ∈ contFrames s' :=
    fun w hw => .inl (unwInvR_rest hU2 w hw)
  have hks' : s'.kept.size ≤ s'.heap.size := by rw [hk, hh]; exact hks
  have hct' : s.conts.size ≤ s'.conts.size := by rw [hct.1]; exact Nat.le_refl _
  refine ⟨m, g, fs, b, hU2, waitsK_keep (hob := othersHoldB_of_eq hfh hh) g fs b hW
    (fun _ _ _ _ _ => ⟨keeps_of_eq (by rw [hh]), by rw [hk]⟩)
    (fun _ hx => ⟨keeps_of_eq (by rw [hh]), by rw [hcp]; exact hx⟩) hks' hown' hsub
    (fun _ _ _ _ _ => linKeepAt_of_eq hl) hct' hsc, hat, ?_, hks', htm, hty⟩
  exact chain_keep (hob := othersHoldB_of_eq hfh hh) fs g.body g.henv hC
    (fun _ _ _ _ _ => ⟨keeps_of_eq (by rw [hh]), by rw [hk]⟩)
    (fun _ hx => ⟨keeps_of_eq (by rw [hh]), by rw [hcp]; exact hx⟩) hks' hown'
    (fun w hw => hsub w (List.mem_cons_of_mem _ hw)) (fun _ _ _ _ _ => linKeepAt_of_eq hl) hct' hn
    (fun _ _ h => h.keep hct) hsc (fun h => h.of_eq hrt)

/-- The step of `UnwindKont` at the pad of `UnwTP`: it drops `k` and puts the frames of
`k` in an inner unwinding on the pad frame. No continuation is fresh after the step, and
the stack has `UnwT` or `UnwTH` (U5g.7 part 3). -/
theorem unwTP_step (env : Env) (tys : Tys) (B : BodyId → Prop)
    (ann : BodyId → CellAnn × CellAnn) (s : State) (h : UnwTP env tys B ann s) :
    Safe (step env) s fun _ s' =>
      (UnwV env tys B ann s' ∧ StillD s s') ∧ OthersKept s s' ∧
        BgKeep s s' ∧ MarkFrom s s' := by
  obtain ⟨G1, W1, rest, h0, k, r, hfr, hnd, hk, hst, hkow, ⟨bd, blk, st, kl, a, hb, hblk, hst0, hkd, hcl,
    hva, hne⟩, hv, hkE⟩ := h
  obtain ⟨hlt, heq⟩ := Array.getElem?_eq_some_iff.mp hst0
  generalize hF : (.unwind r.frames [] (.deliver .unit) false [] ::
    .code { G1 with stmt := G1.stmt + 1 } ::
    .unwind (.clause k :: W1) [] h0 true [] :: rest : List SFrame) = F'
  have hrun : StateT.run (ExceptT.run (step env)) s = (.ok (), inlK s k r F') := by
    rw [run_step_code env s G1 _ bd blk hfr hb hblk]
    simp only [hlt, ↓reduceDIte, run_bind, run_setTop s G1 _ ⟨_, hfr⟩]
    rw [withTop_eq hfr, heq, hkd]
    rw [run_unwindKont_fresh env bd ({ s with frames := (SFrame.code { G1 with stmt := G1.stmt + 1 } ::
      SFrame.unwind (.clause k :: W1) [] h0 true [] :: rest) } : State)
      { G1 with stmt := G1.stmt + 1 } kl a k r ⟨_, rfl⟩ hcl hva hk hst hne]
    subst hF; rfl
  have hVf : (vP s G1 W1 rest h0 k r).frames =
      .code G1 :: .unwind (r.frames ++ W1) [] h0 true [] :: rest := rfl
  have hkv : (vP s G1 W1 rest h0 k r).conts[k]? = some { r with st := .dropped, frames := [] } := by
    simp only [vP]; rw [inlK_conts]; simp [hk]
  have hInv : ∀ after rest0, UnwInvR env after rest0 (vP s G1 W1 rest h0 k r) →
      UnwInvR env after rest0 (inlK s k r F') := by
    intro after rest0 hU
    obtain ⟨hFU, hC, e1, e2⟩ := unwInvR_padTop hU hVf hnd
    subst rest0 after
    obtain ⟨hch, bd', blk', hb', hblk', hcu, -⟩ := hC
    rw [hb] at hb'; cases hb'; rw [hblk] at hblk'; cases hblk'
    have hC' : ChainAt env { G1 with stmt := G1.stmt + 1 } :=
      ⟨hch, bd, blk, hb, hblk, hcu, Nat.succ_le_of_lt hlt⟩
    have hF1 : FramesU env (vP s G1 W1 rest h0 k r)
        (.code { G1 with stmt := G1.stmt + 1 } :: ((r.frames ++ W1) ++ rest)) :=
      framesU_same hFU rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    have hF2 := framesU_padMove (G := { G1 with stmt := G1.stmt + 1 }) (A := r.frames) (Y := W1 ++ rest) (by rw [← List.append_assoc]; exact hF1) hkE hkv (KMine.of_st hkv (by simp))
    have hF3 : FramesU env (inlK s k r F')
        (r.frames ++ .code { G1 with stmt := G1.stmt + 1 } :: ((.clause k :: W1) ++ rest)) :=
      framesU_congr (s' := inlK s k r F') hF2 rfl rfl rfl rfl rfl rfl
    rw [← hF] at hF3 ⊢
    exact ⟨_, .inl ⟨r.frames, [], .deliver .unit, false, _, _, rfl, .inner hC' .base,
      (fun v hv => by cases hv), .inr rfl, rfl⟩, hF3⟩
  unfold Safe
  rw [hrun]
  refine ⟨⟨?_, Still.d ⟨rfl, rfl⟩⟩, fun w hw _ l a ha => ⟨keeps_of_eq rfl, rfl, linKeepAt_of_eq rfl, fun _ _ => keeps_of_eq rfl⟩,
    ⟨fun a ha => ⟨keeps_of_eq rfl, ha⟩, Nat.le_of_eq inlK_size.symm, Nat.le_refl _,
      fun j _ hj => clauseDone_inlK hk hst hj, ScopesKeep.of_view rfl, Nat.le_refl _,
      templEq_inlK hk hst, kmineA_inlK⟩, ?_⟩
  · rcases hv with hT | hH | ⟨⟨r0, hU, hks, her⟩, haa⟩
    · obtain ⟨m, hh, rest', hU, hks, hto, hfd, hne'⟩ := hT
      exact .inl ⟨m, hh, rest', hInv _ _ hU, hks, hto, hfd, hne'⟩
    · exact .inr (.inl (unwTH_of_inv hH hInv rfl rfl rfl rfl (contsSame_of_eq (s := vP s G1 W1 rest h0 k r) (s' := inlK s k r F') rfl rfl) (Nat.le_refl _)
        (ScopesKeep.of_view rfl) rfl))
    · exact .inr (.inr ⟨⟨r0, hInv _ _ hU, hks, her⟩, haa⟩)
  · intro x
    refine ⟨fun hx => .inl ?_, fun _ hx hn => absurd hx hn⟩
    obtain ⟨th, hm⟩ := hx
    refine ⟨th, ?_⟩
    rw [mem_flatU] at hm ⊢
    have hfr' : (inlK s k r F').frames = F' := rfl
    rw [hfr', ← hF] at hm
    rcases hm with hm | ⟨fs, ds, a', p, xs, hu, hm⟩
    · rcases List.mem_append.mp hm with hm | hm
      · rcases List.mem_cons.mp hm with e | hm
        · cases e
        rcases List.mem_cons.mp hm with e | hm
        · cases e
        rcases List.mem_cons.mp hm with e | hm
        · cases e
        exact .inl (List.mem_append_left _ (by
          rw [hfr]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)))
      · exact .inl (List.mem_append_right _ ((contFrames_inlK hk).mpr (.inr hm)))
    · rcases List.mem_append.mp hu with hu | hu
      · rcases List.mem_cons.mp hu with e | hu
        · cases e
          exact .inl (List.mem_append_right _ ((contFrames_inlK (fr := F') hk).mpr (.inl hm)))
        rcases List.mem_cons.mp hu with e | hu
        · cases e
        rcases List.mem_cons.mp hu with e | hu
        · exact .inr ⟨fs, ds, a', p, xs, List.mem_append_left _ (by
            rw [hfr, e]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)), hm⟩
        · exact .inr ⟨fs, ds, a', p, xs, List.mem_append_left _ (by
            rw [hfr]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hu)), hm⟩
      · exact .inr ⟨fs, ds, a', p, xs,
          List.mem_append_right _ ((contFrames_inlK hk).mpr (.inr hu)), hm⟩

/-! ## The step into the pad -/

theorem tmIn_code {x : Nat} {g : Frame} {L : List SFrame} : TmIn x (.code g :: L) ↔ TmIn x L := by
  unfold TmIn flatU
  simp only [List.flatMap_cons, flatW, List.singleton_append, List.mem_cons, reduceCtorEq, false_or]

/-- `tmIn_inlK` with a code frame above the unwinding. -/
theorem tmIn_inlK_code {t : State} {g : Frame} {W1 rest : List SFrame} {ab : List Val} {af : After}
    {p : Bool} {kids : List Nat} {k : Nat} {r : ContRec}
    (hfr : t.frames = .code g :: .unwind (.clause k :: W1) ab af p kids :: rest)
    (hk : t.conts[k]? = some r) (hst : r.st = .fresh) (hnu : ∀ w ∈ r.frames, isUnwind w = false)
    (x : Nat) (hkow : r.owner = t.cur := by assumption) :
    TmIn x ((inlK t k r (.code g :: .unwind (r.frames ++ W1) ab af p kids :: rest)).frames ++
      contFrames (inlK t k r (.code g :: .unwind (r.frames ++ W1) ab af p kids :: rest))) ↔
      TmIn x (t.frames ++ contFrames t) := by
  have e := tmIn_inlK (t := { t with frames := .unwind (.clause k :: W1) ab af p kids :: rest })
    (X := []) (p' := p) rfl hk hst hnu x
  rw [hfr]
  show TmIn x (.code g :: (.unwind (r.frames ++ W1) ab af p kids :: rest ++
    contFrames (inlK t k r (.unwind (r.frames ++ W1) ab af p kids :: rest)))) ↔
    TmIn x (.code g :: (.unwind (.clause k :: W1) ab af p kids :: rest ++ contFrames t))
  rw [tmIn_code, tmIn_code]
  exact e

/-- The step of the frame `G` of `UnwTF0` that waits at a terminator with a pad: `G` goes
on in chain mode at the start of the pad, and the stack has `UnwTP`. The step is a step
of the virtual state (`unwT_step`, `unwTH_step`) (U5g.7 part 3). -/
theorem unwTF_stepP (env : Env) (tys : Tys) (B : BodyId → Prop)
    (ann : BodyId → CellAnn × CellAnn) (s : State) (W1 rest : List SFrame) (h : After)
    (pre : Bool) (k : Nat) (r : ContRec) (G : Frame)
    (hfr : s.frames = .unwind (.code G :: .clause k :: W1) [] h pre [] :: rest)
    (hnd : ∀ v, h ≠ .deliver v)
    (hk : s.conts[k]? = some r) (hst : r.st = .fresh) (hkow : r.owner = s.cur)
    (hnpR : pre = false → NoPend s (.code G :: .clause k :: W1))
    (hG : PadG env s G k r (W1 ++ rest))
    (hv : UnwV env tys B ann (vOf s [.code G] W1 rest h true k r))
    (htk : ∃ t, s.tasks[s.cur]? = some t ∧ t.simWorker = 0) (hTd : TemplDrop env s) :
    Safe (step env) s fun _ s' =>
      (UnwTP env tys B ann s' ∧ StillD s s') ∧ OthersKept s s' ∧ BgKeep s s' ∧ MarkFrom s s' := by
  obtain ⟨bd, blk, p, pblk, st, kl, a, hb, hch, hblk, hge, hp, hpb, hst0, hkd, hcl, hva, hne, hkE⟩ := hG
  have hU := vOf_framesU hnd hv
  -- The real step.
  have hreal : StateT.run (ExceptT.run (step env)) s =
      (.ok (), { s with frames := (.code (chainOf G p) ::
        .unwind (.clause k :: W1) [] h true [] :: rest) }) := by
    rw [run_unwindStep_frame env s (.code G) (.clause k :: W1) _ pre rest hfr hnpR]
    rw [run_unwindFrame_pad env bd _ G blk p hb hch hblk hge hp]
  -- The step of the virtual state.
  have hfr0 : (vOf s [.code G] W1 rest h true k r).frames =
      .unwind (.code G :: (r.frames ++ W1)) [] h true [] :: rest := rfl
  have hvirt : StateT.run (ExceptT.run (step env)) (vOf s [.code G] W1 rest h true k r) =
      (.ok (), inlK s k r (.code (chainOf G p) ::
        .unwind (r.frames ++ W1) [] h true [] :: rest)) := by
    rw [run_unwindStep_frame env _ (.code G) (r.frames ++ W1) _ true rest hfr0 fun e => by cases e]
    rw [run_unwindFrame_pad env bd _ G blk p hb hch hblk hge hp]
    rfl
  have hkw : NoWait (vOf s [.code G] W1 rest h true k r) := by
    intro fs ab af p Y e
    rw [hfr0] at e; cases e
    exact ⟨(fun e => by cases e), (fun _ w more e => by cases e; exact noScopeW_code _), (fun _ _ e => by cases e)⟩
  have hne' : ¬ UnwTEnd (vOf s [.code G] W1 rest h true k r) := by
    rintro ⟨_, _, _, e⟩; rw [hfr0] at e; simp at e
  have hab : ¬ UnwAb (vOf s [.code G] W1 rest h true k r) := by
    rintro ⟨_, _, _, _, _, _, _, e⟩; rw [hfr0] at e; simp at e
  generalize hV' : inlK s k r (.code (chainOf G p) ::
    .unwind (r.frames ++ W1) [] h true [] :: rest) = V' at hvirt
  have hpost : UnwV env tys B ann V' ∧
      StillD (vOf s [.code G] W1 rest h true k r) V' ∧
      MarkFrom (vOf s [.code G] W1 rest h true k r) V' ∧
      OthersKept (vOf s [.code G] W1 rest h true k r) V' ∧
      BgKeepS (vOf s [.code G] W1 rest h true k r) V' := by
    rcases hv with hT | hH | hF
    · have hs := unwT_step env tys B _ hT hne' hab hkw htk (hTd.inlK hk hst)
      unfold Safe at hs; rw [hvirt] at hs
      exact ⟨.inl hs.1.1, hs.1.2, hs.2.2.2, hs.2.1, hs.2.2.1⟩
    · have hs := unwTH_step env tys B ann _ hH hne' hab hkw htk (hTd.inlK hk hst)
      unfold Safe at hs; rw [hvirt] at hs
      exact ⟨.inr (.inl hs.1.1), hs.1.2, hs.2.2.2, hs.2.1, hs.2.2.1⟩
    · have hs := unwFA_step env tys B _ hF (fun ⟨_, _, e⟩ => by rw [hfr0] at e; simp at e)
        hab hkw htk (hTd.inlK hk hst)
      unfold Safe at hs; rw [hvirt] at hs
      exact ⟨.inr (.inr hs.1.1), hs.1.2, hs.2.2.2, hs.2.1, hs.2.2.1⟩
  subst hV'
  have hnu : ∀ w ∈ r.frames, isUnwind w = false := fun w hw =>
    hU.noU w (by simp [hw])
  have hfrs : s.frames = .unwind ([.code G] ++ .clause k :: W1) [] h pre [] :: rest :=
    hfr
  generalize hS1 : ({ s with frames := (.code (chainOf G p) ::
    .unwind (.clause k :: W1) [] h true [] :: rest) } : State) = S1 at hreal
  have hS1f : S1.frames = .code (chainOf G p) ::
      .unwind (.clause k :: W1) [] h true [] :: rest := by rw [← hS1]
  have hS1k : S1.conts = s.conts := by rw [← hS1]
  have eV : inlK s k r (.code (chainOf G p) ::
      .unwind (r.frames ++ W1) [] h true [] :: rest) =
      inlK S1 k r (.code (chainOf G p) ::
      .unwind (r.frames ++ W1) [] h true [] :: rest) := by rw [← hS1]; rfl
  rw [eV] at hpost
  have hkS : S1.conts[k]? = some r := by rw [hS1k]; exact hk
  have hkowS : r.owner = S1.cur := by rw [← hS1]; exact hkow
  have hmf : MarkFrom s S1 := by
    intro x
    refine ⟨fun hx => ?_, fun hl he hn => ?_⟩
    · rcases (hpost.2.2.1 x).1 ((tmIn_inlK_code hS1f hkS hst hnu x).mpr hx) with hm | hm
      · exact .inl ((tmIn_inlK hfrs hk hst hnu x).mp hm)
      · exact .inr hm
    · exact (tmIn_inlK hfrs hk hst hnu x).mp ((hpost.2.2.1 x).2 hl he hn)
  unfold Safe
  rw [hreal]
  refine ⟨⟨⟨chainOf G p, W1, rest, h, k, r, hS1f, hnd, hkS, hst, hkowS,
    ⟨bd, pblk, st, kl, a, hb, hpb, hst0, hkd, hcl, by rw [← hS1]; exact hva, hne⟩, hpost.1, hkE⟩,
    hpost.2.1⟩, fun w hw hw' => hpost.2.2.2.1 w (by rw [vOf, taskFrames_inlK hk hst]; exact hw)
      (by rw [taskFrames_inlK hkS hst]; exact hw'),
    ⟨hpost.2.2.2.2.1, by rw [← hS1]; exact Nat.le_refl _,
      by rw [← hS1]; exact Nat.le_refl _, fun j _ hj => by rw [← hS1]; exact hj,
      ScopesKeep.of_view (by rw [← hS1]; rfl), by rw [← hS1]; exact Nat.le_refl _,
      by rw [← hS1]; exact .refl _, KMineAll.of_eq (by rw [← hS1])⟩, hmf⟩

/-! ## The two forms of the unwinding of a fresh clause after a timeout -/

/-- An unwinding after a timeout that holds the clause mark of a fresh continuation: the
form of `UnwTF0`, or a clause frame at its pad on it (`UnwTP`). -/
def UnwTF (env : Env) (tys : Tys) (B : BodyId → Prop) (ann : BodyId → CellAnn × CellAnn)
    (s : State) : Prop :=
  UnwTF0 env tys B ann s ∨ UnwTP env tys B ann s

/-- The parts of `UnwTP` that the scheduler uses. -/
theorem unwTP_parts {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} (h : UnwTP env tys B ann s) :
    ∃ (G1 : Frame) (W1 rest : List SFrame) (hh : After) (k : Nat) (r : ContRec),
      s.frames = .code G1 :: .unwind (.clause k :: W1) [] hh true [] :: rest ∧
      s.conts[k]? = some r ∧ r.st = .fresh ∧ r.owner = s.cur ∧ AllCode (r.frames ++ W1) ∧
      AllCode rest ∧
      (∀ w ∈ r.frames ++ W1 ++ rest, ∀ si o, w = .sim si o → si < s.sims.size) ∧
      (∃ after rest0, UnwInvR env after rest0 (vP s G1 W1 rest hh k r)) ∧
      s.kept.size ≤ s.heap.size := by
  obtain ⟨G1, W1, rest, hh, k, r, hfr, hnd, hk, hst, hkow, -, hv, -⟩ := h
  obtain ⟨after, rest0, hU⟩ := unwV_inv hv
  obtain ⟨hFU, -⟩ := unwInvR_padTop hU rfl hnd
  have hac := hFU.code
  have hns := hFU.simLt
  have hac' : AllCode ((r.frames ++ W1) ++ rest) := fun w hw => hac w (List.mem_cons_of_mem _ hw)
  obtain ⟨h1, h2⟩ := allCode_app.mp hac'
  have hks : s.kept.size ≤ s.heap.size := by
    rcases hv with ⟨_, _, _, _, hks, -⟩ | ⟨_, _, _, _, _, _, _, _, hks, -⟩ | ⟨⟨_, _, hks, -⟩, -⟩ <;>
      exact hks
  exact ⟨G1, W1, rest, hh, k, r, hfr, hk, hst, hkow, h1, h2, fun w hw => hns w (List.mem_cons_of_mem _ hw),
    ⟨after, rest0, hU⟩, hks⟩

/-- The cells of the frames and continuations of a state of `UnwTP` are the cells of its
virtual state. -/
theorem clW_vP {s : State} {G1 : Frame} {W1 rest : List SFrame} {h : After} {k : Nat}
    {r : ContRec}
    (hfr : s.frames = .code G1 :: .unwind (.clause k :: W1) [] h true [] :: rest)
    (hk : s.conts[k]? = some r) (hst : r.st = .fresh) (hac : AllCode (r.frames ++ W1))
    (hr : AllCode rest) (a : Addr) (hkow : r.owner = s.cur := by assumption) :
    (ClW (s.frames ++ contFrames s) a ↔
      ClW ((vP s G1 W1 rest h k r).frames ++ contFrames (vP s G1 W1 rest h k r)) a) ∧
    (ClW (flatU s.frames ++ contFrames s) a ↔
      ClW (flatU (vP s G1 W1 rest h k r).frames ++ contFrames (vP s G1 W1 rest h k r)) a) := by
  obtain ⟨e1, e2⟩ := clW_vOf (s := { s with frames :=
    (.unwind (.clause k :: W1) [] h true [] :: rest) }) (X := []) rfl hk hst hac hr a
  have hf : ∀ L : List SFrame, flatU (.code G1 :: L) = .code G1 :: flatU L := fun L => rfl
  have hVf : (vP s G1 W1 rest h k r).frames =
      .code G1 :: .unwind (r.frames ++ W1) [] h true [] :: rest := rfl
  rw [hfr, hVf]
  constructor
  · simp only [List.cons_append]
    exact (clW_cons.trans (or_congr Iff.rfl e1)).trans clW_cons.symm
  · rw [hf, hf]
    simp only [List.cons_append]
    exact (clW_cons.trans (or_congr Iff.rfl e2)).trans clW_cons.symm

theorem unwTP_own {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} (h : UnwTP env tys B ann s) :
    OwnInv s ∧ s.kept.size ≤ s.heap.size := by
  obtain ⟨G1, W1, rest, hh, k, r, hfr, hk, hst, hkow, hac, hr, -, ⟨_, _, hU⟩, hks⟩ := unwTP_parts h
  refine ⟨own_cells (unwInvR_own hU) rfl rfl rfl (fun a ha => .inl ?_) (linsUp_of_eq rfl)
    (Nat.le_of_eq (by simp [vP, inlK])), hks⟩
  rcases isCell_clW.mp ha with hc | hc
  · exact isCell_clW.mpr (.inl (((clW_vP hfr hk hst hac hr a).1).mp hc))
  · exact isCell_clW.mpr (.inr (by first | (rw [vOf, taskFrames_inlK hk hst]; exact hc) | (rw [vP, taskFrames_inlK hk hst]; exact hc)))

theorem unwTP_others {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} (h : UnwTP env tys B ann s) : Others s := by
  obtain ⟨G1, W1, rest, hh, k, r, hfr, hk, hst, hkow, hac, hr, -, ⟨_, _, hU⟩, -⟩ := unwTP_parts h
  exact others_of_clW (unwInvR_others hU) (taskFrames_inlK hk hst).symm rfl fun a hc => ((clW_vP hfr hk hst hac hr a).1).mp hc

/-- The frames of a stack of `UnwTP` above its unwinding: the frame of the pad. -/
theorem unwTP_live {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} (h : UnwTP env tys B ann s) :
    AllCode (s.frames.takeWhile (fun f => !isUnwind f)) := by
  obtain ⟨G1, W1, rest, hh, k, r, hfr, -⟩ := h
  rw [hfr]
  intro w hw
  simp only [List.takeWhile, isUnwind, Bool.not_false, Bool.not_true, List.mem_cons] at hw
  rcases hw with rfl | hw
  · exact .inl ⟨G1, rfl⟩
  · simp at hw

/-- `UnwTP` does not depend on the parts of the state that the scheduler changes. -/
theorem unwTP_congr {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s s' : State} (h : UnwTP env tys B ann s)
    (hh : s'.heap = s.heap) (hk : s'.kept = s.kept) (hcp : s'.capture = s.capture)
    (hf : s'.frames = s.frames) (hl : s'.lins = s.lins) (hct : ContsSame s s')
    (hn : s.nextId ≤ s'.nextId) (hsc : ScopesKeep s s') (hrt : RootOf s' = RootOf s)
    (hsz : s.sims.size ≤ s'.sims.size := by sims_le)
    (hfh : ∀ b, ForkHeld s b → ForkHeld s' b := by fork_held) :
    UnwTP env tys B ann s' := by
  obtain ⟨G1, W1, rest, h0, k, r, hfr, hnd, hkr, hst, hkow, ⟨bd, blk, st, kl, a, h1, h2, h3, h4, h5, h6,
    h7⟩, hv⟩ := h
  obtain ⟨r', hr', hrs⟩ := hct.2.1 k r hkr
  have hkow' : r.owner = s'.cur := hkow.trans hct.2.2.2.symm
  have e : r' = r := by
    obtain ⟨h1, h2, h3 | ⟨h3, -⟩⟩ := hrs
    · cases r; cases r'; simp_all
    · exact absurd hst h3
  rw [e] at hr'
  have hcs : ContsSame (vP s G1 W1 rest h0 k r) (vP s' G1 W1 rest h0 k r) := by
    refine ⟨by simp only [vP, inlK_size]; exact hct.1, fun j r0 hj => ?_, by
      rw [vP, vP, taskFrames_inlK hr' hst, taskFrames_inlK hkr hst]; exact hct.2.2⟩
    simp only [vP, inlK_conts] at hj ⊢
    by_cases ej : j = k
    · subst ej
      simp only [↓reduceIte, hkr, hr', Option.map_some] at hj ⊢
      exact ⟨r0, hj, contSame_refl _⟩
    · simp only [ej, ↓reduceIte] at hj ⊢
      exact hct.2.1 j r0 hj
  refine ⟨G1, W1, rest, h0, k, r, hf.trans hfr, hnd, hr', hst, hkow',
    ⟨bd, blk, st, kl, a, h1, h2, h3, h4, h5, by rw [hh]; exact h6, h7⟩, ?_, hv.2⟩
  rcases hv.1 with hv | hv | ⟨hv, haa⟩
  · exact .inl (unwT_congr hv hh hk hcp rfl hl hcs (.of hsc hsz))
  · exact .inr (.inl (unwTH_congr hv hh hk hcp rfl hl hcs hn hsc hrt hsz
      fun b hb => (hfh b (hb.congr rfl rfl (.of_eq rfl))).congr rfl rfl (.of_eq rfl)))
  · exact .inr (.inr ⟨unwF_congr hv hh hk hcp rfl hl hcs (.of hsc hsz), haa⟩)

/-- A stack of `UnwTP` is not at the end of an unwinding, and not at the last `Return`. -/
theorem unwTP_not_end {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} (h : UnwTP env tys B ann s) :
    ¬ UnwEnd s ∧ ¬ LastReturn env s := by
  obtain ⟨G1, W1, rest, h0, k, r, hfr, -⟩ := h
  constructor
  · rintro ⟨after, p, hfr'⟩
    rw [hfr] at hfr'
    simp at hfr'
  · rintro ⟨f, bd, blk, hfr', -⟩
    rw [hfr] at hfr'
    simp at hfr'

theorem unwTF_own {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} (h : UnwTF env tys B ann s) :
    OwnInv s ∧ s.kept.size ≤ s.heap.size :=
  h.elim unwTF0_own unwTP_own

theorem unwTF_others {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} (h : UnwTF env tys B ann s) : Others s :=
  h.elim unwTF0_others unwTP_others

theorem unwTF_live {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} (h : UnwTF env tys B ann s) :
    AllCode (s.frames.takeWhile (fun f => !isUnwind f)) :=
  h.elim unwTF0_live unwTP_live

theorem unwTF_congr {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s s' : State} (h : UnwTF env tys B ann s)
    (hh : s'.heap = s.heap) (hk : s'.kept = s.kept) (hcp : s'.capture = s.capture)
    (hf : s'.frames = s.frames) (hl : s'.lins = s.lins) (hct : ContsSame s s')
    (hn : s.nextId ≤ s'.nextId) (hsc : ScopesKeep s s') (hrt : RootOf s' = RootOf s)
    (hsz : s.sims.size ≤ s'.sims.size := by sims_le)
    (hfh : ∀ b, ForkHeld s b → ForkHeld s' b := by fork_held)
    (hpd : ∀ fs, NoPend s fs → NoPend s' fs := by pend_keep) :
    UnwTF env tys B ann s' :=
  h.elim (fun h => .inl (unwTF0_congr h hh hk hcp hf hl hct hn hsc hrt hsz hfh hpd))
    (fun h => .inr (unwTP_congr h hh hk hcp hf hl hct hn hsc hrt hsz hfh))

theorem unwTF_not_end {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} (h : UnwTF env tys B ann s) :
    ¬ UnwEnd s ∧ ¬ LastReturn env s :=
  h.elim unwTF0_not_end unwTP_not_end

end Weft.Safety
