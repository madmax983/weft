/-
The footprint of a step of the scalar fragment (Track M, stage M5 part 2).

`Foot f O s s'`: from `s` to `s'` the heap only grows, and each cell below the old
heap size that is not a cell of frame `f` keeps its value and its `kept` flag. A
statement of the fragment has this footprint (`stmt_foot`), and so has a step (`step_at`), so the cells of
the other frames on the stack do not change.
-/
import Weft.Safety.Stmt

namespace Weft.Safety

open Weft.Sem Weft.IR

variable {O : Addr → Prop}

/-- The new cells of frame `g` after a step of frame `f` from `s`: each is a cell of
`f`, or a new allocation (at or above the old heap size). -/
def NewCells (f g : Frame) (s : State) : Prop :=
  ∀ (l : LocalId) (a : Addr), g.cells[l]? = some (some a) →
    (∃ l' : LocalId, f.cells[l']? = some (some a) ∧ (l' ∈ f.lent → l ∈ g.lent)) ∨
      s.heap.size ≤ a

theorem NewCells.raw {f g : Frame} {s : State} (h : NewCells f g s) :
    ∀ (l : LocalId) (a : Addr), g.cells[l]? = some (some a) →
      (∃ l' : LocalId, f.cells[l']? = some (some a)) ∨ s.heap.size ≤ a := fun l a ha =>
  (h l a ha).imp (fun ⟨l', h1, _⟩ => ⟨l', h1⟩) id

/-- A cell of the new frame `g` that `g` owns is a new cell or a cell that the old frame
`f` owns. -/
theorem NewCells.own {f g : Frame} {s : State} (h : NewCells f g s) {l : LocalId} {a : Addr}
    (ha : (SFrame.code g).ownCell l = some a) :
    (∃ l', (SFrame.code f).ownCell l' = some a) ∨ s.heap.size ≤ a := by
  have hl : l ∉ g.lent := fun hm => by simp [SFrame.ownCell, hm] at ha
  rcases h l a ((cellOf_code g l a).mp (ownCell_cellOf ha)) with ⟨l', h1, h2⟩ | h
  · exact .inl ⟨l', ownCell_code (fun hm => hl (h2 hm)) h1⟩
  · exact .inr h

theorem topIs_unique {s : State} {f g : Frame} (hf : TopIs s f) (hg : TopIs s g) : f = g := by
  obtain ⟨fs, h1⟩ := hf
  obtain ⟨gs, h2⟩ := hg
  rw [h1] at h2
  cases h2; rfl

theorem tail_withTop (s : State) (g : Frame) : (withTop s g).frames.tail = s.frames.tail := by
  unfold withTop; split
  · rename_i fs h; simp [h]
  · rfl

theorem calm_withTop (s : State) (g : Frame) : Calm s (withTop s g) := by
  unfold withTop; split <;> exact calm_same rfl rfl

theorem foot_free (f : Frame) (s : State) (l : LocalId) (a : Addr)
    (ha : f.cells[l]? = some (some a)) (hl : l ∉ f.lent := by lent_ok) :
    Foot f O s (freeState s a) := by
  refine ⟨by simp [freeState], fun b _ hb _ => ⟨keeps_of_eq ?_, rfl, rfl⟩, rfl, calm_same rfl rfl, linFoot_of_eq (by lins_eq)⟩
  have hne : a ≠ b := fun h => hb l hl (h ▸ ha)
  simp only [freeState, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
  simp [hne]

/-- The drop of a cell of `f` whose buffers are in `O` has the footprint of `f`. -/
theorem foot_drop (f : Frame) (s : State) (l : LocalId) (a : Addr)
    (ha : f.cells[l]? = some (some a)) (hO : ∀ b ∈ bufsAt s.heap a, O b)
    (hl : l ∉ f.lent := by lent_ok) : Foot f O s (dropState s.heap s a) := by
  refine ⟨by rw [size_dropState]; exact Nat.le_refl _, fun b _ hn ho => ⟨keeps_of_eq ?_, by rw [kept_dropState],
    by rw [capture_dropState]⟩,
    by rw [dropState_eq], by rw [dropState_eq]; exact calm_same rfl rfl, linFoot_of_eq (by rw [dropState_eq])⟩
  exact heap_dropState _ _ _ _ (fun e => hn l hl (e ▸ ha)) (fun hm => ho (hO b hm))

theorem foot_alloc (f : Frame) (s : State) (v : Val) : Foot f O s (allocState s v) := by
  refine ⟨by simp [allocState], fun b hb _ _ => ⟨keeps_of_eq ?_, ?_, ?_⟩, rfl, calm_same rfl rfl, linFoot_of_eq (by lins_eq)⟩
  · simp only [allocState]
    rw [Array.getElem?_push]; simp [Nat.ne_of_lt hb]
  · simp only [allocState]; exact getD_push_false _ _
  · simp only [allocState]; exact getD_push_false _ _

/-- A change of the frames only keeps the footprint. -/
theorem foot_frames (f : Frame) (s s' : State) (hh : s'.heap = s.heap) (hk : s'.kept = s.kept)
    (hcp : s'.capture = s.capture)
    (ht : s'.frames.tail = s.frames.tail) (hc : Calm s s') (hl : s'.lins = s.lins := by lins_eq) :
    Foot f O s s' := by
  refine ⟨by rw [hh]; exact Nat.le_refl _, fun b _ _ _ => ⟨keeps_of_eq (by rw [hh]), by rw [hk],
    by rw [hcp]⟩, ht, hc, linFoot_of_eq hl⟩

theorem foot_withTop (f g : Frame) (s s' : State) (h : Foot f O s s') :
    Foot f O s (withTop s' g) := by
  have hc : Calm s (withTop s' g) := by unfold withTop; split <;> exact h.2.2.2.1
  refine ⟨by rw [heap_withTop]; exact h.1, fun b hb hn ho => ?_, by rw [tail_withTop]; exact h.2.2.1,
    hc, fun n oa hn => (h.2.2.2.2 n oa hn).imp_left fun e => by rw [lins_withTop]; exact e⟩
  unfold Keeps; rw [heap_withTop, kept_withTop, capture_withTop']; exact h.2.1 b hb hn ho

theorem footP_frames (f : Frame) (s s' : State) (hh : s'.heap = s.heap) (hk : s'.kept = s.kept)
    (hcp : s'.capture = s.capture)
    (ht : s'.frames.tail = s.frames.tail) (hc : CalmP s s') (hl : s'.lins = s.lins := by lins_eq) :
    FootP f O s s' := by
  refine ⟨by rw [hh]; exact Nat.le_refl _, fun b _ _ _ => ⟨keeps_of_eq (by rw [hh]), by rw [hk],
    by rw [hcp]⟩, ht, hc, linFoot_of_eq hl⟩

/-- A footprint from a state with the same heap, of a frame with the same cells. -/
theorem foot_pre (f g : Frame) (s s1 s' : State) (hh : s1.heap = s.heap) (hk : s1.kept = s.kept)
    (hcp : s1.capture = s.capture)
    (ht : s1.frames.tail = s.frames.tail) (hcs : Calm s s1) (hc : g.cells = f.cells)
    (h : Foot g O s1 s') (hl : s1.lins = s.lins := by lins_eq) (hle : g.lent = f.lent := by lent_eq) :
    Foot f O s s' := by
  refine ⟨hh ▸ h.1, fun b hb hn ho => ?_, by rw [h.2.2.1, ht], h.2.2.2.1.trans hcs,
    fun n oa hn => ?_⟩
  · have := h.2.1 b (hh ▸ hb) (fun l hl => hc ▸ hn l (hle ▸ hl)) ho
    unfold Keeps at this ⊢; rw [hh, hk, hcp] at this; exact this
  · rcases h.2.2.2.2 n oa (by rw [hl]; exact hn) with e | hno
    · exact .inl e
    · refine .inr fun w hw l b hb hbs hnf hO => ?_
      rw [← hh]
      exact hno w (by rw [ht, hcs.conts.park]; exact hw) l b hb (by rw [hh]; exact hbs) (fun l hl => hc ▸ hnf l (hle ▸ hl)) hO

/-- A statement of the fragment has the footprint of its frame. -/
theorem stmt_foot (env : Env) (tys : Tys) (bd : Body) (s : State) (f : Frame) (c i : Cells)
    (htys : env.tys = tys)
    (st : StmtKind) (hinv : FrameInv tys bd s f c i) (hvw : ViewVals tys bd s f)
    (hvr : ViewRefs tys bd s f)
    (hst : stmtFrag tys bd c i st = true) (hclo : StmtClo env tys st)
    (hO : ∀ (l : LocalId) (a : Addr), f.cells[l]? = some (some a) → ∀ b ∈ bufsAt s.heap a, O b)
    (hlt : ∀ a, IsCell s a → a < s.heap.size) :
    Safe (execStmt env bd st) s fun _ s' => Foot f O s s' := by
  match st, hst with
  | .Assign ⟨l, proj⟩ rv, hst =>
    simp only [stmtFrag, Bool.or_eq_true] at hst
    rcases hst with hst | hst
    · simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hst
      obtain ⟨⟨⟨⟨hp, hcl⟩, hsz⟩, hu⟩, hm⟩ := hst
      have hp' : proj = #[] := by simpa using hp
      subst hp'
      exact safe_mono _ s _ _ (assign_any env htys hinv hvw hvr l rv hcl hsz hu hm (hclo _ rv rfl) hO hlt) (fun _ _ h => h.2)
    · exact safe_mono _ s _ _ (deref_assign_step env htys hinv _ rv hst) (fun _ _ h => h.2)
  | .Live l, hst =>
    simp only [stmtFrag, Bool.and_eq_true, decide_eq_true_eq] at hst
    have hl : l < f.cells.size := hinv.fsz ▸ hst.1.1.1.1
    unfold Safe
    rw [run_live env bd s f l hinv.top hl]
    exact foot_withTop f _ s _ (foot_alloc f s _)
  | .Dead l, hst =>
    simp only [stmtFrag, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hst
    obtain ⟨⟨⟨⟨hfor, hcl⟩, _⟩, _⟩, _⟩ := hst
    have hu := upvarL_of_foreign hfor
    obtain ⟨a, ha⟩ := hinv.cell l hcl
    obtain ⟨-, v, hv, hcv⟩ := hinv.live l a ha
    unfold Safe
    cases hkept : s.kept.getD a false with
    | false =>
      by_cases htv : ∃ t, v = .task t
      · obtain ⟨t, rfl⟩ := htv
        rw [run_dead_task env bd s f l a t hinv.top (plain_of_inv hinv ha) hfor hkept hv,
          taskDropState, withTop_dropped]
        exact (foot_withTop f _ s _ (foot_drop f s l a ha (hO l a ha))).dropped _
      rw [run_dead_drop env bd s f l a v hinv.top (plain_of_inv hinv ha) hfor hkept hv hinv.own
        (fun t e => htv ⟨t, e⟩)]
      exact foot_withTop f _ s _ (foot_drop f s l a ha (hO l a ha))
    | true =>
      rw [run_dead_kept env bd s f l a hinv.top (plain_of_inv hinv ha) hfor hkept]
      exact foot_withTop f _ s _ (foot_refl f s)
  | .Drop _, hst => cases hst
  | .Consume ⟨l, proj⟩, hst =>
    simp only [stmtFrag, Bool.and_eq_true, Bool.not_eq_true'] at hst
    obtain ⟨⟨⟨hp, hi⟩, hlk⟩, hu⟩ := hst
    have hp' : proj = #[] := by simpa using hp
    subst hp'
    obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hlk
    exact safe_mono _ s _ _ (consume_step env hinv l hi (lt_of_has hi) hk hu) (fun _ _ h => h.2)
  | .Uninit p, _ => unfold Safe; rw [run_uninit]; exact foot_refl f s
  | .Mention p, hst =>
    simp only [stmtFrag, Bool.and_eq_true] at hst
    unfold Safe; rw [(run_noop env hinv p hst.1 hst.2).1]; exact foot_refl f s
  | .Bounds p o, hst =>
    exact safe_mono _ s _ _ (bounds_safe env hinv p o hst) fun _ s' hs' => by
      subst hs'; exact foot_refl f _
  | .Print ops, hst =>
    simp only [stmtFrag] at hst
    exact safe_mono _ s _ _ (printV_safe env htys hinv hvw ops hst) fun _ s' ⟨o, hs'⟩ => by
      subst hs'; exact foot_frames f s _ rfl rfl rfl rfl (calm_same rfl rfl)
  | .UnwindValue ⟨l, proj⟩ act, hst =>
    simp only [stmtFrag, Bool.and_eq_true] at hst
    obtain ⟨⟨hp, hi⟩, hk⟩ := hst
    have hp' : proj = #[] := by simpa using hp
    subst hp'
    obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hk
    unfold Safe; rw [run_unwindValue env hinv l k act hi hk]; exact foot_refl f s
  | .UnwindKont _, hst => cases hst

/-- After a statement of the fragment, each cell of the top frame is a cell of the
frame before it or a new allocation. -/
theorem stmt_new (env : Env) (tys : Tys) (bd : Body) (s : State) (f : Frame) (c i : Cells)
    (htys : env.tys = tys)
    (st : StmtKind) (hinv : FrameInv tys bd s f c i) (hvw : ViewVals tys bd s f)
    (hvr : ViewRefs tys bd s f)
    (hst : stmtFrag tys bd c i st = true) (hclo : StmtClo env tys st)
    (hlt : ∀ a, IsCell s a → a < s.heap.size) :
    Safe (execStmt env bd st) s fun _ s' => ∀ g, TopIs s' g → NewCells f g s := by
  match st, hst with
  | .Assign ⟨l, proj⟩ rv, hst =>
    simp only [stmtFrag, Bool.or_eq_true] at hst
    refine safe_mono _ s (fun _ s' => FrameInv tys bd s' f c
      (i.run (StmtKind.initOps (.Assign ⟨l, proj⟩ rv))) ∧ Foot f (fun _ => True) s s') _ ?_ ?_
    · rcases hst with hst | hst
      · simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hst
        obtain ⟨⟨⟨⟨hp, hcl⟩, hsz⟩, hu⟩, hm⟩ := hst
        have hp' : proj = #[] := by simpa using hp
        subst hp'
        exact assign_any env htys hinv hvw hvr l rv hcl hsz hu hm (hclo _ rv rfl) (fun _ _ _ _ _ => trivial) hlt
      · exact deref_assign_step env htys hinv _ rv hst
    rintro _ _ ⟨h, _⟩ g hg
    have : g = f := topIs_unique hg h.top
    subst this
    exact fun l' a' h' => Or.inl ⟨l', h', id⟩
  | .Live l, hst =>
    simp only [stmtFrag, Bool.and_eq_true, decide_eq_true_eq] at hst
    have hl : l < f.cells.size := hinv.fsz ▸ hst.1.1.1.1
    unfold Safe
    rw [run_live env bd s f l hinv.top hl]
    intro g hg
    have := topIs_unique hg (topIs_withTop _ f _ (topIs_alloc s f _ hinv.top))
    subst this
    intro l' a' h'
    rw [cells_set _ _ _ _ hl] at h'
    by_cases he : l = l'
    · simp only [he, ↓reduceIte, Option.some.injEq] at h'
      exact Or.inr (h' ▸ Nat.le_refl _)
    · simp only [he, ↓reduceIte] at h'
      exact Or.inl ⟨l', h', id⟩
  | .Dead l, hst =>
    simp only [stmtFrag, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hst
    obtain ⟨⟨⟨⟨hfor, hcl⟩, _⟩, _⟩, _⟩ := hst
    obtain ⟨a, ha⟩ := hinv.cell l hcl
    obtain ⟨-, v, hv, hcv⟩ := hinv.live l a ha
    have hl : l < f.cells.size := lt_of_getElem? ha
    unfold Safe
    have key : ∀ D : State, TopIs D f → ∀ g, TopIs (withTop D { f with cells := f.cells.set! l none }) g →
        NewCells f g s := by
      intro D hD g hg
      have := topIs_unique hg (topIs_withTop _ f _ hD)
      subst this
      intro l' a' h'
      rw [cells_set _ _ _ _ hl] at h'
      by_cases he : l = l'
      · simp [he] at h'
      · simp only [he, ↓reduceIte] at h'
        exact Or.inl ⟨l', h', id⟩
    cases hkept : s.kept.getD a false with
    | false =>
      by_cases htv : ∃ t, v = .task t
      · obtain ⟨t, rfl⟩ := htv
        rw [run_dead_task env bd s f l a t hinv.top (plain_of_inv hinv ha) hfor hkept hv]
        exact key (taskDropState s a t) (topIs_dropState _ s f a hinv.top)
      rw [run_dead_drop env bd s f l a v hinv.top (plain_of_inv hinv ha) hfor hkept hv hinv.own
        (fun t e => htv ⟨t, e⟩)]
      exact key _ (topIs_dropState _ s f a hinv.top)
    | true =>
      rw [run_dead_kept env bd s f l a hinv.top (plain_of_inv hinv ha) hfor hkept]
      exact key _ hinv.top
  | .Drop _, hst => cases hst
  | .Consume ⟨l, proj⟩, hst =>
    simp only [stmtFrag, Bool.and_eq_true, Bool.not_eq_true'] at hst
    obtain ⟨⟨⟨hp, hi⟩, hlk⟩, hu⟩ := hst
    have hp' : proj = #[] := by simpa using hp
    subst hp'
    obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hlk
    refine safe_mono _ s _ _ (consume_step (O := fun _ => True) env hinv l hi (lt_of_has hi) hk hu)
      fun _ _ h g hg => ?_
    have : g = f := topIs_unique hg h.1.top
    subst this
    exact fun l a h => Or.inl ⟨l, h, id⟩
  | .Uninit p, _ =>
    unfold Safe; rw [run_uninit]
    intro g hg
    have : g = f := topIs_unique hg hinv.top
    subst this
    exact fun l a h => Or.inl ⟨l, h, id⟩
  | .Mention p, hst =>
    simp only [stmtFrag, Bool.and_eq_true] at hst
    unfold Safe; rw [(run_noop env hinv p hst.1 hst.2).1]
    intro g hg
    have : g = f := topIs_unique hg hinv.top
    subst this
    exact fun l a h => Or.inl ⟨l, h, id⟩
  | .Bounds p o, hst =>
    refine safe_mono _ s _ _ (bounds_safe env hinv p o hst) fun _ s' hs' g hg => ?_
    subst hs'
    have : g = f := topIs_unique hg hinv.top
    subst this
    exact fun l a h => Or.inl ⟨l, h, id⟩
  | .Print ops, hst =>
    simp only [stmtFrag] at hst
    exact safe_mono _ s _ _ (printV_safe env htys hinv hvw ops hst) fun _ s' ⟨o, hs'⟩ g hg => by
      subst hs'
      have : g = f := topIs_unique hg hinv.top
      subst this
      exact fun l a h => Or.inl ⟨l, h, id⟩
  | .UnwindValue ⟨l, proj⟩ act, hst =>
    simp only [stmtFrag, Bool.and_eq_true] at hst
    obtain ⟨⟨hp, hi⟩, hk⟩ := hst
    have hp' : proj = #[] := by simpa using hp
    subst hp'
    obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hk
    unfold Safe; rw [run_unwindValue env hinv l k act hi hk]
    intro g hg
    have : g = f := topIs_unique hg hinv.top
    subst this
    exact fun l a h => Or.inl ⟨l, h, id⟩
  | .UnwindKont _, hst => cases hst

end Weft.Safety
