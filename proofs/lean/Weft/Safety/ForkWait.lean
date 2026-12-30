/-
Track M, stage FK: the wait of a task at its `fork` mark.

`forkStep` with a branch task that is not done: an interrupt (a cancel, a late timeout, a
scope failure) or a block on the scope. Each interrupt needs `AllAbort`; then the frames of
the task are frames of an unwinding (`fork_framesU`).
-/
import Weft.Safety.ForkStep

namespace Weft.Safety

open Weft.Sem Weft.IR

/-- With `AllAbort`, the frames of a task that waits at its `fork` mark are frames of an
unwinding (stage FK). -/
theorem fork_framesU {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} (hP : ProgFrag env tys B ann) (hab : AllAbort env tys B)
    {s : State} (h : ForkTop env tys B ann s) (hnf : NoFresh s) (hO : Others s) :
    FramesU env s s.frames := by
  obtain ⟨sid, ts, g, fs, hfr, hW, hsc, hC, hd, -⟩ := h
  obtain ⟨-, hB, hwo, -, bd, blk, c0, i0, sites, branches, l, n, u, ks, hb, hblk, -, -, -, -, hkd,
    -, -, -, -, hinv⟩ := hW
  have hac : ∀ w ∈ fs, isUnwind w = false :=
    (chain_code_nl hC (not_leaf_of_term hb hblk (by rw [hkd]; simp [OnAbT, LeafT, RootT, SleepT]))).noU
  have hr : NoRegion env g.body := (frag_unique hP g.body bd hB hb).2
  have hgU : FrameU env s g := by
    have h1 := frameInv_U hinv hb (hab.1 _ _ hB hb) hr hwo
    exact ⟨h1.body, h1.noRegion, h1.owned, h1.cells, h1.distinct, h1.lent⟩
  refine ⟨own_sub hinv.own rfl rfl rfl (fun a ⟨w, hw, y, hy⟩ => ?_) (linsUp_of_eq rfl)
      (contsSame_of_eq rfl rfl), hd, fun w hw => ?_, hnf, hO, ?_⟩
  · rw [hfr] at hw
    rcases List.mem_cons.mp hw with rfl | hw
    · simp [SFrame.cellOf] at hy
    · exact ⟨w, hw, y, hy⟩
  · rw [hfr] at hw
    rcases List.mem_cons.mp hw with rfl | hw
    · obtain ⟨sc, h1, h2, -⟩ := hsc
      exact .inr (.inr (.inr (.inr (.inr (.inr ⟨sid, ts, g.henv, sc, rfl, h1, h2⟩)))))
    rcases List.mem_cons.mp hw with rfl | hw
    · exact .inl ⟨g, rfl, hgU⟩
    · exact chain_U hP hab fs g.body g.henv hC hac w hw
  · rw [hfr]
    exact lentIn_mark (fun _ e => by cases e) (fun _ _ _ _ _ e => by cases e)
      (lentIn_code (lentIn_head hinv rfl) (chain_lentIn _ fs _ _ (Nat.le_refl _) hC))

/-- The abort of a task that waits at its `fork` mark (a cancel, stage FK): with `AllAbort`,
the frames are an unwinding to the end of the task (`UnwF`), and the step keeps the view of
the scheduler and the cells of the other tasks. -/
theorem fork_abort {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} (hP : ProgFrag env tys B ann) (hab : AllAbort env tys B)
    {s : State} (h : ForkTop env tys B ann s) (hnf : NoFresh s) (hO : Others s)
    (hks : s.kept.size ≤ s.heap.size) (r : TaskRes) (her : EndR r := by end_r) :
    ((UnwF env (abortedState s r) ∧ AllAbort env tys B) ∧ Still s (abortedState s r)) ∧
      OthersStep s (abortedState s r) := by
  have hnc := hnf.frames
  have hFU := fork_framesU hP hab h hnf hO
  have hmf : MarkFrom s (abortedState s r) := by
    refine markFrom_flat (fun w hw => ?_) (fun x hx => .inl hx)
    have e : contFrames (abortedState s r) = [] := hnc
    change w ∈ flatU ([SFrame.unwind s.frames [] (.finish r) false []] ++
      contFrames (abortedState s r)) at hw
    rw [e, List.append_nil] at hw
    rcases mem_flatU.mp hw with hw | ⟨fs, ds, a, p', xs, hu, hm⟩
    · rw [List.mem_singleton.mp hw]; exact .inr (.inl rfl)
    · simp only [List.mem_singleton, SFrame.unwind.injEq] at hu
      rw [hu.1] at hm
      exact .inr (.inr (mem_flatU.mpr (.inl (List.mem_append_left _ hm))))
  refine ⟨⟨⟨⟨r, ⟨_, .inl ⟨_, [], _, false, _, _, rfl, .base, abVs_nil, .inr rfl, rfl⟩, ?_⟩, hks, her⟩,
    hab⟩, ⟨rfl, rfl⟩⟩, fun w _ _ l a _ => ⟨keeps_of_eq rfl, rfl, linKeepAt_of_eq rfl,
      fun _ _ => keeps_of_eq rfl⟩, fun w hw y a hy => ?_,
    ⟨fun a h => ⟨keeps_of_eq rfl, h⟩, Nat.le_refl _, Nat.le_refl _, fun _ _ h => h,
      ScopesKeep.of_eq rfl rfl, Nat.le_refl _, TemplEq.refl _⟩, hmf⟩
  · rw [List.append_nil]
    unfold abortedState
    exact framesU_congr hFU rfl rfl rfl rfl rfl
  · rcases List.mem_append.mp hw with hw | hw
    · simp only [abortedState, List.mem_singleton] at hw; subst hw
      obtain ⟨w', hw', l', hl'⟩ := cellOf_unwind_mem hy
      exact .inl ⟨w', List.mem_append_left _ hw', l', hl'⟩
    · have hw' : w ∈ contFrames s := hw
      rw [hnc] at hw'; cases hw'

end Weft.Safety
