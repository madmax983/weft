/-
The entry move of a closure body (Track M, stage M7 part 5).

A closure that captures a `Vec` by move owns a cell that holds the `Vec`. A call of the
closure moves the value of each owned cell to a new cell (`valueFrame`), and the frame
of the closure body views the new cell as field `j` of its environment. The entry block
of the body moves the `Vec` out: its call gives `move env.j` as the first argument. At
that point the new cell is not a cell of a frame, not a capture cell and not a buffer
of a cell, and the buffers of the `Vec` are loose (`VecLoose`). The read stores `.moved`
in the cell; the `Vec` goes to the parameter cell of the callee.
-/
import Weft.Safety.Entry
import Weft.Safety.EnvRead

namespace Weft.Safety

open Weft.Sem Weft.IR

/-- Address `a` holds a `Vec` with elements of shape `e` whose buffers are loose. The address is not a cell of a
frame, not a capture cell, not a buffer of a cell, and not a buffer of the `Vec`. -/
def VecLoose (s : State) (e : VTy) (a : Addr) : Prop :=
  ∃ b, s.heap[a]? = some (some (.vec b (some e))) ∧ ¬ IsCell s a ∧ s.capture.getD a false = false ∧
    (∀ c, IsCell s c → a ∉ bufsAt s.heap c) ∧ Loose s [.vec b (some e)] ∧
    ∀ bx, treeBufsL s.heap treeDepth [.vec b (some e)] = some bx → a ∉ bx

/-- `VecLoose` depends only on the heap, the flags and the frames. -/
theorem vecLoose_congr {s s' : State} {e : VTy} {a : Addr} (h : VecLoose s e a) (hh : s'.heap = s.heap)
    (hk : s'.kept = s.kept) (hcp : s'.capture = s.capture) (hf : s'.frames = s.frames)
    (hct : ContsSame s s' := by conts_same) :
    VecLoose s' e a := by
  have hc : ∀ x, IsCell s' x ↔ IsCell s x := fun x => by simp only [IsCell, hf, hct.park]
  obtain ⟨b, hv, hnc, hca, hnb, ⟨bx, hbx, hn, hd, ho, hc2, -, hfl⟩, hnx⟩ := h
  refine ⟨b, by rw [hh]; exact hv, fun h' => hnc ((hc a).mp h'), by rw [hcp]; exact hca,
    fun c hc' => by rw [hh]; exact hnb c ((hc c).mp hc'),
    ⟨bx, by rw [hh]; exact hbx, hn, fun c hc' y hy => by rw [hh]; exact hd c ((hc c).mp hc') y hy,
      fun y hy => ?_, fun y hy => by rw [hcp]; exact hc2 y hy, looseIds_vec,
      fun y hy _ xs hxs => hfl y hy xs (by rw [hh] at hxs; exact hxs)⟩,
    fun bx' hbx' => hnx bx' (by rw [hh] at hbx'; exact hbx')⟩
  obtain ⟨h1, h2, h3⟩ := ho y hy
  exact ⟨fun h' => h1 ((hc y).mp h'), by rw [hh]; exact h2, by rw [hk]; exact h3⟩

theorem storeCell_size (s : State) (a : Addr) (x : Val) :
    (storeCell s a x).heap.size = s.heap.size := by
  simp [storeCell]

/-- A store to an address that is not a cell and not a buffer of cell `c` keeps the value
and the buffers of `c`. -/
theorem bufsAt_storeOut {s : State} {a c : Addr} {x : Val} (h : OwnInv s) (hc : IsCell s c)
    (hca : ¬ IsCell s a) (hn : a ∉ bufsAt s.heap c) :
    (storeCell s a x).heap[c]? = s.heap[c]? ∧
      bufsAt (storeCell s a x).heap c = bufsAt s.heap c := by
  have ne : a ≠ c := fun e => hca (e ▸ hc)
  have e1 : (storeCell s a x).heap[c]? = s.heap[c]? := by
    rw [storeCell_heap]; simp [ne]
  refine ⟨e1, ?_⟩
  cases hv : s.heap[c]? with
  | none => simp only [bufsAt, e1, hv]
  | some o =>
    cases o with
    | none => simp only [bufsAt, e1, hv]
    | some v =>
      rcases h.treeC c hc v hv with ⟨bs, hbs⟩ | ⟨tk, htk⟩
      rotate_left
      · subst htk; simp [bufsAt, e1, hv, treeDepth, treeBufs]
      have hb0 : bufsAt s.heap c = bs := bufsAt_some hv hbs
      rw [hb0]
      refine bufsAt_some (by rw [e1]; exact hv) (treeBufs_congr _ _ _ _ _ hbs fun y hy => ?_)
      rw [storeCell_heap]
      have : a ≠ y := fun e => hn (by rw [hb0, e]; exact hy)
      simp [this]

/-- A store to an address that is not a cell and not a buffer of a cell keeps the
ownership invariant. -/
theorem own_storeOut {s : State} {a : Addr} {x : Val} (h : OwnInv s) (hca : ¬ IsCell s a)
    (hn : ∀ c, IsCell s c → a ∉ bufsAt s.heap c) : OwnInv (storeCell s a x) := by
  have keep : ∀ c, IsCell s c → (storeCell s a x).heap[c]? = s.heap[c]? ∧
      bufsAt (storeCell s a x).heap c = bufsAt s.heap c :=
    fun c hc => bufsAt_storeOut h hc hca (hn c hc)
  refine ⟨fun c hc v hv => ?_, fun c hc => ?_, fun c c' hc1 hc2 ne b hb hb' => ?_,
    fun c b hc hb => ?_, fun c hc => h.capC c hc, fun c b hc hb => ?_, ?_,
    fun c n hc hn => ?_, fun c n hc hn => ?_, fun c c' n hc hc' hn hn' => ?_,
    fun c b hc hb _ xs hxs => ?_, fun c k hc hv => by
      rw [(keep c hc).1] at hv; exact h.kont c k hc hv⟩
  rotate_left 6
  · rw [cellId_congr (keep c hc).1] at hn; exact h.lid c n hc hn
  · rw [cellId_congr (keep c hc).1] at hn; exact h.lflag c n hc hn
  · rw [cellId_congr (keep c hc).1] at hn
    rw [cellId_congr (keep c' hc').1] at hn'
    exact h.luniq c c' n hc hc' hn hn'
  · rw [(keep c hc).2] at hb
    have ne : a ≠ b := fun e => hn c hc (e ▸ hb)
    rw [storeCell_heap] at hxs
    simp only [ne] at hxs
    exact h.nolin c b hc hb xs hxs
  · rw [(keep c hc).1] at hv
    rcases h.treeC c hc v hv with ⟨bs, hbs⟩ | ⟨tk, htk⟩
    rotate_left
    · exact .inr ⟨tk, htk⟩
    have hb0 : bufsAt s.heap c = bs := bufsAt_some hv hbs
    have : treeBufs (storeCell s a x).heap treeDepth v = some bs :=
      treeBufs_congr _ _ _ _ _ hbs fun y hy => by
        rw [storeCell_heap]
        have : a ≠ y := fun e => hn c hc (by rw [hb0, e]; exact hy)
        simp [this]
    rw [this]; exact .inl rfl
  · rw [(keep c hc).2]; exact h.nodup c hc
  · rw [(keep c hc1).2] at hb
    rw [(keep c' hc2).2] at hb'
    exact h.disj c c' hc1 hc2 ne b hb hb'
  · rw [(keep c hc).2] at hb
    obtain ⟨h1, h2, h3⟩ := h.out c b hc hb
    exact ⟨h1, by rw [storeCell_size]; exact h2, h3⟩
  · rw [(keep c hc).2] at hb; exact h.capB c b hc hb
  · rw [storeCell_size]; exact h.csz

/-- After the move out of a loose `Vec` cell, the `Vec` is loose. -/
theorem loose_storeOut {s : State} {e : VTy} {a b : Addr} (h : OwnInv s) (hL : VecLoose s e a)
    (hv : s.heap[a]? = some (some (.vec b (some e)))) : Loose (storeCell s a .moved) [.vec b (some e)] := by
  obtain ⟨b', hv', hnc, -, hnb, ⟨bx, hbx, hn, hd, ho, hcp, -, hfl⟩, hnx⟩ := hL
  rw [hv] at hv'; cases hv'
  have hax := hnx bx hbx
  have same : SameAt s.heap (storeCell s a .moved).heap bx := fun y hy => by
    rw [storeCell_heap]
    have : a ≠ y := fun e => hax (e ▸ hy)
    simp [this]
  refine ⟨bx, treeBufsL_congr _ _ _ _ _ hbx same, hn, fun c hc y hy => ?_,
    fun y hy => ?_, hcp, looseIds_vec,
    fun y hy _ xs hxs => hfl y hy xs (by rw [same y hy] at hxs; exact hxs)⟩
  · rw [(bufsAt_storeOut h hc hnc (hnb c hc)).2]; exact hd c hc y hy
  · obtain ⟨h1, h2, h3⟩ := ho y hy
    exact ⟨h1, by rw [storeCell_size]; exact h2, h3⟩

/-- A kill of a local with no value keeps the init state. -/
theorem run_kill_none (i : Cells) (x : LocalId) (hx : i.has x = false) :
    i.run [.kill x] = i := by
  show i.setIfInBounds x false = i
  by_cases hxs : x < i.size
  · have hix : i[x] = false := by
      simpa [Cells.has, Array.getD, hxs] using hx
    apply Array.ext
    · simp
    · intro n h1 h2
      rw [Array.getElem_setIfInBounds]
      split
      · rename_i e; subst e; exact hix.symm
      · rfl
  · simp [Array.setIfInBounds, hxs]

/-- The move `move env.j` of a `Vec` field out of a loose cell of the view: the value is
the `Vec`, the cell holds `.moved` after it, and the `Vec` is loose. The step changes
only that cell. -/
theorem envMove_safe {tys : Tys} {bd : Body} {s : State} {f : Frame} {c i : Cells}
    (hinv : FrameInv tys bd s f c i) (x : LocalId) (caps : Array Addr) (j : Nat) {e : VTy}
    (hv : f.views.lookup x = some caps) (hj : j < caps.size) (hL : VecLoose s e caps[j])
    (hx : i.has x = false) :
    Safe (readOperand (.Move ⟨x, #[.Field j]⟩)) s fun v s' =>
      (FrameInv tys bd s' f c (i.run (Operand.Move ⟨x, #[.Field j]⟩).initOps) ∧
        Foot f (· = caps[j]) s s' ∧ s'.capture = s.capture) ∧ ∃ b, v = .vec b (some e) ∧ Loose s' [v] := by
  obtain ⟨b, hva, hnc, hcp, hnb, -, -⟩ := id hL
  have hasz : caps[j] < s.heap.size := lt_of_getElem? hva
  unfold Safe
  simp only [readOperand, evalPlace, deepFuel_succ, run_bind,
    run_evalPlace_view s f x caps j 99999 hinv.top hinv.noEnv.1 hv hj, run_load s _ _ hva,
    run_store_cell s _ _ .moved hva, run_pure]
  have hne : ∀ y : Addr, IsCell s y → (storeCell s caps[j] .moved).heap[y]? = s.heap[y]? :=
    fun y hy => by
      rw [storeCell_heap]
      have : caps[j] ≠ y := fun e => hnc (e ▸ hy)
      simp [this]
  have hi : i.run (Operand.Move ⟨x, #[.Field j]⟩).initOps = i := by
    simp only [Operand.initOps, Cells.run, List.foldl_append]
    rw [show List.foldl Cells.step i (Place.readOps ⟨x, #[.Field j]⟩) = i from
      run_usesOnly i _ (usesOnly_readOps _)]
    exact run_kill_none i x hx
  rw [hi]
  obtain ⟨fs, hfs⟩ := hinv.top
  refine ⟨⟨inv_keep (s' := storeCell s caps[j] .moved) hinv ⟨fs, hfs⟩
    (fun l a ha => ⟨keeps_of_eq (hne a (isCell_top hinv.top ha)), rfl⟩)
    (by rw [storeCell_size]; exact hinv.ksz) rfl
    (fun w hw l a ha => keeps_of_eq (hne a (.inl ⟨w, by
      rw [hfs] at hw ⊢; exact List.mem_cons_of_mem _ hw, l, ha⟩)))
    (own_storeOut hinv.own hnc hnb)
    (fun a ha => ⟨keeps_of_eq (by
      rw [storeCell_heap]
      have : caps[j] ≠ a := fun e => by rw [e, ha] at hcp; cases hcp
      simp [this]), ha⟩)
    (hbs := fun _ a y ha hy => by
      rw [storeCell_heap]
      have : caps[j] ≠ y := fun e => hnb a ha (e ▸ hy)
      simp [this])
    (hot := fun _ b h => ⟨h, fun _ => by
      obtain ⟨w, hw, l, hl⟩ := h.task
      exact keeps_of_eq (hne b (.inr ⟨w, List.mem_append_right _ hw, l, hl⟩))⟩), ?_, rfl⟩, b, rfl,
    loose_storeOut hinv.own hL hva⟩
  refine ⟨by rw [storeCell_size]; exact Nat.le_refl _, fun y _ _ hy => ⟨keeps_of_eq ?_, rfl, rfl⟩, rfl,
    calm_same rfl rfl, linFoot_of_eq (by lins_eq)⟩
  rw [storeCell_heap]
  have : caps[j] ≠ y := fun e => hy e.symm
  simp [this]

/-- The arguments of the entry call of a closure body: first the move of a `Vec` field
out of a loose cell of the view, then arguments of the fragment. -/
theorem entryArgs_read {tys : Tys} {bd cb : Body} {s : State} {f : Frame} {c i : Cells}
    (hinv : FrameInv tys bd s f c i) (x : LocalId) (caps : Array Addr) (j : Nat) (e : VTy)
    (hv : f.views.lookup x = some caps) (hj : j < caps.size) (hL : VecLoose s e caps[j])
    (hx : i.has x = false) (rest : List Operand) (l0 : LocalId) (ls : List LocalId)
    (hl0 : vecOf tys cb l0 = some e)
    (hty : ArgsTyped tys bd cb [] (i.run (Operand.Move ⟨x, #[.Field j]⟩).initOps) rest ls)
    (hE : EnvArgVals tys bd s f (· = caps[j])) :
    Safe ((Operand.Move ⟨x, #[.Field j]⟩ :: rest).mapM readOperand) s fun vs s' =>
      FrameInv tys bd s' f c
        (i.run ((Operand.Move ⟨x, #[.Field j]⟩ :: rest).flatMap Operand.initOps)) ∧
      Foot f (· = caps[j]) s s' ∧ (l0 :: ls).length = vs.length ∧
      (∀ y ∈ (l0 :: ls).zip vs, ArgV tys cb s' f.henv y.1 y.2) ∧ Loose s' vs ∧
      s'.capture = s.capture := by
  rw [List.mapM_cons]
  refine safe_bind _ _ s _ _ (envMove_safe hinv x caps j hv hj hL hx) ?_
  rintro v s1 ⟨⟨hinv1, hft1, hcp1⟩, b, rfl, hL1⟩
  refine safe_bind _ _ s1 _ _ (mapM_read (O := (· = caps[j])) rest ls [] _ s1 [.vec b (some e)] hinv1 (hE.keep hft1) hty
    hL1) ?_
  rintro vs s2 ⟨hinv2, hft2, -, hlen, hall, hL2, hcp2, -⟩
  refine safe_pure _ _ _ ⟨by simpa [Cells.run, List.foldl_append] using hinv2,
    foot_trans hft1 hft2, by simp [hlen], ?_, by simpa using hL2, hcp2.trans hcp1⟩
  intro y hy
  rcases List.mem_cons.mp hy with rfl | hy
  · exact Or.inr (Or.inr (Or.inl ⟨e, b, hl0, rfl⟩))
  · exact hall y hy

/-- The arguments of an entry call that moves a `Vec` field of the environment: first
`move x.j` of the environment local `x` (no value in init state `i`) with `Vec` field
`j`, for a `Vec` parameter of the same element shape; then arguments of the fragment. -/
def EntryArgs (tys : Tys) (bd cb : Body) (i : Cells) (args : List Operand)
    (pars : List LocalId) : Prop :=
  ∃ x j e rest l0 ls, args = .Move ⟨x, #[.Field j]⟩ :: rest ∧ pars = l0 :: ls ∧
    isEnvL bd x = true ∧ i.has x = false ∧ envFieldB tys bd j = some (.vec e) ∧
    vecOf tys cb l0 = some e ∧
    ArgsTyped tys bd cb [] (i.run (Operand.Move ⟨x, #[.Field j]⟩).initOps) rest ls

/-- Each `Vec` field of the view of frame `f` (of body `bd`) is a loose cell (M7 part 5):
the state at the entry of a closure body that owns a `Vec`. -/
def EntryLoose (tys : Tys) (bd : Body) (s : State) (f : Frame) : Prop :=
  ∀ l caps, f.views.lookup l = some caps → ∀ (j : Nat) (hj : j < caps.size) (e : VTy),
    envFieldB tys bd j = some (.vec e) → VecLoose s e caps[j]

/-- A body with no `Vec` field. -/
theorem entryLoose_noVec {tys : Tys} {bd : Body} {s : State} {f : Frame}
    (h : ∀ (j : Nat) (e : VTy), envFieldB tys bd j ≠ some (.vec e)) : EntryLoose tys bd s f :=
  fun _ _ _ j _ e he => absurd he (h j e)

end Weft.Safety
