/-
The unwinder (Track M, stage M9 step D, part 2): the invariant of an unwinding.

When a task aborts, `abortTask` puts its frames into an unwinding. The frames of an
unwinding are not cells of the state (`IsCell` reads only the code frames on the stack),
so the frame invariant of the fragment does not hold for them. This file has a lighter
invariant (`FramesU`): the ownership invariant of the state with the frames of the
unwinding on the stack, no two frames with a common cell, and cells with values that have
no linear id. A reference is not read in an unwinding of the first cut, so the invariant
has no reference facts.

`UnwInvA`: the stack is the unwinding, or a frame in chain mode (at a cleanup block of its
body) on it. The cleanup blocks of the first cut (`LightBody`, Bool check `lightBodyB`)
have only `Dead` and `UnwindValue` of a whole local, and end with a `Goto` to a cleanup
block or with `UnwindExit`. `unw_step`: each step of an unwinding before its end has no UB
and keeps `UnwInvA`.
-/
import Weft.Safety.UnwindLin
import Weft.Safety.Stack

namespace Weft.Safety

open Weft.Sem Weft.IR

theorem noFresh_congr {s s' : State} (h : NoFresh s) (hc : s'.conts = s.conts)
    (hcur : s'.cur = s.cur := by cur_eq) : NoFresh s' :=
  fun k r hk ho => h k r (by rw [← hc]; exact hk) (by rw [hcur] at ho; exact ho)

/-- The state with the frames of the unwinding on the stack. -/
abbrev virt (s : State) (W : List SFrame) : State := { s with frames := W }

/-- The frames `W` of an unwinding in state `s`: the cells of their code frames are the
cells of an ownership invariant (`OwnInv` of the state with the frames `W`), no two frames
have a cell in common, and each frame is a code frame of `FrameU` or a mark (`MarkU`). -/
structure FramesU (env : Env) (s : State) (W : List SFrame) : Prop where
  own : OwnInv { s with frames := W }
  disj : List.Pairwise Disj W
  each : ∀ w ∈ W, (∃ f, w = .code f ∧ FrameU env s f) ∨ MarkU s w
  /-- No continuation is fresh or holds frames (the first cut of step D). -/
  nf : NoFresh s
  /-- The cells of the other tasks are addresses of the heap and no cells of the
  frames `W` (M10 part 2). -/
  ot : Others (virt s W)
  /-- Each lent local of a code frame holds a cell of a frame below it (U5f.4: the stack
  of an `on abort` function needs it). -/
  lentIn : LentIn W

theorem FramesU.nc {env : Env} {s : State} {W : List SFrame} (h : FramesU env s W) :
    contFrames s = [] := h.nf.frames

/-- The `Others` facts of a virtual state for other frames `W'` whose cells are cells of
`W`. -/
theorem Others.virt {s s' : State} {W W' : List SFrame} (h : Others (virt s W))
    (hsub : ∀ w ∈ W', ∀ (l : LocalId) (a : Addr), w.cellOf l = some a →
      ∃ w0 ∈ W, ∃ l0 : LocalId, w0.cellOf l0 = some a)
    (hc : contFrames s' = contFrames s) (ht : taskFrames s' = taskFrames s)
    (hz : s.heap.size ≤ s'.heap.size) : Others (virt s' W') := by
  intro w hw l a ha
  have hw' : w ∈ taskFrames s := by rw [← ht]; exact hw
  obtain ⟨hlt, hno⟩ := h w hw' l a ha
  refine ⟨Nat.lt_of_lt_of_le hlt hz, fun w' hw2 l' hl' => ?_⟩
  rcases List.mem_append.mp hw2 with hw2 | hw2
  · obtain ⟨w0, hw0, l0, hl0⟩ := hsub w' hw2 l' a hl'
    exact hno w0 (List.mem_append_left _ hw0) l0 hl0
  · have hw3 : w' ∈ contFrames s := by rw [← hc]; exact hw2
    exact hno w' (List.mem_append_right _ hw3) l' hl'

/-- A cell of a virtual state with no frame in a continuation is a cell of a frame of
`W` or of another task. -/
theorem IsCell.virt {s : State} {W : List SFrame} {a : Addr} (h : IsCell (virt s W) a)
    (hnc : contFrames s = []) :
    (∃ w ∈ W, ∃ l : LocalId, w.cellOf l = some a) ∨
      ∃ w ∈ taskFrames s, ∃ l : LocalId, w.cellOf l = some a := by
  obtain ⟨w, hw, l, hl⟩ := h.frT hnc
  rcases List.mem_append.mp hw with hw | hw
  · exact .inl ⟨w, hw, l, hl⟩
  · exact .inr ⟨w, hw, l, hl⟩

/-- The top frame of an unwinding is of `FrameU`. -/
theorem FramesU.top {env : Env} {s : State} {g : Frame} {W : List SFrame}
    (h : FramesU env s (.code g :: W)) : FrameU env s g := by
  rcases h.each (.code g) (List.mem_cons_self ..) with ⟨f, hf, hU⟩ | hm
  · cases hf; exact hU
  · exact absurd hm MarkU.not_code



theorem framesU_congr {env : Env} {s s' : State} {W : List SFrame} (h : FramesU env s W)
    (hh : s'.heap = s.heap) (hk : s'.kept = s.kept) (hcp : s'.capture = s.capture)
    (hl : s'.lins = s.lins) (hc : s'.conts = s.conts)
    (ht : taskFrames s' = taskFrames s := by tasks_eq)
    (hz : MarksLe s s' := by marks_le) (hcur : s'.cur = s.cur := by cur_eq) : FramesU env s' W := by
  refine ⟨own_cells h.own hh hk hcp (fun a ha => Or.inl ?_) (linsUp_of_eq hl), h.disj, ?_, ?_, ?_, ?_⟩
  · rcases ha with ⟨w, hw, l, hl⟩ | ⟨w, hw, l, hl⟩
    · exact .inl ⟨w, hw, l, hl⟩
    · refine .inr ⟨w, ?_, l, hl⟩
      have e1 : contFrames s' = contFrames s := contFrames_of_conts hc hcur
      have hw' : w ∈ contFrames s' ++ taskFrames s' := hw
      show w ∈ contFrames s ++ taskFrames s
      rwa [e1, ht] at hw'
  · intro w hw
    rcases h.each w hw with ⟨f, rfl, hf⟩ | hm
    · refine .inl ⟨f, rfl, hf.body, hf.noRegion, hf.owned, fun l a ha => ?_, hf.distinct, hf.lent,
        hf.kmine_of (fun _ _ h => h) (fun _ _ _ => by rw [hh]) hz.km
          (Nat.le_of_eq (congrArg Array.size hc).symm)⟩
      rw [hh]
      obtain ⟨v, hv, hn, hln⟩ := hf.cells l a ha
      exact ⟨v, hv, cellU_of_eq hn hl hz.tsk, hln⟩
    · exact .inr (hm.congr hc hz)
  · exact noFresh_congr h.nf hc
  · exact h.ot.virt (fun w hw l a ha => ⟨w, hw, l, ha⟩) (contFrames_of_conts hc hcur) ht
      (by first | (apply linsUp_of_eq; rw [hh]; done) | (apply linsUp_of_eq; rw [hh]; rfl) | (rw [hh]; exact Nat.le_refl _))
  · exact h.lentIn

/-- The real state of an unwinding has the ownership invariant: its cells are cells of
the frames of the unwinding. -/
theorem own_real {env : Env} {s : State} {g : Frame} {rest fs : List SFrame}
    (h : FramesU env s (.code g :: fs)) (hs : s.frames = .code g :: rest)
    (hr : ∀ w ∈ rest, ∀ (l : LocalId) (a : Addr), w.cellOf l = some a →
      ∃ w' ∈ fs, ∃ l' : LocalId, w'.cellOf l' = some a) : OwnInv s := by
  refine own_subC h.own rfl rfl rfl (fun a ⟨w, hw, l, hl⟩ => .inl ?_)
  rw [hs] at hw
  rcases List.mem_cons.mp hw with rfl | hw
  · exact ⟨_, List.mem_cons_self .., l, hl⟩
  · obtain ⟨w', hw', l', hl'⟩ := hr w hw l a hl
    exact ⟨w', List.mem_cons_of_mem _ hw', l', hl'⟩

theorem dropState_frames (h : Array (Option Val)) (t : State) (a : Addr) (W : List SFrame) :
    dropState h { t with frames := W } a = { dropState h t a with frames := W } := by
  unfold dropState
  suffices ∀ (xs : List Addr) (t : State),
      xs.foldl freeState { t with frames := W } = { xs.foldl freeState t with frames := W } by
    rw [this]; rfl
  intro xs
  induction xs with
  | nil => intro t; rfl
  | cons x xs ih => intro t; exact ih (freeState t x)


/-- The frames of an unwinding keep `FramesU` when the top frame loses cells and the
heap keeps the values of the cells of the frames. -/
theorem framesU_shrink {env : Env} {s s' : State} {g g' : Frame} {fs : List SFrame}
    (h : FramesU env s (.code g :: fs)) (hown : OwnInv (virt s' (.code g' :: fs)))
    (hsub : ∀ (l : LocalId) (b : Addr), g'.cells[l]? = some (some b) → g.cells[l]? = some (some b))
    (hb : g'.body = g.body) (hv : g'.views = g.views) (hc : g'.copyEnvs = g.copyEnvs)
    (ho : g'.owned = g.owned) (hct : s'.conts = s.conts)
    (hheap : ∀ w ∈ (SFrame.code g' :: fs), ∀ (l : LocalId) (x : Addr), w.cellOf l = some x →
      s'.heap[x]? = s.heap[x]?) (hz : s.heap.size ≤ s'.heap.size)
    (ht : taskFrames s' = taskFrames s := by tasks_eq) (hle : g'.lent = g.lent := by lent_eq)
    (hli : s'.lins = s.lins := by lins_eq)
    (hlc : ∀ l ∈ g.lent, g'.cells[l]? = g.cells[l]? := by intro _ _; rfl)
    (hsz : MarksLe s s' := by marks_le) (hcur : s'.cur = s.cur := by cur_eq) :
    FramesU env s' (.code g' :: fs) := by
  have hd := h.disj
  rw [List.pairwise_cons] at hd
  refine ⟨hown, List.pairwise_cons.mpr ⟨fun y hy l₁ l₂ a h1 h2 => ?_, hd.2⟩, ?_,
    noFresh_congr h.nf hct, h.ot.virt (fun w hw l a ha => ?_) (contFrames_of_conts hct hcur)
      ht hz, lentIn_top h.lentIn hle hlc⟩
  · obtain ⟨hn, hc1⟩ := ownCell_code_inv h1
    exact hd.1 y hy l₁ l₂ a (ownCell_code (hle ▸ hn) (hsub l₁ a hc1)) h2
  · intro w hw
    rcases List.mem_cons.mp hw with rfl | hw'
    · have hU := h.top
      obtain ⟨bd, hbd, hl, he⟩ := hU.body
      refine .inl ⟨g', rfl, ⟨⟨bd, hb ▸ hbd, hl, he.cells hc hv (fun l a ha _ => .inl (hsub l a ha))
          (fun l a ha _ => hsub l a ha) (fun l hl => by first | (rw [hle]; exact hl) | (rw [← hle]; exact hl))⟩,
        hb ▸ hU.noRegion, ho ▸ hU.owned, fun l a ha => ?_,
        fun l₁ l₂ a h1 h2 => hU.distinct l₁ l₂ a (hsub _ _ h1) (hsub _ _ h2),
        fun bd' hbd' l hl => hU.lent bd' (hb ▸ hbd') l (hle ▸ hl),
        hU.kmine_of hsub (fun l a ha => hheap _ (List.mem_cons_self ..) l a
          ((cellOf_code g' l a).mpr ha)) hsz.km (Nat.le_of_eq (congrArg Array.size hct).symm)⟩⟩
      rw [hheap _ (List.mem_cons_self ..) l a ((cellOf_code g' l a).mpr ha)]
      obtain ⟨v, hv, hn, hln⟩ := hU.cells l a (hsub l a ha)
      exact ⟨v, hv, cellU_of_eq hn hli hsz.tsk, fun hl => hln (hle ▸ hl)⟩
    · rcases h.each w (List.mem_cons_of_mem _ hw') with ⟨f, rfl, hU⟩ | hm
      · refine .inl ⟨f, rfl, hU.body, hU.noRegion, hU.owned, fun l a ha => ?_, hU.distinct, hU.lent,
          hU.kmine_of (fun _ _ h => h) (fun l a ha => hheap _ (List.mem_cons_of_mem _ hw') l a
            ((cellOf_code f l a).mpr ha)) hsz.km (Nat.le_of_eq (congrArg Array.size hct).symm)⟩
        rw [hheap _ (List.mem_cons_of_mem _ hw') l a ((cellOf_code f l a).mpr ha)]
        obtain ⟨v, hv, hn, hln⟩ := hU.cells l a ha
        exact ⟨v, hv, cellU_of_eq hn hli hsz.tsk, hln⟩
      · exact .inr (hm.congr hct hsz)
  · rcases List.mem_cons.mp hw with rfl | hw
    · exact ⟨.code g, List.mem_cons_self .., l,
        (cellOf_code g l a).mpr (hsub l a ((cellOf_code g' l a).mp ha))⟩
    · exact ⟨w, List.mem_cons_of_mem _ hw, l, ha⟩


theorem withTop_eq {s : State} {g g' : Frame} {rest : List SFrame}
    (hs : s.frames = .code g :: rest) : withTop s g' = { s with frames := .code g' :: rest } := by
  unfold withTop; rw [hs]

theorem set_none_sub {c : Array (Option Addr)} {l l' : LocalId} {b : Addr}
    (h : (c.set! l none)[l']? = some (some b)) : c[l']? = some (some b) ∧ l' ≠ l := by
  simp only [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds] at h
  split at h
  · split at h <;> simp_all
  · rename_i hne; exact ⟨h, fun e => hne e.symm⟩

/-- `Dead l` of the top frame of an unwinding (M9 step D part 2): the frame loses the cell
of `l` (if it has one), the heap changes, and the frames of the unwinding keep `FramesU`. -/
theorem dead_U {env : Env} {bd : Body} {s : State} {g : Frame} {rest fs : List SFrame}
    {l : LocalId} (hU : FramesU env s (.code g :: fs)) (hs : s.frames = .code g :: rest)
    (hr : ∀ w ∈ rest, ∀ (l : LocalId) (a : Addr), w.cellOf l = some a →
      ∃ w' ∈ fs, ∃ l' : LocalId, w'.cellOf l' = some a)
    (hbd : env.prog.bodies[g.body]? = some bd) :
    ∃ (h' : Array (Option Val)) (cs : Array (Option Addr)) (D : List Nat),
      StateT.run (ExceptT.run (execStmt env bd (.Dead l))) s =
        (.ok (), { s with heap := h', frames := .code { g with cells := cs } :: rest, droppedTasks := D }) ∧
      cs.size = g.cells.size ∧
      (∀ (l' : LocalId) (b : Addr), cs[l']? = some (some b) → g.cells[l']? = some (some b)) ∧
      (∀ w ∈ fs, ∀ (l' : LocalId) (x : Addr), w.cellOf l' = some x → h'[x]? = s.heap[x]?) ∧
      (∀ x, s.capture.getD x false = true → h'[x]? = s.heap[x]?) ∧ h'.size = s.heap.size ∧
      (∀ w ∈ taskFrames s, ∀ (l' : LocalId) (x : Addr), w.cellOf l' = some x →
        h'[x]? = s.heap[x]?) ∧ (∀ b, TaskBuf s b → h'[b]? = s.heap[b]?) ∧
      FramesU env { s with heap := h' } (.code { g with cells := cs } :: fs) := by
  have ht : TopIs s g := ⟨rest, hs⟩
  have hgU : FrameU env s g := hU.top
  have hsame : s = { s with heap := s.heap, frames := .code { g with cells := g.cells } :: rest } := by
    rw [← hs]
  have hnoop : StateT.run (ExceptT.run (execStmt env bd (.Dead l))) s = (.ok (), s) →
      ∃ (h' : Array (Option Val)) (cs : Array (Option Addr)) (D : List Nat),
      StateT.run (ExceptT.run (execStmt env bd (.Dead l))) s =
        (.ok (), { s with heap := h', frames := .code { g with cells := cs } :: rest, droppedTasks := D }) ∧
      cs.size = g.cells.size ∧
      (∀ (l' : LocalId) (b : Addr), cs[l']? = some (some b) → g.cells[l']? = some (some b)) ∧
      (∀ w ∈ fs, ∀ (l' : LocalId) (x : Addr), w.cellOf l' = some x → h'[x]? = s.heap[x]?) ∧
      (∀ x, s.capture.getD x false = true → h'[x]? = s.heap[x]?) ∧ h'.size = s.heap.size ∧
      (∀ w ∈ taskFrames s, ∀ (l' : LocalId) (x : Addr), w.cellOf l' = some x →
        h'[x]? = s.heap[x]?) ∧ (∀ b, TaskBuf s b → h'[b]? = s.heap[b]?) ∧
      FramesU env { s with heap := h' } (.code { g with cells := cs } :: fs) := fun hrun =>
    ⟨s.heap, g.cells, s.droppedTasks, by rw [hrun]; exact congrArg _ hsame, rfl, fun _ _ h => h,
      fun _ _ _ _ _ => rfl, fun _ _ => rfl, rfl, fun _ _ _ _ _ => rfl, fun _ _ => rfl, hU⟩
  cases hfor : bd.foreign l
  · cases hcl : g.cells[l]? with
    | none =>
      refine hnoop ?_
      show StateT.run (ExceptT.run (if bd.foreign l then pure () else endCell l)) s = _
      rw [hfor]; simp only [Bool.false_eq_true, ↓reduceIte]
      unfold endCell; simp only [run_bind, run_top s g ht, hcl]; rfl
    | some o =>
      cases o with
      | none =>
        refine hnoop ?_
        show StateT.run (ExceptT.run (if bd.foreign l then pure () else endCell l)) s = _
        rw [hfor]; simp only [Bool.false_eq_true, ↓reduceIte]
        unfold endCell; simp only [run_bind, run_top s g ht, hcl]; rfl
      | some a =>
        have hpl : PlainLocal g l a := by
          refine ⟨by rw [(hgU.body.choose_spec.2.2).1]; rfl, ?_, hcl⟩
          by_cases hv : g.views.lookup l = none
          · exact hv
          · exact absurd hcl (((hgU.body.choose_spec.2.2).2.1 l hv).2 a)
        obtain ⟨v, hv, -, -⟩ := hgU.cells l a hcl
        have hown := own_real hU hs hr
        have hW : TopIs (virt s (.code g :: fs)) g := ⟨fs, rfl⟩
        have hsz : (g.cells.set! l none).size = g.cells.size := by
          simp [Array.set!_eq_setIfInBounds]
        have hsub : ∀ (l' : LocalId) (b : Addr), (g.cells.set! l none)[l']? = some (some b) →
            g.cells[l']? = some (some b) := fun _ _ h => (set_none_sub h).1
        cases hk : s.kept.getD a false
        · have hkeepW : ∀ w ∈ SFrame.code { g with cells := g.cells.set! l none } :: fs,
              ∀ (l' : LocalId) (x : Addr), w.cellOf l' = some x →
              (dropState s.heap s a).heap[x]? = s.heap[x]? := by
            intro w hw l' x hx
            have hxW : IsCell (virt s (.code g :: fs)) x := by
              rcases List.mem_cons.mp hw with rfl | hw'
              · exact .inl ⟨.code g, List.mem_cons_self .., l',
                  (cellOf_code g l' x).mpr (hsub l' x ((cellOf_code _ l' x).mp hx))⟩
              · exact .inl ⟨w, List.mem_cons_of_mem _ hw', l', hx⟩
            have hxa : x ≠ a := by
              rintro rfl
              rcases List.mem_cons.mp hw with rfl | hw'
              · have h1 := set_none_sub ((cellOf_code _ l' x).mp hx)
                exact h1.2 (hgU.distinct l' l x h1.1 hcl)
              · have hd := hU.disj
                rw [List.pairwise_cons] at hd
                exact hd.1 w hw' l l' x (ownCell_code (hgU.notLent hbd hfor) hcl) hx
            have hxb : x ∉ bufsAt s.heap a := fun hb =>
              (hU.own.out a x (isCell_top hW hcl) hb).1 hxW
            exact heap_dropState s.heap s a x hxa hxb
          -- The drop of a task handle also puts it on the list of dropped handles.
          obtain ⟨D, hD⟩ : ∃ D, StateT.run (ExceptT.run (execStmt env bd (.Dead l))) s =
              (.ok (), withTop { dropState s.heap s a with droppedTasks := D }
                { g with cells := g.cells.set! l none }) := by
            by_cases hvt : ∃ k, v = .task k
            · obtain ⟨k, rfl⟩ := hvt
              exact ⟨_, run_dead_task env bd s g l a k ht hpl hfor hk hv⟩
            · refine ⟨s.droppedTasks, ?_⟩
              rw [run_dead_drop env bd s g l a v ht hpl hfor hk hv hown fun k e => hvt ⟨k, e⟩]
              rw [dropState_eq]
          refine ⟨(dropState s.heap s a).heap, g.cells.set! l none, D, ?_, hsz, hsub,
            fun w hw => hkeepW w (List.mem_cons_of_mem _ hw), fun x hx => ?_,
            size_dropState _ _ _, fun w hw l' x hx => ?_, fun b ⟨w, hw, l', c, hc, hb⟩ => ?_, ?_⟩
          · rw [hD]
            congr 1
            rw [withTop_eq (s := { dropState s.heap s a with droppedTasks := D }) (by rw [dropState_eq]; exact hs)]
            rw [dropState_eq s.heap s a]
          · have hca : s.capture.getD a false = false := hU.own.capC a (isCell_top hW hcl)
            refine heap_dropState s.heap s a x (fun e => ?_) fun hb => ?_
            · subst e; rw [hca] at hx; cases hx
            · have h2 : s.capture.getD x false = false := hU.own.capB a x (isCell_top hW hcl) hb
              rw [h2] at hx; cases hx
          · refine heap_dropState s.heap s a x (fun e => ?_) fun hb => ?_
            · subst e
              exact (hU.ot w hw l' x hx).2 (.code g) (List.mem_append_left _ (List.mem_cons_self ..))
                l ((cellOf_code g l x).mpr hcl)
            · exact (hU.own.out a x (isCell_top hW hcl) hb).1
                (.inr ⟨w, List.mem_append_right _ hw, l', hx⟩)
          · -- A buffer of a cell of another task is no cell and no buffer of `a`.
            have hcc : IsCell (virt s (.code g :: fs)) c := .inr ⟨w, List.mem_append_right _ hw, l', hc⟩
            have hca : c ≠ a := fun e => (hU.ot w hw l' c hc).2 (.code g)
              (List.mem_append_left _ (List.mem_cons_self ..)) l ((cellOf_code g l c).mpr (e ▸ hcl))
            refine heap_dropState s.heap s a b (fun e => ?_) fun hb' => ?_
            · exact (hU.own.out c b hcc hb).1 (e ▸ isCell_top hW hcl)
            · exact hU.own.disj c a hcc (isCell_top hW hcl) hca b hb hb'
          · refine framesU_shrink (s' := { s with heap := (dropState s.heap s a).heap }) hU ?_
              hsub rfl rfl rfl rfl rfl hkeepW
              (by show s.heap.size ≤ (dropState s.heap s a).heap.size; rw [size_dropState]; exact Nat.le_refl _) rfl
              rfl rfl (fun l' hl' => by
                have hne : l' ≠ l := fun e => hgU.notLent hbd hfor (e ▸ hl')
                simp only [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_ne (Ne.symm hne)])
            · have := own_deadDrop hU.own hW hcl
              have e : withTop (dropState (virt s (.code g :: fs)).heap (virt s (.code g :: fs)) a)
                  { g with cells := g.cells.set! l none } =
                  virt { s with heap := (dropState s.heap s a).heap }
                    (.code { g with cells := g.cells.set! l none } :: fs) := by
                show withTop (dropState s.heap { s with frames := .code g :: fs } a) _ = _
                rw [dropState_frames, dropState_eq s.heap s a]
                rfl
              rwa [e] at this
        · refine ⟨s.heap, g.cells.set! l none, s.droppedTasks, ?_, hsz, hsub, fun _ _ _ _ _ => rfl,
            fun _ _ => rfl, rfl, fun _ _ _ _ _ => rfl, fun _ _ => rfl, ?_⟩
          · rw [run_dead_kept env bd s g l a ht hpl hfor hk]
            congr 1
            exact withTop_eq hs
          · exact framesU_shrink hU (own_deadKept hU.own hW) hsub rfl rfl rfl rfl rfl
              (fun _ _ _ _ _ => rfl) (Nat.le_refl _) rfl rfl rfl (fun l' hl' => by
              have hne : l' ≠ l := fun e => hgU.notLent hbd hfor (e ▸ hl')
              simp only [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_ne (Ne.symm hne)])
  · refine hnoop ?_
    show StateT.run (ExceptT.run (if bd.foreign l then pure () else endCell l)) s = _
    rw [hfor]; rfl


theorem run_extractLinear_noLin' {v : Val} (s : State) (hv : NoLin v) :
    StateT.run (ExceptT.run (extractLinear v)) s = (.ok (v, []), s) :=
  run_extractLinear_noLin flatDepth deepFuel v s hv (by decide)

/-- `UnwindKont l` changes nothing when no continuation is fresh (U5g): `dropNow` finds
the record of the continuation in the cell of `l` (`OwnInv.kont`) and gives `false`. -/
theorem run_unwindKont_nf (env : Env) (bd : Body) (s : State) (g : Frame) (l : LocalId)
    (ht : TopIs s g) (hown : OwnInv s) (hnf : NoFresh s)
    (hkm : ∀ (a : Addr) (k : Nat), g.cells[l]? = some (some a) →
      s.heap[a]? = some (some (.kont k)) → KMine s k) :
    StateT.run (ExceptT.run (execStmt env bd (.UnwindKont l))) s = (.ok (), s) := by
  cases hcl : g.cells[l]? with
  | none => simp only [execStmt, run_bind, run_top s g ht, hcl]; rfl
  | some o =>
    cases o with
    | none => simp only [execStmt, run_bind, run_top s g ht, hcl]; rfl
    | some a =>
      simp only [execStmt, run_bind, run_top s g ht, hcl, Option.join, Option.bind_some, id_eq,
        run_get]
      split
      · rename_i k hv
        have hv' : s.heap[a]? = some (some (.kont k)) := by
          cases e : s.heap[a]? with
          | none => rw [e] at hv; cases hv
          | some o => rw [e] at hv; cases o <;> simp_all [Option.bind]
        have hlt := hown.kont a k (isCell_top ht hcl) hv'
        have hk : s.conts[k]? = some s.conts[k] := Array.getElem?_eq_getElem hlt
        have hst := (hnf k _ hk ((hkm a k hcl hv').rel hk)).1
        have hb : (s.conts[k].st == ContSt.fresh) = false := by
          revert hst; cases s.conts[k].st <;> intro h <;> first | rfl | exact absurd rfl h
        simp only [dropNow, run_bind, run_get, hk, hb, Bool.false_eq_true, ↓reduceIte, run_pure]
      · rfl

/-- `UnwindValue` of a whole local of the top frame of an unwinding: it keeps the state
when the value has no linear id (M9 step D part 2); a live linear value of `LinV` in an own
cell is aborted, and an inner unwinding with it goes on top (U5f.4); the same holds for a
live task handle (stage X3). -/
theorem unwindValue_U {env : Env} {bd : Body} {s : State} {g : Frame} (hgU : FrameU env s g)
    (ht : TopIs s g) (hown : OwnInv s) (l : LocalId) (act : UnwindAction) :
    StateT.run (ExceptT.run (execStmt env bd (.UnwindValue ⟨l, #[]⟩ act))) s = (.ok (), s) ∨
      ∃ a v ts, g.cells[l]? = some (some a) ∧ s.heap[a]? = some (some v) ∧
        (LinV env s v ∨ TskV s v) ∧ HdlAb s ts ∧ l ∉ g.lent ∧
        StateT.run (ExceptT.run (execStmt env bd (.UnwindValue ⟨l, #[]⟩ act))) s =
          (.ok (), abortCell s a v ts) := by
  cases hcl : g.cells[l]? with
  | none =>
    left; simp only [execStmt, unwindPlace, run_bind, run_top s g ht, hcl]; rfl
  | some o =>
    cases o with
    | none => left; simp only [execStmt, unwindPlace, run_bind, run_top s g ht, hcl]; rfl
    | some a =>
      obtain ⟨v, hv, hnl, hln⟩ := hgU.cells l a hcl
      rcases hnl with hnl | hlv
      · left
        simp only [execStmt, unwindPlace, run_bind, run_top s g ht, hcl, Option.join,
          Option.bind_some, id_eq]
        simp only [Array.forIn_toList.symm, List.forIn_nil, run_pure, run_get, hv,
          Option.bind_some, Val.get?, id_eq, run_bind,
          run_extractLinear_cell hown (isCell_top ht hcl) hv rfl (fun _ _ => rfl) hnl,
          run_store_cell s a v v hv, storeCell_same s a v hv]
        rfl
      rcases hlv with hlv | hdv | htv
      rotate_right
      · have htv0 := htv
        obtain ⟨k, rfl, hr⟩ := htv
        rw [run_unwindValue_task env bd s g l a act k ht hcl hv]
        split
        · refine .inr ⟨a, _, _, rfl, hv, .inr htv0, fun j => ?_,
            fun hl => absurd rfl ((hln hl).notTask k), rfl⟩
          rw [Array.getElem?_modify]
          split
          · rename_i e; subst e; exact .inr ⟨hr.1, rfl⟩
          · exact .inl rfl
        · exact .inl rfl
      · right
        have hlv0 := hlv
        obtain ⟨x, fs, n, ks, rfl, -, -, hn, -⟩ := hlv
        exact ⟨a, _, _, rfl, hv, .inl hlv0, .refl s, fun hl => absurd (hln hl).1 (by simp),
          run_unwindValue_lin env bd s g l a act x fs n ht hcl hv hn⟩
      · left
        obtain ⟨x, fs, n, st, rfl, hnl, hn, hst⟩ := hdv
        simp only [execStmt, unwindPlace, run_bind, run_top s g ht, hcl, Option.join,
          Option.bind_some, id_eq]
        simp only [Array.forIn_toList.symm, List.forIn_nil, run_pure, run_get, hv,
          Option.bind_some, Val.get?, id_eq, run_bind, run_extractLinear_dead hn hst hnl,
          run_store_cell s a _ _ hv, storeCell_same s a _ hv]
        rfl


/-- The end of the first frame `f` of an unwinding (its own cells dropped) keeps
`FramesU` for the frames below it. -/
theorem framesU_pop {env : Env} {s : State} {f : Frame} {more : List SFrame} (bd : Body)
    (h : FramesU env s (.code f :: more)) (hbd : env.prog.bodies[f.body]? = some bd) :
    FramesU env { s with heap := (endState s (ownList s bd f)).heap } more := by
  have hd := h.disj
  rw [List.pairwise_cons] at hd
  have hL : ∀ x ∈ ownList s bd f, IsCell (virt s (.code f :: more)) x := fun x hx => by
    obtain ⟨j, hj⟩ := mem_ownList hx
    exact .inl ⟨.code f, List.mem_cons_self .., j, (cellOf_code f j x).mpr hj⟩
  have hLm : ∀ x ∈ ownList s bd f, ∀ w ∈ more, ∀ l, w.cellOf l = some x → False := by
    intro x hx w hw l hl
    obtain ⟨j, hfj, hj⟩ := mem_ownList_fg hx
    exact hd.1 w hw j l x (ownCell_code (h.top.notLent hbd hfj) hj) hl
  have hmc : ∀ w ∈ more, ∀ l x, w.cellOf l = some x → IsCell (virt s (.code f :: more)) x :=
    fun w hw l x hl => .inl ⟨w, List.mem_cons_of_mem _ hw, l, hl⟩
  have hsame : ∀ w ∈ more, ∀ l x, w.cellOf l = some x →
      (endState s (ownList s bd f)).heap[x]? = s.heap[x]? := by
    intro w hw l x hl
    refine heap_endState s _ x (fun hx => hLm x hx w hw l hl) fun a ha hb => ?_
    exact (h.own.out a x (hL a ha) hb).1 (hmc w hw l x hl)
  refine ⟨?_, hd.2, ?_, h.nf, h.ot.virt (fun w hw l a ha => ⟨w, List.mem_cons_of_mem _ hw, l, ha⟩)
    rfl rfl (by rw [size_endState]; exact Nat.le_refl _), h.lentIn.2⟩
  · refine own_change h.own (fun a ha => ?_) rfl rfl (size_endState _ _) (fun x hx => ?_)
    · rcases ha.virt h.nc with ⟨w, hw, l, hl⟩ | ⟨w, hw, l, hl⟩
      · exact hmc w hw l a hl
      · exact .inr ⟨w, List.mem_append_right _ hw, l, hl⟩
    · have hne : ∀ y ∈ ownList s bd f,
          ¬ IsCell (virt { s with heap := (endState s (ownList s bd f)).heap } more) y := by
        intro y hy hy'
        rcases hy'.virt h.nc with ⟨w, hw, l, hl⟩ | ⟨w, hw, l, hl⟩
        · exact hLm y hy w hw l hl
        · obtain ⟨j, hj⟩ := mem_ownList hy
          exact (h.ot w hw l y hl).2 (.code f) (List.mem_append_left _ (List.mem_cons_self ..)) j
            ((cellOf_code f j y).mpr hj)
      rcases heap_endState_ch s _ x hx with hx' | ⟨a, ha, hb⟩
      · exact ⟨hne x hx', .inl (hL x hx')⟩
      · refine ⟨fun hx' => ?_, .inr ⟨a, hL a ha, hne a ha, hb⟩⟩
        rcases hx'.virt h.nc with ⟨w, hw, l, hl⟩ | ⟨w, hw, l, hl⟩
        · exact (h.own.out a x (hL a ha) hb).1 (hmc w hw l x hl)
        · exact (h.own.out a x (hL a ha) hb).1 (.inr ⟨w, List.mem_append_right _ hw, l, hl⟩)
  · intro w hw
    rcases h.each w (List.mem_cons_of_mem _ hw) with ⟨f', rfl, hU⟩ | hm
    · refine .inl ⟨f', rfl, hU.body, hU.noRegion, hU.owned, fun l a ha => ?_, hU.distinct, hU.lent,
        hU.kmine_of (fun _ _ h => h) (fun l a ha => hsame _ hw l a ((cellOf_code f' l a).mpr ha))
          (KMineUp.of_eq rfl rfl) (Nat.le_refl _)⟩
      show ∃ v, (endState s (ownList s bd f)).heap[a]? = some (some v) ∧
        CellU env { s with heap := (endState s (ownList s bd f)).heap } v ∧
        (l ∈ f'.lent → NoLinT flatDepth v)
      rw [hsame _ hw l a ((cellOf_code f' l a).mpr ha)]
      obtain ⟨v, hv, hn, hln⟩ := hU.cells l a ha
      exact ⟨v, hv, cellU_of_eq hn rfl fun _ h => h, hln⟩
    · exact .inr hm


/-- The drop of the own cells of the top frame of an unwinding keeps the values of the
cells of the frames below it and of the capture cells. -/
theorem keep_endState {env : Env} {s : State} {f : Frame} {V : List SFrame} (bd : Body)
    (h : FramesU env s (.code f :: V)) (hbd : env.prog.bodies[f.body]? = some bd) :
    (∀ w ∈ V, ∀ (l : LocalId) (x : Addr), w.cellOf l = some x →
      (endState s (ownList s bd f)).heap[x]? = s.heap[x]?) ∧
    (∀ x, s.capture.getD x false = true → (endState s (ownList s bd f)).heap[x]? = s.heap[x]?) := by
  have hd := h.disj
  rw [List.pairwise_cons] at hd
  have hL : ∀ x ∈ ownList s bd f, IsCell (virt s (.code f :: V)) x := fun x hx => by
    obtain ⟨j, hj⟩ := mem_ownList hx
    exact .inl ⟨.code f, List.mem_cons_self .., j, (cellOf_code f j x).mpr hj⟩
  refine ⟨fun w hw l x hl => heap_endState s _ x (fun hx => ?_) fun a ha hb => ?_,
    fun x hx => heap_endState s _ x (fun hm => ?_) fun a ha hb => ?_⟩
  · obtain ⟨j, hfj, hj⟩ := mem_ownList_fg hx
    exact hd.1 w hw j l x (ownCell_code (h.top.notLent hbd hfj) hj) hl
  · exact (h.own.out a x (hL a ha) hb).1 (.inl ⟨w, List.mem_cons_of_mem _ hw, l, hl⟩)
  · have h2 : s.capture.getD x false = false := h.own.capC x (hL x hm)
    rw [h2] at hx; cases hx
  · have h2 : s.capture.getD x false = false := h.own.capB a x (hL a ha) hb
    rw [h2] at hx; cases hx

/-- The drop of the own cells of the top frame of an unwinding keeps the values of the
cells of the other tasks. -/
theorem keep_endState_ot {env : Env} {s : State} {f : Frame} {V : List SFrame} (bd : Body)
    (h : FramesU env s (.code f :: V)) :
    ∀ w ∈ taskFrames s, ∀ (l : LocalId) (x : Addr), w.cellOf l = some x →
      (endState s (ownList s bd f)).heap[x]? = s.heap[x]? := by
  intro w hw l x hl
  have hL : ∀ y ∈ ownList s bd f, IsCell (virt s (.code f :: V)) y := fun y hy => by
    obtain ⟨j, hj⟩ := mem_ownList hy
    exact .inl ⟨.code f, List.mem_cons_self .., j, (cellOf_code f j y).mpr hj⟩
  refine heap_endState s _ x (fun hx => ?_) fun a ha hb => ?_
  · obtain ⟨j, hj⟩ := mem_ownList hx
    exact (h.ot w hw l x hl).2 (.code f) (List.mem_append_left _ (List.mem_cons_self ..)) j
      ((cellOf_code f j x).mpr hj)
  · exact (h.own.out a x (hL a ha) hb).1 (.inr ⟨w, List.mem_append_right _ hw, l, hl⟩)

/-- The end of the own cells of the top frame `f` keeps the buffers of the cells of the
other tasks. -/
theorem keep_endState_otB {env : Env} {s : State} {f : Frame} {V : List SFrame} (bd : Body)
    (h : FramesU env s (.code f :: V)) :
    ∀ b, TaskBuf s b → (endState s (ownList s bd f)).heap[b]? = s.heap[b]? := by
  rintro b ⟨w, hw, l, c, hl, hb⟩
  have hL : ∀ y ∈ ownList s bd f, IsCell (virt s (.code f :: V)) y := fun y hy => by
    obtain ⟨j, hj⟩ := mem_ownList hy
    exact .inl ⟨.code f, List.mem_cons_self .., j, (cellOf_code f j y).mpr hj⟩
  have hcc : IsCell (virt s (.code f :: V)) c := .inr ⟨w, List.mem_append_right _ hw, l, hl⟩
  refine heap_endState s _ b (fun hx => (h.own.out c b hcc hb).1 (hL b hx)) fun a ha hb' => ?_
  have hca : c ≠ a := fun e => by
    obtain ⟨j, hj⟩ := mem_ownList ha
    exact (h.ot w hw l c hl).2 (.code f) (List.mem_append_left _ (List.mem_cons_self ..)) j
      ((cellOf_code f j c).mpr (e ▸ hj))
  exact h.own.disj c a hcc (hL a ha) hca b hb hb'

/-- A `Goto` of a frame in chain mode, in a body with no copy region: the frame goes to
the start of the block, and nothing else changes. -/
theorem run_goto_chain (env : Env) (s : State) (f : Frame) (b : BlockId) (ht : TopIs s f)
    (hr : NoRegion env f.body) (hc : f.chain = true) :
    StateT.run (ExceptT.run (goto env b)) s = (.ok (), withTop s { f with block := b, stmt := 0 }) := by
  obtain ⟨fs, hfs⟩ := ht
  unfold goto enterBlock enterAt
  simp only [run_bind, run_top s f ⟨fs, hfs⟩, find_region_none env f f.block hr,
    find_region_none env f b hr, run_pure, setTop, run_modify, run_get]
  rw [hfs]
  simp only [hc, Bool.not_true, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  simp only [withTop, hfs]
  rfl


/-- The pad of frame `f` (the cleanup block that its unwinding starts at) is none. -/
def NoPad (bd : Body) (f : Frame) : Prop :=
  f.chain = true ∨ ∀ blk, bd.blocks[f.block]? = some blk → blk.stmts.size ≤ f.stmt →
    blk.term.kind.unwindSucc = none

/-- The unwinding of a code frame with no pad, whose cells have values of `NoLinT` or of
`LinV` and that owns no closure cell: its own cells are dropped (as at a `Return`), the
records of its linear values become aborted, and the values go on the abort list of the
unwinding (U5f.4). -/
theorem run_unwindFrame_free (env : Env) (bd : Body) (s : State) (f : Frame) (more : List SFrame)
    (ab : List Val) (after : After) (pre : Bool) (kids : List Nat) (ws V : List SFrame)
    (hfr : s.frames = .unwind more ab after pre kids :: ws)
    (hb : env.prog.bodies[f.body]? = some bd) (hpad : NoPad bd f) (hfo : f.owned = [])
    (hown : OwnInv (virt s (.code f :: V))) (hnd : (ownList s bd f).Nodup)
    (hu : ∀ a ∈ ownList s bd f, ∀ v, s.heap[a]? = some (some v) →
      CellU env s v) :
    StateT.run (ExceptT.run (unwindFrame env (.code f))) s =
      (.ok (), abortPop s bd f
        (.unwind more (ab ++ (popOut s bd f).1) after pre kids :: ws)) := by
  have hc : ∀ a ∈ ownList s bd f, IsCell (virt s (.code f :: V)) a := fun a ha => by
    obtain ⟨j, hj⟩ := mem_ownList ha
    exact .inl ⟨.code f, List.mem_cons_self .., j, (cellOf_code f j a).mpr hj⟩
  unfold unwindFrame
  simp only [run_bind, body, hb, run_pure]
  rcases hpad with hch | hpad
  simp only [hch, ↓reduceIte]
  rotate_left
  rcases hbk : bd.blocks[f.block]? with _ | blk
  simp only [ite_self]
  rotate_left
  by_cases hge : f.stmt ≥ blk.stmts.size
  simp only [hge, ↓reduceIte, hpad blk hbk hge, ite_self]
  rotate_left
  simp only [hge, ↓reduceIte, ite_self]
  all_goals
    simp only [run_bind]
    rw [run_ownCells env _ f bd hb, hfo]
    have hol : (List.range f.cells.size).reverse.filterMap (ownPred s bd f) = ownList s bd f := rfl
    simp only [hol, List.append_nil]
    rw [run_forIn_rest_accG _ _ _ (fun a t => { dropState s.heap t a with
      droppedTasks := dropTsk s a ++ t.droppedTasks }) (fun a b => b ++ foundAt s a)
      (fun ys t => (∀ a ∈ ys, IsCell (virt s (.code f :: V)) a) ∧ ys.Nodup ∧
        DropRest (virt s (.code f :: V)) t ys ∧ (t.lins = s.lins ∧ t.tasks = s.tasks) ∧
        ∀ a ∈ ys, ∀ v, s.heap[a]? = some (some v) → CellU env s v) ?_ ?_ s
      ⟨hc, hnd, fun a _ => ⟨rfl, fun _ _ => rfl⟩, ⟨rfl, rfl⟩, hu⟩]
    rotate_left
    · intro a ys t b ⟨hsub, _, hr, hlt, hu⟩
      obtain ⟨ht, hsame⟩ := hr a (List.mem_cons_self ..)
      simp only [run_bind, run_get]
      split
      · rename_i v hv
        obtain ⟨r, h1, h2⟩ := cell_extract_drop (env := env) hown (hsub a (List.mem_cons_self ..))
          hv ht hsame hlt.1 hlt.2 (hu a (List.mem_cons_self ..) v (ht ▸ hv))
        change _ = (Except.ok (r, foundAt s a), t) at h1
        simp only [run_bind, h1, h2, List.contains_nil, Bool.not_false, ↓reduceIte, run_free]
        rfl
      · rename_i hv
        have hb0 := dropCell_none _ t a ht (fun v e => hv v e)
        simp only [List.contains_nil, Bool.not_false, ↓reduceIte, run_bind, run_free]
        have hd0 : dropAt s.heap a = [] := dropAt_nil hb0
        rw [foundAt_none (S := s) (fun v e => hv v (ht.trans e)),
          dropTsk_nil (S := s) (fun k e => hv _ (ht.trans e))]
        simp only [dropState, hd0, List.foldl_nil, List.append_nil, List.nil_append]
        rfl
    · intro a ys t ⟨hsub, hn, hr, hlt, hu⟩
      exact ⟨fun b hb => hsub b (List.mem_cons_of_mem _ hb), (List.nodup_cons.mp hn).2,
        dropRest_step (virt s (.code f :: V)) t a ys hown hsub hn hr,
         ⟨(lins_dropState ..).trans hlt.1, (tasks_dropState ..).trans hlt.2⟩,
        fun b hb => hu b (List.mem_cons_of_mem _ hb)⟩
    rw [foldl_append_found, List.nil_append]
    have e1 : (ownList s bd f).foldl (fun t a => { dropState s.heap t a with
        droppedTasks := dropTsk s a ++ t.droppedTasks }) s = { endState s (ownList s bd f) with
        droppedTasks := (ownList s bd f).foldl (fun D a => dropTsk s a ++ D) s.droppedTasks } :=
      foldl_dropTsk s.heap s _ s
    rw [e1]
    have hL : LiveIds { endState s (ownList s bd f) with
        droppedTasks := (ownList s bd f).foldl (fun D a => dropTsk s a ++ D) s.droppedTasks }
        ((ownList s bd f).flatMap (foundAt s)) :=
      liveIds_found (env := env) (S := virt s (.code f :: V)) hown hc hnd (lins_endState _ _) hu
    simp only [run_abortFound_live env _ _ hL]
    have hfr' : (endState s (ownList s bd f)).frames = .unwind more ab after pre kids :: ws := by
      rw [frames_endState]; exact hfr
    unfold addToUnwind abortPop popOut
    simp only [run_bind, run_get, run_modify, hfr', List.nil_append, lins_endState, tasks_endState]
    rw [endState_eq]


/-- Frame `f` in chain mode at the start of cleanup block `p`. -/
def chainOf (f : Frame) (p : BlockId) : Frame :=
  { f with chain := true, block := p, stmt := 0, pending := none }

/-- The unwinding of a code frame that waits at a terminator with a cleanup block `p`: the
frame goes on in chain mode at the start of `p`. -/
theorem run_unwindFrame_pad (env : Env) (bd : Body) (s : State) (f : Frame) (blk : Block)
    (p : BlockId) (hb : env.prog.bodies[f.body]? = some bd) (hch : f.chain = false)
    (hblk : bd.blocks[f.block]? = some blk) (hge : blk.stmts.size ≤ f.stmt)
    (hp : blk.term.kind.unwindSucc = some p) :
    StateT.run (ExceptT.run (unwindFrame env (.code f))) s =
      (.ok (), { s with frames := .code (chainOf f p) :: s.frames }) := by
  unfold unwindFrame
  simp only [run_bind, body, hb, run_pure, hch, Bool.false_eq_true, ↓reduceIte, hblk,
    show f.stmt ≥ blk.stmts.size from hge, hp]
  rfl


/-- `dropFrames` of no frame does nothing. -/
theorem dropFrames_nil (env : Env) (s : State) :
    StateT.run (ExceptT.run (dropFrames env [])) s = (.ok (), s) := by
  unfold dropFrames
  rw [show deepFuel = 99999 + 1 from rfl]
  rfl

/-- The unwinding of the clause mark of a continuation that is not fresh and holds no
frame: the continuation is dropped. -/
theorem run_unwindFrame_clause (env : Env) (s : State) (k : Nat) (r : ContRec)
    (hk : s.conts[k]? = some r) (hfr : r.frames = []) (hst : r.st ≠ .fresh) :
    StateT.run (ExceptT.run (unwindFrame env (.clause k))) s =
      (.ok (), { s with conts := s.conts.set! k { r with st := .dropped } }) := by
  have hlt : k < s.conts.size := lt_of_getElem? hk
  have hr : { r with frames := [] } = r := by cases r; simp_all
  unfold unwindFrame takeFrames dropNow endCont
  simp only [run_bind, run_get, hk, run_modify, hr]
  have h2 : (s.conts.set! k r)[k]? = some r := by
    simp [Array.set!_eq_setIfInBounds, hlt]
  have hb : (r.st == .fresh) = false := by
    cases h : r.st <;> first | rfl | exact absurd h hst
  simp only [h2, hb, Bool.false_eq_true, ↓reduceIte, run_pure, hfr]
  simp only [run_bind, run_get, h2, run_modify, dropFrames_nil, hfr]
  simp only [Array.set!_eq_setIfInBounds, Array.setIfInBounds_setIfInBounds]

/-- A drop of a continuation that is not fresh, or of the running task, keeps `NoFresh`. -/
theorem noFresh_drop {s : State} {k : Nat} {r : ContRec} (h : NoFresh s)
    (hk : s.conts[k]? = some r) (ho : r.st ≠ .fresh ∨ r.owner = s.cur) :
    NoFresh { s with conts := s.conts.set! k { r with st := .dropped } } := by
  intro j r' hj ho'
  simp only [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds] at hj
  split at hj
  · split at hj
    · cases hj
      exact (h k r hk ho).drop
    · rename_i e _; subst e; exact absurd (lt_of_getElem? hk) ‹_›
  · exact h j r' hj ho'

/-- Each continuation of `s` that stays in `s'` makes the table of `s'` no shorter. -/
theorem conts_le_of_get {s s' : State}
    (hc : ∀ (j : Nat) (r : ContRec), s.conts[j]? = some r → ∃ r', s'.conts[j]? = some r') :
    s.conts.size ≤ s'.conts.size := by
  by_cases hz : s.conts.size = 0
  · omega
  obtain ⟨r', h'⟩ := hc (s.conts.size - 1) _ (Array.getElem?_eq_getElem (by omega))
  have := lt_of_getElem? h'
  omega

/-- The frames of an unwinding keep `FramesU` in a state with the same heap, where each
continuation stays, and no continuation is fresh. -/
theorem framesU_conts {env : Env} {s s' : State} {W : List SFrame} (h : FramesU env s W)
    (hh : s'.heap = s.heap) (hk : s'.kept = s.kept) (hcp : s'.capture = s.capture)
    (hl : s'.lins = s.lins) (hnf : NoFresh s')
    (hc : ∀ (j : Nat) (r : ContRec), s.conts[j]? = some r → ∃ r', s'.conts[j]? = some r')
    (ht : taskFrames s' = taskFrames s := by tasks_eq)
    (hz : MarksLe s s' := by marks_le) : FramesU env s' W := by
  refine ⟨own_cells h.own hh hk hcp (fun a ha => Or.inl ?_) (linsUp_of_eq hl)
      (conts_le_of_get hc), h.disj, ?_, hnf,
    h.ot.virt (fun w hw l a ha => ⟨w, hw, l, ha⟩) (by rw [hnf.frames, h.nc]) ht
      (by first | (apply linsUp_of_eq; rw [hh]; done) | (apply linsUp_of_eq; rw [hh]; rfl) | (rw [hh]; exact Nat.le_refl _)),
    h.lentIn⟩
  · rcases ha with ⟨w, hw, l, hl⟩ | ⟨w, hw, l, hl⟩
    · exact .inl ⟨w, hw, l, hl⟩
    · have hw' : w ∈ contFrames s' ++ taskFrames s' := hw
      rw [hnf.frames, List.nil_append, ht] at hw'
      exact .inr ⟨w, List.mem_append_right _ hw', l, hl⟩
  · intro w hw
    rcases h.each w hw with ⟨f, rfl, hf⟩ | hm
    · refine .inl ⟨f, rfl, hf.body, hf.noRegion, hf.owned, fun l a ha => ?_, hf.distinct, hf.lent,
        hf.kmine_of (fun _ _ h => h) (fun _ _ _ => by rw [hh]) hz.km (conts_le_of_get hc)⟩
      rw [hh]
      obtain ⟨v, hv, hn, hln⟩ := hf.cells l a ha
      exact ⟨v, hv, cellU_of_eq hn hl hz.tsk, hln⟩
    · exact .inr (hm.keepSz (conts_le_of_get hc) hz)

/-- A frame of the first cut of an unwinding: a code frame or a mark. -/
def CodeOrHandle (s : State) (w : SFrame) : Prop := (∃ f, w = .code f) ∨ MarkU s w

theorem childrenIn_go_nil (n : Nat) (s : State) :
    StateT.run (ExceptT.run (childrenIn.go (n + 1) [])) s = (.ok [], s) := rfl

/-- Code frames and handler marks have no child task (stage MM: the frames of a template). -/
theorem run_childrenIn_ch (n : Nat) (fs : List SFrame) (s : State)
    (hfs : ∀ w ∈ fs, (∃ f, w = .code f) ∨ ∃ i c o, w = .handle i c o) :
    StateT.run (ExceptT.run (childrenIn.go (n + 1) fs)) s = (.ok [], s) := by
  unfold childrenIn.go
  simp only [run_bind]
  rw [run_forIn_rest_acc _ _ _ (fun _ t => t)
    (fun ys t => t = s ∧ ∀ w ∈ ys, (∃ f, w = .code f) ∨ ∃ i c o, w = .handle i c o) ?_ ?_ s
    ⟨rfl, hfs⟩]
  · have : ∀ (xs : List SFrame) (t : State), xs.foldl (fun s _ => s) t = t := by
      intro xs; induction xs with
      | nil => intro t; rfl
      | cons _ _ ih => intro t; exact ih t
    rw [this]; rfl
  · intro a ys t ⟨rfl, h⟩
    rcases h a (List.mem_cons_self ..) with ⟨f, rfl⟩ | ⟨i, c, o, rfl⟩
    · rfl
    · rfl
  · intro a ys t ⟨ht, h⟩
    exact ⟨ht, fun w hw => h w (List.mem_cons_of_mem _ hw)⟩

/-- The frames of a template of the first cut are code frames and handler marks. -/
theorem CopyShape.ch {env : Env} {fs : List SFrame} (h : CopyShape env fs) :
    ∀ w ∈ fs, (∃ f, w = .code f) ∨ ∃ i c o, w = .handle i c o := fun w hw => by
  rcases h w hw with ⟨cf, _, rfl, -⟩ | ⟨i, cls, o, rfl, -⟩
  · exact .inl ⟨cf, rfl⟩
  · exact .inr ⟨i, cls, o, rfl⟩

/-- Task `c` is a child of a scope of the running task (stage X). -/
def ScopeKid (s : State) (c : Nat) : Prop :=
  ∃ (sid : Nat) (sc : Weft.Sem.ScopeRec),
    s.scopes[sid]? = some sc ∧ sc.owner = s.cur ∧ c ∈ sc.children

/-- The tasks that `childrenIn` finds in the frames of an unwinding are children of scopes
of the running task. The marks of continuations have no frames, and with no scope there is
no child. -/
theorem run_childrenIn {env : Env} (fs : List SFrame) (s : State)
    (hfs : ∀ w ∈ fs, CodeOrHandle s w) (hnf : NoFresh s) (hTd : TemplDrop env s) : ∃ out, StateT.run (ExceptT.run (childrenIn fs)) s = (.ok out, s) ∧
      (∀ c ∈ out, ScopeKid s c) ∧ ((∀ w ∈ fs, NoScopeW w) → out = []) := by
  unfold childrenIn
  rw [show deepFuel = 99998 + 1 + 1 from rfl]
  unfold childrenIn.go
  simp only [run_bind]
  suffices H : ∀ (fs : List SFrame) (acc : List Nat), (∀ w ∈ fs, CodeOrHandle s w) →
      (∀ c ∈ acc, ScopeKid s c) → ∃ out,
        StateT.run (ExceptT.run (forIn fs acc fun fr out => (match fr with
          | .scope sid | .fork sid _ _ => do
            pure (ForInStep.yield (out ++ (((← get).scopes[sid]?).map (·.children)).getD []))
          | .clause k => do
            let inner : List SFrame := (((← get).conts[k]?).map (·.frames)).getD []
            pure (ForInStep.yield (out ++ (← childrenIn.go (99998 + 1) inner)))
          | .unwind inner .. => do
            pure (ForInStep.yield (out ++ (← childrenIn.go (99998 + 1) inner)))
          | _ => pure (ForInStep.yield out) : M (ForInStep (List Nat))))) s = (.ok out, s) ∧
        (∀ c ∈ out, ScopeKid s c) ∧ ((∀ w ∈ fs, NoScopeW w) → out = acc) by
    obtain ⟨out, h1, h2, h3⟩ := H fs [] hfs (fun _ h => by cases h)
    refine ⟨out, ?_, h2, h3⟩
    erw [h1]
    rfl
  intro fs
  induction fs with
  | nil => intro acc _ ha; exact ⟨acc, rfl, ha, fun _ => rfl⟩
  | cons a fs ih =>
    intro acc h ha
    have h' := fun w hw => h w (List.mem_cons_of_mem _ hw)
    rw [List.forIn_cons]
    rcases h a (List.mem_cons_self ..) with ⟨f, rfl⟩ | ⟨i, c, o, rfl⟩ | ⟨k, r, rfl, hk, hkk⟩ |
      ⟨id, h0, rfl⟩ | ⟨si, rfl, -⟩ | ⟨sid, sc, rfl, hsc, how⟩ | ⟨sid, ts, h0, sc, rfl, hsc, how⟩
    · obtain ⟨out, e, h2, h3⟩ := ih acc h' ha
      exact ⟨out, e, h2, fun hn => h3 fun w hw => hn w (List.mem_cons_of_mem _ hw)⟩
    · obtain ⟨out, e, h2, h3⟩ := ih acc h' ha
      exact ⟨out, e, h2, fun hn => h3 fun w hw => hn w (List.mem_cons_of_mem _ hw)⟩
    · obtain ⟨out, e, h2, h3⟩ := ih acc h' ha
      refine ⟨out, ?_, h2, fun hn => h3 fun w hw => hn w (List.mem_cons_of_mem _ hw)⟩
      have hr := (hTd.rec_of hk (hnf k r hk (hkk.rel hk)).1).1.ch
      simp only [run_bind, run_get, hk, Option.map_some, Option.getD_some]
      rw [run_childrenIn_ch _ r.frames _ hr]
      simp only [List.append_nil, run_pure]
      exact e
    · obtain ⟨out, e, h2, h3⟩ := ih acc h' ha
      exact ⟨out, e, h2, fun hn => h3 fun w hw => hn w (List.mem_cons_of_mem _ hw)⟩
    · obtain ⟨out, e, h2, h3⟩ := ih acc h' ha
      exact ⟨out, e, h2, fun hn => h3 fun w hw => hn w (List.mem_cons_of_mem _ hw)⟩
    · obtain ⟨out, e, h2, h3⟩ := ih (acc ++ sc.children) h' fun c hc =>
        (List.mem_append.mp hc).elim (ha c) fun hc => ⟨sid, sc, hsc, how, hc⟩
      refine ⟨out, ?_, h2, fun hn => absurd rfl ((hn _ (List.mem_cons_self ..)).1 sid)⟩
      simp only [run_bind, run_get, hsc, Option.map_some, Option.getD_some, run_pure]
      exact e
    · obtain ⟨out, e, h2, h3⟩ := ih (acc ++ sc.children) h' fun c hc =>
        (List.mem_append.mp hc).elim (ha c) fun hc => ⟨sid, sc, hsc, how, hc⟩
      refine ⟨out, ?_, h2, fun hn => absurd rfl ((hn _ (List.mem_cons_self ..)).2 sid ts h0)⟩
      simp only [run_bind, run_get, hsc, Option.map_some, Option.getD_some, run_pure]
      exact e

/-- The task `c` is done, or there is no task `c` (`isDone`). -/
def DoneB (s : State) (c : Nat) : Bool := ((s.tasks[c]?).map (·.st == .done)).getD true

theorem run_notDone (ts : List Nat) (s : State) :
    StateT.run (ExceptT.run (notDone ts)) s = (.ok (ts.filter fun c => !DoneB s c), s) := rfl

/-- `NoPend` reads only the scopes, the records and the tasks of the state. -/
theorem noPend_congr {s s' : State} {fs : List SFrame} (h : NoPend s fs)
    (hsc : s'.scopes = s.scopes) (hc : s'.conts = s.conts) (ht : s'.tasks = s.tasks) :
    NoPend s' fs := by
  obtain ⟨out, h1, h2⟩ := h
  obtain ⟨e, he⟩ := readSC_childrenIn_go deepFuel fs s
  have e1 := he s rfl rfl
  have h1' : StateT.run (ExceptT.run (childrenIn.go deepFuel fs)) s = (.ok out, s) := h1
  have : e = .ok out := by rw [e1] at h1'; exact (Prod.mk.inj h1').1
  subst this
  refine ⟨out, he s' hsc hc, ?_⟩
  rw [run_notDone] at h2 ⊢
  have hd : ∀ c, DoneB s' c = DoneB s c := fun c => by unfold DoneB; rw [ht]
  simp only [hd]
  rw [(Prod.mk.inj h2).1]

/-- The default proof that a change keeps `NoPend`: it keeps the scopes, the records and
the tasks. -/
syntax "pend_keep" : tactic
macro_rules
  | `(tactic| pend_keep) => `(tactic| exact fun _ h => h)
macro_rules
  | `(tactic| pend_keep) => `(tactic| exact fun _ h => noPend_congr h rfl rfl rfl)

/-- A step of an unwinding with no value to abort and no child to wait for: the first
frame leaves the unwinding, and it unwinds. -/
theorem run_unwindStep_frame (env : Env) (s : State) (w : SFrame) (more : List SFrame)
    (after : After) (pre : Bool) (rest : List SFrame)
    (hfr : s.frames = .unwind (w :: more) [] after pre [] :: rest)
    (hnp : pre = false → NoPend s (w :: more)) :
    StateT.run (ExceptT.run (step env)) s =
      StateT.run (ExceptT.run (unwindFrame env w))
        { s with frames := .unwind more [] after true [] :: rest } := by
  rw [run_step_pre env s _ _ _ pre _ hfr hnp]
  unfold unwindStep
  simp only [run_bind, run_get, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rfl

/-- A frame leaves the frames of an unwinding. -/
theorem framesU_tail {env : Env} {s : State} {w : SFrame}
    {more : List SFrame} (h : FramesU env s (w :: more)) : FramesU env s more := by
  have hd := h.disj
  rw [List.pairwise_cons] at hd
  refine ⟨own_subC h.own rfl rfl rfl (fun a ⟨w, hw, l, hl⟩ =>
      .inl ⟨w, List.mem_cons_of_mem _ hw, l, hl⟩), hd.2,
    fun w hw => h.each w (List.mem_cons_of_mem _ hw), h.nf,
    h.ot.virt (fun w hw l a ha => ⟨w, List.mem_cons_of_mem _ hw, l, ha⟩) rfl rfl (Nat.le_refl _),
    h.lentIn.2⟩

/-- The top frame of an unwinding changes, with the same cells, body and environments. -/
theorem framesU_same {env : Env} {s s' : State} {g g' : Frame} {fs : List SFrame}
    (h : FramesU env s (.code g :: fs)) (hcl : g'.cells = g.cells) (hb : g'.body = g.body)
    (hv : g'.views = g.views) (hc : g'.copyEnvs = g.copyEnvs) (ho : g'.owned = g.owned)
    (hh : s'.heap = s.heap) (hk : s'.kept = s.kept) (hcp : s'.capture = s.capture)
    (hl : s'.lins = s.lins) (hct : s'.conts = s.conts)
    (ht : taskFrames s' = taskFrames s := by tasks_eq) (hle : g'.lent = g.lent := by lent_eq)
    (hsz : MarksLe s s' := by marks_le) (hcur : s'.cur = s.cur := by cur_eq) :
    FramesU env s' (.code g' :: fs) := by
  have h' := framesU_congr h hh hk hcp hl hct ht hsz hcur
  refine framesU_shrink h' ?_ (fun l b hb' => hcl ▸ hb') hb hv hc ho rfl (fun _ _ _ _ _ => rfl)
    (Nat.le_refl _) rfl hle rfl (fun l _ => by rw [hcl])
  refine own_subC h'.own rfl rfl rfl (fun a ⟨w, hw, l, hl'⟩ => ?_)
  rcases List.mem_cons.mp hw with rfl | hw'
  · refine .inl ⟨.code g, List.mem_cons_self .., l, ?_⟩
    rw [cellOf_code] at hl' ⊢; rw [← hcl]; exact hl'
  · exact .inl ⟨w, List.mem_cons_of_mem _ hw', l, hl'⟩


/-- The frames of an unwinding keep `FramesU` in a state with the same heap, where the
records of the linear values in their cells stay (U5f.4: the unwinder aborts the records
of other values). -/
theorem framesU_lins {env : Env} {s s' : State} {W : List SFrame} (h : FramesU env s W)
    (hh : s'.heap = s.heap) (hk : s'.kept = s.kept) (hcp : s'.capture = s.capture)
    (hc : s'.conts = s.conts) (hlu : LinsUp s s')
    (hlk : ∀ w ∈ W, ∀ (l : LocalId) (a : Addr), w.cellOf l = some a → LinKeepAt s s' a)
    (ht : taskFrames s' = taskFrames s := by tasks_eq)
    (hz : MarksLe s s' := by marks_le) (hcur : s'.cur = s.cur := by cur_eq) : FramesU env s' W := by
  refine ⟨own_cells h.own hh hk hcp (fun a ha => Or.inl ?_) hlu, h.disj, ?_, ?_, ?_, h.lentIn⟩
  · rcases ha with ⟨w, hw, l, hl⟩ | ⟨w, hw, l, hl⟩
    · exact .inl ⟨w, hw, l, hl⟩
    · refine .inr ⟨w, ?_, l, hl⟩
      have e1 : contFrames s' = contFrames s := contFrames_of_conts hc hcur
      have hw' : w ∈ contFrames s' ++ taskFrames s' := hw
      show w ∈ contFrames s ++ taskFrames s
      rwa [e1, ht] at hw'
  · intro w hw
    rcases h.each w hw with ⟨f, rfl, hf⟩ | hm
    · refine .inl ⟨f, rfl, hf.body, hf.noRegion, hf.owned, fun l a ha => ?_, hf.distinct, hf.lent,
        hf.kmine_of (fun _ _ h => h) (fun _ _ _ => by rw [hh]) hz.km
          (Nat.le_of_eq (congrArg Array.size hc).symm)⟩
      obtain ⟨v, hv, hn, hln⟩ := hf.cells l a ha
      refine ⟨v, by rw [hh]; exact hv, cellU_keep hn
        (hlk _ hw l a ((cellOf_code f l a).mpr ha)) hv hz.tsk, hln⟩
    · exact .inr (hm.congr hc hz)
  · exact noFresh_congr h.nf hc
  · exact h.ot.virt (fun w hw l a ha => ⟨w, hw, l, ha⟩) (contFrames_of_conts hc hcur) ht
      (by rw [hh]; exact Nat.le_refl _)

/-- A value that the unwinder finds in an own cell of a frame of `FrameU` is a live linear
value of `LinV` in that cell, or a task handle (stage X3). -/
theorem found_lin {env : Env} {s : State} {bd : Body} {f : Frame} {b : Addr} {x : Val}
    (hU : FrameU env s f) (hb : b ∈ ownList s bd f) (hx : x ∈ foundAt s b) :
    (LinV env s x ∨ TskV s x) ∧ s.heap[b]? = some (some x) := by
  obtain ⟨j, hj⟩ := mem_ownList hb
  obtain ⟨hv, hx'⟩ := mem_foundAt hx
  obtain ⟨v, hv', hn, -⟩ := hU.cells j b hj
  rw [hv] at hv'; cases hv'
  rcases hx' with ⟨fs, y, n, rfl, hlv⟩ | ⟨k, rfl⟩
  · rcases hn with hn | hn | ⟨_, _, n', st, e, -, hn', hst⟩ | hn
    · exact absurd hn.1 (by simp)
    · exact ⟨.inl hn, hv⟩
    · cases e; rw [hn'] at hlv; cases hlv; exact absurd rfl hst
    · exact ⟨.inr hn, hv⟩
  · rcases hn with hn | hn | hn | hn
    · exact absurd rfl (hn.notTask k)
    · exact absurd rfl (hn.notTask k)
    · exact absurd rfl (hn.notTask k)
    · exact ⟨.inr hn, hv⟩

/-- A value that the unwinder found has a record with a flag, if it has a linear id. -/
theorem found_flag {env : Env} {s : State} {x : Val} (h : LinV env s x ∨ TskV s x) {m : Nat}
    (hm : linIdOf x = some m) : ∃ st, s.lins[m]? = some (st, true) := by
  rcases h with ⟨y, fs, m', ks, rfl, -, -, hl, -⟩ | ⟨k, rfl, -⟩
  · simp only [linIdOf] at hm; cases hm
    exact ⟨_, hl⟩
  · cases hm

/-- The value that the unwinder found goes on the abort list (stage X3). -/
theorem found_abV {env : Env} {s s' : State} {x : Val} (h : LinV env s x ∨ TskV s x)
    (hz : ∀ t, ResT s t → ResT s' t) : AbV env s' x :=
  h.elim (·.abV) fun ⟨k, e, hr⟩ => .inr ⟨k, e, hz k hr⟩

/-- The end of the own cells of frame `f` ends only handles of child tasks (stage X3). -/
theorem popOut_hdl {env : Env} {s : State} {bd : Body} {f : Frame} (hU : FrameU env s f) :
    HdlAb s (popOut s bd f).2.1 := by
  intro k
  refine (abRun_tasks _ _ _ k).imp id fun ⟨hm, e⟩ => ⟨?_, e⟩
  obtain ⟨b, hb, hx⟩ := List.mem_flatMap.mp hm
  rcases (found_lin hU hb hx).1 with h | ⟨k', e, hr⟩
  · exact absurd rfl (h.notTask k)
  · cases e; exact hr.1

/-- The values that go on the abort list at the end of the own cells of frame `f`. -/
theorem popOut_abVs {env : Env} {s : State} {bd : Body} {f : Frame} {fr : List SFrame}
    (hU : FrameU env s f) : AbVs env (abortPop s bd f fr) (popOut s bd f).1 := by
  intro x hx
  obtain ⟨b, hb, hxb⟩ := List.mem_flatMap.mp (abRun_sub _ _ _ x hx)
  exact found_abV (found_lin hU hb hxb).1 fun t h =>
    h.keep (s' := abortPop s bd f fr) (.of_eqT rfl rfl (.of_map (popOut_hdl hU).keep))

/-- The records of the values found in the own cells of the top frame `f` are not the
records of the values in the cells of the other frames `V`. -/
theorem found_other {env : Env} {s : State} {bd : Body} {f : Frame} {V : List SFrame}
    (h : FramesU env s (.code f :: V)) (_hbd : env.prog.bodies[f.body]? = some bd)
    {a : Addr} (ha : IsCell (virt s (.code f :: V)) a)
    (hno : ∀ b ∈ ownList s bd f, a ≠ b) {v : Val} (hv : s.heap[a]? = some (some v)) {n : Nat}
    (hn : linIdOf v = some n) : ∀ x ∈ (ownList s bd f).flatMap (foundAt s), linIdOf x ≠ some n := by
  intro x hx e
  obtain ⟨b, hb, hxb⟩ := List.mem_flatMap.mp hx
  obtain ⟨hbx, ⟨fs, y, m, rfl, -⟩ | ⟨k, rfl⟩⟩ := mem_foundAt hxb
  rotate_left
  · cases e
  obtain ⟨j, hj⟩ := mem_ownList hb
  have hcb : IsCell (virt s (.code f :: V)) b := .inl ⟨.code f, List.mem_cons_self .., j, (cellOf_code f j b).mpr hj⟩
  exact hno b hb (h.own.luniq a b n ha hcb (by rw [cellId_some hv]; exact hn)
    (by rw [cellId_some hbx]; exact e))

/-- The end of the own cells of the top frame `f` of an unwinding (`abortPop`): the frames
`V` below it keep `FramesU`. -/
theorem framesU_abortPop {env : Env} {s : State} {f : Frame} {V : List SFrame} (bd : Body)
    (fr : List SFrame) (h : FramesU env s (.code f :: V)) (hbd : env.prog.bodies[f.body]? = some bd) :
    FramesU env (abortPop s bd f fr) V := by
  have h1 := framesU_pop bd h hbd
  obtain ⟨k1, -⟩ := keep_endState bd h hbd
  have hd := h.disj
  rw [List.pairwise_cons] at hd
  have hh : HdlAb s (abortPop s bd f fr).tasks := popOut_hdl h.top
  refine framesU_lins h1 rfl rfl rfl rfl ?_ ?_ (hh.taskFrames (s' := abortPop s bd f fr) rfl) (.of_hdl rfl rfl rfl hh)
  · intro n e he
    refine abortLins_flag s.lins _ n e he fun x hx m hm => ?_
    obtain ⟨b, hb, hxb⟩ := List.mem_flatMap.mp hx
    exact found_flag (found_lin h.top hb hxb).1 hm
  · intro w hw l a ha v hv n oa hn hl
    have hv0 : s.heap[a]? = some (some v) := by
      rw [← k1 w hw l a ha]; exact hv
    show (abortLins s.lins _)[n]? = _
    rw [abortLins_other _ _ _ (found_other h hbd (.inl ⟨w, List.mem_cons_of_mem _ hw, l, ha⟩)
      (fun b hb e => ?_) hv0 hn)]
    · exact hl
    · subst e
      obtain ⟨j, hfj, hj⟩ := mem_ownList_fg hb
      exact hd.1 w hw j l a (ownCell_code (h.top.notLent hbd hfj) hj) ha

/-- The state after `abortPop` keeps the frames `rest` below `V` (U5f.4). -/
theorem restKeep_abortPop {env : Env} {s : State} {f : Frame} {V rest : List SFrame} (bd : Body)
    (fr : List SFrame) (h : FramesU env s (.code f :: V)) (hbd : env.prog.bodies[f.body]? = some bd)
    (hrest : ∀ w ∈ rest, w ∈ V) (_hct : contFrames (abortPop s bd f fr) = contFrames s) :
    (LinsUp s (abortPop s bd f fr) ∧ ∀ w ∈ rest ++ taskFrames s, ∀ (l : LocalId) (a : Addr),
      w.cellOf l = some a → LinKeepAt s (abortPop s bd f fr) a) := by
  have hd := h.disj
  rw [List.pairwise_cons] at hd
  refine ⟨fun n e he => abortLins_flag s.lins _ n e he fun x hx m hm => ?_, ?_⟩
  · obtain ⟨b, hb, hxb⟩ := List.mem_flatMap.mp hx
    exact found_flag (found_lin h.top hb hxb).1 hm
  · intro w hw l a ha v hv n oa hn hl
    show (abortLins s.lins _)[n]? = _
    rcases List.mem_append.mp hw with hw | hw
    · rw [abortLins_other _ _ _ (found_other h hbd (.inl ⟨w, List.mem_cons_of_mem _ (hrest w hw), l, ha⟩)
        (fun b hb e => ?_) hv hn)]
      · exact hl
      · subst e
        obtain ⟨j, hfj, hj⟩ := mem_ownList_fg hb
        exact hd.1 w (hrest w hw) j l a (ownCell_code (h.top.notLent hbd hfj) hj) ha
    · rw [abortLins_other _ _ _ (found_other h hbd (.inr ⟨w, by
          show w ∈ contFrames s ++ taskFrames s
          rw [h.nc]; exact hw, l, ha⟩) (fun b hb e => ?_) hv hn)]
      · exact hl
      · subst e
        obtain ⟨j, hj⟩ := mem_ownList hb
        exact (h.ot w hw l a ha).2 (.code f) (List.mem_append_left _ (List.mem_cons_self ..)) j
          ((cellOf_code f j a).mpr hj)

/-- After `UnwindValue` of the live linear value `v` in the own cell `a` of the top frame
(`abortCell`), each other cell of the unwinding and of the other tasks keeps its value and
the record of its linear value (U5f.4). -/
theorem abortCell_keep {env : Env} {s : State} {g : Frame} {V : List SFrame} {a c : Addr}
    {v : Val} {ts : Array Weft.Sem.Task} (h : FramesU env s (.code g :: V)) (ha : IsCell (virt s (.code g :: V)) a)
    (hv : s.heap[a]? = some (some v)) (hc : IsCell (virt s (.code g :: V)) c) (hne : c ≠ a) :
    (abortCell s a v ts).heap[c]? = s.heap[c]? ∧ LinKeepAt s (abortCell s a v ts) c := by
  have hh : (abortCell s a v ts).heap[c]? = s.heap[c]? := by
    show (s.heap.set! a (some .moved))[c]? = _
    simp only [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_ne (Ne.symm hne)]
  refine ⟨hh, fun w hw n oa hn hl => ?_⟩
  show (abortLins s.lins [v])[n]? = _
  rw [abortLins_other _ _ _ fun x hx e => ?_]
  · exact hl
  · rw [List.mem_singleton] at hx; subst hx
    exact hne (h.own.luniq c a n hc ha (by rw [cellId_some hw]; exact hn) (by rw [cellId_some hv]; exact e))

/-- `UnwindValue` of the live linear value `v` in the own cell `a` (local `l`) of the top
frame `g` of an unwinding keeps `FramesU` (U5f.4): the cell holds `.moved`, and the record
of `v` is aborted. -/
theorem framesU_abortCell {env : Env} {s : State} {g : Frame} {V : List SFrame} {l : LocalId}
    {a : Addr} {v : Val} {ts : Array Weft.Sem.Task} (h : FramesU env s (.code g :: V)) (hcl : g.cells[l]? = some (some a))
    (_hnl : l ∉ g.lent) (hv : s.heap[a]? = some (some v)) (hlv : LinV env s v ∨ TskV s v)
    (hts : HdlAb s ts) :
    FramesU env (abortCell s a v ts) (.code g :: V) := by
  have ha : IsCell (virt s (.code g :: V)) a :=
    .inl ⟨.code g, List.mem_cons_self .., l, (cellOf_code g l a).mpr hcl⟩
  have hsz : a < s.heap.size := lt_of_getElem? hv
  have hd := h.disj
  rw [List.pairwise_cons] at hd
  have hown : OwnInv (virt (abortCell s a v ts) (.code g :: V)) := by
    have h1 := own_store_flat h.own ha hsz flat_moved
    refine own_cells h1 rfl rfl rfl (fun b hb => .inl ?_) ?_
    · rcases hb with hb | ⟨w, hw, l, hl⟩
      · exact .inl hb
      · refine .inr ⟨w, ?_, l, hl⟩
        have hw' : w ∈ contFrames s ++ taskFrames (abortCell s a v ts) := hw
        rw [HdlAb.taskFrames (s' := abortCell s a v ts) hts rfl] at hw'
        exact hw'
    intro n e he
    show ∃ st, (abortLins s.lins [v])[n]? = some (st, e.2)
    refine abortLins_flag s.lins [v] n e he fun x hx m hm => ?_
    rw [List.mem_singleton] at hx; subst hx
    exact found_flag hlv hm
  have hmz : MarksLe s (abortCell s a v ts) := .of_hdl rfl rfl rfl hts (KMineUp.of_eq rfl rfl)
  -- The cells of the frames other than `a`.
  have hother : ∀ w ∈ (SFrame.code g :: V), ∀ (l' : LocalId) (c : Addr), w.cellOf l' = some c →
      c ≠ a → (abortCell s a v ts).heap[c]? = s.heap[c]? ∧ LinKeepAt s (abortCell s a v ts) c :=
    fun w hw l' c hc hne => abortCell_keep h ha hv (.inl ⟨w, hw, l', hc⟩) hne
  refine ⟨hown, h.disj, fun w hw => ?_, noFresh_congr h.nf rfl,
    h.ot.virt (fun w hw l a ha => ⟨w, hw, l, ha⟩) rfl
      (HdlAb.taskFrames (s' := abortCell s a v ts) hts rfl)
      (by show s.heap.size ≤ (s.heap.set! a (some .moved)).size; simp), h.lentIn⟩
  rcases h.each w hw with ⟨f, rfl, hf⟩ | hm
  · refine .inl ⟨f, rfl, hf.body, hf.noRegion, hf.owned, fun l' c hc => ?_, hf.distinct, hf.lent,
      fun l' c k hc hv => by
        by_cases hne : c = a
        · subst hne
          have e : (s.heap.set! c (some .moved))[c]? = some (some .moved) := by
            simp [Array.set!_eq_setIfInBounds, hsz]
          change (s.heap.set! c (some .moved))[c]? = _ at hv
          rw [e] at hv; cases hv
        · obtain ⟨hlt, hm⟩ := hf.kmine l' c k hc
            (by rw [← (hother _ hw l' c ((cellOf_code f l' c).mpr hc) hne).1]; exact hv)
          exact ⟨hlt, hmz.km k hlt hm⟩⟩
    by_cases hne : c = a
    · subst hne
      refine ⟨.moved, ?_, .inl trivial, fun _ => trivial⟩
      show (s.heap.set! c (some .moved))[c]? = _
      simp [Array.set!_eq_setIfInBounds, hsz]
    · obtain ⟨hh, hk⟩ := hother _ hw l' c ((cellOf_code f l' c).mpr hc) hne
      obtain ⟨w', hw', hn, hln⟩ := hf.cells l' c hc
      exact ⟨w', by rw [hh]; exact hw', cellU_keep hn hk hw' hmz.tsk, hln⟩
  · exact .inr (hm.congr rfl hmz)

/-- The cell `a` of a local `l` that is not lent of the top frame `g` is not a cell of the
frames `V` below it, nor of the other tasks. -/
theorem own_ne {env : Env} {s : State} {g : Frame} {V : List SFrame} {l : LocalId} {a : Addr}
    (h : FramesU env s (.code g :: V)) (hcl : g.cells[l]? = some (some a)) (hnl : l ∉ g.lent) :
    (∀ w ∈ V, ∀ (l' : LocalId) (c : Addr), w.cellOf l' = some c → c ≠ a) ∧
    (∀ w ∈ taskFrames s, ∀ (l' : LocalId) (c : Addr), w.cellOf l' = some c → c ≠ a) := by
  have hd := h.disj
  rw [List.pairwise_cons] at hd
  refine ⟨fun w hw l' c hc e => ?_, fun w hw l' c hc e => ?_⟩
  · subst e
    exact hd.1 w hw l l' c (ownCell_code hnl hcl) hc
  · subst e
    exact (h.ot w hw l' c hc).2 (.code g) (List.mem_append_left _ (List.mem_cons_self ..)) l
      ((cellOf_code g l c).mpr hcl)

/-- A step of an unwinding keeps the frames `rest` below it (M9 step D part 4): the values
of their cells and of the capture cells, the tables, the continuations up to `ContsSame`
and the next handler id. The records of linear values can become aborted (U5f.4), but the
records of the values in the cells of `rest` and of the other tasks stay. -/
def RestKeep (rest : List SFrame) (s s' : State) : Prop :=
  (∀ w ∈ rest, ∀ (l : LocalId) (a : Addr), w.cellOf l = some a → s'.heap[a]? = s.heap[a]?) ∧
  (∀ a, s.capture.getD a false = true → s'.heap[a]? = s.heap[a]?) ∧
  s'.kept = s.kept ∧ s'.capture = s.capture ∧
  (LinsUp s s' ∧ ∀ w ∈ rest ++ taskFrames s, ∀ (l : LocalId) (a : Addr), w.cellOf l = some a →
    LinKeepAt s s' a) ∧ ContsSameD s s' ∧
  s'.nextId = s.nextId ∧ s'.heap.size = s.heap.size ∧
  (∀ w ∈ taskFrames s, w ∈ taskFrames s' → ∀ (l : LocalId) (a : Addr), w.cellOf l = some a →
    s'.heap[a]? = s.heap[a]?) ∧
  ∀ b, TaskBuf s b → s'.heap[b]? = s.heap[b]?

/-- The records part of `RestKeep` for a step that keeps the records. -/
theorem restLins_eq {rest : List SFrame} {s s' : State} (h : s'.lins = s.lins) :
    LinsUp s s' ∧ ∀ w ∈ rest ++ taskFrames s, ∀ (l : LocalId) (a : Addr), w.cellOf l = some a →
      LinKeepAt s s' a :=
  ⟨linsUp_of_eq h, fun _ _ _ _ _ => linKeepAt_of_eq h⟩

/-- The frames `Y` below an unwinding of the kind `af`, with the frames `R` that have
`FramesU` (U5g.6a): the frames `rest` below the unwinding of the task, or a frame `g` in
chain mode on an unwinding (frames `fs`, empty abort list) on such frames. In the second
case the inner unwinding gives a unit back to `g` (`af = .deliver ()`), so unwindings can
nest to any depth. -/
inductive UnwCtx (env : Env) (after : After) (rest : List SFrame) :
    List SFrame → List SFrame → After → Prop
  | base : UnwCtx env after rest rest rest after
  | inner {g : Frame} {fs Y R : List SFrame} {af : After} : ChainAt env g →
      UnwCtx env after rest Y R af →
      UnwCtx env after rest (.code g :: .unwind fs [] af true [] :: Y) (.code g :: (fs ++ R))
        (.deliver .unit)

/-- The shapes of the stack `fr` of an unwinding on the frames `rest` (U5f.4, U5g.6a), with
the frames `W` that have `FramesU`:
1. an unwinding (frames `fs`, abort list `ab`) on frames of `UnwCtx`;
2. a frame in chain mode on an unwinding with an empty abort list on frames of `UnwCtx`.
With `UnwCtx.base` these are the unwinding of the task and its pad frame; an inner
unwinding (of `UnwindValue` or of `UnwindKont`) is case 1 on `UnwCtx.inner`. -/
def UnwAt (env : Env) (s : State) (after : After) (rest fr W : List SFrame) : Prop :=
  (∃ fs ab af pre Y R, fr = .unwind fs ab af pre [] :: Y ∧ UnwCtx env after rest Y R af ∧
    AbVs env s ab ∧ (pre = true ∨ ab = []) ∧ W = fs ++ R) ∨
  (∃ g fs af Y R, fr = .code g :: .unwind fs [] af true [] :: Y ∧ UnwCtx env after rest Y R af ∧
    ChainAt env g ∧ W = .code g :: (fs ++ R))

/-- The shape stays in a state where the child tasks stay child tasks (stage X3). -/
theorem UnwAt.mono {env : Env} {s s' : State} {after : After} {rest fr W : List SFrame}
    (h : UnwAt env s after rest fr W) (hz : ∀ t, ResT s t → ResT s' t) :
    UnwAt env s' after rest fr W :=
  h.imp (fun ⟨fs, ab, af, pre, Y, R, e, hY, hab, h⟩ => ⟨fs, ab, af, pre, Y, R, e, hY, hab.mono hz, h⟩) id

/-- The invariant of an unwinding (M9 step D parts 2 and 4, U5f.4): the stack has a shape
of `UnwAt` on the frames `rest`, and the frames of the unwinding and the frames below it
have `FramesU` together. -/
def UnwInvR (env : Env) (after : After) (rest : List SFrame) (s : State) : Prop :=
  ∃ W, UnwAt env s after rest s.frames W ∧ FramesU env s W

/-- The frames `rest` are at the end of the frames of `UnwCtx`. -/
theorem UnwCtx.suffix {env : Env} {after af : After} {rest Y R : List SFrame}
    (h : UnwCtx env after rest Y R af) : (∃ P, Y = P ++ rest) ∧ ∃ Q, R = Q ++ rest := by
  induction h with
  | base => exact ⟨⟨[], rfl⟩, ⟨[], rfl⟩⟩
  | @inner g fs Y R af _ _ ih =>
    obtain ⟨⟨P, rfl⟩, ⟨Q, rfl⟩⟩ := ih
    exact ⟨⟨_ :: _ :: P, rfl⟩, ⟨.code g :: (fs ++ Q), by simp⟩⟩

/-- The frames `rest` themselves are of `UnwCtx` only as its base. -/
theorem UnwCtx.self {env : Env} {after af : After} {rest R : List SFrame}
    (h : UnwCtx env after rest rest R af) : R = rest ∧ af = after := by
  cases h with
  | base => exact ⟨rfl, rfl⟩
  | @inner g fs Y R' af' _ hY =>
    obtain ⟨⟨P, hP⟩, -⟩ := hY.suffix
    have := congrArg List.length hP
    simp at this
    omega

/-- An unwinding of `UnwAt` right on the frames `rest`: its frames and `rest` are `W`. -/
theorem UnwAt.base {env : Env} {s : State} {after af : After} {rest fr W fs : List SFrame} {ab : List Val}
    {pre : Bool} {k : List Nat} (h : UnwAt env s after rest fr W)
    (hfr : fr = .unwind fs ab af pre k :: rest) : W = fs ++ rest := by
  rcases h with ⟨fs', ab', af', pre', Y, R, e, hY, -, -, rfl⟩ | ⟨g, fs', af', Y, R, e, -⟩
  · rw [hfr] at e
    simp only [List.cons.injEq, SFrame.unwind.injEq] at e
    obtain ⟨⟨rfl, -, -, -, -⟩, rfl⟩ := e
    rw [hY.self.1]
  · rw [hfr] at e; cases e

/-- A cell of a frame of `UnwCtx` is a cell of a frame of `R`. -/
theorem UnwCtx.cells {env : Env} {after af : After} {rest Y R : List SFrame}
    (h : UnwCtx env after rest Y R af) : ∀ w ∈ Y, ∀ (l : LocalId) (a : Addr), w.cellOf l = some a →
      ∃ w' ∈ R, ∃ l' : LocalId, w'.cellOf l' = some a := by
  induction h with
  | base => exact fun w hw l a ha => ⟨w, hw, l, ha⟩
  | @inner g fs Y R af _ _ ih =>
    intro w hw l a ha
    rcases List.mem_cons.mp hw with rfl | hw
    · exact ⟨_, List.mem_cons_self .., l, ha⟩
    rcases List.mem_cons.mp hw with rfl | hw
    · obtain ⟨w', hw', l', hl'⟩ := cellOf_unwind_mem ha
      exact ⟨w', List.mem_cons_of_mem _ (List.mem_append_left _ hw'), l', hl'⟩
    · obtain ⟨w', hw', l', hl'⟩ := ih w hw l a ha
      exact ⟨w', List.mem_cons_of_mem _ (List.mem_append_right _ hw'), l', hl'⟩

/-- Each frame of `R` is a frame of `Y`, or of an unwinding in it. -/
theorem UnwCtx.sub {env : Env} {after af : After} {rest Y R : List SFrame}
    (h : UnwCtx env after rest Y R af) : ∀ w ∈ R, w ∈ flatU Y := by
  induction h with
  | base => exact fun w hw => mem_flatU_self hw
  | @inner g fs Y R af _ _ ih =>
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact mem_flatU_self (List.mem_cons_self ..)
    rcases List.mem_append.mp hw with hw | hw
    · exact mem_flatU.mpr (.inr ⟨fs, [], af, true, [],
        List.mem_cons_of_mem _ (List.mem_cons_self ..), hw⟩)
    · rcases mem_flatU.mp (ih w hw) with h' | ⟨fs0, ds, a0, p0, xs, hu, hm⟩
      · exact mem_flatU_self (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h'))
      · exact mem_flatU.mpr (.inr ⟨fs0, ds, a0, p0, xs,
          List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hu), hm⟩)

/-- Each frame of `Y`, or of an unwinding in `Y`, is a frame of `R` or an unwinding
(U5g.6a). -/
theorem UnwCtx.memU {env : Env} {after af : After} {rest Y R : List SFrame}
    (h : UnwCtx env after rest Y R af) (hnu : ∀ w ∈ R, isUnwind w = false) :
    ∀ w ∈ flatU Y, w ∈ R ∨ isUnwind w = true := by
  induction h with
  | base =>
    intro w hw
    rw [flatU_of_noUnwind hnu] at hw
    exact .inl hw
  | @inner g fs Y R af _ _ ih =>
    have ih := ih (fun w hw => hnu w (List.mem_cons_of_mem _ (List.mem_append_right _ hw)))
    intro w hw
    rcases mem_flatU.mp hw with hw | ⟨fs0, ds, a0, p0, xs, hu, hm⟩
    · rcases List.mem_cons.mp hw with rfl | hw
      · exact .inl (List.mem_cons_self ..)
      rcases List.mem_cons.mp hw with rfl | hw
      · exact .inr rfl
      · exact (ih w (mem_flatU_self hw)).imp
          (fun h => List.mem_cons_of_mem _ (List.mem_append_right _ h)) id
    · rcases List.mem_cons.mp hu with hu | hu
      · cases hu
      rcases List.mem_cons.mp hu with hu | hu
      · simp only [SFrame.unwind.injEq] at hu
        rw [hu.1] at hm
        exact .inl (List.mem_cons_of_mem _ (List.mem_append_left _ hm))
      · exact (ih w (mem_flatU.mpr (.inr ⟨fs0, ds, a0, p0, xs, hu, hm⟩))).imp
          (fun h => List.mem_cons_of_mem _ (List.mem_append_right _ h)) id

/-- The frames of each unwinding of `Y` are frames of `R` (U5g.6a). -/
theorem UnwCtx.unwIn {env : Env} {after af : After} {rest Y R : List SFrame}
    (h : UnwCtx env after rest Y R af) (hnu : ∀ w ∈ R, isUnwind w = false) :
    ∀ W ab af' p k, SFrame.unwind W ab af' p k ∈ Y → ∀ x ∈ W, x ∈ R := by
  induction h with
  | base =>
    intro W ab af' p k hw
    exact absurd (hnu _ hw) (by simp [isUnwind])
  | @inner g fs Y R af _ _ ih =>
    have ih := ih (fun w hw => hnu w (List.mem_cons_of_mem _ (List.mem_append_right _ hw)))
    intro W ab af' p k hw x hx
    rcases List.mem_cons.mp hw with hw | hw
    · cases hw
    rcases List.mem_cons.mp hw with hw | hw
    · simp only [SFrame.unwind.injEq] at hw
      rw [hw.1] at hx
      exact List.mem_cons_of_mem _ (List.mem_append_left _ hx)
    · exact List.mem_cons_of_mem _ (List.mem_append_right _ (ih W ab af' p k hw x hx))

/-- Each frame of the stack of `UnwAt`, or of an unwinding in it, is a frame of `W` or an
unwinding; the frames of each unwinding in it are frames of `W` (U5g.6a). -/
theorem UnwAt.memU {env : Env} {s : State} {after : After} {rest fr W : List SFrame}
    (h : UnwAt env s after rest fr W) (hnu : ∀ w ∈ W, isUnwind w = false) :
    (∀ w ∈ flatU fr, w ∈ W ∨ isUnwind w = true) ∧
      ∀ W' ab af p k, SFrame.unwind W' ab af p k ∈ fr → ∀ x ∈ W', x ∈ W := by
  rcases h with ⟨fs, ab, af, pre, Y, R, rfl, hY, -, -, rfl⟩ | ⟨g, fs, af, Y, R, rfl, hY, -, rfl⟩
  · have hR : ∀ w ∈ R, isUnwind w = false := fun w hw => hnu w (List.mem_append_right _ hw)
    have hm := hY.memU hR
    have hi := hY.unwIn hR
    refine ⟨fun w hw => ?_, fun W' ab' af' p' k' hw x hx => ?_⟩
    · rcases mem_flatU.mp hw with hw | ⟨fs0, ds, a0, p0, xs, hu, hm'⟩
      · rcases List.mem_cons.mp hw with rfl | hw
        · exact .inr rfl
        · exact (hm w (mem_flatU_self hw)).imp (List.mem_append_right _) id
      · rcases List.mem_cons.mp hu with hu | hu
        · simp only [SFrame.unwind.injEq] at hu
          rw [hu.1] at hm'
          exact .inl (List.mem_append_left _ hm')
        · exact (hm w (mem_flatU.mpr (.inr ⟨fs0, ds, a0, p0, xs, hu, hm'⟩))).imp
            (List.mem_append_right _) id
    · rcases List.mem_cons.mp hw with hw | hw
      · simp only [SFrame.unwind.injEq] at hw
        rw [hw.1] at hx
        exact List.mem_append_left _ hx
      · exact List.mem_append_right _ (hi W' ab' af' p' k' hw x hx)
  · have hR : ∀ w ∈ R, isUnwind w = false :=
      fun w hw => hnu w (List.mem_cons_of_mem _ (List.mem_append_right _ hw))
    have hm := hY.memU hR
    have hi := hY.unwIn hR
    refine ⟨fun w hw => ?_, fun W' ab' af' p' k' hw x hx => ?_⟩
    · rcases mem_flatU.mp hw with hw | ⟨fs0, ds, a0, p0, xs, hu, hm'⟩
      · rcases List.mem_cons.mp hw with rfl | hw
        · exact .inl (List.mem_cons_self ..)
        rcases List.mem_cons.mp hw with rfl | hw
        · exact .inr rfl
        · exact (hm w (mem_flatU_self hw)).imp
            (fun h => List.mem_cons_of_mem _ (List.mem_append_right _ h)) id
      · rcases List.mem_cons.mp hu with hu | hu
        · cases hu
        rcases List.mem_cons.mp hu with hu | hu
        · simp only [SFrame.unwind.injEq] at hu
          rw [hu.1] at hm'
          exact .inl (List.mem_cons_of_mem _ (List.mem_append_left _ hm'))
        · exact (hm w (mem_flatU.mpr (.inr ⟨fs0, ds, a0, p0, xs, hu, hm'⟩))).imp
            (fun h => List.mem_cons_of_mem _ (List.mem_append_right _ h)) id
    · rcases List.mem_cons.mp hw with hw | hw
      · cases hw
      rcases List.mem_cons.mp hw with hw | hw
      · simp only [SFrame.unwind.injEq] at hw
        rw [hw.1] at hx
        exact List.mem_cons_of_mem _ (List.mem_append_left _ hx)
      · exact List.mem_cons_of_mem _ (List.mem_append_right _ (hi W' ab' af' p' k' hw x hx))

theorem allCode_notU {W : List SFrame} (hac : AllCode W) {fs : List SFrame} {ab : List Val}
    {af : After} {p : Bool} {k : List Nat} (hw : SFrame.unwind fs ab af p k ∈ W) : False := by
  rcases hac _ hw with ⟨_, h⟩ | ⟨_, _, _, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ |
    ⟨_, _, _, h⟩ <;> cases h

/-- Each frame of `Y`, or of an unwinding in it, is a frame of `R`, or its cells are cells
of frames of `R`. -/
theorem UnwCtx.flat {env : Env} {after af : After} {rest Y R : List SFrame}
    (h : UnwCtx env after rest Y R af) (hac : AllCode R) :
    ∀ w ∈ flatU Y, w ∈ R ∨ ∀ (l : LocalId) (a : Addr), w.cellOf l = some a →
      ∃ w' ∈ R, ∃ l' : LocalId, w'.cellOf l' = some a := by
  induction h with
  | base =>
    intro w hw
    rcases mem_flatU.mp hw with hw | ⟨_, _, _, _, _, hu, _⟩
    · exact .inl hw
    · exact (allCode_notU hac hu).elim
  | @inner g fs Y R af _ hY ih =>
    have hacR : AllCode R := fun w hw => hac w (List.mem_cons_of_mem _ (List.mem_append_right _ hw))
    have hup : ∀ w, w ∈ R ∨ (∀ (l : LocalId) (a : Addr), w.cellOf l = some a →
        ∃ w' ∈ R, ∃ l' : LocalId, w'.cellOf l' = some a) →
        w ∈ SFrame.code g :: (fs ++ R) ∨ (∀ (l : LocalId) (a : Addr), w.cellOf l = some a →
        ∃ w' ∈ SFrame.code g :: (fs ++ R), ∃ l' : LocalId, w'.cellOf l' = some a) := by
      intro w hw
      rcases hw with hw | hw
      · exact .inl (List.mem_cons_of_mem _ (List.mem_append_right _ hw))
      · exact .inr fun l a ha => by
          obtain ⟨w', hw', l', hl'⟩ := hw l a ha
          exact ⟨w', List.mem_cons_of_mem _ (List.mem_append_right _ hw'), l', hl'⟩
    intro w hw
    rcases mem_flatU.mp hw with hw | ⟨fs0, ds, a0, p0, xs, hu, hm⟩
    · rcases List.mem_cons.mp hw with rfl | hw
      · exact .inl (List.mem_cons_self ..)
      rcases List.mem_cons.mp hw with rfl | hw
      · exact .inr fun l a ha => by
          obtain ⟨w', hw', l', hl'⟩ := cellOf_unwind_mem ha
          exact ⟨w', List.mem_cons_of_mem _ (List.mem_append_left _ hw'), l', hl'⟩
      · exact hup w (ih hacR w (mem_flatU_self hw))
    · rcases List.mem_cons.mp hu with e | hu
      · cases e
      rcases List.mem_cons.mp hu with e | hu
      · cases e; exact .inl (List.mem_cons_of_mem _ (List.mem_append_left _ hm))
      · exact hup w (ih hacR w (mem_flatU.mpr (.inr ⟨fs0, ds, a0, p0, xs, hu, hm⟩)))

theorem unwInvR_one {env : Env} {after : After} {rest fs : List SFrame} {s : State} {ab : List Val}
    {pre : Bool} (hfr : s.frames = .unwind fs ab after pre [] :: rest) (hab : AbVs env s ab)
    (hp : pre = true ∨ ab = []) (h : FramesU env s (fs ++ rest)) : UnwInvR env after rest s :=
  ⟨_, .inl ⟨fs, ab, after, pre, rest, rest, hfr, .base, hab, hp, rfl⟩, h⟩

theorem unwInvR_two {env : Env} {after : After} {rest fs : List SFrame} {s : State} {g : Frame}
    (hfr : s.frames = .code g :: .unwind fs [] after true [] :: rest) (hC : ChainAt env g)
    (h : FramesU env s (.code g :: (fs ++ rest))) : UnwInvR env after rest s :=
  ⟨_, .inr ⟨g, fs, after, rest, rest, hfr, .base, hC, rfl⟩, h⟩

theorem unwInvR_three {env : Env} {after : After} {rest fs : List SFrame} {s : State} {g : Frame}
    {ab : List Val}
    (hfr : s.frames = .unwind [] ab (.deliver .unit) true [] :: .code g :: .unwind fs [] after true [] :: rest)
    (hab : AbVs env s ab) (hC : ChainAt env g)
    (h : FramesU env s (.code g :: (fs ++ rest))) : UnwInvR env after rest s :=
  ⟨_, .inl ⟨[], ab, _, true, _, _, hfr, .inner hC .base, hab, .inl rfl, rfl⟩, h⟩

theorem abVs_nil {env : Env} {s : State} : AbVs env s [] := fun _ h => absurd h List.not_mem_nil

/-- `UnwInvR` with an unwinding on top of frames of `UnwCtx` (U5g.6a). -/
theorem unwInvR_top {env : Env} {after af : After} {rest fs Y R : List SFrame} {s : State}
    {ab : List Val} {pre : Bool} (hfr : s.frames = .unwind fs ab af pre [] :: Y)
    (hY : UnwCtx env after rest Y R af) (hab : AbVs env s ab) (hp : pre = true ∨ ab = [])
    (h : FramesU env s (fs ++ R)) : UnwInvR env after rest s :=
  ⟨_, .inl ⟨fs, ab, af, pre, Y, R, hfr, hY, hab, hp, rfl⟩, h⟩

/-- `UnwInvR` with a frame in chain mode on top of frames of `UnwCtx` (U5g.6a). -/
theorem unwInvR_chain {env : Env} {after af : After} {rest fs Y R : List SFrame} {s : State}
    {g : Frame} (hfr : s.frames = .code g :: .unwind fs [] af true [] :: Y)
    (hY : UnwCtx env after rest Y R af) (hC : ChainAt env g)
    (h : FramesU env s (.code g :: (fs ++ R))) : UnwInvR env after rest s :=
  ⟨_, .inr ⟨g, fs, af, Y, R, hfr, hY, hC, rfl⟩, h⟩

/-- `UnwInvR` with an inner unwinding on a frame in chain mode (U5g.6a). -/
theorem unwInvR_inner {env : Env} {after af : After} {rest fs fs0 Y R : List SFrame} {s : State}
    {g : Frame} {ab : List Val} {pre : Bool}
    (hfr : s.frames = .unwind fs0 ab (.deliver .unit) pre [] :: .code g :: .unwind fs [] af true [] :: Y)
    (hY : UnwCtx env after rest Y R af) (hab : AbVs env s ab) (hp : pre = true ∨ ab = [])
    (hC : ChainAt env g) (h : FramesU env s (fs0 ++ .code g :: (fs ++ R))) :
    UnwInvR env after rest s :=
  unwInvR_top hfr (.inner hC hY) hab hp h

/-- `RestKeep` of fewer frames. -/
theorem RestKeep.mono {R Y : List SFrame} {s s' : State} (h : RestKeep R s s')
    (hs : ∀ w ∈ Y, w ∈ R) : RestKeep Y s s' :=
  ⟨fun w hw => h.1 w (hs w hw), h.2.1, h.2.2.1, h.2.2.2.1,
    ⟨h.2.2.2.2.1.1, fun w hw => h.2.2.2.2.1.2 w (by
      rcases List.mem_append.mp hw with hw | hw
      · exact List.mem_append_left _ (hs w hw)
      · exact List.mem_append_right _ hw)⟩, h.2.2.2.2.2⟩

/-- The unwinding on top has a value on its abort list: the next step runs its `on abort`
function (U5f.4). -/
def UnwAb (s : State) : Prop :=
  ∃ W v more af p k r, s.frames = .unwind W (v :: more) af p k :: r

/-- The invariant of an unwinding of the whole stack of a task. -/
abbrev UnwInvA (env : Env) (after : After) (s : State) : Prop := UnwInvR env after [] s

/-- The unwinding has no frame left: the next step ends it. -/
def UnwEnd (s : State) : Prop := ∃ after pre, s.frames = [.unwind [] [] after pre []]

/-- `UnwindValue` of the live linear value `v` in the own cell `a` (local `l`) of the top
frame `g` keeps the frames `rest` below the unwinding (U5f.4). -/
theorem restKeep_abortCell {env : Env} {s : State} {g : Frame} {V rest : List SFrame} {l : LocalId}
    {a : Addr} {v : Val} {ts : Array Weft.Sem.Task} (h : FramesU env s (.code g :: V)) (hcl : g.cells[l]? = some (some a))
    (hnl : l ∉ g.lent) (hv : s.heap[a]? = some (some v)) (hlv : LinV env s v ∨ TskV s v)
    (hts : HdlAb s ts) (hrest : ∀ w ∈ rest, w ∈ V) : RestKeep rest s (abortCell s a v ts) := by
  have ha : IsCell (virt s (.code g :: V)) a :=
    .inl ⟨.code g, List.mem_cons_self .., l, (cellOf_code g l a).mpr hcl⟩
  obtain ⟨hV, hT⟩ := own_ne h hcl hnl
  have hcT : ∀ w ∈ taskFrames s, ∀ (l' : LocalId) (c : Addr), w.cellOf l' = some c →
      IsCell (virt s (.code g :: V)) c := fun w hw l' c hc =>
    .inr ⟨w, by show w ∈ contFrames s ++ taskFrames s; rw [h.nc]; exact hw, l', hc⟩
  have hcR : ∀ w ∈ rest, ∀ (l' : LocalId) (c : Addr), w.cellOf l' = some c →
      IsCell (virt s (.code g :: V)) c := fun w hw l' c hc =>
    .inl ⟨w, List.mem_cons_of_mem _ (hrest w hw), l', hc⟩
  refine ⟨fun w hw l' c hc => (abortCell_keep h ha hv (hcR w hw l' c hc) (hV w (hrest w hw) l' c hc)).1,
    fun c hc => ?_, rfl, rfl, ⟨fun n e he => ?_, fun w hw l' c hc => ?_⟩,
    contsSameD_of_eq rfl (HdlAb.otherTaskFrames (s' := abortCell s a v ts) hts rfl), rfl, ?_,
    fun w hw _ l' c hc => (abortCell_keep h ha hv (hcT w hw l' c hc) (hT w hw l' c hc)).1,
    fun b ⟨w, hw, l', c, hc, hb⟩ => by
      -- A buffer of a cell of another task is no cell, so it is not `a`.
      have hne : b ≠ a := fun e => (h.own.out c b (hcT w hw l' c hc) hb).1 (e ▸ ha)
      show (s.heap.set! a (some .moved))[b]? = _
      simp only [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_ne (Ne.symm hne)]⟩
  · have hne : c ≠ a := fun e => by subst e; rw [h.own.capC c ha] at hc; cases hc
    show (s.heap.set! a (some .moved))[c]? = _
    simp only [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_ne (Ne.symm hne)]
  · show ∃ st, (abortLins s.lins [v])[n]? = some (st, e.2)
    refine abortLins_flag s.lins [v] n e he fun x hx m hm => ?_
    rw [List.mem_singleton] at hx; subst hx
    exact found_flag hlv hm
  · rcases List.mem_append.mp hw with hw | hw
    · exact (abortCell_keep h ha hv (hcR w hw l' c hc) (hV w (hrest w hw) l' c hc)).2
    · exact (abortCell_keep h ha hv (hcT w hw l' c hc) (hT w hw l' c hc)).2
  · show (s.heap.set! a (some .moved)).size = s.heap.size
    simp

/-- The unwinding of the clause mark of a continuation that is not fresh, with a template
of the first cut: the continuation is dropped, and its template drops (stage MM). -/
theorem run_unwindFrame_clauseT (env : Env) (s : State) (k : Nat) (r : ContRec)
    (hk : s.conts[k]? = some r) (hst : r.st ≠ .fresh) (hsh : CopyShape env r.frames)
    (hv : ∀ a ∈ dropCells env r.frames, ∀ v, s.heap[a]? = some (some v) → RefOrFree v) :
    ∃ t', StateT.run (ExceptT.run (unwindFrame env (.clause k))) s = (.ok (), t') ∧
      DropKeep (endRecS s k r) (dropCells env r.frames) t' := by
  have hlt : k < s.conts.size := lt_of_getElem? hk
  obtain ⟨t', h1, h2⟩ := run_dropFrames_flat env (endRecS s k r) r.frames hsh hv
  refine ⟨t', ?_, h2⟩
  unfold unwindFrame takeFrames dropNow endCont
  simp only [run_bind, run_get, hk, run_modify]
  have h2 : (s.conts.set! k { r with frames := [] })[k]? = some { r with frames := [] } := by
    simp [Array.set!_eq_setIfInBounds, hlt]
  have hb : (({ r with frames := [] } : ContRec).st == .fresh) = false := by
    cases h : r.st <;> first | rfl | exact absurd h hst
  simp only [h2, hb, Bool.false_eq_true, ↓reduceIte, run_pure]
  simp only [run_bind, run_get, h2, run_modify]
  rw [← h1]
  simp only [Array.set!_eq_setIfInBounds, Array.setIfInBounds_setIfInBounds]
  rfl

/-- The facts of the drop of the template of record `k` in an unwinding: the state `t`
after the drop has the same records as `endRecS s k r`, and only the heap changes. A
changed address is a cell of the template, and it is no cell of the frames `W` of the
unwinding, of a frame that stays, or of a continuation. -/
theorem dropT_cells {env : Env} {s t : State} {W : List SFrame} {k : Nat} {r : ContRec}
    (h : FramesU env s W) (hF : TemplFacts env s) (hk : s.conts[k]? = some r)
    (hst : r.st ≠ .fresh) (hd : DropKeep (endRecS s k r) (dropCells env r.frames) t) :
    ∀ x : Addr, t.heap[x]? ≠ s.heap[x]? →
      (∃ w0 ∈ taskFrames s, ∃ l0 : LocalId, w0.cellOf l0 = some x) ∧
      (∀ w ∈ W ++ contFrames s, ∀ l : LocalId, w.cellOf l ≠ some x) ∧
      ∀ w ∈ taskFrames (endRecS s k r), ∀ l : LocalId, w.cellOf l ≠ some x := by
  intro x hx
  have hxS : x ∈ dropCells env r.frames := by
    by_cases hm : x ∈ dropCells env r.frames
    · exact hm
    · exact absurd (hd.out x hm) hx
  obtain ⟨w0, hw0, l0, hl0⟩ := mem_dropCells_own (hF.rec_of hk hst).1 hxS
  have hw0T : stripF w0 ∈ taskFrames s := List.mem_append_right _ (mem_templFrames_of hk hst hw0)
  have hl0' : (stripF w0).cellOf l0 = some x := by rw [cellOf_stripF]; exact hl0
  refine ⟨⟨stripF w0, hw0T, l0, hl0'⟩, fun w hw l => (h.ot _ hw0T l0 x hl0').2 w hw l,
    dropT_notLeft hF hk hst (templFr_dropRec r) hw0 hl0⟩


/-- The frames of an unwinding keep `FramesU` after the drop of the template of record
`k` (stage MM). -/
theorem framesU_dropT {env : Env} {s t : State} {W : List SFrame} {k : Nat} {r : ContRec}
    (h : FramesU env s W) (hF : TemplFacts env s) (hk : s.conts[k]? = some r)
    (hst : r.st ≠ .fresh) (hd : DropKeep (endRecS s k r) (dropCells env r.frames) t) :
    FramesU env t W := by
  have hD := dropT_cells h hF hk hst hd
  have hr := hd.rest
  have eC : t.conts = (endRecS s k r).conts := by rw [hr]
  have eK : t.kept = s.kept := by rw [hr]
  have eP : t.capture = s.capture := by rw [hr]
  have eL : t.lins = s.lins := by rw [hr]
  have eF : t.frames = s.frames := by rw [hr]
  have eT : t.tasks = s.tasks := by rw [hr]
  have eU : t.cur = s.cur := by rw [hr]
  have eS : t.scopes = s.scopes := by rw [hr]
  have eM : t.sims = s.sims := by rw [hr]
  have hsz : t.heap.size = s.heap.size := hd.size
  have hcs : ContsSameD s t := by
    obtain ⟨c1, c2, c3, -⟩ := contsSameD_endRec (s := s) hk hst
    refine ⟨by rw [eC]; exact c1, fun j r0 hj => ?_, ?_, eU⟩
    · rw [eC]; exact c2 j r0 hj
    · rw [← c3]; unfold otherTaskFrames stackFrames heldFrames; rw [eT, eU, eC]
  have hcf : contFrames t = contFrames s := hcs.frames
  have htk : ∀ w ∈ taskFrames t, w ∈ taskFrames s := hcs.task
  have htk' : taskFrames t = taskFrames (endRecS s k r) := by
    unfold taskFrames otherTaskFrames stackFrames heldFrames templFrames; rw [eT, eU, eC]
  -- A cell of a frame of `W` keeps its value.
  have hW : ∀ w ∈ W, ∀ (l : LocalId) (a : Addr), w.cellOf l = some a → t.heap[a]? = s.heap[a]? := by
    intro w hw l a ha
    by_cases e : t.heap[a]? = s.heap[a]?
    · exact e
    · exact absurd ha ((hD a e).2.1 w (List.mem_append_left _ hw) l)
  refine ⟨?_, h.disj, fun w hw => ?_, h.nf.keepD hcs, fun w hw l a ha => ?_, h.lentIn⟩
  · refine own_change (s := virt s W) (s' := virt t W) h.own (fun a ha => ?_) eK eP hsz
      (fun x hx => ?_) (linsUp_of_eq eL) (by rw [hcs.size]; exact Nat.le_refl _)
    · rcases ha with ⟨w, hw, l, hl⟩ | ⟨w, hw, l, hl⟩
      · exact .inl ⟨w, hw, l, hl⟩
      · refine .inr ⟨w, ?_, l, hl⟩
        have hw' : w ∈ contFrames t ++ taskFrames t := hw
        show w ∈ contFrames s ++ taskFrames s
        rcases List.mem_append.mp hw' with hw' | hw'
        · exact List.mem_append_left _ (hcf ▸ hw')
        · exact List.mem_append_right _ (htk w hw')
    · obtain ⟨⟨w0, hw0, l0, hl0⟩, hno, hnt⟩ := hD x hx
      have hw0' : w0 ∈ contFrames s ++ taskFrames s := List.mem_append_right _ hw0
      refine ⟨fun hc => ?_, .inl (.inr ⟨w0, hw0', l0, hl0⟩)⟩
      rcases hc with ⟨w, hw, l, hl⟩ | ⟨w, hw, l, hl⟩
      · exact hno w (List.mem_append_left _ hw) l hl
      · have hw' : w ∈ contFrames t ++ taskFrames t := hw
        rcases List.mem_append.mp hw' with hw' | hw'
        · exact hno w (List.mem_append_right _ (hcf ▸ hw')) l hl
        · exact hnt w (htk' ▸ hw') l hl
  · rcases h.each w hw with ⟨f, rfl, hf⟩ | hm
    · refine .inl ⟨f, rfl, hf.body, hf.noRegion, hf.owned, fun l a ha => ?_, hf.distinct, hf.lent,
        hf.kmine_of (fun _ _ h => h) (fun l a ha => hW _ hw l a ((cellOf_code f l a).mpr ha))
          hcs.kmine (by rw [hcs.size]; exact Nat.le_refl _)⟩
      obtain ⟨v, hv, hn, hln⟩ := hf.cells l a ha
      refine ⟨v, ?_, cellU_of_eq hn eL fun x hx => ?_, hln⟩
      · rw [hW _ hw l a ((cellOf_code f l a).mpr ha)]; exact hv
      · simp only [ResT, ChildT, eT, eU, eS] at hx ⊢; exact hx
    · rcases hm with hm | ⟨j, r0, rfl, hj, hjk⟩ | hm
      · exact .inr (.inl hm)
      · obtain ⟨r', hr', -⟩ := hcs.2.1 j r0 hj
        exact .inr (.inr (.inl ⟨j, r', rfl, hr', hcs.kmine j (lt_of_getElem? hj) hjk⟩))
      · exact .inr (.inr (.inr (by rw [eM, eS, eU]; exact hm)))
  · obtain ⟨hlt, hno⟩ := h.ot w (htk w hw) l a ha
    refine ⟨hsz ▸ hlt, fun w' hw' l' => ?_⟩
    have hw2 : w' ∈ W ++ contFrames s := by
      rcases List.mem_append.mp hw' with hw' | hw'
      · exact List.mem_append_left _ hw'
      · exact List.mem_append_right _ (hcf ▸ hw')
    exact hno w' hw2 l'


/-- The drop of the template of record `k` in an unwinding keeps the frames `R` of the
unwinding (stage MM). -/
theorem restKeep_dropT {env : Env} {s t : State} {W R : List SFrame} {k : Nat} {r : ContRec}
    (h : FramesU env s W) (hF : TemplFacts env s) (hk : s.conts[k]? = some r)
    (hst : r.st ≠ .fresh) (hd : DropKeep (endRecS s k r) (dropCells env r.frames) t)
    (hR : ∀ w ∈ R, w ∈ W) : RestKeep R s t := by
  have hD := dropT_cells h hF hk hst hd
  have hr := hd.rest
  have eC : t.conts = (endRecS s k r).conts := by rw [hr]
  have eK : t.kept = s.kept := by rw [hr]
  have eP : t.capture = s.capture := by rw [hr]
  have eL : t.lins = s.lins := by rw [hr]
  have eN : t.nextId = s.nextId := by rw [hr]
  have eT : t.tasks = s.tasks := by rw [hr]
  have eU : t.cur = s.cur := by rw [hr]
  have hcs : ContsSameD s t := by
    obtain ⟨c1, c2, c3, -⟩ := contsSameD_endRec (s := s) hk hst
    refine ⟨by rw [eC]; exact c1, fun j r0 hj => ?_, ?_, eU⟩
    · rw [eC]; exact c2 j r0 hj
    · rw [← c3]; unfold otherTaskFrames stackFrames heldFrames; rw [eT, eU, eC]
  have htk' : taskFrames t = taskFrames (endRecS s k r) := by
    unfold taskFrames otherTaskFrames stackFrames heldFrames templFrames; rw [eT, eU, eC]
  refine ⟨fun w hw l a ha => ?_, fun a ha => ?_, eK, eP, restLins_eq eL, hcs, eN, hd.size,
    fun w _ hw' l a ha => ?_, fun b ⟨w, hw, l, a, ha, hb⟩ => ?_⟩
  · by_cases e : t.heap[a]? = s.heap[a]?
    · exact e
    · exact absurd ha ((hD a e).2.1 w (List.mem_append_left _ (hR w hw)) l)
  · by_cases e : t.heap[a]? = s.heap[a]?
    · exact e
    · exfalso
      obtain ⟨w0, hw0, l0, hl0⟩ := (hD a e).1
      have hc : IsCell (virt s W) a := .inr ⟨w0, List.mem_append_right _ hw0, l0, hl0⟩
      have hcf : s.capture.getD a false = false := h.own.capC a hc
      rw [hcf] at ha; cases ha
  · by_cases e : t.heap[a]? = s.heap[a]?
    · exact e
    · exact absurd ha ((hD a e).2.2 w (htk' ▸ hw') l)
  · -- A buffer of a cell of another task is no cell: the drop does not change it.
    by_cases e : t.heap[b]? = s.heap[b]?
    · exact e
    · exfalso
      obtain ⟨w0, hw0, l0, hl0⟩ := (hD b e).1
      have hac : IsCell (virt s W) a := .inr ⟨w, List.mem_append_right _ hw, l, ha⟩
      exact (h.own.out a b hac hb).1 (.inr ⟨w0, List.mem_append_right _ hw0, l0, hl0⟩)

/-- A step that changes only the abort list (and the flags) of the unwinding under the top
frames keeps the timeout marks. -/
theorem markFrom_ab {s s' : State} {X fs rest : List SFrame} {ds ds' : List Val} {a : After}
    {p p' : Bool} {xs xs' : List Nat}
    (hfr : s.frames = X ++ .unwind fs ds a p xs :: rest)
    (hfr' : s'.frames = .unwind fs ds' a p' xs' :: rest) (hc : contFrames s' = contFrames s)
    (he : ∀ x ∈ s.expired, x ∈ s'.expired) : MarkFrom s s' := by
  have hin : ∀ w ∈ rest ++ contFrames s, w ∈ s.frames ++ contFrames s := fun w hw => by
    rw [hfr, List.append_assoc]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hw)
  have hU : SFrame.unwind fs ds a p xs ∈ s.frames ++ contFrames s := by
    rw [hfr, List.append_assoc]; exact List.mem_append_right _ (List.mem_cons_self ..)
  refine markFrom_flat (fun w hw => ?_) (fun x hx => .inl (he x hx))
  rw [hfr', hc, List.cons_append, mem_flatU] at hw
  rcases hw with hw | ⟨fs0, ds0, a0, p0, xs0, hu, hm⟩
  · rcases List.mem_cons.mp hw with rfl | hw
    · exact .inr (.inl rfl)
    · exact .inr (.inr (mem_flatU.mpr (.inl (hin w hw))))
  · rcases List.mem_cons.mp hu with e | hu
    · cases e; exact .inr (.inr (mem_flatU.mpr (.inr ⟨_, _, _, _, _, hU, hm⟩)))
    · exact .inr (.inr (mem_flatU.mpr (.inr ⟨_, _, _, _, _, hin _ hu, hm⟩)))

/-- Each cell of a frame of the stack of an unwinding is a cell of its frames `W`. -/
theorem UnwAt.cells {env : Env} {s : State} {after : After} {rest fr W : List SFrame}
    (h : UnwAt env s after rest fr W) : ∀ w ∈ fr, ∀ (l : LocalId) (a : Addr), w.cellOf l = some a →
      ∃ w' ∈ W, ∃ l' : LocalId, w'.cellOf l' = some a := by
  intro w hw l a ha
  rcases h with ⟨fs, ab, af, pre, Y, R, rfl, hY, -, -, rfl⟩ | ⟨g, fs, af, Y, R, rfl, hY, -, rfl⟩
  · rcases List.mem_cons.mp hw with rfl | hw
    · obtain ⟨w', hw', l', hl'⟩ := cellOf_unwind_mem ha
      exact ⟨w', List.mem_append_left _ hw', l', hl'⟩
    · obtain ⟨w', hw', l', hl'⟩ := hY.cells w hw l a ha
      exact ⟨w', List.mem_append_right _ hw', l', hl'⟩
  · rcases List.mem_cons.mp hw with rfl | hw
    · exact ⟨_, List.mem_cons_self .., l, ha⟩
    rcases List.mem_cons.mp hw with rfl | hw
    · obtain ⟨w', hw', l', hl'⟩ := cellOf_unwind_mem ha
      exact ⟨w', List.mem_cons_of_mem _ (List.mem_append_left _ hw'), l', hl'⟩
    · obtain ⟨w', hw', l', hl'⟩ := hY.cells w hw l a ha
      exact ⟨w', List.mem_cons_of_mem _ (List.mem_append_right _ hw'), l', hl'⟩

/-- The frames `rest` below an unwinding are frames of its stack. -/
theorem UnwAt.rest {env : Env} {s : State} {after : After} {rest fr W : List SFrame}
    (h : UnwAt env s after rest fr W) : ∀ w ∈ rest, w ∈ fr := by
  intro w hw
  rcases h with ⟨fs, ab, af, pre, Y, R, rfl, hY, -⟩ | ⟨g, fs, af, Y, R, rfl, hY, -⟩
  · obtain ⟨⟨P, rfl⟩, -⟩ := hY.suffix
    exact List.mem_cons_of_mem _ (List.mem_append_right _ hw)
  · obtain ⟨⟨P, rfl⟩, -⟩ := hY.suffix
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ hw))

/-- An unwinding with no frame and an empty abort list on the frames `Y` is the end of the
unwinding of `UnwAt`, unless it is an inner unwinding on a frame in chain mode (U5f.4,
U5g.6a). -/
theorem unwAt_end {env : Env} {s : State} {after af : After} {rest fr W Y : List SFrame} {pre : Bool}
    {k : List Nat} (h : UnwAt env s after rest fr W) (hfr : fr = .unwind [] [] af pre k :: Y)
    (hx : af ≠ .deliver .unit ∨ ∀ g ys, Y = .code g :: ys → g.chain = false) :
    W = rest ∧ Y = rest ∧ af = after ∧ k = [] := by
  rcases h with ⟨fs, ab, af', pre', Y', R, e, hY, -, -, rfl⟩ | ⟨g, fs, af', Y', R, e, -⟩
  · rw [hfr] at e
    simp only [List.cons.injEq, SFrame.unwind.injEq] at e
    obtain ⟨⟨rfl, -, rfl, -, rfl⟩, rfl⟩ := e
    cases hY with
    | base => exact ⟨by simp, rfl, rfl, rfl⟩
    | inner hC _ =>
      rcases hx with hx | hx
      · exact absurd rfl hx
      · have e2 := hC.1
        rw [hx _ _ rfl] at e2; cases e2
  · rw [hfr] at e; cases e

/-- Each frame of `W` is a frame of the stack of `UnwAt`, or of an unwinding in it. -/
theorem UnwAt.sub {env : Env} {s : State} {after : After} {rest fr W : List SFrame}
    (h : UnwAt env s after rest fr W) : ∀ w ∈ W, w ∈ flatU fr := by
  have lift : ∀ (x : SFrame) (Y : List SFrame) (w : SFrame), w ∈ flatU Y → w ∈ flatU (x :: Y) :=
    fun x Y w hw => by
      rcases mem_flatU.mp hw with h' | ⟨fs0, ds, a0, p0, xs, hu, hm⟩
      · exact mem_flatU_self (List.mem_cons_of_mem _ h')
      · exact mem_flatU.mpr (.inr ⟨fs0, ds, a0, p0, xs, List.mem_cons_of_mem _ hu, hm⟩)
  intro w hw
  rcases h with ⟨fs, ab, af, pre, Y, R, rfl, hY, -, -, rfl⟩ | ⟨g, fs, af, Y, R, rfl, hY, -, rfl⟩
  · rcases List.mem_append.mp hw with hw | hw
    · exact mem_flatU.mpr (.inr ⟨fs, ab, af, pre, [], List.mem_cons_self .., hw⟩)
    · exact lift _ _ _ (hY.sub w hw)
  · rcases List.mem_cons.mp hw with rfl | hw
    · exact mem_flatU_self (List.mem_cons_self ..)
    rcases List.mem_append.mp hw with hw | hw
    · exact mem_flatU.mpr (.inr ⟨fs, [], af, true, [],
        List.mem_cons_of_mem _ (List.mem_cons_self ..), hw⟩)
    · exact lift _ _ _ (lift _ _ _ (hY.sub w hw))

/-- Each frame of the stack of `UnwAt`, or of an unwinding in it, is a frame of `W`, or
its cells are cells of frames of `W`. -/
theorem UnwAt.flat {env : Env} {s : State} {after : After} {rest fr W : List SFrame}
    (h : UnwAt env s after rest fr W) (hac : AllCode W) :
    ∀ w ∈ flatU fr, w ∈ W ∨ ∀ (l : LocalId) (a : Addr), w.cellOf l = some a →
      ∃ w' ∈ W, ∃ l' : LocalId, w'.cellOf l' = some a := by
  intro w hw
  have up : ∀ (P R : List SFrame), (w ∈ R ∨ ∀ (l : LocalId) (a : Addr), w.cellOf l = some a →
      ∃ w' ∈ R, ∃ l' : LocalId, w'.cellOf l' = some a) →
      w ∈ P ++ R ∨ ∀ (l : LocalId) (a : Addr), w.cellOf l = some a →
        ∃ w' ∈ P ++ R, ∃ l' : LocalId, w'.cellOf l' = some a := by
    intro P R hw
    rcases hw with hw | hw
    · exact .inl (List.mem_append_right _ hw)
    · exact .inr fun l a ha => by
        obtain ⟨w', hw', l', hl'⟩ := hw l a ha
        exact ⟨w', List.mem_append_right _ hw', l', hl'⟩
  rcases h with ⟨fs, ab, af, pre, Y, R, rfl, hY, -, -, rfl⟩ | ⟨g, fs, af, Y, R, rfl, hY, -, rfl⟩
  · have hacR : AllCode R := fun w hw => hac w (List.mem_append_right _ hw)
    rcases mem_flatU.mp hw with hw | ⟨fs0, ds, a0, p0, xs, hu, hm⟩
    · rcases List.mem_cons.mp hw with rfl | hw
      · exact .inr fun l a ha => by
          obtain ⟨w', hw', l', hl'⟩ := cellOf_unwind_mem ha
          exact ⟨w', List.mem_append_left _ hw', l', hl'⟩
      · exact up fs R (hY.flat hacR w (mem_flatU_self hw))
    · rcases List.mem_cons.mp hu with e | hu
      · cases e; exact .inl (List.mem_append_left _ hm)
      · exact up fs R (hY.flat hacR w (mem_flatU.mpr (.inr ⟨fs0, ds, a0, p0, xs, hu, hm⟩)))
  · have hacR : AllCode R := fun w hw => hac w (List.mem_cons_of_mem _ (List.mem_append_right _ hw))
    rcases mem_flatU.mp hw with hw | ⟨fs0, ds, a0, p0, xs, hu, hm⟩
    · rcases List.mem_cons.mp hw with rfl | hw
      · exact .inl (List.mem_cons_self ..)
      rcases List.mem_cons.mp hw with rfl | hw
      · exact .inr fun l a ha => by
          obtain ⟨w', hw', l', hl'⟩ := cellOf_unwind_mem ha
          exact ⟨w', List.mem_cons_of_mem _ (List.mem_append_left _ hw'), l', hl'⟩
      · exact up (.code g :: fs) R (hY.flat hacR w (mem_flatU_self hw))
    · rcases List.mem_cons.mp hu with e | hu
      · cases e
      rcases List.mem_cons.mp hu with e | hu
      · cases e; exact .inl (List.mem_cons_of_mem _ (List.mem_append_left _ hm))
      · exact up (.code g :: fs) R
          (hY.flat hacR w (mem_flatU.mpr (.inr ⟨fs0, ds, a0, p0, xs, hu, hm⟩)))

/-- The bottom frame of the stack of `UnwAt` on a nonempty `rest` is the bottom frame of
`rest`. -/
theorem UnwAt.last {env : Env} {s : State} {after : After} {w : SFrame} {rest fr W : List SFrame}
    (h : UnwAt env s after (w :: rest) fr W) : lastBody fr = lastBody (w :: rest) := by
  have e : ∀ (xs P : List SFrame), (xs ++ (P ++ w :: rest)).getLast? = (w :: rest).getLast? :=
    fun xs P => by
      rw [← List.append_assoc, List.getLast?_append]
      cases h : (w :: rest).getLast? with
      | none => simp at h
      | some x => rfl
  rcases h with ⟨fs, ab, af, pre, Y, R, rfl, hY, -⟩ | ⟨g, fs, af, Y, R, rfl, hY, -⟩
  · obtain ⟨⟨P, rfl⟩, -⟩ := hY.suffix
    unfold lastBody; rw [show SFrame.unwind fs ab af pre [] :: (P ++ w :: rest) =
      [SFrame.unwind fs ab af pre []] ++ (P ++ w :: rest) from rfl, e]
  · obtain ⟨⟨P, rfl⟩, -⟩ := hY.suffix
    unfold lastBody; rw [show SFrame.code g :: SFrame.unwind fs [] af true [] :: (P ++ w :: rest) =
      [SFrame.code g, SFrame.unwind fs [] af true []] ++ (P ++ w :: rest) from rfl, e]

theorem FramesU.coh {env : Env} {s : State} {W : List SFrame} (h : FramesU env s W) :
    ∀ w ∈ W, CodeOrHandle s w := fun w hw => by
  rcases h.each w hw with ⟨f, rfl, _⟩ | hm
  · exact .inl ⟨f, rfl⟩
  · exact .inr hm

theorem still_hf (s : State) (H : Array (Option Val)) (F : List SFrame) :
    Still s { s with heap := H, frames := F } := ⟨rfl, rfl⟩

/-- A step of an unwinding with a frame (the first frame leaves it): no UB, and the
invariant of the unwinding holds after it. -/
theorem unw_stepA (env : Env) (s : State) (w : SFrame) (more Y : List SFrame) (af : After)
    (pre : Bool) {after : After} {rest R : List SFrame} (hY : UnwCtx env after rest Y R af)
    (h : FramesU env s (w :: (more ++ R)))
    (hfr : s.frames = .unwind (w :: more) [] af pre [] :: Y) (hnw : NoWait s)
    (htk : ∃ t, s.tasks[s.cur]? = some t ∧ t.simWorker = 0) (hTd : TemplDrop env s) :
    Safe (step env) s fun _ s' => UnwInvR env after rest s' ∧ StillD s s' ∧ MarkFrom s s' ∧ RestKeep R s s' := by
  have hst : Safe (unwindFrame env w) { s with frames := .unwind more [] af true [] :: Y }
      (fun _ s' => UnwInvR env after rest s' ∧ StillD s s' ∧ MarkFrom s s' ∧ RestKeep R s s') → Safe (step env) s (fun _ s' => UnwInvR env after rest s' ∧ StillD s s' ∧ MarkFrom s s' ∧ RestKeep R s s') := by
    intro hs; unfold Safe at hs ⊢; rw [run_unwindStep_frame env s w more af pre Y hfr
      (hnw _ _ _ _ _ hfr).1]; exact hs
  refine hst ?_
  have h1 : FramesU env { s with frames := .unwind more [] af true [] :: Y } (w :: (more ++ R)) :=
    framesU_congr h rfl rfl rfl rfl rfl
  rcases h.each w (List.mem_cons_self ..) with ⟨f, rfl, hU⟩ | ⟨i, c, o, rfl⟩ | ⟨k, r, rfl, hk, hkk⟩ |
    ⟨id, h', rfl⟩ | ⟨si, rfl, -⟩ | ⟨sid, sc, rfl, -⟩ | ⟨sid, ts, h0, sc, rfl, -⟩
  rotate_right 2
  · exact absurd rfl (((hnw _ _ _ _ _ hfr).2.1 rfl _ more rfl).1 sid)
  · exact absurd rfl (((hnw _ _ _ _ _ hfr).2.1 rfl _ more rfl).2 sid ts h0)
  rotate_left 3
  · -- A `with_timeout` mark: its timer goes (U5b).
    unfold Safe
    show (fun _ s' => UnwInvR env after rest s' ∧ StillD s s' ∧ MarkFrom s s' ∧ RestKeep R s s') ()
      (tmDel { s with frames := .unwind more [] af true [] :: Y } id)
    refine ⟨unwInvR_top rfl hY abVs_nil (.inl rfl) (framesU_congr (framesU_tail h1) rfl rfl rfl rfl rfl rfl),
      Still.dels (ids := [id]) (xs := [id]) ⟨?_, rfl⟩, markFrom_pop (pre := []) hfr rfl (by simp) rfl fun x hx => ?_,
      fun _ _ _ _ _ => rfl, fun _ _ => rfl, rfl, rfl, restLins_eq rfl,
      contsSameD_of_eq rfl, rfl, rfl, fun _ _ _ _ _ _ => rfl, fun _ _ => rfl⟩
    · rw [tmDel_eq]; rfl
    · by_cases e : x = id
      · subst e
        exact .inr ⟨h', mem_flatU.mpr (.inr ⟨_, [], af, pre, [],
          List.mem_append_left _ (by rw [hfr]; exact List.mem_cons_self ..), List.mem_cons_self ..⟩)⟩
      · exact .inl (List.mem_filter.mpr ⟨hx, by simp [e]⟩)
  · -- A `sim` mark: the worker of the task is 0 before and after (stage X1).
    obtain ⟨t, ht, hsw⟩ := htk
    unfold Safe
    show (fun _ s' => UnwInvR env after rest s' ∧ StillD s s' ∧ MarkFrom s s' ∧ RestKeep R s s') ()
      { s with frames := .unwind more [] af true [] :: Y, tasks := s.tasks.modify s.cur fun x => { x with simWorker := 0 } }
    have hm := modify_simWorker' s.tasks s.cur t ht
    rw [hsw] at hm
    rw [hm]
    exact ⟨unwInvR_top rfl hY abVs_nil (.inl rfl) (framesU_tail h1), Still.d ⟨rfl, rfl⟩,
      markFrom_pop (pre := []) hfr rfl (by simp) rfl (fun x hx => .inl hx), fun _ _ _ _ _ => rfl,
      fun _ _ => rfl, rfl, rfl, restLins_eq rfl, contsSameD_of_eq rfl, rfl, rfl, fun _ _ _ _ _ _ => rfl, fun _ _ => rfl⟩
  · obtain ⟨bd, hbd, hL, -⟩ := hU.body
    have hfree : NoPad bd f → Safe (unwindFrame env (.code f))
        { s with frames := .unwind more [] af true [] :: Y }
        (fun _ s' => UnwInvR env after rest s' ∧ StillD s s' ∧ MarkFrom s s' ∧ RestKeep R s s') := by
      intro hpad
      unfold Safe
      rw [run_unwindFrame_free env bd _ f more [] af true [] Y _ rfl hbd hpad hU.owned h1.own
        (ownList_nodup hU.distinct) ?_]
      · obtain ⟨k1, k2⟩ := keep_endState bd h1 hbd
        refine ⟨unwInvR_top rfl hY (by rw [List.nil_append]; exact popOut_abVs h1.top) (.inl rfl)
            (framesU_abortPop bd _ h1 hbd),
          StillD.of_hdl (ts := (popOut { s with frames := .unwind more [] af true [] :: Y } bd f).2.1)
            ⟨rfl, rfl⟩
            (popOut_hdl (s := { s with frames := .unwind more [] af true [] :: Y }) h1.top),
          markFrom_pop (pre := []) hfr rfl (by simp) rfl fun x hx => .inl hx,
          fun w hw l a ha => k1 w (List.mem_append_right _ hw) l a ha, k2, rfl, rfl,
          (restKeep_abortPop bd _ h1 hbd (fun w hw => List.mem_append_right _ hw) rfl :),
          contsSameD_of_eq rfl (HdlAb.otherTaskFrames (s := { s with frames := .unwind more [] af true [] :: Y })
            (s' := abortPop { s with frames := .unwind more [] af true [] :: Y } bd f _) (popOut_hdl h1.top) rfl), rfl,
          size_endState _ _, fun w hw _ => keep_endState_ot bd h1 w hw, keep_endState_otB bd h1⟩
      · intro a ha v hv
        obtain ⟨j, hj⟩ := mem_ownList ha
        obtain ⟨v', hv', hn, -⟩ := hU.cells j a hj
        rw [hv] at hv'; cases hv'; exact hn
    cases hch : f.chain
    · cases hbk : bd.blocks[f.block]? with
      | none => exact hfree (.inr fun blk hb => by rw [hbk] at hb; cases hb)
      | some blk =>
        by_cases hge : blk.stmts.size ≤ f.stmt
        · cases hp : blk.term.kind.unwindSucc with
          | none => exact hfree (.inr fun blk' hb _ => by rw [hbk] at hb; cases hb; exact hp)
          | some p =>
            unfold Safe
            rw [run_unwindFrame_pad env bd _ f blk p hbd hch hbk hge hp]
            obtain ⟨blk', hb', hc'⟩ := hL.pads f.block blk p hbk hp
            refine ⟨unwInvR_chain rfl hY ⟨rfl, bd, blk', hbd, hb', hc', Nat.zero_le _⟩ ?_, Still.d ⟨rfl, rfl⟩,
              markFrom_pop (pre := [_]) hfr rfl (by simp [noTm]) rfl (fun x hx => .inl hx),
              fun _ _ _ _ _ => rfl, fun _ _ => rfl, rfl,
              rfl, restLins_eq rfl, contsSameD_of_eq rfl, rfl, rfl, fun _ _ _ _ _ _ => rfl, fun _ _ => rfl⟩
            exact framesU_same h1 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        · exact hfree (.inr fun blk' hb h' => by rw [hbk] at hb; cases hb; exact absurd h' hge)
    · exact hfree (.inl hch)
  · unfold Safe
    show (fun _ s' => UnwInvR env after rest s' ∧ StillD s s' ∧ MarkFrom s s' ∧ RestKeep R s s') ()
      { s with frames := .unwind more [] af true [] :: Y }
    exact ⟨unwInvR_top rfl hY abVs_nil (.inl rfl) (framesU_tail h1), Still.d ⟨rfl, rfl⟩,
      markFrom_pop (pre := []) hfr rfl (by simp) rfl (fun x hx => .inl hx), fun _ _ _ _ _ => rfl,
      fun _ _ => rfl, rfl, rfl, restLins_eq rfl, contsSameD_of_eq rfl, rfl, rfl, fun _ _ _ _ _ _ => rfl, fun _ _ => rfl⟩
  · unfold Safe
    have hr := h.nf k r hk (hkk.rel hk)
    -- The template of the record drops (stage MM). In the first cut it has no frames.
    have hF0 : TemplFacts env { s with frames := .unwind more [] af true [] :: Y } := hTd
    have hR := hF0.rec_of hk hr.1
    obtain ⟨t, hrun, hd⟩ := run_unwindFrame_clauseT env { s with frames := .unwind more [] af true [] :: Y }
      k r hk hr.1 hR.1 hR.2.2
    rw [hrun]
    have hU := framesU_tail h1
    have ht := hd.rest
    have eF : t.frames = .unwind more [] af true [] :: Y := by rw [ht]
    have eE : t.expired = s.expired := by rw [ht]
    have hRK : RestKeep R { s with frames := .unwind more [] af true [] :: Y } t :=
      restKeep_dropT hU hF0 hk hr.1 hd (fun w hw => List.mem_append_right _ hw)
    have hcf : contFrames t = contFrames s := hRK.2.2.2.2.2.1.frames
    exact ⟨unwInvR_top eF hY abVs_nil (.inl rfl) (framesU_dropT hU hF0 hk hr.1 hd),
      Still.d ⟨by rw [ht]; rfl, by rw [ht]⟩,
      markFrom_pop (pre := []) hfr eF (by simp) hcf (fun x hx => .inl (eE ▸ hx)), hRK⟩


/-- A step of a frame in chain mode on an unwinding: no UB, and the invariant of the
unwinding holds after it. -/
theorem unw_stepB (env : Env) (s : State) (g : Frame) (fs Y : List SFrame) (af : After)
    {after : After} {rest R : List SFrame} (hY : UnwCtx env after rest Y R af)
    (hfr : s.frames = .code g :: .unwind fs [] af true [] :: Y) (hC : ChainAt env g)
    (h : FramesU env s (.code g :: (fs ++ R))) :
    Safe (step env) s fun _ s' => UnwInvR env after rest s' ∧ StillD s s' ∧ MarkFrom s s' ∧ RestKeep R s s' := by
  obtain ⟨hch, bd, blk, hbd, hblk, hcl, hle⟩ := hC
  have hgU : FrameU env s g := h.top
  have hL : LightBody bd := by
    obtain ⟨bd', hb', hl, -⟩ := hgU.body
    rw [hbd] at hb'; cases hb'; exact hl
  have hr : ∀ w ∈ SFrame.unwind fs [] af true [] :: Y, ∀ (l : LocalId) (a : Addr),
      w.cellOf l = some a → ∃ w' ∈ fs ++ R, ∃ l' : LocalId, w'.cellOf l' = some a := by
    intro w hw l a ha
    rcases List.mem_cons.mp hw with rfl | hw
    · obtain ⟨w', hw', l', hl'⟩ := cellOf_unwind_mem ha
      exact ⟨w', List.mem_append_left _ hw', l', hl'⟩
    · obtain ⟨w', hw', l', hl'⟩ := hY.cells w hw l a ha
      exact ⟨w', List.mem_append_right _ hw', l', hl'⟩
  have ht : TopIs s g := ⟨_, hfr⟩
  unfold Safe
  rw [run_step_code env s g _ bd blk hfr hbd hblk]
  by_cases hk : g.stmt < blk.stmts.size
  · simp only [hk, ↓reduceDIte, run_bind, run_setTop s g _ ht]
    rw [withTop_eq hfr]
    have hls := hL.stmts g.block blk hblk hcl g.stmt hk
    have hU2 : FramesU env { s with frames := (SFrame.code { g with stmt := g.stmt + 1 } ::
        SFrame.unwind fs [] af true [] :: Y) } (.code { g with stmt := g.stmt + 1 } :: (fs ++ R)) :=
      framesU_same h rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    generalize blk.stmts[g.stmt].kind = kd at hls
    cases kd with
    | Dead l =>
      obtain ⟨h', cs, D, hrun, -, -, hk1, hk2, hsz', hk3, hk4, hF⟩ := dead_U (l := l) (bd := bd) hU2 rfl hr hbd
      rw [hrun]
      refine ⟨unwInvR_chain rfl hY ⟨hch, bd, blk, hbd, hblk, hcl, hk⟩
        (framesU_congr hF rfl rfl rfl rfl rfl), Still.d ⟨rfl, rfl⟩, markFrom_top hfr rfl rfl rfl,
        fun w hw l a ha => hk1 w (List.mem_append_right _ hw) l a ha, hk2, rfl, rfl, restLins_eq rfl,
        contsSameD_of_eq rfl, rfl, hsz', fun w hw _ => hk3 w hw, hk4⟩
    | UnwindValue p act =>
      obtain ⟨l, proj⟩ := p
      have hp : proj = #[] := by simpa [lightStmt] using hls
      subst hp
      have hgU2 : FrameU env { s with frames := (SFrame.code { g with stmt := g.stmt + 1 } ::
          SFrame.unwind fs [] af true [] :: Y) } { g with stmt := g.stmt + 1 } := by
        exact hU2.top
      rcases unwindValue_U hgU2 ⟨_, rfl⟩ (own_real hU2 rfl hr) l act with hrun |
        ⟨a, v, ts, hcl', hv, hlv, hts, hnl, hrun⟩
      · rw [hrun]
        exact ⟨unwInvR_chain rfl hY ⟨hch, bd, blk, hbd, hblk, hcl, hk⟩ hU2, Still.d ⟨rfl, rfl⟩,
          markFrom_top hfr rfl rfl rfl, fun _ _ _ _ _ => rfl, fun _ _ => rfl, rfl, rfl, restLins_eq rfl,
          contsSameD_of_eq rfl, rfl, rfl, fun _ _ _ _ _ _ => rfl, fun _ _ => rfl⟩
      · rw [hrun]
        refine ⟨unwInvR_inner rfl hY (fun y hy => ?_) (.inl rfl) ⟨hch, bd, blk, hbd, hblk, hcl, hk⟩
          (framesU_abortCell hU2 hcl' hnl hv hlv hts), StillD.of_hdl (ts := ts) ⟨rfl, rfl⟩ hts,
          markFrom_flat (fun w hw => ?_) (fun x hx => .inl hx),
          restKeep_abortCell hU2 hcl' hnl hv hlv hts (fun w hw => List.mem_append_right _ hw)⟩
        · rw [List.mem_singleton] at hy; subst hy
          exact found_abV hlv fun t h => h.keep (.of_eqT rfl rfl (.of_map hts.keep))
        · rw [mem_flatU] at hw
          rcases hw with hw | ⟨fs0, ds, a0, p0, xs, hu, hm⟩
          · rcases List.mem_cons.mp hw with rfl | hw
            · exact .inr (.inl rfl)
            rcases List.mem_cons.mp hw with rfl | hw
            · exact .inl rfl
            refine .inr (.inr (mem_flatU.mpr (.inl ?_)))
            rw [hfr]; exact List.mem_cons_of_mem _ hw
          · rcases List.mem_cons.mp hu with e | hu
            · cases e; cases hm
            rcases List.mem_cons.mp hu with e | hu
            · cases e
            refine .inr (.inr (mem_flatU.mpr (.inr ⟨fs0, ds, a0, p0, xs, ?_, hm⟩)))
            rw [hfr]; exact List.mem_cons_of_mem _ hu
    | UnwindKont l =>
      rw [run_unwindKont_nf env bd _ { g with stmt := g.stmt + 1 } l ⟨_, rfl⟩ (own_real hU2 rfl hr)
        hU2.nf (fun a k ha hv => (hU2.top.kmine l a k ha hv).2)]
      exact ⟨unwInvR_chain rfl hY ⟨hch, bd, blk, hbd, hblk, hcl, hk⟩ hU2, Still.d ⟨rfl, rfl⟩,
        markFrom_top hfr rfl rfl rfl, fun _ _ _ _ _ => rfl, fun _ _ => rfl, rfl, rfl, restLins_eq rfl,
        contsSameD_of_eq rfl, rfl, rfl, fun _ _ _ _ _ _ => rfl, fun _ _ => rfl⟩
    | _ => simp [lightStmt] at hls
  · simp only [hk, ↓reduceDIte]
    have hst : g.stmt = blk.stmts.size := by omega
    rcases hL.term g.block blk hblk hcl with hx | ⟨b', blk', hg, hb', hc'⟩
    · rw [hx]
      rw [run_unwindExitL env bd s g fs [] af true [] Y hfr hbd hgU.owned (own_real h hfr hr)
        (fun a ha => by obtain ⟨j, hj⟩ := mem_ownList ha; exact isCell_top ht hj)
        (ownList_nodup hgU.distinct) ?_]
      · obtain ⟨k1, k2⟩ := keep_endState bd h hbd
        refine ⟨unwInvR_top rfl hY (by rw [List.nil_append]; exact popOut_abVs h.top) (.inl rfl)
            (framesU_abortPop bd _ h hbd),
          StillD.of_hdl (ts := (popOut s bd g).2.1) ⟨rfl, rfl⟩ (popOut_hdl h.top), markFrom_ab (X := [.code g]) hfr rfl rfl fun x hx => hx,
          fun w hw l a ha => k1 w (List.mem_append_right _ hw) l a ha, k2, rfl, rfl,
          restKeep_abortPop bd _ h hbd (fun w hw => List.mem_append_right _ hw) rfl,
          contsSameD_of_eq rfl ((popOut_hdl h.top).otherTaskFrames (s' := abortPop _ bd g _) rfl), rfl,
          size_endState _ _, fun w hw _ => keep_endState_ot bd h w hw, keep_endState_otB bd h⟩
      · intro a ha v hv
        obtain ⟨j, hj⟩ := mem_ownList ha
        obtain ⟨v', hv', hn, -⟩ := hgU.cells j a hj
        rw [hv] at hv'; cases hv'; exact hn
    · rw [hg]
      rw [show StateT.run (ExceptT.run (execTerm env bd (.Goto b'))) s = _ from
        run_goto_chain env s g b' ht hgU.noRegion hch, withTop_eq hfr]
      refine ⟨unwInvR_chain rfl hY ⟨hch, bd, blk', hbd, hb', hc', Nat.zero_le _⟩ ?_,
        Still.d ⟨rfl, rfl⟩, markFrom_top hfr rfl rfl rfl, fun _ _ _ _ _ => rfl, fun _ _ => rfl, rfl, rfl, restLins_eq rfl,
        contsSameD_of_eq rfl, rfl, rfl, fun _ _ _ _ _ _ => rfl, fun _ _ => rfl⟩
      exact framesU_same h rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl


/-- A step of the inner unwinding of `UnwindValue` with an empty abort list: the frame in
chain mode below it goes on (U5f.4). -/
theorem unw_stepC (env : Env) (s : State) (g : Frame) (fs Y : List SFrame) (af : After)
    {after : After} {rest R : List SFrame} (hY : UnwCtx env after rest Y R af) {pre : Bool}
    (hfr : s.frames = .unwind [] [] (.deliver .unit) pre [] :: .code g :: .unwind fs [] af true [] :: Y)
    (hC : ChainAt env g) (h : FramesU env s (.code g :: (fs ++ R)))
    (htk : ∃ t, s.tasks[s.cur]? = some t) :
    Safe (step env) s fun _ s' => UnwInvR env after rest s' ∧ Still s s' ∧ MarkFrom s s' ∧ RestKeep R s s' := by
  obtain ⟨t, ht⟩ := htk
  have e0 : StateT.run (ExceptT.run (step env)) s = StateT.run (ExceptT.run (unwindStep env)) s := by
    unfold step; simp only [run_bind, run_get, hfr]
  unfold Safe
  rw [e0, run_unwindStep_innerEndP env s g fs af Y t pre hfr hC.1 ht]
  exact ⟨unwInvR_chain rfl hY hC (framesU_congr h rfl rfl rfl rfl rfl), ⟨rfl, rfl⟩,
    markFrom_sub (fun w hw => .inr (by rw [hfr]; exact List.mem_cons_of_mem _ hw)) (fun x hx => .inl hx),
    fun _ _ _ _ _ => rfl, fun _ _ => rfl, rfl, rfl, restLins_eq rfl, contsSameD_of_eq rfl, rfl, rfl,
    fun _ _ _ _ _ _ => rfl, fun _ _ => rfl⟩

/-- A step of an unwinding that is not at its end and that runs no `on abort` function: no
UB, and the invariant of the unwinding holds after it (M9 step D part 2, U5f.4). -/
theorem unw_step (env : Env) (after : After) (rest : List SFrame) (s : State)
    (h : UnwInvR env after rest s) (he : ∀ pre, s.frames ≠ .unwind [] [] after pre [] :: rest)
    (hab : ¬ UnwAb s) (hnw : NoWait s) (htk : ∃ t, s.tasks[s.cur]? = some t ∧ t.simWorker = 0)
    (hTd : TemplDrop env s) :
    Safe (step env) s fun _ s' => UnwInvR env after rest s' ∧ StillD s s' ∧ MarkFrom s s' ∧ RestKeep rest s s' := by
  have hmono : ∀ {Y R : List SFrame} {af : After}, UnwCtx env after rest Y R af →
      ∀ {s' : State}, RestKeep R s s' → RestKeep rest s s' := fun hY _ hk =>
    hk.mono fun w hw => by
      obtain ⟨-, ⟨Q, rfl⟩⟩ := hY.suffix
      exact List.mem_append_right _ hw
  obtain ⟨W, ⟨fs, ab, af, pre, Y, R, hfr, hY, -, -, rfl⟩ | ⟨g, fs, af, Y, R, hfr, hY, hC, rfl⟩, hU⟩ := h
  · cases ab with
    | cons v more => exact absurd ⟨_, v, more, _, _, _, _, hfr⟩ hab
    | nil =>
      cases fs with
      | nil =>
        -- The end of an inner unwinding on a frame in chain mode (U5f.4, U5g.6a).
        cases hY with
        | base => exact absurd hfr (he pre)
        | @inner g fs0 Y0 R0 af0 hC hY0 =>
          exact safe_mono _ s _ _ (unw_stepC env s g fs0 Y0 af0 hY0 hfr hC hU (htk.imp fun _ h => h.1))
            fun _ _ h => ⟨h.1, h.2.1.d, h.2.2.1, hmono hY0 h.2.2.2⟩
      | cons w more =>
        exact safe_mono _ s _ _ (unw_stepA env s w more Y af pre hY hU hfr hnw htk hTd)
          fun _ _ h => ⟨h.1, h.2.1, h.2.2.1, hmono hY h.2.2.2⟩
  · exact safe_mono _ s _ _ (unw_stepB env s g fs Y af hY hfr hC hU)
      fun _ _ h => ⟨h.1, h.2.1, h.2.2.1, hmono hY h.2.2.2⟩

/-- A step of an unwinding keeps the cells of the other tasks. -/
theorem RestKeep.others {rest : List SFrame} {s s' : State} (h : RestKeep rest s s') :
    OthersKept s s' :=
  fun w hw hw' l a ha => ⟨keeps_of_eq (h.2.2.2.2.2.2.2.2.1 w hw hw' l a ha), by rw [h.2.2.1],
    h.2.2.2.2.1.2 w (List.mem_append_right _ hw) l a ha,
    fun b hb => keeps_of_eq (h.2.2.2.2.2.2.2.2.2 b ⟨w, hw, l, a, ha, hb⟩)⟩

/-- A step that keeps the frames `rest` keeps the background facts of the stacks of the
other tasks. -/
theorem RestKeep.bg {rest : List SFrame} {s s' : State} (h : RestKeep rest s s')
    (hst : StillD s s') : BgKeepS s s' :=
  ⟨fun a ha => ⟨keeps_of_eq (h.2.1 a ha), by rw [h.2.2.2.1]; exact ha⟩,
    Nat.le_of_eq h.2.2.2.2.2.1.size.symm, Nat.le_of_eq h.2.2.2.2.2.2.1.symm,
    fun _ _ hj => hj.keepD h.2.2.2.2.2.1, hst.scopesLe,
    hst.simsLe, h.2.2.2.2.2.1.templS, h.2.2.2.2.2.1.kmineA⟩

/-- In an unwinding the cells of the other tasks are addresses of the heap and no cells
of the frames of the stack. -/
theorem unwInvR_others {env : Env} {after : After} {rest : List SFrame} {s : State}
    (h : UnwInvR env after rest s) : Others s := by
  obtain ⟨W, hA, hU⟩ := h
  exact hU.ot.virt (s' := s) (W' := s.frames) hA.cells rfl rfl (Nat.le_refl _)

end Weft.Safety
