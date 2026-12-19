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
import Weft.Safety.Unwind
import Weft.Safety.Stack

namespace Weft.Safety

open Weft.Sem Weft.IR

/-- Each cell of frame `f` has a value with no linear id outside its buffers (stage U1:
a `Vec`, an owning value with `Vec` parts or a closure is allowed). -/
def CellsNoLin (s : State) (f : Frame) : Prop :=
  ∀ (l : LocalId) (a : Addr), f.cells[l]? = some (some a) →
    ∃ v, s.heap[a]? = some (some v) ∧ NoLinT flatDepth v

/-- A code frame of an unwinding (M9 step D part 2): its body has light cleanup blocks,
its cells hold values with no linear id, and it owns no closure cell. -/
structure FrameU (env : Env) (s : State) (f : Frame) : Prop where
  body : ∃ bd, env.prog.bodies[f.body]? = some bd ∧ LightBody bd ∧ EnvOk bd f
  noRegion : NoRegion env f.body
  owned : f.owned = []
  cells : CellsNoLin s f
  distinct : ∀ (l₁ l₂ : LocalId) (a : Addr), f.cells[l₁]? = some (some a) →
    f.cells[l₂]? = some (some a) → l₁ = l₂
  /-- Only upvar locals of the body hold lent cells. -/
  lent : ∀ bd, env.prog.bodies[f.body]? = some bd → ∀ l ∈ f.lent, upvarL bd l = true

/-- A local of the body that is not foreign holds no lent cell in a frame of an
unwinding. -/
theorem FrameU.notLent {env : Env} {s : State} {f : Frame} {bd : Body} {l : LocalId}
    (h : FrameU env s f) (hb : env.prog.bodies[f.body]? = some bd)
    (hfor : bd.foreign l = false) : l ∉ f.lent := fun hl => by
  have := h.lent bd hb l hl
  rw [upvarL_of_foreign hfor] at this
  cases this

/-- A mark of an unwinding of the first cut: a `handle` mark, the clause mark of a
continuation of the state, or a `with_timeout` mark (U5b). -/
def MarkU (s : State) (w : SFrame) : Prop :=
  (∃ i c o, w = .handle i c o) ∨ (∃ k r, w = .clause k ∧ s.conts[k]? = some r) ∨
    ∃ id h, w = .timeout id h

theorem MarkU.congr {s s' : State} {w : SFrame} (h : MarkU s w) (hc : s'.conts = s.conts) :
    MarkU s' w := by
  rcases h with hm | ⟨k, r, hw, hr⟩ | hm
  · exact .inl hm
  · exact .inr (.inl ⟨k, r, hw, by rw [hc]; exact hr⟩)
  · exact .inr (.inr hm)

theorem MarkU.not_code {s : State} {g : Frame} (h : MarkU s (.code g)) : False := by
  rcases h with ⟨_, _, _, h⟩ | ⟨_, _, h, _⟩ | ⟨_, _, h⟩ <;> cases h

theorem noFresh_congr {s s' : State} (h : NoFresh s) (hc : s'.conts = s.conts) : NoFresh s' :=
  fun k r hk => h k r (by rw [← hc]; exact hk)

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

theorem FramesU.nc {env : Env} {s : State} {W : List SFrame} (h : FramesU env s W) :
    contFrames s = [] := h.nf.frames

/-- The parked frames of a virtual state depend on the continuations and the other tasks
only. -/
theorem park_virt_eq {s s' : State} {W : List SFrame} (hc : contFrames s' = contFrames s)
    (ht : taskFrames s' = taskFrames s) :
    parkFrames (Safety.virt s' W) = parkFrames (Safety.virt s W) := by
  show contFrames s' ++ (belowU (contFrames s') ++ (taskFrames s' ++ belowU W)) =
    contFrames s ++ (belowU (contFrames s) ++ (taskFrames s ++ belowU W))
  rw [hc, ht]

/-- A parked frame of a virtual state with no continuation frames, on frames of the stack or
of the continuations, is a parked frame of the real state. -/
theorem park_virt_of {s S : State} {W : List SFrame} (hc : contFrames S = [])
    (ht : taskFrames S = taskFrames s) (hW : ∀ w ∈ W, w ∈ s.frames ++ contFrames s) {w : SFrame}
    (hw : w ∈ parkFrames (Safety.virt S W)) : w ∈ parkFrames s := by
  have hw' : w ∈ contFrames S ++ (belowU (contFrames S) ++ (taskFrames S ++ belowU W)) := hw
  rw [hc, ht] at hw'
  simp only [List.nil_append, belowU_nil, List.mem_append] at hw'
  rcases hw' with hw' | hw'
  · exact park_of_hid (hid_of_task hw')
  · have h2 := belowU_mono (L' := s.frames ++ contFrames s) (fun x hx => .inl (hW x hx)) hw'
    rw [belowU_append_eq] at h2
    rcases List.mem_append.mp h2 with h2 | h2
    · exact park_of_hid (hid_of_below h2)
    · exact park_of_hid (hid_of_contB h2)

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

/-- A cell of a virtual state with no frame in a continuation and no unwinding is a cell of
a frame of `W` or of another task. -/
theorem IsCell.virt {s : State} {W : List SFrame} {a : Addr} (h : IsCell (virt s W) a)
    (hnc : contFrames s = []) (hbW : belowU W = []) :
    (∃ w ∈ W, ∃ l : LocalId, w.cellOf l = some a) ∨
      ∃ w ∈ taskFrames s, ∃ l : LocalId, w.cellOf l = some a := by
  obtain ⟨w, hw, l, hl⟩ := h.frT hnc
  rcases List.mem_append.mp hw with hw | hw
  · exact .inl ⟨w, hw, l, hl⟩
  · rcases mem_hid.mp hw with hw | hw | hw
    · change w ∈ belowU (contFrames s) at hw; rw [hnc] at hw; cases hw
    · exact .inr ⟨w, hw, l, hl⟩
    · change w ∈ belowU W at hw; rw [hbW] at hw; cases hw

/-- The frames of an unwinding hold no unwinding. -/
theorem FramesU.below {env : Env} {s : State} {W : List SFrame} (h : FramesU env s W) :
    belowU W = [] := by
  apply belowU_of_noUnwind
  intro w hw
  rcases h.each w hw with ⟨f, rfl, -⟩ | ⟨i, c, o, rfl⟩ | ⟨k, r, rfl, -⟩ | ⟨id, th, rfl⟩ <;> rfl

/-- The frames below the top frame of an unwinding hold no unwinding. -/
theorem FramesU.below_tl {env : Env} {s : State} {w : SFrame} {W : List SFrame}
    (h : FramesU env s (w :: W)) : belowU W = [] := by
  have e := h.below
  rcases h.each w (List.mem_cons_self ..) with ⟨f, rfl, -⟩ | ⟨i, c, o, rfl⟩ | ⟨k, r, rfl, -⟩ |
    ⟨id, th, rfl⟩ <;> simpa [belowU] using e

/-- The top frame of an unwinding is of `FrameU`. -/
theorem FramesU.top {env : Env} {s : State} {g : Frame} {W : List SFrame}
    (h : FramesU env s (.code g :: W)) : FrameU env s g := by
  rcases h.each (.code g) (List.mem_cons_self ..) with ⟨f, hf, hU⟩ | hm
  · cases hf; exact hU
  · exact absurd hm MarkU.not_code



theorem framesU_congr {env : Env} {s s' : State} {W : List SFrame} (h : FramesU env s W)
    (hh : s'.heap = s.heap) (hk : s'.kept = s.kept) (hcp : s'.capture = s.capture)
    (hl : s'.lins = s.lins) (hc : s'.conts = s.conts)
    (ht : taskFrames s' = taskFrames s := by tasks_eq) : FramesU env s' W := by
  refine ⟨own_cells h.own hh hk hcp (fun a ha => Or.inl ?_) (by simp [hl]), h.disj, ?_, ?_, ?_⟩
  · rcases ha with ⟨w, hw, l, hl⟩ | ⟨w, hw, l, hl⟩
    · exact .inl ⟨w, hw, l, hl⟩
    · refine .inr ⟨w, ?_, l, hl⟩
      have e1 : contFrames s' = contFrames s := by unfold contFrames; rw [hc]
      have hw' : w ∈ contFrames s' ++ (belowU (contFrames s') ++ (taskFrames s' ++ belowU W)) :=
        hw
      show w ∈ contFrames s ++ (belowU (contFrames s) ++ (taskFrames s ++ belowU W))
      rwa [e1, ht] at hw'
  · intro w hw
    rcases h.each w hw with ⟨f, rfl, hf⟩ | hm
    · refine .inl ⟨f, rfl, hf.body, hf.noRegion, hf.owned, fun l a ha => ?_, hf.distinct, hf.lent⟩
      rw [hh]; exact hf.cells l a ha
    · exact .inr (hm.congr hc)
  · exact noFresh_congr h.nf hc
  · exact h.ot.virt (fun w hw l a ha => ⟨w, hw, l, ha⟩) (by unfold contFrames; rw [hc]) ht
      (by rw [hh]; exact Nat.le_refl _)

/-- The real state of an unwinding has the ownership invariant: its cells are cells of
the frames of the unwinding. -/
theorem own_real {env : Env} {s : State} {g : Frame} {rest fs : List SFrame}
    (h : FramesU env s (.code g :: fs)) (hs : s.frames = .code g :: rest)
    (hr : ∀ w ∈ rest, ∀ (l : LocalId) (a : Addr), w.cellOf l = some a → w ∈ fs)
    (hb : ∀ w ∈ belowU rest, w ∈ fs) : OwnInv s := by
  refine own_subC h.own rfl rfl rfl (fun a ⟨w, hw, l, hl⟩ => .inl ⟨w, ?_, l, hl⟩)
    (hb := fun a ⟨w, hw, l, hl⟩ => .inl ⟨w, ?_, l, hl⟩)
  · rw [hs] at hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (hr w hw l a hl)
  · rw [hs, belowU_code] at hw
    exact List.mem_cons_of_mem _ (hb w hw)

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
    (ht : taskFrames s' = taskFrames s := by tasks_eq) (hle : g'.lent = g.lent := by lent_eq) :
    FramesU env s' (.code g' :: fs) := by
  have hd := h.disj
  rw [List.pairwise_cons] at hd
  refine ⟨hown, List.pairwise_cons.mpr ⟨fun y hy l₁ l₂ a h1 h2 => ?_, hd.2⟩, ?_,
    noFresh_congr h.nf hct, h.ot.virt (fun w hw l a ha => ?_) (by unfold contFrames; rw [hct])
      ht hz⟩
  · obtain ⟨hn, hc1⟩ := ownCell_code_inv h1
    exact hd.1 y hy l₁ l₂ a (ownCell_code (hle ▸ hn) (hsub l₁ a hc1)) h2
  · intro w hw
    rcases List.mem_cons.mp hw with rfl | hw'
    · have hU := h.top
      obtain ⟨bd, hbd, hl, he⟩ := hU.body
      refine .inl ⟨g', rfl, ⟨⟨bd, hb ▸ hbd, hl, he.cells hc hv fun l a ha _ => .inl (hsub l a ha)⟩,
        hb ▸ hU.noRegion, ho ▸ hU.owned, fun l a ha => ?_,
        fun l₁ l₂ a h1 h2 => hU.distinct l₁ l₂ a (hsub _ _ h1) (hsub _ _ h2),
        fun bd' hbd' l hl => hU.lent bd' (hb ▸ hbd') l (hle ▸ hl)⟩⟩
      rw [hheap _ (List.mem_cons_self ..) l a ((cellOf_code g' l a).mpr ha)]
      exact hU.cells l a (hsub l a ha)
    · rcases h.each w (List.mem_cons_of_mem _ hw') with ⟨f, rfl, hU⟩ | hm
      · refine .inl ⟨f, rfl, hU.body, hU.noRegion, hU.owned, fun l a ha => ?_, hU.distinct, hU.lent⟩
        rw [hheap _ (List.mem_cons_of_mem _ hw') l a ((cellOf_code f l a).mpr ha)]
        exact hU.cells l a ha
      · exact .inr (hm.congr hct)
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
    (hr : ∀ w ∈ rest, ∀ (l : LocalId) (a : Addr), w.cellOf l = some a → w ∈ fs)
    (hb : ∀ w ∈ belowU rest, w ∈ fs) (hbd : env.prog.bodies[g.body]? = some bd) :
    ∃ (h' : Array (Option Val)) (cs : Array (Option Addr)),
      StateT.run (ExceptT.run (execStmt env bd (.Dead l))) s =
        (.ok (), { s with heap := h', frames := .code { g with cells := cs } :: rest }) ∧
      cs.size = g.cells.size ∧
      (∀ (l' : LocalId) (b : Addr), cs[l']? = some (some b) → g.cells[l']? = some (some b)) ∧
      (∀ w ∈ fs, ∀ (l' : LocalId) (x : Addr), w.cellOf l' = some x → h'[x]? = s.heap[x]?) ∧
      (∀ x, s.capture.getD x false = true → h'[x]? = s.heap[x]?) ∧ h'.size = s.heap.size ∧
      (∀ w ∈ taskFrames s, ∀ (l' : LocalId) (x : Addr), w.cellOf l' = some x →
        h'[x]? = s.heap[x]?) ∧
      FramesU env { s with heap := h' } (.code { g with cells := cs } :: fs) := by
  have ht : TopIs s g := ⟨rest, hs⟩
  have hgU : FrameU env s g := hU.top
  have hsame : s = { s with heap := s.heap, frames := .code { g with cells := g.cells } :: rest } := by
    rw [← hs]
  have hnoop : StateT.run (ExceptT.run (execStmt env bd (.Dead l))) s = (.ok (), s) →
      ∃ (h' : Array (Option Val)) (cs : Array (Option Addr)),
      StateT.run (ExceptT.run (execStmt env bd (.Dead l))) s =
        (.ok (), { s with heap := h', frames := .code { g with cells := cs } :: rest }) ∧
      cs.size = g.cells.size ∧
      (∀ (l' : LocalId) (b : Addr), cs[l']? = some (some b) → g.cells[l']? = some (some b)) ∧
      (∀ w ∈ fs, ∀ (l' : LocalId) (x : Addr), w.cellOf l' = some x → h'[x]? = s.heap[x]?) ∧
      (∀ x, s.capture.getD x false = true → h'[x]? = s.heap[x]?) ∧ h'.size = s.heap.size ∧
      (∀ w ∈ taskFrames s, ∀ (l' : LocalId) (x : Addr), w.cellOf l' = some x →
        h'[x]? = s.heap[x]?) ∧
      FramesU env { s with heap := h' } (.code { g with cells := cs } :: fs) := fun hrun =>
    ⟨s.heap, g.cells, by rw [hrun]; exact congrArg _ hsame, rfl, fun _ _ h => h,
      fun _ _ _ _ _ => rfl, fun _ _ => rfl, rfl, fun _ _ _ _ _ => rfl, hU⟩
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
          · exact absurd hcl (((hgU.body.choose_spec.2.2).2 l hv).2 a)
        obtain ⟨v, hv, hnlv⟩ := hgU.cells l a hcl
        have hown := own_real hU hs hr hb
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
          refine ⟨(dropState s.heap s a).heap, g.cells.set! l none, ?_, hsz, hsub,
            fun w hw => hkeepW w (List.mem_cons_of_mem _ hw), fun x hx => ?_,
            size_dropState _ _ _, fun w hw l' x hx => ?_, ?_⟩
          · rw [run_dead_drop env bd s g l a v ht hpl hfor hk hv hown hnlv.notTask]
            congr 1
            rw [withTop_eq (s := dropState s.heap s a) (by rw [dropState_eq]; exact hs)]
            rw [dropState_eq s.heap s a]
          · have hca : s.capture.getD a false = false := hU.own.capC a (isCell_top hW hcl)
            refine heap_dropState s.heap s a x (fun e => ?_) fun hb => ?_
            · subst e; rw [hca] at hx; cases hx
            · have h2 : s.capture.getD x false = false := hU.own.capB a x (isCell_top hW hcl) hb
              rw [h2] at hx; cases hx
          · refine heap_dropState s.heap s a x (fun e => ?_) fun hb => ?_
            · subst e
              exact (hU.ot w hw l' x hx).2 (.code g)
                (List.mem_append_left _ (List.mem_cons_self ..)) l ((cellOf_code g l x).mpr hcl)
            · exact (hU.own.out a x (isCell_top hW hcl) hb).1
                (.inr ⟨w, park_of_hid (hid_of_task hw), l', hx⟩)
          · refine framesU_shrink (s' := { s with heap := (dropState s.heap s a).heap }) hU ?_
              hsub rfl rfl rfl rfl rfl hkeepW
              (by show s.heap.size ≤ (dropState s.heap s a).heap.size; rw [size_dropState]; exact Nat.le_refl _) rfl
            · have := own_deadDrop hU.own hW hcl
              have e : withTop (dropState (virt s (.code g :: fs)).heap (virt s (.code g :: fs)) a)
                  { g with cells := g.cells.set! l none } =
                  virt { s with heap := (dropState s.heap s a).heap }
                    (.code { g with cells := g.cells.set! l none } :: fs) := by
                show withTop (dropState s.heap { s with frames := .code g :: fs } a) _ = _
                rw [dropState_frames, dropState_eq s.heap s a]
                rfl
              rwa [e] at this
        · refine ⟨s.heap, g.cells.set! l none, ?_, hsz, hsub, fun _ _ _ _ _ => rfl,
            fun _ _ => rfl, rfl, fun _ _ _ _ _ => rfl, ?_⟩
          · rw [run_dead_kept env bd s g l a ht hpl hfor hk]
            congr 1
            exact withTop_eq hs
          · exact framesU_shrink hU (own_deadKept hU.own hW) hsub rfl rfl rfl rfl rfl
              (fun _ _ _ _ _ => rfl) (Nat.le_refl _)
  · refine hnoop ?_
    show StateT.run (ExceptT.run (if bd.foreign l then pure () else endCell l)) s = _
    rw [hfor]; rfl


theorem run_extractLinear_noLin' {v : Val} (s : State) (hv : NoLin v) :
    StateT.run (ExceptT.run (extractLinear v)) s = (.ok (v, []), s) :=
  run_extractLinear_noLin flatDepth deepFuel v s hv (by decide)

/-- `UnwindValue` of a whole local of the top frame of an unwinding keeps the state: the
value has no linear id (M9 step D part 2). -/
theorem unwindValue_U {env : Env} {bd : Body} {s : State} {g : Frame} (hgU : FrameU env s g)
    (ht : TopIs s g) (hown : OwnInv s) (l : LocalId) (act : UnwindAction) :
    StateT.run (ExceptT.run (execStmt env bd (.UnwindValue ⟨l, #[]⟩ act))) s = (.ok (), s) := by
  cases hcl : g.cells[l]? with
  | none =>
    simp only [execStmt, unwindPlace, run_bind, run_top s g ht, hcl]; rfl
  | some o =>
    cases o with
    | none => simp only [execStmt, unwindPlace, run_bind, run_top s g ht, hcl]; rfl
    | some a =>
      obtain ⟨v, hv, hnl⟩ := hgU.cells l a hcl
      simp only [execStmt, unwindPlace, run_bind, run_top s g ht, hcl, Option.join,
        Option.bind_some, id_eq]
      simp only [Array.forIn_toList.symm, List.forIn_nil, run_pure, run_get, hv,
        Option.bind_some, Val.get?, id_eq, run_bind,
        run_extractLinear_cell hown (isCell_top ht hcl) hv rfl (fun _ _ => rfl) hnl,
        run_store_cell s a v v hv, storeCell_same s a v hv]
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
    rfl rfl (by rw [size_endState]; exact Nat.le_refl _)⟩
  · refine own_change h.own (fun a ha => ?_) rfl rfl (size_endState _ _) (fun x hx => ?_)
    · rcases ha.virt h.nc h.below_tl with ⟨w, hw, l, hl⟩ | ⟨w, hw, l, hl⟩
      · exact hmc w hw l a hl
      · exact .inr ⟨w, park_of_hid (hid_of_task hw), l, hl⟩
    · have hne : ∀ y ∈ ownList s bd f,
          ¬ IsCell (virt { s with heap := (endState s (ownList s bd f)).heap } more) y := by
        intro y hy hy'
        rcases hy'.virt h.nc h.below_tl with ⟨w, hw, l, hl⟩ | ⟨w, hw, l, hl⟩
        · exact hLm y hy w hw l hl
        · obtain ⟨j, hj⟩ := mem_ownList hy
          exact (h.ot w hw l y hl).2 (.code f) (List.mem_append_left _ (List.mem_cons_self ..)) j
            ((cellOf_code f j y).mpr hj)
      rcases heap_endState_ch s _ x hx with hx' | ⟨a, ha, hb⟩
      · exact ⟨hne x hx', .inl (hL x hx')⟩
      · refine ⟨fun hx' => ?_, .inr ⟨a, hL a ha, hne a ha, hb⟩⟩
        rcases hx'.virt h.nc h.below_tl with ⟨w, hw, l, hl⟩ | ⟨w, hw, l, hl⟩
        · exact (h.own.out a x (hL a ha) hb).1 (hmc w hw l x hl)
        · exact (h.own.out a x (hL a ha) hb).1 (.inr ⟨w, park_of_hid (hid_of_task hw), l, hl⟩)
  · intro w hw
    rcases h.each w (List.mem_cons_of_mem _ hw) with ⟨f', rfl, hU⟩ | hm
    · refine .inl ⟨f', rfl, hU.body, hU.noRegion, hU.owned, fun l a ha => ?_, hU.distinct, hU.lent⟩
      show ∃ v, (endState s (ownList s bd f)).heap[a]? = some (some v) ∧ NoLinT flatDepth v
      rw [hsame _ hw l a ((cellOf_code f' l a).mpr ha)]
      exact hU.cells l a ha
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
  · exact (h.own.out a x (hL a ha) hb).1 (.inr ⟨w, park_of_hid (hid_of_task hw), l, hl⟩)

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

/-- The unwinding of a code frame with no pad, whose cells have values with no linear id
and that owns no closure cell: its own cells are dropped (as at a `Return`), and the
unwinding gets no value. -/
theorem run_unwindFrame_free (env : Env) (bd : Body) (s : State) (f : Frame) (more : List SFrame)
    (ab : List Val) (after : After) (pre : Bool) (kids : List Nat) (ws V : List SFrame)
    (hfr : s.frames = .unwind more ab after pre kids :: ws)
    (hb : env.prog.bodies[f.body]? = some bd) (hpad : NoPad bd f) (hfo : f.owned = [])
    (hown : OwnInv (virt s (.code f :: V))) (hnd : (ownList s bd f).Nodup)
    (hnl : ∀ a ∈ ownList s bd f, ∀ v, s.heap[a]? = some (some v) → NoLinT flatDepth v) :
    StateT.run (ExceptT.run (unwindFrame env (.code f))) s =
      (.ok (), { s with heap := (endState s (ownList s bd f)).heap }) := by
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
    rw [run_forIn_rest_acc _ _ _ (fun a t => dropState s.heap t a)
      (fun ys t => (∀ a ∈ ys, IsCell (virt s (.code f :: V)) a) ∧ ys.Nodup ∧
        DropRest (virt s (.code f :: V)) t ys ∧
        ∀ a ∈ ys, ∀ v, s.heap[a]? = some (some v) → NoLinT flatDepth v) ?_ ?_ s
      ⟨hc, hnd, fun a _ => ⟨rfl, fun _ _ => rfl⟩, hnl⟩]
    rotate_left
    · intro a ys t ⟨hsub, _, hr, hnl⟩
      obtain ⟨ht, hsame⟩ := hr a (List.mem_cons_self ..)
      simp only [run_bind, run_get]
      split
      · rename_i v hv
        have hnv : NoLinT flatDepth v := hnl a (List.mem_cons_self ..) v (ht ▸ hv)
        obtain ⟨hbt, hnd'⟩ := dropCell_free _ t a v hown (hsub a (List.mem_cons_self ..)) hv ht hsame
          hnv.notTask
        simp only [run_bind,
          run_extractLinear_cell hown (hsub a (List.mem_cons_self ..)) hv ht hsame hnv,
          run_dropVal_free v t _ hbt hnd', List.contains_nil, Bool.not_false, ↓reduceIte,
          run_free, List.append_nil]
        rfl
      · rename_i hv
        have hb0 := dropCell_none _ t a ht (fun v e => hv v e)
        simp only [List.contains_nil, Bool.not_false, ↓reduceIte, run_bind, run_free]
        have hd0 : dropAt s.heap a = [] := dropAt_nil hb0
        simp only [dropState, hd0, List.foldl_nil]
        rfl
    · intro a ys t ⟨hsub, hn, hr, hnl⟩
      exact ⟨fun b hb => hsub b (List.mem_cons_of_mem _ hb), (List.nodup_cons.mp hn).2,
        dropRest_step _ t a ys hown hsub hn hr, fun b hb => hnl b (List.mem_cons_of_mem _ hb)⟩
    simp only [run_abortFound_nil]
    have e1 : List.foldl (fun t a => dropState s.heap t a) s (ownList s bd f) =
        endState s (ownList s bd f) := rfl
    rw [e1]
    have hfr' : (endState s (ownList s bd f)).frames = .unwind more ab after pre kids :: ws := by
      rw [frames_endState]; exact hfr
    unfold addToUnwind
    simp only [run_bind, run_get, hfr', run_modify, List.nil_append, List.append_nil]
    rw [← hfr', ← endState_eq]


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

/-- A drop of a continuation that is not fresh keeps `NoFresh`. -/
theorem noFresh_drop {s : State} {k : Nat} {r : ContRec} (h : NoFresh s)
    (hk : s.conts[k]? = some r) :
    NoFresh { s with conts := s.conts.set! k { r with st := .dropped } } := by
  intro j r' hj
  simp only [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds] at hj
  split at hj
  · split at hj
    · cases hj
      obtain ⟨-, h2, h3⟩ := h k r hk
      refine ⟨?_, h2, h3⟩
      intro e; cases e
    · rename_i e _; subst e; exact absurd (lt_of_getElem? hk) ‹_›
  · exact h j r' hj

/-- The frames of an unwinding keep `FramesU` in a state with the same heap, where each
continuation stays, and no continuation is fresh. -/
theorem framesU_conts {env : Env} {s s' : State} {W : List SFrame} (h : FramesU env s W)
    (hh : s'.heap = s.heap) (hk : s'.kept = s.kept) (hcp : s'.capture = s.capture)
    (hl : s'.lins = s.lins) (hnf : NoFresh s')
    (hc : ∀ (j : Nat) (r : ContRec), s.conts[j]? = some r → ∃ r', s'.conts[j]? = some r')
    (ht : taskFrames s' = taskFrames s := by tasks_eq) : FramesU env s' W := by
  refine ⟨own_cells h.own hh hk hcp (fun a ha => Or.inl ?_) (by simp [hl]), h.disj, ?_, hnf,
    h.ot.virt (fun w hw l a ha => ⟨w, hw, l, ha⟩) (by rw [hnf.frames, h.nc]) ht
      (by rw [hh]; exact Nat.le_refl _)⟩
  · rcases ha with ⟨w, hw, l, hl⟩ | ⟨w, hw, l, hl⟩
    · exact .inl ⟨w, hw, l, hl⟩
    · exact .inr ⟨w, (park_virt_eq (by rw [hnf.frames, h.nc]) ht) ▸ hw, l, hl⟩
  · intro w hw
    rcases h.each w hw with ⟨f, rfl, hf⟩ | hm
    · refine .inl ⟨f, rfl, hf.body, hf.noRegion, hf.owned, fun l a ha => ?_, hf.distinct, hf.lent⟩
      rw [hh]; exact hf.cells l a ha
    · rcases hm with hm | ⟨k, r, rfl, hr⟩ | hm
      · exact .inr (.inl hm)
      · obtain ⟨r', hr'⟩ := hc k r hr
        exact .inr (.inr (.inl ⟨k, r', rfl, hr'⟩))
      · exact .inr (.inr (.inr hm))

/-- A frame of the first cut of an unwinding: a code frame or a mark. -/
def CodeOrHandle (s : State) (w : SFrame) : Prop := (∃ f, w = .code f) ∨ MarkU s w

theorem childrenIn_go_nil (n : Nat) (s : State) :
    StateT.run (ExceptT.run (childrenIn.go (n + 1) [])) s = (.ok [], s) := rfl

/-- Code frames and marks of continuations with no frames have no child task. -/
theorem run_childrenIn_nil (fs : List SFrame) (s : State) (hfs : ∀ w ∈ fs, CodeOrHandle s w)
    (hnf : NoFresh s) : StateT.run (ExceptT.run (childrenIn fs)) s = (.ok [], s) := by
  unfold childrenIn
  rw [show deepFuel = 99998 + 1 + 1 from rfl]
  unfold childrenIn.go
  simp only [run_bind]
  rw [run_forIn_rest_acc _ _ _ (fun _ t => t)
    (fun ys t => t = s ∧ ∀ w ∈ ys, CodeOrHandle s w) ?_ ?_ s ⟨rfl, hfs⟩]
  · have : ∀ (xs : List SFrame) (t : State), xs.foldl (fun s _ => s) t = t := by
      intro xs; induction xs with
      | nil => intro t; rfl
      | cons _ _ ih => intro t; exact ih t
    rw [this]; rfl
  · intro a ys t ⟨rfl, h⟩
    rcases h a (List.mem_cons_self ..) with ⟨f, rfl⟩ | ⟨i, c, o, rfl⟩ | ⟨k, r, rfl, hk⟩ |
      ⟨id, h', rfl⟩
    · rfl
    · rfl
    rotate_right
    · rfl
    · have hr := (hnf k r hk).2.1
      simp only [run_bind, run_get, hk, Option.map_some, hr, Option.getD_some, childrenIn_go_nil,
        List.append_nil]
      rfl
  · intro a ys t ⟨ht, h⟩
    exact ⟨ht, fun w hw => h w (List.mem_cons_of_mem _ hw)⟩


/-- A step of an unwinding with no value to abort and no child task: the first frame
leaves the unwinding, and it unwinds. -/
theorem run_unwindStep_frame (env : Env) (s : State) (w : SFrame) (more : List SFrame)
    (after : After) (pre : Bool) (rest : List SFrame)
    (hfr : s.frames = .unwind (w :: more) [] after pre [] :: rest)
    (hch : ∀ x ∈ (w :: more), CodeOrHandle s x) (hnf : NoFresh s) :
    StateT.run (ExceptT.run (unwindStep env)) s =
      StateT.run (ExceptT.run (unwindFrame env w))
        { s with frames := .unwind more [] after true [] :: rest } := by
  unfold unwindStep
  simp only [run_bind, run_get, hfr]
  cases pre
  · simp only [Bool.not_false, ↓reduceIte, run_bind, run_childrenIn_nil _ s hch hnf]
    rfl
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rfl


/-- A frame leaves the frames of an unwinding. -/
theorem framesU_tail {env : Env} {s : State} {w : SFrame}
    {more : List SFrame} (h : FramesU env s (w :: more)) : FramesU env s more := by
  have hd := h.disj
  rw [List.pairwise_cons] at hd
  refine ⟨own_subC h.own rfl rfl rfl (fun a ⟨w, hw, l, hl⟩ =>
      .inl ⟨w, List.mem_cons_of_mem _ hw, l, hl⟩)
      (hb := fun a ⟨w, hw, _⟩ => by rw [show belowU more = [] from h.below_tl] at hw; cases hw), hd.2,
    fun w hw => h.each w (List.mem_cons_of_mem _ hw), h.nf,
    h.ot.virt (fun w hw l a ha => ⟨w, List.mem_cons_of_mem _ hw, l, ha⟩) rfl rfl (Nat.le_refl _)⟩

/-- The top frame of an unwinding changes, with the same cells, body and environments. -/
theorem framesU_same {env : Env} {s s' : State} {g g' : Frame} {fs : List SFrame}
    (h : FramesU env s (.code g :: fs)) (hcl : g'.cells = g.cells) (hb : g'.body = g.body)
    (hv : g'.views = g.views) (hc : g'.copyEnvs = g.copyEnvs) (ho : g'.owned = g.owned)
    (hh : s'.heap = s.heap) (hk : s'.kept = s.kept) (hcp : s'.capture = s.capture)
    (hl : s'.lins = s.lins) (hct : s'.conts = s.conts)
    (ht : taskFrames s' = taskFrames s := by tasks_eq) (hle : g'.lent = g.lent := by lent_eq) :
    FramesU env s' (.code g' :: fs) := by
  have h' := framesU_congr h hh hk hcp hl hct ht
  refine framesU_shrink h' ?_ (fun l b hb' => hcl ▸ hb') hb hv hc ho rfl (fun _ _ _ _ _ => rfl)
    (Nat.le_refl _) rfl hle
  refine own_subC h'.own rfl rfl rfl (fun a ⟨w, hw, l, hl'⟩ => ?_)
  rcases List.mem_cons.mp hw with rfl | hw'
  · refine .inl ⟨.code g, List.mem_cons_self .., l, ?_⟩
    rw [cellOf_code] at hl' ⊢; rw [← hcl]; exact hl'
  · exact .inl ⟨w, List.mem_cons_of_mem _ hw', l, hl'⟩


/-- Frame `g` runs its cleanup chain at a cleanup block of its body. -/
def ChainAt (env : Env) (g : Frame) : Prop :=
  g.chain = true ∧ ∃ bd blk, env.prog.bodies[g.body]? = some bd ∧ bd.blocks[g.block]? = some blk ∧
    blk.cleanup = true ∧ g.stmt ≤ blk.stmts.size

/-- A step of an unwinding keeps the frames `rest` below it (M9 step D part 4): the values
of their cells and of the capture cells, the tables, the continuations up to `ContsSame`
and the next handler id. -/
def RestKeep (rest : List SFrame) (s s' : State) : Prop :=
  (∀ w ∈ rest, ∀ (l : LocalId) (a : Addr), w.cellOf l = some a → s'.heap[a]? = s.heap[a]?) ∧
  (∀ a, s.capture.getD a false = true → s'.heap[a]? = s.heap[a]?) ∧
  s'.kept = s.kept ∧ s'.capture = s.capture ∧ s'.lins = s.lins ∧ ContsSame s s' ∧
  s'.nextId = s.nextId ∧ s'.heap.size = s.heap.size ∧
  (∀ w ∈ taskFrames s, ∀ (l : LocalId) (a : Addr), w.cellOf l = some a → s'.heap[a]? = s.heap[a]?)

/-- The invariant of an unwinding (M9 step D parts 2 and 4): the stack is the unwinding
(frames `fs`) on the frames `rest`, or a frame in chain mode on it. The frames of the
unwinding and the frames below it have `FramesU` together. -/
def UnwInvR (env : Env) (after : After) (rest : List SFrame) (s : State) : Prop :=
  ∃ fs : List SFrame,
    (∃ pre, s.frames = .unwind fs [] after pre [] :: rest ∧ FramesU env s (fs ++ rest)) ∨
    (∃ g, s.frames = .code g :: .unwind fs [] after true [] :: rest ∧ ChainAt env g ∧
      FramesU env s (.code g :: (fs ++ rest)))

/-- The invariant of an unwinding of the whole stack of a task. -/
abbrev UnwInvA (env : Env) (after : After) (s : State) : Prop := UnwInvR env after [] s

/-- The unwinding has no frame left: the next step ends it. -/
def UnwEnd (s : State) : Prop := ∃ after pre, s.frames = [.unwind [] [] after pre []]

theorem FramesU.coh {env : Env} {s : State} {W : List SFrame} (h : FramesU env s W) :
    ∀ w ∈ W, CodeOrHandle s w := fun w hw => by
  rcases h.each w hw with ⟨f, rfl, _⟩ | hm
  · exact .inl ⟨f, rfl⟩
  · exact .inr hm

theorem still_hf (s : State) (H : Array (Option Val)) (F : List SFrame) :
    Still s { s with heap := H, frames := F } := ⟨rfl, rfl⟩

/-- A step of an unwinding with a frame (the first frame leaves it): no UB, and the
invariant of the unwinding holds after it. -/
theorem unw_stepA (env : Env) (s : State) (w : SFrame) (more rest : List SFrame) (after : After)
    (pre : Bool) (h : FramesU env s (w :: (more ++ rest)))
    (hfr : s.frames = .unwind (w :: more) [] after pre [] :: rest) :
    Safe (step env) s fun _ s' => UnwInvR env after rest s' ∧ StillD s s' ∧ MarkFrom s s' ∧ RestKeep rest s s' := by
  have e0 : StateT.run (ExceptT.run (step env)) s = StateT.run (ExceptT.run (unwindStep env)) s := by
    unfold step; simp only [run_bind, run_get, hfr]
  have hst : Safe (unwindFrame env w) { s with frames := .unwind more [] after true [] :: rest }
      (fun _ s' => UnwInvR env after rest s' ∧ StillD s s' ∧ MarkFrom s s' ∧ RestKeep rest s s') → Safe (step env) s (fun _ s' => UnwInvR env after rest s' ∧ StillD s s' ∧ MarkFrom s s' ∧ RestKeep rest s s') := by
    intro hs; unfold Safe at hs ⊢; rw [e0, run_unwindStep_frame env s w more after pre rest hfr
      (fun x hx => h.coh x (List.mem_append_left _ hx)) h.nf]; exact hs
  refine hst ?_
  have h1 : FramesU env { s with frames := .unwind more [] after true [] :: rest } (w :: (more ++ rest)) :=
    framesU_congr h rfl rfl rfl rfl rfl
  rcases h.each w (List.mem_cons_self ..) with ⟨f, rfl, hU⟩ | ⟨i, c, o, rfl⟩ | ⟨k, r, rfl, hk⟩ |
    ⟨id, h', rfl⟩
  rotate_right
  · -- A `with_timeout` mark: its timer goes (U5b).
    unfold Safe
    show (fun _ s' => UnwInvR env after rest s' ∧ StillD s s' ∧ MarkFrom s s' ∧ RestKeep rest s s') ()
      (tmDel { s with frames := .unwind more [] after true [] :: rest } id)
    refine ⟨⟨more, .inl ⟨true, rfl, framesU_congr (framesU_tail h1) rfl rfl rfl rfl rfl rfl⟩⟩,
      ⟨[id], [id], ?_, rfl⟩, markFrom_pop (pre := []) hfr rfl (by simp) rfl fun x hx => ?_,
      fun _ _ _ _ _ => rfl, fun _ _ => rfl, rfl, rfl, rfl,
      contsSame_of_eq rfl, rfl, rfl, fun _ _ _ _ _ => rfl⟩
    · rw [tmDel_eq]; rfl
    · by_cases e : x = id
      · subst e
        exact .inr ⟨h', mem_flatU.mpr (.inr ⟨_, [], after, pre, [],
          List.mem_append_left _ (by rw [hfr]; exact List.mem_cons_self ..), List.mem_cons_self ..⟩)⟩
      · exact .inl (List.mem_filter.mpr ⟨hx, by simp [e]⟩)
  · obtain ⟨bd, hbd, hL, -⟩ := hU.body
    have hfree : NoPad bd f → Safe (unwindFrame env (.code f))
        { s with frames := .unwind more [] after true [] :: rest }
        (fun _ s' => UnwInvR env after rest s' ∧ StillD s s' ∧ MarkFrom s s' ∧ RestKeep rest s s') := by
      intro hpad
      unfold Safe
      rw [run_unwindFrame_free env bd _ f more [] after true [] rest _ rfl hbd hpad hU.owned h1.own
        (ownList_nodup hU.distinct) ?_]
      · obtain ⟨k1, k2⟩ := keep_endState bd h1 hbd
        exact ⟨⟨more, .inl ⟨true, rfl, framesU_pop bd h1 hbd⟩⟩, (still_hf _ _ _).d,
          markFrom_pop (pre := []) hfr rfl (by simp) rfl fun x hx => .inl hx,
          fun w hw l a ha => k1 w (List.mem_append_right _ hw) l a ha, k2, rfl, rfl, rfl,
          contsSame_of_eq rfl, rfl, size_endState _ _, keep_endState_ot bd h1⟩
      · intro a ha v hv
        obtain ⟨j, hj⟩ := mem_ownList ha
        obtain ⟨v', hv', hn⟩ := hU.cells j a hj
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
            refine ⟨⟨more, .inr ⟨chainOf f p, rfl, ⟨rfl, bd, blk', hbd, hb', hc',
              Nat.zero_le _⟩, ?_⟩⟩, Still.d ⟨rfl, rfl⟩,
              markFrom_pop (pre := [_]) hfr rfl (by simp [noTm]) rfl (fun x hx => .inl hx),
              fun _ _ _ _ _ => rfl, fun _ _ => rfl, rfl,
              rfl, rfl, contsSame_of_eq rfl, rfl, rfl, fun _ _ _ _ _ => rfl⟩
            exact framesU_same h1 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        · exact hfree (.inr fun blk' hb h' => by rw [hbk] at hb; cases hb; exact absurd h' hge)
    · exact hfree (.inl hch)
  · unfold Safe
    show (fun _ s' => UnwInvR env after rest s' ∧ StillD s s' ∧ MarkFrom s s' ∧ RestKeep rest s s') ()
      { s with frames := .unwind more [] after true [] :: rest }
    exact ⟨⟨more, .inl ⟨true, rfl, framesU_tail h1⟩⟩, Still.d ⟨rfl, rfl⟩,
      markFrom_pop (pre := []) hfr rfl (by simp) rfl (fun x hx => .inl hx), fun _ _ _ _ _ => rfl,
      fun _ _ => rfl, rfl, rfl, rfl, contsSame_of_eq rfl, rfl, rfl, fun _ _ _ _ _ => rfl⟩
  · unfold Safe
    have hr := h.nf k r hk
    rw [run_unwindFrame_clause env { s with frames := .unwind more [] after true [] :: rest } k r hk
      hr.2.1 hr.1]
    refine ⟨⟨more, .inl ⟨true, rfl, ?_⟩⟩, Still.d ⟨rfl, rfl⟩,
      markFrom_pop (pre := []) hfr rfl (by simp)
        (by rw [(noFresh_drop h1.nf hk).frames, h.nf.frames]) (fun x hx => .inl hx),
      fun _ _ _ _ _ => rfl, fun _ _ => rfl,
      rfl, rfl, rfl, contsSame_dropCont (s := { s with frames := .unwind more [] after true [] :: rest })
        hk hr.1, rfl, rfl, fun _ _ _ _ _ => rfl⟩
    refine framesU_conts (framesU_tail h1) rfl rfl rfl rfl (noFresh_drop h1.nf hk) ?_
    intro j r' hj
    show ∃ r'', (s.conts.set! k { r with st := .dropped })[j]? = some r''
    simp only [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
    split
    · split
      · exact ⟨_, rfl⟩
      · rename_i e hn; subst e; exact absurd (lt_of_getElem? hj) hn
    · exact ⟨r', hj⟩


/-- A step of a frame in chain mode on an unwinding: no UB, and the invariant of the
unwinding holds after it. -/
theorem unw_stepB (env : Env) (s : State) (g : Frame) (fs rest : List SFrame) (after : After)
    (hfr : s.frames = .code g :: .unwind fs [] after true [] :: rest) (hC : ChainAt env g)
    (h : FramesU env s (.code g :: (fs ++ rest))) :
    Safe (step env) s fun _ s' => UnwInvR env after rest s' ∧ Still s s' ∧ MarkFrom s s' ∧ RestKeep rest s s' := by
  obtain ⟨hch, bd, blk, hbd, hblk, hcl, hle⟩ := hC
  have hgU : FrameU env s g := h.top
  have hL : LightBody bd := by
    obtain ⟨bd', hb', hl, -⟩ := hgU.body
    rw [hbd] at hb'; cases hb'; exact hl
  have hr : ∀ w ∈ SFrame.unwind fs [] after true [] :: rest, ∀ (l : LocalId) (a : Addr),
      w.cellOf l = some a → w ∈ fs ++ rest := by
    intro w hw l a ha
    rcases List.mem_cons.mp hw with rfl | hw
    · cases ha
    · exact List.mem_append_right _ hw
  have hbr : ∀ w ∈ belowU (SFrame.unwind fs [] after true [] :: rest), w ∈ fs ++ rest := by
    have e : belowU rest = [] := by
      have e0 := h.below_tl
      rw [belowU_append_eq] at e0
      exact List.append_eq_nil_iff.mp e0 |>.2
    intro w hw
    have hw' : w ∈ fs ++ belowU rest := hw
    rw [e, List.append_nil] at hw'
    exact List.mem_append_left _ hw'
  have ht : TopIs s g := ⟨_, hfr⟩
  unfold Safe
  rw [run_step_code env s g _ bd blk hfr hbd hblk]
  by_cases hk : g.stmt < blk.stmts.size
  · simp only [hk, ↓reduceDIte, run_bind, run_setTop s g _ ht]
    rw [withTop_eq hfr]
    have hls := hL.stmts g.block blk hblk hcl g.stmt hk
    have hU2 : FramesU env { s with frames := (SFrame.code { g with stmt := g.stmt + 1 } ::
        SFrame.unwind fs [] after true [] :: rest) } (.code { g with stmt := g.stmt + 1 } :: (fs ++ rest)) :=
      framesU_same h rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    generalize blk.stmts[g.stmt].kind = kd at hls
    cases kd with
    | Dead l =>
      obtain ⟨h', cs, hrun, -, -, hk1, hk2, hsz', hk3, hF⟩ := dead_U (l := l) (bd := bd) hU2 rfl hr hbr hbd
      rw [hrun]
      refine ⟨⟨fs, .inr ⟨_, rfl, ⟨hch, bd, blk, hbd, hblk, hcl, hk⟩,
        framesU_congr hF rfl rfl rfl rfl rfl⟩⟩, ⟨rfl, rfl⟩, markFrom_top hfr rfl rfl rfl,
        fun w hw l a ha => hk1 w (List.mem_append_right _ hw) l a ha, hk2, rfl, rfl, rfl,
        contsSame_of_eq rfl, rfl, hsz', hk3⟩
    | UnwindValue p act =>
      obtain ⟨l, proj⟩ := p
      have hp : proj = #[] := by simpa [lightStmt] using hls
      subst hp
      have hgU2 : FrameU env { s with frames := (SFrame.code { g with stmt := g.stmt + 1 } ::
          SFrame.unwind fs [] after true [] :: rest) } { g with stmt := g.stmt + 1 } := by
        exact hU2.top
      rw [unwindValue_U hgU2 ⟨_, rfl⟩ (own_real hU2 rfl hr hbr) l act]
      exact ⟨⟨fs, .inr ⟨_, rfl, ⟨hch, bd, blk, hbd, hblk, hcl, hk⟩, hU2⟩⟩, ⟨rfl, rfl⟩,
        markFrom_top hfr rfl rfl rfl, fun _ _ _ _ _ => rfl, fun _ _ => rfl, rfl, rfl, rfl, contsSame_of_eq rfl, rfl, rfl,
        fun _ _ _ _ _ => rfl⟩
    | _ => simp [lightStmt] at hls
  · simp only [hk, ↓reduceDIte]
    have hst : g.stmt = blk.stmts.size := by omega
    rcases hL.term g.block blk hblk hcl with hx | ⟨b', blk', hg, hb', hc'⟩
    · rw [hx]
      rw [run_unwindExit env bd s g fs [] after true [] rest hfr hbd hgU.owned (own_real h hfr hr hbr)
        (fun a ha => by obtain ⟨j, hj⟩ := mem_ownList ha; exact isCell_top ht hj)
        (ownList_nodup hgU.distinct) ?_]
      · refine ⟨⟨fs, .inl ⟨true, rfl, ?_⟩⟩, ?_⟩
        · refine framesU_congr (framesU_pop bd h hbd) rfl (kept_endState _ _) (capture_endState _ _)
            (lins_endState _ _) ?_
          show (endState s _).conts = s.conts
          rw [endState_eq]
        · obtain ⟨k1, k2⟩ := keep_endState bd h hbd
          show Still s { endState s (ownList s bd g) with frames := _ } ∧
            MarkFrom s { endState s (ownList s bd g) with frames := _ } ∧
            RestKeep rest s { endState s (ownList s bd g) with frames := _ }
          rw [endState_eq]
          exact ⟨⟨rfl, rfl⟩, markFrom_codes (pre := []) hfr rfl (by simp) rfl rfl, fun w hw l a ha => k1 w (List.mem_append_right _ hw) l a ha, k2,
            rfl, rfl, rfl, contsSame_of_eq rfl, rfl, size_endState _ _, keep_endState_ot bd h⟩
      · intro a ha v hv
        obtain ⟨j, hj⟩ := mem_ownList ha
        obtain ⟨v', hv', hn⟩ := hgU.cells j a hj
        rw [hv] at hv'; cases hv'; exact hn
    · rw [hg]
      rw [show StateT.run (ExceptT.run (execTerm env bd (.Goto b'))) s = _ from
        run_goto_chain env s g b' ht hgU.noRegion hch, withTop_eq hfr]
      refine ⟨⟨fs, .inr ⟨_, rfl, ⟨hch, bd, blk', hbd, hb', hc', Nat.zero_le _⟩, ?_⟩⟩,
        ⟨rfl, rfl⟩, markFrom_top hfr rfl rfl rfl, fun _ _ _ _ _ => rfl, fun _ _ => rfl, rfl, rfl, rfl,
        contsSame_of_eq rfl, rfl, rfl, fun _ _ _ _ _ => rfl⟩
      exact framesU_same h rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl


/-- A step of an unwinding that is not at its end: no UB, and the invariant of the
unwinding holds after it (M9 step D part 2). -/
theorem unw_step (env : Env) (after : After) (rest : List SFrame) (s : State)
    (h : UnwInvR env after rest s) (he : ∀ pre, s.frames ≠ .unwind [] [] after pre [] :: rest) :
    Safe (step env) s fun _ s' => UnwInvR env after rest s' ∧ StillD s s' ∧ MarkFrom s s' ∧ RestKeep rest s s' := by
  obtain ⟨fs, ⟨pre, hfr, hU⟩ | ⟨g, hfr, hC, hU⟩⟩ := h
  · cases fs with
    | nil => exact absurd hfr (he pre)
    | cons w more => exact unw_stepA env s w more rest after pre hU hfr
  · exact safe_mono _ s _ _ (unw_stepB env s g fs rest after hfr hC hU)
      fun _ _ h => ⟨h.1, h.2.1.d, h.2.2.1, h.2.2.2⟩

/-- A step of an unwinding keeps the cells of the other tasks. -/
theorem RestKeep.others {rest : List SFrame} {s s' : State} (h : RestKeep rest s s') :
    OthersKept s s' :=
  fun w hw l a ha => ⟨keeps_of_eq (h.2.2.2.2.2.2.2.2 w hw l a ha), by rw [h.2.2.1],
    linKeepAt_of_eq h.2.2.2.2.1⟩

/-- A step that keeps the frames `rest` keeps the background facts of the stacks of the
other tasks. -/
theorem RestKeep.bg {rest : List SFrame} {s s' : State} (h : RestKeep rest s s')
    (hst : StillD s s') : BgKeep s s' :=
  ⟨fun a ha => ⟨keeps_of_eq (h.2.1 a ha), by rw [h.2.2.2.1]; exact ha⟩,
    Nat.le_of_eq h.2.2.2.2.2.1.size.symm, Nat.le_of_eq h.2.2.2.2.2.2.1.symm,
    fun _ hj => hj.keep h.2.2.2.2.2.1, hst.scopesLe⟩

/-- In an unwinding the cells of the other tasks are addresses of the heap and no cells
of the frames of the stack. -/
theorem unwInvR_others {env : Env} {after : After} {rest : List SFrame} {s : State}
    (h : UnwInvR env after rest s) : Others s := by
  obtain ⟨fs, ⟨pre, hfr, hU⟩ | ⟨g, hfr, -, hU⟩⟩ := h
  · have := hU.ot.virt (s' := s) (W' := s.frames) (fun w hw l a ha => ?_) rfl rfl (Nat.le_refl _)
    · exact this
    rw [hfr] at hw
    rcases List.mem_cons.mp hw with rfl | hw
    · cases ha
    · exact ⟨w, List.mem_append_right _ hw, l, ha⟩
  · have := hU.ot.virt (s' := s) (W' := s.frames) (fun w hw l a ha => ?_) rfl rfl (Nat.le_refl _)
    · exact this
    rw [hfr] at hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact ⟨_, List.mem_cons_self .., l, ha⟩
    rcases List.mem_cons.mp hw with rfl | hw
    · cases ha
    · exact ⟨w, List.mem_cons_of_mem _ (List.mem_append_right _ hw), l, ha⟩

end Weft.Safety
