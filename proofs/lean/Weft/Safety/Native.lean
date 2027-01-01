/-
A call of the native function `Vec.new` (Track M, stage M6 part 4, step C).

A call of a function with no body runs in one step of the frame: `native` makes a
new buffer that holds an empty list, and `deliver` drops the old value of the
destination local and stores `.vec a0` in its cell. `store_new_inv` gives the frame
invariant after the store, and `run_callFn_new` the run of the call.
-/
import Weft.Safety.Entry
import Weft.Safety.Block
import Weft.Safety.Return
import Weft.Safety.VecMove

namespace Weft.Safety

open Weft.Sem Weft.IR

/-- A `Vec` with no elements owns only its buffer. -/
theorem tree_new (h : Array (Option Val)) (a0 : Addr) (e : VTy) (ha0 : h[a0]? = some (some (.list (some e) []))) :
    treeBufs h treeDepth (.vec a0 (some e)) = some [a0] := by
  simp [treeBufs, treeDepth, flatDepth, bufOf_eq.mpr ha0, treeBufsL]

/-- The store of a new empty `Vec` (buffer `a0`) to the cell of a `Vec` local `l`, after
the drop of its old value, keeps the frame invariant, and `l` has a value after it. -/
theorem store_new_inv {tys : Tys} {bd : Body} {s : State} {f : Frame} {c i : Cells}
    (h : FrameInv tys bd s f c i) (l : LocalId) (b : Addr) (hb : f.cells[l]? = some (some b))
    (e : VTy) (he : vecOf tys bd l = some e) (hsz : l < i.size)
    (hit : itrFree tys bd i l = true) (a0 : Addr)
    (ha0 : s.heap[a0]? = some (some (.list (some e) []))) (hna : ¬ IsCell s a0)
    (hnb : ∀ x, IsCell s x → a0 ∉ bufsAt s.heap x) (hk0 : s.kept.getD a0 false = false)
    (hc0 : s.capture.getD a0 false = false) :
    FrameInv tys bd (storeCell (dropBufs s.heap s b) b (.vec a0 (some e))) f c (i.run (setOps l)) :=
  store_vec_inv h l b hb e he hsz hit a0 [a0] (tree_new s.heap a0 e ha0) (by simp)
    (fun x hx y hy => by simp at hy; subst hy; exact hnb x hx)
    (fun y hy => by simp at hy; subst hy; exact ⟨hna, lt_of_getElem? ha0, hk0⟩)
    (fun y hy => by simp at hy; subst hy; exact hc0)
    (fun y hy _ xs hxs z hz => by simp at hy; subst hy; simp [ha0] at hxs; obtain ⟨-, rfl⟩ := hxs; cases hz)

theorem heap_foldl_free_congr (xs : List Addr) :
    ∀ (t t' : State), t.heap = t'.heap → (xs.foldl freeState t).heap = (xs.foldl freeState t').heap := by
  induction xs with
  | nil => intro t t' h; exact h
  | cons a xs ih =>
    intro t t' h
    simp only [List.foldl_cons]
    exact ih _ _ (by simp only [freeState, h])

/-- A value comes back to a frame that waits for it in a whole plain local whose cell
is a cell of `OwnInv`: the old value of the cell is dropped (its buffers are freed),
the value goes to the cell, and the frame goes on at the next block. -/
theorem deliver_dropN (env : Env) (s : State) (g : Frame) (rest : List SFrame) (v : Val)
    (l : LocalId) (b : Addr) (old : Val) (n : BlockId)
    (hfr : s.frames = .code g :: rest) (hch : g.chain = false)
    (hp : g.pending = some ⟨⟨l, #[]⟩, some n⟩) (hl : PlainLocal g l b)
    (ho : s.heap[b]? = some (some old)) (hown : OwnInv s) (hr : NoRegion env g.body)
    (hnt : ∀ t, old ≠ .task t) :
    Safe (deliver env v) s fun _ s' =>
      TopIs s' { g with pending := none, chain := false, block := n, stmt := 0 } ∧
      s'.heap = (storeCell (dropBufs s.heap s b) b v).heap ∧ s'.kept = s.kept ∧
      s'.capture = s.capture ∧ s'.frames.tail = rest ∧ s'.lins = s.lins ∧ CalmP s s' ∧
      (g.block < n → s'.flow = s.flow) := by
  let g1 : Frame := { g with pending := none, chain := false }
  have hs1 : TopIs (withTop s g1) g1 := topIs_withTop s g g1 ⟨rest, hfr⟩
  have hl1 : PlainLocal g1 l b := ⟨hl.copyEnv, hl.view, hl.cell⟩
  have ho1 : (withTop s g1).heap[b]? = some (some old) := by rw [heap_withTop]; exact ho
  have hown1 : OwnInv (withTop s g1) :=
    own_cells hown (heap_withTop' _ _) (kept_withTop' _ _) (capture_withTop' _ _) fun a ha =>
      Or.inl (isCell_same_top ⟨rest, hfr⟩ hs1 rfl (tail_withTop' _ _) ha)
  have hcb1 : IsCell (withTop s g1) b := isCell_top hs1 hl1.cell
  have hfr1 := freed_dropBufs (withTop s g1).heap (withTop s g1) b
  have ho2 : (dropBufs (withTop s g1).heap (withTop s g1) b).heap[b]? = some (some old) := by
    rw [hfr1.2.2 b]
    have : b ∉ bufsAt (withTop s g1).heap b := fun hm => (hown1.out b b hcb1 hm).1 hcb1
    simp [not_mem_dropAt this, ho1]
  have e : StateT.run (ExceptT.run (deliver env v)) s =
      StateT.run (ExceptT.run (goto env n))
        (storeCell (dropBufs (withTop s g1).heap (withTop s g1) b) b v) := by
    unfold deliver
    rw [deepFuel_succ]
    unfold deliver.go
    simp only [run_bind, run_get, hfr, hch, hp, Bool.false_eq_true, ↓reduceIte]
    rw [run_setTop s g g1 ⟨rest, hfr⟩]
    simp only [evalPlace, deepFuel_succ, run_evalPlace_local _ g1 l b 99999 hs1 hl1,
      run_load _ b old ho1, run_dropVal_cell _ b old hown1 hcb1 ho1 hnt, run_store_cell _ b old v ho2]
  have hs2 : TopIs (storeCell (dropBufs (withTop s g1).heap (withTop s g1) b) b v) g1 := by
    obtain ⟨fs, hfs⟩ := hs1
    exact ⟨fs, by show (dropBufs _ _ b).frames = _; rw [hfr1.1]; exact hfs⟩
  have h := goto_post env _ g1 n hs2 hr
  have hheap : (storeCell (dropBufs (withTop s g1).heap (withTop s g1) b) b v).heap =
      (storeCell (dropBufs s.heap s b) b v).heap := by
    simp only [storeCell, dropBufs, heap_withTop]
    rw [heap_foldl_free_congr _ (withTop s g1) s (heap_withTop _ _)]
  have hkept : (storeCell (dropBufs (withTop s g1).heap (withTop s g1) b) b v).kept = s.kept := by
    show (dropBufs _ _ b).kept = _
    rw [hfr1.1]; exact kept_withTop _ _
  have htl : (storeCell (dropBufs (withTop s g1).heap (withTop s g1) b) b v).frames.tail = rest := by
    show (dropBufs _ _ b).frames.tail = _
    rw [hfr1.1]; show (withTop s g1).frames.tail = rest
    rw [tail_withTop', hfr]; rfl
  have hcalm : Calm s (storeCell (dropBufs (withTop s g1).heap (withTop s g1) b) b v) := by
    have : Calm (withTop s g1) (storeCell (dropBufs (withTop s g1).heap (withTop s g1) b) b v) := by
      show Calm (withTop s g1) { (dropBufs _ _ b) with heap := _ }
      rw [hfr1.1]; exact calm_same rfl rfl
    exact this.trans (calm_withTop s g1)
  unfold Safe at h ⊢
  rw [e]
  split at h
  · rename_i heq
    rw [heq]
    obtain ⟨ht, hh, hk, hcp, htl', hli, hcm, hfw⟩ := h
    have hcap : (storeCell (dropBufs (withTop s g1).heap (withTop s g1) b) b v).capture =
        s.capture := by
      show (dropBufs _ _ b).capture = _
      rw [hfr1.1]; exact capture_withTop _ _
    have hlins : (storeCell (dropBufs (withTop s g1).heap (withTop s g1) b) b v).lins =
        s.lins := by
      show (dropBufs _ _ b).lins = _
      rw [hfr1.1]; exact lins_withTop _ _
    exact ⟨ht, by rw [hh, hheap], by rw [hk, hkept], by rw [hcp, hcap], by rw [htl', htl],
      by rw [hli, hlins], hcm.trans hcalm, fun hb => (hfw hb).trans hcalm.2.1⟩
  · rename_i heq; rw [heq]; exact h
  · rename_i heq; rw [heq]; split <;> simp_all

/-- `deliver_dropN` for any old value: the drop of an old task handle puts the task on
the list of dropped handles, which no fact here reads (step T3). -/
theorem deliver_drop (env : Env) (s : State) (g : Frame) (rest : List SFrame) (v : Val)
    (l : LocalId) (b : Addr) (old : Val) (n : BlockId)
    (hfr : s.frames = .code g :: rest) (hch : g.chain = false)
    (hp : g.pending = some ⟨⟨l, #[]⟩, some n⟩) (hl : PlainLocal g l b)
    (ho : s.heap[b]? = some (some old)) (hown : OwnInv s) (hr : NoRegion env g.body) :
    Safe (deliver env v) s fun _ s' =>
      TopIs s' { g with pending := none, chain := false, block := n, stmt := 0 } ∧
      s'.heap = (storeCell (dropBufs s.heap s b) b v).heap ∧ s'.kept = s.kept ∧
      s'.capture = s.capture ∧ s'.frames.tail = rest ∧ s'.lins = s.lins ∧ CalmP s s' := by
  by_cases hnt : ∀ t, old ≠ .task t
  · exact safe_mono _ _ _ _ (deliver_dropN env s g rest v l b old n hfr hch hp hl ho hown hr hnt)
      fun _ _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1⟩
  obtain ⟨t, ht⟩ := Classical.not_forall.mp hnt
  have ht' : old = .task t := Classical.not_not.mp ht
  subst ht'
  let g1 : Frame := { g with pending := none, chain := false }
  have hs1 : TopIs (withTop s g1) g1 := topIs_withTop s g g1 ⟨rest, hfr⟩
  have hl1 : PlainLocal g1 l b := ⟨hl.copyEnv, hl.view, hl.cell⟩
  have ho1 : (withTop s g1).heap[b]? = some (some (.task t)) := by rw [heap_withTop]; exact ho
  let W : State := { withTop s g1 with droppedTasks := t :: (withTop s g1).droppedTasks }
  have hsW : TopIs W g1 := hs1
  have hoW : W.heap[b]? = some (some (.task t)) := ho1
  have e : StateT.run (ExceptT.run (deliver env v)) s =
      StateT.run (ExceptT.run (goto env n)) (storeCell W b v) := by
    unfold deliver
    rw [deepFuel_succ]
    unfold deliver.go
    simp only [run_bind, run_get, hfr, hch, hp, Bool.false_eq_true, ↓reduceIte]
    rw [run_setTop s g g1 ⟨rest, hfr⟩]
    simp only [evalPlace, deepFuel_succ, run_evalPlace_local _ g1 l b 99999 hs1 hl1,
      run_load _ b _ ho1, run_dropVal_task]
    erw [run_store_cell W b _ v hoW]
  have hs2 : TopIs (storeCell W b v) g1 := hsW
  have h := goto_post env _ g1 n hs2 hr
  have hB : bufsAt s.heap b = [] := bufsAt_task ho
  have hdrop : (dropBufs s.heap s b).heap = s.heap := by simp [dropBufs, dropAt_nil hB]
  have hcalm : Calm s (storeCell W b v) := by
    have : Calm (withTop s g1) (storeCell W b v) := calm_same rfl rfl
    exact this.trans (calm_withTop s g1)
  unfold Safe at h ⊢
  rw [e]
  split at h
  · rename_i heq
    rw [heq]
    obtain ⟨ht, hh, hk, hcp, htl', hli, hcm, -⟩ := h
    refine ⟨ht, ?_, ?_, ?_, ?_, ?_, hcm.trans hcalm⟩
    · rw [hh]; show (withTop s g1).heap.set! b (some v) = (storeCell (dropBufs s.heap s b) b v).heap
      simp only [storeCell, hdrop, heap_withTop]
    · rw [hk]; exact kept_withTop _ _
    · rw [hcp]; exact capture_withTop _ _
    · rw [htl']; show (withTop s g1).frames.tail = rest
      rw [tail_withTop', hfr]; rfl
    · rw [hli]; exact lins_withTop _ _
  · rename_i heq; rw [heq]; exact h
  · rename_i heq; rw [heq]; split <;> simp_all

/-- At a code frame, `deliver` does not use its fuel. -/
theorem deliver_go_code (env : Env) (s : State) (g : Frame) (rest : List SFrame) (v : Val)
    (hfr : s.frames = .code g :: rest) (m k : Nat) :
    StateT.run (ExceptT.run (deliver.go (m + 1) env v)) s =
      StateT.run (ExceptT.run (deliver.go (k + 1) env v)) s := by
  unfold deliver.go
  simp only [run_bind, run_get, hfr]

/-- `deliver` pops a `handle` mark (M9): it gives the value to the frame below. -/
theorem deliver_handle (env : Env) (s : State) (i : Nat) (c : List Clause) (o : HEnv) (g : Frame)
    (rest : List SFrame) (v : Val) (hfr : s.frames = .handle i c o :: .code g :: rest) :
    StateT.run (ExceptT.run (deliver env v)) s =
      StateT.run (ExceptT.run (deliver env v)) { s with frames := .code g :: rest } := by
  unfold deliver
  rw [deepFuel_succ]
  conv => lhs; unfold deliver.go
  simp only [run_bind, run_get, hfr]
  rw [run_pop _ _ _ hfr]
  exact deliver_go_code env _ g rest v rfl 99998 99999

/-- A value that comes to a `scope` mark goes to the frame below it (M10 part 2). -/
theorem deliver_scope (env : Env) (s : State) (sid : Nat) (g : Frame)
    (rest : List SFrame) (v : Val) (hfr : s.frames = .scope sid :: .code g :: rest) :
    StateT.run (ExceptT.run (deliver env v)) s =
      StateT.run (ExceptT.run (deliver env v)) { s with frames := .code g :: rest } := by
  unfold deliver
  rw [deepFuel_succ]
  conv => lhs; unfold deliver.go
  simp only [run_bind, run_get, hfr]
  rw [run_pop _ _ _ hfr]
  exact deliver_go_code env _ g rest v rfl 99998 99999

/-- Record `r` holds no frames, or its template has the facts `P` (stage MM). -/
def TemplO (r : ContRec) (P : List SFrame → Prop) : Prop := r.frames = [] ∨ P r.frames

/-- Continuation `k` of `s` has resumed or is dropped (M9): the end of its clause drops
it, and its template if it has one (stage MM). The template has the facts `P`: the
chain of the clause frame says what they are (`TemplFor`). -/
def ClauseDone (s : State) (k : Nat) (P : List SFrame → Prop) : Prop :=
  ∃ r : ContRec, s.conts[k]? = some r ∧ r.st ≠ .fresh ∧ TemplO r P

/-- Continuation `k` of `s` is fresh (stage N): the clause mark of a fresh record can be
in the frames of another fresh record. -/
def FreshK (s : State) (k : Nat) : Prop :=
  ∃ r : ContRec, s.conts[k]? = some r ∧ r.st = .fresh ∧ r.owner = s.cur

/-- `FreshK` holds in a state with the same continuations up to `ContsSame`. -/
theorem FreshK.keep {s s' : State} {k : Nat} (hd : FreshK s k) (hc : ContsSame s s') :
    FreshK s' k := by
  obtain ⟨r, hr, hst, ho⟩ := hd
  obtain ⟨r', hr', -, -, hs', ho'⟩ := hc.2.1 k r hr
  refine ⟨r', hr', ?_, by rw [ho', ho, hc.2.2.2]⟩
  rcases hs' with e | ⟨hne, -⟩
  · rw [e, hst]
  · exact absurd hst hne

/-- The continuations of `s` stay in `s'` up to `ContSame`, and `s'` can have more (a
`perform` pushes a record, stage N). -/
def ContsGrow (s s' : State) : Prop :=
  s.conts.size ≤ s'.conts.size ∧
    (∀ (k : Nat) (r : ContRec), s.conts[k]? = some r → ∃ r', s'.conts[k]? = some r' ∧ ContSame r r') ∧
    s'.cur = s.cur

theorem ContsSame.grow {s s' : State} (h : ContsSame s s') : ContsGrow s s' :=
  ⟨Nat.le_of_eq h.1.symm, h.2.1, h.2.2.2⟩

theorem ContsGrow.kmine {s s' : State} (h : ContsGrow s s') : KMineUp s s' := by
  intro k hk hm r' hr' hst
  obtain ⟨r, hr, hs⟩ := h.2.1 k s.conts[k] (Array.getElem?_eq_getElem hk)
  rw [hr'] at hr; cases hr
  rw [hs.2.2.2, h.2.2]
  exact hm _ (Array.getElem?_eq_getElem hk) (hs.fresh_back hst)

theorem ContsGrow.kmineA {s s' : State} (h : ContsGrow s s')
    (hn : ∀ k r, s.conts.size ≤ k → s'.conts[k]? = some r → r.st = .fresh → r.owner = s.cur)
    (hnS : ∀ k r, s.conts.size ≤ k → s'.conts[k]? = some r → r.st ≠ .fresh → Settled r) :
    KMineAll s s' := by
  refine ⟨?_, fun k r hr hst _ => ?_, fun hN k r' hr' hst' => ?_⟩
  rotate_left
  · obtain ⟨r', hr', hs⟩ := h.2.1 k r hr
    rw [hr', hs.eq_fresh hst]
  · by_cases hk : k < s.conts.size
    · obtain ⟨r, hr, hs⟩ := h.2.1 k s.conts[k] (Array.getElem?_eq_getElem hk)
      rw [hr'] at hr; cases hr
      have hsr : s.conts[k].st ≠ .fresh := fun e => hst' (by rw [hs.eq_fresh e]; exact e)
      exact (hN k _ (Array.getElem?_eq_getElem hk) hsr).of_same hs
    · exact hnS k r' (Nat.not_lt.mp hk) hr' hst'
  intro t k hm0 hn0 r' hr' hst
  by_cases hk : k < s.conts.size
  · have hm := hm0 hk
    obtain ⟨r, hr, hs⟩ := h.2.1 k s.conts[k] (Array.getElem?_eq_getElem hk)
    rw [hr'] at hr; cases hr
    rw [hs.2.2.2]
    exact hm _ (Array.getElem?_eq_getElem hk) (hs.fresh_back hst)
  · have hle := Nat.not_lt.mp hk
    rw [hn k r' hle hr' hst, hn0 hle]

/-- `FreshK` holds in a state with more continuations (`ContsGrow`). -/
theorem FreshK.keepG {s s' : State} {k : Nat} (hd : FreshK s k) (hc : ContsGrow s s') :
    FreshK s' k := by
  obtain ⟨r, hr, hst, ho⟩ := hd
  obtain ⟨r', hr', -, -, hs', ho'⟩ := hc.2.1 k r hr
  refine ⟨r', hr', ?_, by rw [ho', ho, hc.2.2]⟩
  rcases hs' with e | ⟨hne, -⟩
  · rw [e, hst]
  · exact absurd hst hne

/-- The records of `s` that are not fresh, and the records `ids`, stay in `s'` up to
`ContSame` (stage N: a `resume` of another fresh record changes only that record). -/
def ContsGrowOn (s s' : State) (ids : List Nat) : Prop :=
  s.conts.size ≤ s'.conts.size ∧
    (∀ (k : Nat) (r : ContRec), s.conts[k]? = some r → (r.st ≠ .fresh ∨ k ∈ ids) →
      ∃ r', s'.conts[k]? = some r' ∧ ContSame r r') ∧
    s'.cur = s.cur

theorem ContsGrow.on {s s' : State} (h : ContsGrow s s') (ids : List Nat) : ContsGrowOn s s' ids :=
  ⟨h.1, fun k r hr _ => h.2.1 k r hr, h.2.2⟩

theorem ContsGrowOn.mono {s s' : State} {ids ids' : List Nat} (h : ContsGrowOn s s' ids)
    (hs : ∀ x ∈ ids', x ∈ ids) : ContsGrowOn s s' ids' :=
  ⟨h.1, fun k r hr hk => h.2.1 k r hr (hk.imp id (hs k)), h.2.2⟩

/-- `FreshK` of a record of `ids` holds in a state with `ContsGrowOn`. -/
theorem FreshK.keepOn {s s' : State} {k : Nat} {ids : List Nat} (hd : FreshK s k) (hk : k ∈ ids)
    (hc : ContsGrowOn s s' ids) : FreshK s' k := by
  obtain ⟨r, hr, hst, ho⟩ := hd
  obtain ⟨r', hr', -, -, hs', ho'⟩ := hc.2.1 k r hr (.inr hk)
  refine ⟨r', hr', ?_, by rw [ho', ho, hc.2.2]⟩
  rcases hs' with e | ⟨hne, -⟩
  · rw [e, hst]
  · exact absurd hst hne

/-- A fresh record is not `ClauseDone`. -/
theorem FreshK.not_done {s : State} {k : Nat} {h : List SFrame → Prop} (hf : FreshK s k)
    (hd : ClauseDone s k h) : False := by
  obtain ⟨r, hr, hst, -⟩ := hf
  obtain ⟨r', hr', hst', -⟩ := hd
  rw [hr] at hr'; cases hr'
  exact hst' hst

/-- `ClauseDone`, and the continuation holds no frame: the end of its clause only drops
it. -/
def ClauseNil (s : State) (k : Nat) : Prop :=
  ∃ r : ContRec, s.conts[k]? = some r ∧ r.st ≠ .fresh ∧ r.frames = []

/-- `ClauseDone` holds in a state with the same continuations up to `ContsSame`. -/
theorem ClauseDone.keep {s s' : State} {k : Nat} {h : List SFrame → Prop} (hd : ClauseDone s k h)
    (hc : ContsSame s s') : ClauseDone s' k h := by
  obtain ⟨r, hr, hst, ho⟩ := hd
  obtain ⟨r', hr', ef, -, hs'⟩ := hc.2.1 k r hr
  refine ⟨r', hr', ?_, by unfold TemplO; rw [ef]; exact ho⟩
  rcases hs' with e | ⟨-, e⟩ <;> rw [e]
  · exact hst
  · intro h; cases h

/-- `ClauseDone` holds in a state with more continuations (`ContsGrow`). -/
theorem ClauseDone.keepG {s s' : State} {k : Nat} {h : List SFrame → Prop}
    (hd : ClauseDone s k h) (hc : ContsGrow s s') : ClauseDone s' k h := by
  obtain ⟨r, hr, hst, ho⟩ := hd
  obtain ⟨r', hr', ef, -, hs'⟩ := hc.2.1 k r hr
  refine ⟨r', hr', ?_, by unfold TemplO; rw [ef]; exact ho⟩
  rcases hs' with e | ⟨-, e⟩ <;> rw [e]
  · exact hst
  · intro h; cases h

/-- `ClauseDone` holds in a state with `ContsGrowOn`: the record is not fresh. -/
theorem ClauseDone.keepOn {s s' : State} {k : Nat} {h : List SFrame → Prop} {ids : List Nat}
    (hd : ClauseDone s k h) (hc : ContsGrowOn s s' ids) : ClauseDone s' k h := by
  obtain ⟨r, hr, hst, ho⟩ := hd
  obtain ⟨r', hr', ef, -, hs'⟩ := hc.2.1 k r hr (.inl hst)
  refine ⟨r', hr', ?_, by unfold TemplO; rw [ef]; exact ho⟩
  rcases hs' with e | ⟨-, e⟩ <;> rw [e]
  · exact hst
  · intro h; cases h

/-- `ClauseDone` holds in a state with the same continuations up to `ContsSameD`. -/
theorem ClauseDone.keepD {s s' : State} {k : Nat} {h : List SFrame → Prop} (hd : ClauseDone s k h)
    (hc : ContsSameD s s') : ClauseDone s' k h := by
  obtain ⟨r, hr, hst, ho⟩ := hd
  obtain ⟨r', hr', hs'⟩ := hc.2.1 k r hr
  rcases hs' with ⟨ef, -, hs'⟩ | ⟨-, hd, -, hf⟩
  · refine ⟨r', hr', ?_, by unfold TemplO; rw [ef]; exact ho⟩
    rcases hs' with e | ⟨-, e⟩ <;> rw [e]
    · exact hst
    · intro h; cases h
  · exact ⟨r', hr', by rw [hd]; exact (fun h => by cases h), .inl hf⟩

/-- The state after the end of the clause of continuation `k` (M9): the continuation
is dropped. -/
def dropCont (s : State) (k : Nat) (r : ContRec) : State :=
  { s with conts := s.conts.set! k { r with st := .dropped } }

/-- The end of a clause keeps the continuations up to `ContsSame`. -/
theorem contsSame_dropCont {s : State} {k : Nat} {r : ContRec} (hr : s.conts[k]? = some r)
    (hst : r.st ≠ .fresh) : ContsSame s (dropCont s k r) := by
  refine ⟨by simp [dropCont], fun j q hq => ?_, taskFrames_conts_set hr (by
    unfold templFr; cases e : r.st with
    | fresh => exact absurd e hst
    | _ => rfl) (freshFrO_of_not hst (by simp)), rfl⟩
  by_cases e : j = k
  · subst e
    rw [hr] at hq; cases hq
    refine ⟨{ r with st := .dropped }, ?_, rfl, rfl, .inr ⟨hst, rfl⟩, rfl⟩
    simp only [dropCont, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_self_of_lt
      (lt_of_getElem? hr)]
  · refine ⟨q, ?_, contSame_refl q⟩
    simp only [dropCont, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_ne (Ne.symm e)]
    exact hq

/-- The end of a clause is `Calm`. -/
theorem calm_dropCont {s : State} {k : Nat} {r : ContRec} (hr : s.conts[k]? = some r)
    (hst : r.st ≠ .fresh) : Calm s (dropCont s k r) :=
  ⟨rfl, rfl, contsSame_dropCont hr hst, Nat.le_refl _⟩

/-- `deliver` at a clause mark of a continuation that has resumed (M9): the mark goes,
the continuation is dropped, and the value goes to the frame below. -/
theorem deliver_clause (env : Env) (s : State) (k : Nat) (r : ContRec) (g : Frame)
    (rest : List SFrame) (v : Val) (hfr : s.frames = .clause k :: .code g :: rest)
    (hr : s.conts[k]? = some r) (hst : r.st ≠ .fresh) (hrf : r.frames = []) :
    StateT.run (ExceptT.run (deliver env v)) s =
      StateT.run (ExceptT.run (deliver env v))
        (dropCont { s with frames := .code g :: rest } k r) := by
  unfold deliver
  rw [deepFuel_succ]
  conv => lhs; unfold deliver.go
  simp only [run_bind, run_get, hfr]
  rw [run_pop _ _ _ hfr]
  have hr1 : ({ s with frames := .code g :: rest } : State).conts[k]? = some r := hr
  have hsame : ({ r with frames := [] } : ContRec) = r := by
    cases r; simp only at hrf; subst hrf; rfl
  unfold takeFrames dropNow endCont dropFrames
  simp only [run_bind, run_get, hr1, run_modify, run_pure, hsame]
  have hk : k < s.conts.size := lt_of_getElem? hr
  have hrk : s.conts[k] = r := by
    rw [Array.getElem?_eq_getElem hk] at hr; exact Option.some.inj hr
  have hset : s.conts.set! k r = s.conts := by
    simp only [Array.set!_eq_setIfInBounds, Array.setIfInBounds, hk, ↓reduceDIte, ← hrk,
      Array.set_getElem_self]
  have hst' : (r.st == ContSt.fresh) = false := by
    cases h : r.st
    · exact absurd h hst
    all_goals rfl
  simp only [hset, hr, hst', Bool.false_eq_true, ↓reduceIte, run_pure, run_bind, run_get, run_modify]
  have hdf : ∀ t : State, StateT.run (ExceptT.run (dropFrames.go deepFuel env r.frames)) t =
      (.ok (), t) := by
    intro t; rw [hrf, deepFuel_succ]; rfl
  rw [hdf]
  exact deliver_go_code env _ g rest v rfl 99998 99999

/-- The write of the `simWorker` that a task record has already does not change the
records. -/
theorem modify_simWorker' (ts : Array Weft.Sem.Task) (c : Nat) (t : Weft.Sem.Task)
    (ht : ts[c]? = some t) :
    ts.modify c (fun x => { x with simWorker := t.simWorker }) = ts := by
  apply Array.ext_getElem?
  intro k
  rw [Array.getElem?_modify]
  by_cases e : c = k
  · subst e
    rw [ht]
    simp only [↓reduceIte, Option.map_some]
  · simp [e]

/-- A value that comes to a `sim` mark goes to the frame below it (stage S). The task
gets back its simulated worker `o`, which it has already. -/
theorem deliver_sim (env : Env) (s : State) (si o : Nat) (g : Frame)
    (rest : List SFrame) (v : Val) (hfr : s.frames = .sim si o :: .code g :: rest)
    (t : Weft.Sem.Task) (ht : s.tasks[s.cur]? = some t) (hsw : t.simWorker = o) :
    StateT.run (ExceptT.run (deliver env v)) s =
      StateT.run (ExceptT.run (deliver env v)) { s with frames := .code g :: rest } := by
  unfold deliver
  rw [deepFuel_succ]
  conv => lhs; unfold deliver.go
  simp only [run_bind, run_get, hfr]
  rw [run_pop _ _ _ hfr]
  unfold setTask
  simp only [run_modify]
  subst hsw
  rw [modify_simWorker' s.tasks s.cur t ht]
  exact deliver_go_code env _ g rest v rfl 99998 99999

/-- The frames between a frame that returns and the frame that waits for it (M9):
none, one `handle` mark, the clause mark of a continuation that has resumed, a `scope`
mark, a timeout mark (U5a), or a `sim` mark of worker 0 of a task with worker 0
(stage S). -/
def MarkList (s : State) (ms : List SFrame) : Prop :=
  ms = [] ∨ (∃ i c o, ms = [.handle i c o]) ∨ (∃ k, ms = [.clause k] ∧ ClauseNil s k) ∨
    (∃ sid, ms = [.scope sid]) ∨ (∃ id h, ms = [.timeout id h]) ∨
    ∃ si, ms = [.sim si 0] ∧ ∃ t : Weft.Sem.Task, s.tasks[s.cur]? = some t ∧ t.simWorker = 0

/-- The change of the timers when a value goes through the marks `ms` (U5a). -/
def tmDelM : List SFrame → State → State
  | [.timeout id _], s => tmDel s id
  | _, s => s

theorem calm_tmDelM {s s' : State} (ms : List SFrame) (h : Calm s s') :
    Calm (tmDelM ms s) (tmDelM ms s') := by
  unfold tmDelM
  split
  · have hv := h.1
    simp only [schedView, Prod.mk.injEq] at hv
    refine ⟨?_, h.2.1, ?_, h.2.2.2⟩
    · simp only [schedView, tmDel, hv]
    · exact ⟨h.2.2.1.1, h.2.2.1.2.1, h.2.2.1.2.2⟩
  · exact h

theorem tmDelM_conts (ms : List SFrame) (s : State) : ContsSame s (tmDelM ms s) := by
  unfold tmDelM
  split <;> exact contsSame_of_eq rfl rfl

theorem tmDelM_scopes (ms : List SFrame) (s : State) : ScopesKeep s (tmDelM ms s) := by
  unfold tmDelM
  split <;> exact ScopesKeep.refl s

theorem tmDelM_nextId (ms : List SFrame) (s : State) : (tmDelM ms s).nextId = s.nextId := by
  unfold tmDelM
  split <;> rfl

theorem tmDelM_sims (ms : List SFrame) (s : State) : (tmDelM ms s).sims = s.sims := by
  unfold tmDelM
  split <;> rfl

theorem tmDelM_forkHeld (ms : List SFrame) (s : State) (b : Addr) :
    ForkHeld (tmDelM ms s) b ↔ ForkHeld s b := by
  unfold tmDelM
  split <;> rfl

/-- `tmDelM` takes ids from `expired` and adds none. -/
theorem tmDelM_expired (ms : List SFrame) (s : State) :
    ∀ z ∈ (tmDelM ms s).expired, z ∈ s.expired := by
  unfold tmDelM
  split
  · intro z hz
    simp only [tmDel, List.mem_filter] at hz
    exact hz.1
  · exact fun _ h => h

/-- A value that comes to a timeout mark goes to the frame below it, and the timer of
the mark goes (U5a). -/
theorem deliver_timeout (env : Env) (s : State) (id : Nat) (h : HEnv) (g : Frame)
    (rest : List SFrame) (v : Val) (hfr : s.frames = .timeout id h :: .code g :: rest) :
    StateT.run (ExceptT.run (deliver env v)) s =
      StateT.run (ExceptT.run (deliver env v)) (tmDel { s with frames := .code g :: rest } id) := by
  unfold deliver
  rw [deepFuel_succ]
  conv => lhs; unfold deliver.go
  simp only [run_bind, run_get, hfr]
  rw [run_pop _ _ _ hfr]
  simp only [removeTimeout, run_modify]
  exact deliver_go_code env _ g rest v rfl 99998 99999

/-- `Return` of a frame whose result cell holds `v`, to a caller frame that waits in
a whole plain local of `OwnInv`: the callee's own cells are dropped, the old value of
the caller's cell is dropped, the result goes to the cell, and the caller goes on at
its next block (M6 part 4). -/
theorem return_drop (env : Env) (bd : Body) (s : State) (f g : Frame)
    (rest : List SFrame) (a : Addr) (v : Val) (l : LocalId) (b : Addr) (old : Val)
    (n : BlockId) (ms : List SFrame) (hms : MarkList s ms)
    (hfr : s.frames = .code f :: (ms ++ .code g :: rest)) (hb : env.prog.bodies[f.body]? = some bd)
    (hret : f.cells[bd.ret]? = some (some a)) (hv : s.heap[a]? = some (some v))
    (hown : OwnInv (storeCell s a .moved))
    (hcl : ∀ x ∈ ownList (storeCell s a .moved) bd f, IsCell (storeCell s a .moved) x)
    (hnd : (ownList (storeCell s a .moved) bd f).Nodup)
    (hnt : NoTaskIn (storeCell s a .moved) (ownList (storeCell s a .moved) bd f))
    (hch : g.chain = false) (hp : g.pending = some ⟨⟨l, #[]⟩, some n⟩)
    (hl : PlainLocal g l b)
    (ho2 : (popState (storeCell s a .moved) bd f (.code g :: rest)).heap[b]? = some (some old))
    (hownP : OwnInv (popState (storeCell s a .moved) bd f (.code g :: rest)))
    (hr : NoRegion env g.body) :
    Safe (execTerm env bd .Return) s fun _ s' =>
      TopIs s' { g with pending := none, chain := false, block := n, stmt := 0 } ∧
      s'.heap = (storeCell (dropBufs (popState (storeCell s a .moved) bd f (.code g :: rest)).heap
        (popState (storeCell s a .moved) bd f (.code g :: rest)) b) b v).heap ∧
      s'.kept = s.kept ∧ s'.capture = s.capture ∧ s'.frames.tail = rest ∧ s'.lins = s.lins ∧
      CalmP (tmDelM ms s) s' := by
  let s1 := storeCell s a .moved
  let s2 := popState s1 bd f (.code g :: rest)
  have e0 : StateT.run (ExceptT.run (execTerm env bd .Return)) s =
      StateT.run (ExceptT.run (deliver env v)) { s2 with frames := ms ++ .code g :: rest } := by
    show StateT.run (ExceptT.run (top >>= fun f => match f.cells[bd.ret]? with
      | some (some a) => load ⟨a, []⟩ >>= fun v => store ⟨a, []⟩ .moved >>= fun _ =>
          endFrame env f >>= fun _ => pop >>= fun _ => deliver env v
      | _ => ub "the result has no cell")) s = _
    simp only [run_bind, run_top s f ⟨_, hfr⟩, hret, run_load s a v hv, run_store_cell s a v _ hv,
      run_endFrame env _ f bd hb hown hcl hnd hnt]
    rw [run_pop _ (.code f) (ms ++ .code g :: rest) (by rw [frames_endState]; exact hfr)]
    rfl
  -- The marks go: the state `S` at the frame that waits.
  obtain ⟨S, eS, hSc, hSh, hSk, hScp, hSl, hSf⟩ : ∃ S : State,
      StateT.run (ExceptT.run (deliver env v)) { s2 with frames := ms ++ .code g :: rest } =
        StateT.run (ExceptT.run (deliver env v)) S ∧ Calm (tmDelM ms s2) S ∧ S.heap = s2.heap ∧
      S.kept = s2.kept ∧ S.capture = s2.capture ∧ S.lins = s2.lins ∧ S.frames = .code g :: rest := by
    rcases hms with rfl | ⟨i, c, o, rfl⟩ | ⟨k, rfl, r, hr, hst, hrf⟩ | ⟨sid, rfl⟩ | ⟨id, h, rfl⟩ |
      ⟨si, rfl, t, ht, hsw⟩
    rotate_right
    · have ht2 : s2.tasks[s2.cur]? = some t := by
        show (endState s1 _).tasks[(endState s1 _).cur]? = _
        rw [endState_eq]; exact ht
      exact ⟨s2, deliver_sim env _ si 0 g rest v rfl t ht2 hsw, calm_same rfl rfl, rfl, rfl, rfl, rfl,
        rfl⟩
    · exact ⟨s2, rfl, calm_same rfl rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact ⟨s2, deliver_handle env _ i c o g rest v rfl, calm_same rfl rfl, rfl, rfl, rfl, rfl, rfl⟩
    rotate_left
    · exact ⟨s2, deliver_scope env _ sid g rest v rfl, calm_same rfl rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact ⟨_, deliver_timeout env _ id h g rest v rfl, calm_same rfl rfl, rfl, rfl, rfl, rfl, rfl⟩
    · have hr2 : s2.conts[k]? = some r := by
        show (endState s1 _).conts[k]? = _
        rw [endState_eq]; exact hr
      exact ⟨dropCont s2 k r, deliver_clause env _ k r g rest v rfl hr2 hst hrf,
        calm_dropCont hr2 hst, rfl, rfl, rfl, rfl, rfl⟩
  have hownS : OwnInv S := own_eq hownP hSh hSk hScp (by rw [hSf]; rfl) (by first | (apply linsUp_of_eq; rw [hSl]; done) | (apply linsUp_of_eq; rw [hSl]; rfl) | (rw [hSl]; exact Nat.le_refl _))
    ((tmDelM_conts ms _).trans hSc.conts)
  have h := deliver_drop env S g rest v l b old n hSf hch hp hl (by rw [hSh]; exact ho2) hownS
    hr
  unfold Safe at h ⊢
  rw [e0, eS]
  split at h
  · rename_i heq
    rw [heq]
    obtain ⟨ht, hh, hk, hcp, htl, hli, hcm⟩ := h
    refine ⟨ht, by rw [hh, heap_storeCell_congr (heap_dropBufs_congr _ _ _ _ hSh) b v, hSh], ?_, ?_,
      htl, ?_, (hcm.trans hSc).trans (calm_tmDelM ms (calm_endState s1 _))⟩
    · rw [hk, hSk]
      show (endState s1 (ownList s1 bd f)).kept = s.kept
      rw [kept_endState]; rfl
    · rw [hcp, hScp]
      show (endState s1 (ownList s1 bd f)).capture = s.capture
      rw [capture_endState]; rfl
    · rw [hli, hSl]
      show (endState s1 (ownList s1 bd f)).lins = s.lins
      rw [lins_endState]; rfl
  · rename_i heq; rw [heq]; exact h
  · rename_i heq; rw [heq]; split <;> simp_all

/-- A call of the native function `Vec.new`: a new buffer with an empty list, and the
`Vec` goes to the frame, which waits for it. The tag is the shape of the elements of the
destination local (stage E1). -/
theorem run_callFn_new (env : Env) (fn : FnId) (d : FnDecl)
    (l : LocalId) (bd : Body) (next : Option BlockId) (s : State) (f : Frame) (ht : TopIs s f)
    (hbd : env.prog.bodies[f.body]? = some bd)
    (hd : env.prog.fns[fn]? = some d) (hdb : d.body = none) (hi : d.intrinsic = none)
    (hx : env.externs.find? (·.f == fn) = none) (hn : d.name = "Vec.new") :
    StateT.run (ExceptT.run (callFn env fn [] ⟨l, #[]⟩ next)) s =
      StateT.run (ExceptT.run (deliver env (.vec s.heap.size (tagOf env.tys bd l))))
        (withTop (allocState s (.list (tagOf env.tys bd l) [])) { f with pending := some ⟨⟨l, #[]⟩, next⟩ }) := by
  unfold callFn
  simp only [run_bind, hd, hdb, run_top s f ht, hi, hn]
  split
  all_goals (try (rename_i h; simp at h; done))
  simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, hx]
  unfold native await destTag
  simp only [run_bind, run_top s f ht, hbd, Array.isEmpty_empty, ↓reduceIte, Option.bind_some,
    run_alloc, run_pure]
  rw [run_top _ f (topIs_alloc s f _ ht)]
  dsimp only
  rw [run_setTop _ f _ (topIs_alloc s f _ ht)]

/-- A step of a frame of the fragment at a call of `Vec.new` has no UB: the frame goes
on at the next block, its destination local holds a new empty `Vec`, and the step
changes only cells of the frame, their buffers (`O`) and new addresses. -/
theorem new_step {O : Addr → Prop} (env : Env) (tys : Tys) (bd : Body) (ca ia : CellAnn)
    (s : State) (f : Frame) (hfrag : Frag tys bd ca ia) (hat : At env tys bd ca ia s f)
    (blk : Block) (hblk : bd.blocks[f.block]? = some blk) (hend : f.stmt = blk.stmts.size)
    (fn : FnId) (ty : Array TyId) (l : LocalId) (caps : CapArgs) (n : BlockId)
    (u : Option BlockId)
    (hk : blk.term.kind = .Call (.Fn fn ty) #[] ⟨l, #[]⟩ caps (some n) u)
    (d : FnDecl) (hd : env.prog.fns[fn]? = some d) (hdb : d.body = none)
    (hi : d.intrinsic = none) (hx : env.externs.find? (·.f == fn) = none)
    (hn : d.name = "Vec.new") (e : VTy) (he : vecOf tys bd l = some e) (hch : f.chain = false)
    (hlt0 : ∀ a, IsCell s a → a < s.heap.size) (b : Addr) (hbc : f.cells[l]? = some (some b))
    (hu : upvarL bd l = false)
    (hO : ∀ (l : LocalId) (a : Addr), f.cells[l]? = some (some a) → ∀ x ∈ bufsAt s.heap a, O x) :
    Safe (step env) s fun _ s' =>
      (∃ g, At env tys bd ca ia s' g ∧ NewCells f g s ∧ g.body = f.body ∧ g.chain = f.chain ∧ Moved bd f g) ∧
        FootP f O s s' := by
  obtain ⟨hb, hr, ⟨blk', c0, i0, hblk', hc0, hi0, hcl, -, hinv⟩, htys⟩ := hat
  rw [hblk] at hblk'; cases hblk'
  rw [hend] at hinv
  obtain ⟨fs, hfr⟩ := hinv.top
  have hlt : f.block < bd.blocks.size := lt_of_getElem? hblk
  have hbe : bd.blocks[f.block] = blk := by
    rw [Array.getElem?_eq_getElem hlt] at hblk; exact Option.some.inj hblk
  have hug : UsesOnly blk.term.kind.useOps := by
    rw [hk]
    exact usesOnly_append (usesOnly_append (fun _ h => by cases h) (usesOnly_flatMap _))
      (usesOnly_place _)
  have hsz : l < (i0.run (stmtsInit blk blk.stmts.size)).size := by
    rw [← hinv.fsz]; exact lt_of_getElem? hbc
  -- The states of the step.
  let s1 := allocState s (.list (some e) [])
  let g1 : Frame := { f with pending := some ⟨⟨l, #[]⟩, some n⟩ }
  let W := withTop s1 g1
  have hfrW : W.frames = .code g1 :: fs := by
    show (withTop (allocState s (.list (some e) [])) g1).frames = _
    simp only [withTop, allocState, hfr]
  have hinv1 := inv_alloc (.list (some e) []) hinv hlt0
  have hinvW : FrameInv tys bd W g1 (c0.run (stmtsOps bd blk blk.stmts.size))
      (i0.run (stmtsInit blk blk.stmts.size)) :=
    inv_move hinv1 ⟨fs, hfrW⟩ rfl rfl rfl (heap_withTop _ _) (kept_withTop _ _)
      (capture_withTop _ _)
      (by rw [hfrW]; show fs = (allocState s (.list (some e) [])).frames.tail; simp [allocState, hfr])
      (lins_withTop _ _)
  obtain ⟨hkb, old, ho, -⟩ := hinvW.live l b hbc
  have hlt1 : ∀ a, IsCell s1 a → a < s.heap.size := hlt0
  have ha0 : W.heap[s.heap.size]? = some (some (.list (some e) [])) := by
    show (withTop (allocState s (.list (some e) [])) g1).heap[s.heap.size]? = _
    rw [heap_withTop]; simp [allocState]
  have hcW : ∀ a, IsCell W a → IsCell s a := fun a ha =>
    isCell_same_top (topIs_alloc s f (.list (some e) []) ⟨fs, hfr⟩) ⟨fs, hfrW⟩ rfl
      (by rw [hfrW]; show fs = (allocState s (.list (some e) [])).frames.tail; simp [allocState, hfr]) ha
  have hnaW : ¬ IsCell W s.heap.size := fun hc => Nat.lt_irrefl _ (hlt0 _ (hcW _ hc))
  have hbufW : ∀ x, IsCell W x → bufsAt W.heap x = bufsAt s.heap x := by
    intro x hx
    show bufsAt (withTop (allocState s (.list (some e) [])) g1).heap x = _
    rw [heap_withTop]; exact bufsAt_alloc_lt hinv.own (hlt0 x (hcW x hx)) (hcW x hx)
  have hnbW : ∀ x, IsCell W x → s.heap.size ∉ bufsAt W.heap x := by
    intro x hx hm
    rw [hbufW x hx] at hm
    exact Nat.lt_irrefl _ (hinv.own.out x _ (hcW x hx) hm).2.1
  have hk0 : W.kept.getD s.heap.size false = false := by
    show (withTop (allocState s (.list (some e) [])) g1).kept.getD _ false = false
    rw [kept_withTop]; show (s.kept.push false).getD _ false = false
    rw [getD_push_false]
    simp only [Array.getD, Nat.not_lt.mpr hinv.ksz]; rfl
  have hcz : W.capture.getD s.heap.size false = false := by
    show (withTop (allocState s (.list (some e) [])) g1).capture.getD _ false = false
    rw [capture_withTop]; exact capture_alloc_new hinv.own
  have hit : itrFree tys bd (i0.run (stmtsInit blk blk.stmts.size)) l = true :=
    hfrag.idests f.block blk i0 hblk hi0 l (by rw [hk]; rfl)
  have hst := store_new_inv hinvW l b hbc e he hsz hit s.heap.size ha0 hnaW hnbW hk0 hcz
  -- The run of the step.
  refine (safe_congr _ _ s _ (run_step_code env s f fs bd blk hfr hb hblk)).mpr ?_
  simp only [show ¬ f.stmt < blk.stmts.size by omega, ↓reduceDIte, hk]
  show Safe ((#[] : Array Operand).toList.mapM readOperand >>= fun vs =>
    callFn env fn vs ⟨l, #[]⟩ (some n)) s _
  have hd2 := deliver_dropN env W g1 fs (.vec s.heap.size (some e)) l b old n hfrW hch rfl
    (plain_of_inv hinvW hbc) ho hinvW.own hr (hinvW.notTask hbc ho (tskOf_of_vec he))
  unfold Safe
  simp only [List.mapM_nil, run_bind, run_pure]
  rw [run_callFn_new env fn d _ bd _ s f ⟨fs, hfr⟩ hb hd hdb hi hx hn, htys, tagOf_of_vec he]
  show Safe (deliver env (.vec s.heap.size (some e))) W _
  refine safe_mono _ _ _ _ hd2 ?_
  rintro _ s' ⟨htop, hheap, hkept, hcapt, htl, hli, hcm, -⟩
  have hfrS := freed_dropBufs W.heap W b
  -- The frame at the next block.
  have h3 := inv_move (s' := s')
    (g := { g1 with pending := none, chain := false, block := n, stmt := 0 })
    (hfh := fun _ x h => hcm.forkHeld x (forkHeld_dropBufs.mp (forkHeld_storeCell.mp h)))
    hst htop rfl rfl rfl hheap (by rw [hkept]; show W.kept = (dropBufs W.heap W b).kept; rw [hfrS.1])
    (by rw [hcapt]; show W.capture = (dropBufs W.heap W b).capture; rw [hfrS.1])
    (by rw [htl]; show fs = (dropBufs W.heap W b).frames.tail; rw [hfrS.1, hfrW]; rfl)
    (by rw [hli]; show W.lins = (dropBufs W.heap W b).lins; rw [hfrS.1])
    (by first
      | exact (contsSame_of_eq (by simp [storeCell, conts_dropBufs])
          (by rw [taskFrames_storeCell, taskFrames_dropBufs])).trans hcm.conts
      | exact hcm.conts.eq_right (by simp [storeCell, conts_dropBufs])
          (by rw [taskFrames_storeCell, taskFrames_dropBufs]))
    (hsc := ScopesKeep.trans (ScopesKeep.of_eq (by simp [storeCell, scopes_dropBufs])
      (by simp [storeCell, cur_dropBufs])) hcm.scopesLe)
  obtain ⟨-, -, -, hsucc⟩ := (hbe ▸ hfrag.cells.2.2 f.block hlt) c0 hc0
  obtain ⟨t, ht, hsub⟩ := hsucc n (by rw [hk]; simp [TermKind.succs, TermKind.normalSuccs])
  obtain ⟨-, -, hisucc⟩ := (hbe ▸ hfrag.init.2.2 f.block hlt) i0 hi0
  obtain ⟨t', ht', -, hsub'⟩ := hisucc n (by rw [hk]; simp [TermKind.succs, TermKind.normalSuccs])
  have hnl : n < bd.blocks.size := hfrag.cells.1 ▸ lt_of_getElem? ht
  have hncl : bd.blocks[n].cleanup = false := by
    obtain ⟨b', hb', hc'⟩ := (hfrag.blocks f.block blk c0 i0 hblk hc0 hi0 hcl).2.2.1 n
      (by rw [hk]; simp [TermKind.normalSuccs])
    rw [Array.getElem?_eq_getElem hnl] at hb'; cases hb'; exact hc'
  rw [Body.blockOps, run_append, run_usesOnly _ _ hug, ← stmtsOps_all] at hsub
  rw [Body.initBlockOps, run_append, ← stmtsInit_all, hk] at hsub'
  simp only [TermKind.initOps, List.nil_append, operandsInit, TermKind.edgeOps, ↓reduceIte,
    Place.writeOps, Array.isEmpty_empty, List.flatMap_nil] at hsub'
  have htc := hfrag.tedges f.block blk c0 hblk hc0 n
    (by rw [hk]; simp [TermKind.succs, TermKind.normalSuccs]) t ht
  rw [Body.blockOps, run_append, run_usesOnly _ _ hug, ← stmtsOps_all] at htc
  have h4 := inv_sub h3 hsub hsub' (hfrag.closed n t' ht') htc
  refine ⟨⟨{ g1 with pending := none, chain := false, block := n, stmt := 0 },
    ⟨hb, hr, ⟨bd.blocks[n], t, t', Array.getElem?_eq_getElem hnl, ht, ht', hncl, Nat.zero_le _,
      by simp only [stmtsOps, stmtsInit, List.take_zero, List.flatMap_nil]; exact h4⟩, htys,
      noGuard_start rfl⟩,
    fun l' a h => Or.inl ⟨l', h, id⟩, rfl, by simp [hch],
    ⟨rfl, rfl, rfl, Or.inr ⟨blk, hblk, by rw [hk]; simp [TermKind.succs, TermKind.normalSuccs], rfl⟩, rfl⟩⟩, ?_⟩
  -- The footprint: the cell of `l`, its old buffers and the new buffer change.
  have hSz : s'.heap.size = s.heap.size + 1 := by
    rw [hheap]
    simp only [storeCell, Array.size_set!]
    rw [hfrS.2.1]
    show (withTop (allocState s (.list (some e) [])) g1).heap.size = _
    rw [heap_withTop]; simp [allocState]
  refine ⟨by rw [hSz]; exact Nat.le_succ _, fun x hx hnf hnO => ⟨keeps_of_eq ?_, ?_⟩,
    by rw [htl, hfr]; rfl, hcm.trans ((calm_withTop s1 g1).trans (calm_same rfl rfl)),
    linFoot_of_eq (by rw [hli]; show (withTop s1 g1).lins = s.lins; rw [lins_withTop]; rfl)⟩
  · have hxb : x ≠ b := fun e' => hnf l (hinv.notLent hu) (e' ▸ hbc)
    have hxB : x ∉ bufsAt W.heap b := by
      rw [hbufW b (isCell_top ⟨fs, hfrW⟩ hbc)]; exact fun hm => hnO (hO l b hbc x hm)
    rw [hheap, storeCell_heap, hfrS.2.2 x]
    simp only [Ne.symm hxb, false_and, ↓reduceIte, not_mem_dropAt hxB]
    show (withTop (allocState s (.list (some e) [])) g1).heap[x]? = _
    rw [heap_withTop]; simp [allocState, Array.getElem?_push, Nat.ne_of_lt hx]
  · refine ⟨?_, ?_⟩
    · rw [hkept]
      show (withTop (allocState s (.list (some e) [])) g1).kept.getD x false = _
      rw [kept_withTop]; exact getD_push_false s.kept x
    · rw [hcapt]
      show (withTop (allocState s (.list (some e) [])) g1).capture.getD x false = _
      rw [capture_withTop']; exact getD_push_false s.capture x

end Weft.Safety
