/-
The drop of the cells of a frame (Track M, stage M6 part 4).

`dropState h t a` frees the buffers of cell `a` (by heap `h`) and then the cell.
`run_dropCell` gives the run of `dropVal` and `free` on a cell of `OwnInv`, and
`run_dropCells` the run of a loop that does this for each cell of a list. The end
of a frame (`endFrame`) and `Dead` (`endCell`) use them: a cell with a `Vec`
frees its buffer, a cell with data frees only itself.
-/
import Weft.Safety.Own

namespace Weft.Safety

open Weft.Sem Weft.IR

theorem freed_unique {s s1 s2 : State} {bs : List Addr} (h1 : Freed s s1 bs)
    (h2 : Freed s s2 bs) : s1 = s2 := by
  have hh : s1.heap = s2.heap := by
    apply Array.ext_getElem?
    intro x
    rw [h1.2.2 x, h2.2.2 x]
  rw [h1.1, h2.1, hh]

theorem freed_foldl : ∀ (bs : List Addr) (s : State), Freed s (bs.foldl freeState s) bs
  | [], s => freed_refl s
  | b :: bs, s => by
    simp only [List.foldl_cons]
    exact freed_mem (freed_trans (freed_free s b) (freed_foldl bs (freeState s b)))
      (fun x => by simp)

/-- `dropVal` of a value whose buffers are `bs` frees them, one by one. -/
theorem run_dropVal_free (v : Val) (s : State) (bs : List Addr)
    (hb : treeBufs s.heap treeDepth v = some bs) (hn : bs.Nodup) :
    StateT.run (ExceptT.run (dropVal v)) s = (.ok (), bs.foldl freeState s) := by
  obtain ⟨s', h, hf⟩ := run_dropVal_tree deepFuel treeDepth v s bs hb hn (by decide)
  rw [freed_unique hf (freed_foldl bs s)] at h
  exact h

/-- The state after the drop of cell `a`: its buffers (by heap `h`) are freed, and
then the cell. -/
def dropState (h : Array (Option Val)) (t : State) (a : Addr) : State :=
  freeState ((bufsAt h a).foldl freeState t) a

theorem freed_dropState (h : Array (Option Val)) (t : State) (a : Addr) :
    Freed t (dropState h t a) (bufsAt h a ++ [a]) :=
  freed_trans (freed_foldl _ t) (freed_free _ a)

/-- The drop changes only the cell and its buffers. -/
theorem heap_dropState (h : Array (Option Val)) (t : State) (a x : Addr)
    (hx : x ≠ a) (hb : x ∉ bufsAt h a) : (dropState h t a).heap[x]? = t.heap[x]? := by
  rw [(freed_dropState h t a).2.2 x]
  have : x ∉ bufsAt h a ++ [a] := by simp [hx, hb]
  simp [this]

theorem dropState_eq (h : Array (Option Val)) (t : State) (a : Addr) :
    dropState h t a = { t with heap := (dropState h t a).heap } :=
  (freed_dropState h t a).1

theorem size_dropState (h : Array (Option Val)) (t : State) (a : Addr) :
    (dropState h t a).heap.size = t.heap.size :=
  (freed_dropState h t a).2.1

/-- The drop of each cell of `xs`, in order. -/
def endState (s : State) (xs : List Addr) : State := xs.foldl (dropState s.heap) s

/-- A loop over a list with an invariant that can read the rest of the list. -/
theorem run_forIn_rest {α} (xs : List α) (F : α → PUnit → M (ForInStep PUnit))
    (g : α → State → State) (P : List α → State → Prop)
    (hF : ∀ a ys s, P (a :: ys) s → StateT.run (ExceptT.run (F a ⟨⟩)) s = (.ok (.yield ⟨⟩), g a s))
    (hP : ∀ a ys s, P (a :: ys) s → P ys (g a s)) (s : State) (hs : P xs s) :
    StateT.run (ExceptT.run (forIn xs ⟨⟩ F)) s = (.ok ⟨⟩, xs.foldl (fun s a => g a s) s) := by
  induction xs generalizing s with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.forIn_cons, run_bind, hF a xs s hs, List.foldl_cons]
    exact ih _ (hP a xs s hs)

/-- The rest `ys` of the cells to drop keep their values and buffers in `t`. -/
def DropRest (s t : State) (ys : List Addr) : Prop :=
  ∀ a ∈ ys, t.heap[a]? = s.heap[a]? ∧ SameAt s.heap t.heap (bufsAt s.heap a)

/-- The buffers of a cell of `OwnInv`, if its value is that of `s`. -/
theorem dropCell_bufs (s t : State) (a : Addr) (v : Val) (hown : OwnInv s) (hc : IsCell s a)
    (hv : t.heap[a]? = some (some v)) (ht : t.heap[a]? = s.heap[a]?)
    (hsame : SameAt s.heap t.heap (bufsAt s.heap a)) :
    treeBufs t.heap treeDepth v = some (bufsAt s.heap a) ∧ (bufsAt s.heap a).Nodup := by
  rw [ht] at hv
  obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.mp (hown.tree a hc v hv)
  have hb0 := bufsAt_some hv hbs
  rw [hb0]
  exact ⟨treeBufs_congr _ _ _ _ _ hbs (hb0 ▸ hsame), hb0 ▸ hown.nodup a hc⟩

/-- A cell with no value has no buffers. -/
theorem dropCell_none (s t : State) (a : Addr) (ht : t.heap[a]? = s.heap[a]?)
    (hv : ∀ v, t.heap[a]? ≠ some (some v)) : bufsAt s.heap a = [] := by
  unfold bufsAt
  cases e : s.heap[a]? with
  | none => rfl
  | some o =>
    cases o with
    | none => rfl
    | some v => rw [← ht] at e; exact absurd e (hv v)

/-- The drop of cell `a` keeps the values and buffers of the other cells of `ys`. -/
theorem dropRest_step (s t : State) (a : Addr) (ys : List Addr) (hown : OwnInv s)
    (hc : ∀ b ∈ a :: ys, IsCell s b) (hn : (a :: ys).Nodup) (hr : DropRest s t (a :: ys)) :
    DropRest s (dropState s.heap t a) ys := by
  have hna : a ∉ ys := (List.nodup_cons.mp hn).1
  have hca := hc a (List.mem_cons_self ..)
  intro a' ha'
  have hca' := hc a' (List.mem_cons_of_mem _ ha')
  have hne : a' ≠ a := fun e => hna (e ▸ ha')
  obtain ⟨ht, hsame⟩ := hr a' (List.mem_cons_of_mem _ ha')
  refine ⟨by rw [heap_dropState _ _ _ _ hne fun hm => (hown.out a a' hca hm).1 hca']; exact ht,
    fun x hx => ?_⟩
  rw [← hsame x hx]
  refine heap_dropState _ _ _ _ ?_ ?_
  · intro e; subst e; exact (hown.out a' x hca' hx).1 hca
  · exact hown.disj a' a hca' hca hne x hx

/-! The state after the drops. -/

theorem endState_eq (s : State) (xs : List Addr) :
    endState s xs = { s with heap := (endState s xs).heap } := by
  unfold endState
  generalize s.heap = h
  induction xs generalizing s with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.foldl_cons]
    rw [ih (dropState h s a), dropState_eq h s a]

theorem size_foldl_dropState (h : Array (Option Val)) :
    ∀ (xs : List Addr) (t : State), (xs.foldl (dropState h) t).heap.size = t.heap.size
  | [], _ => rfl
  | a :: xs, t => by
    simp only [List.foldl_cons]; rw [size_foldl_dropState h xs, size_dropState]

theorem size_endState (s : State) (xs : List Addr) :
    (endState s xs).heap.size = s.heap.size := size_foldl_dropState _ _ _

theorem heap_foldl_dropState (h : Array (Option Val)) (x : Addr) :
    ∀ (xs : List Addr) (t : State), x ∉ xs → (∀ a ∈ xs, x ∉ bufsAt h a) →
      (xs.foldl (dropState h) t).heap[x]? = t.heap[x]?
  | [], _, _, _ => rfl
  | a :: xs, t, hx, hb => by
    simp only [List.foldl_cons]
    rw [heap_foldl_dropState h x xs _ (fun h' => hx (List.mem_cons_of_mem _ h'))
      (fun b hb' => hb b (List.mem_cons_of_mem _ hb'))]
    exact heap_dropState h t a x (fun e => hx (e ▸ List.mem_cons_self ..))
      (hb a (List.mem_cons_self ..))

/-- An address that is not a cell of `xs` and not a buffer of one keeps its value. -/
theorem heap_endState (s : State) (xs : List Addr) (x : Addr) (hx : x ∉ xs)
    (hb : ∀ a ∈ xs, x ∉ bufsAt s.heap a) : (endState s xs).heap[x]? = s.heap[x]? :=
  heap_foldl_dropState _ x xs s hx hb

/-- An address that changes is a cell of `xs` or a buffer of one. -/
theorem heap_endState_ch (s : State) (xs : List Addr) (x : Addr)
    (hch : (endState s xs).heap[x]? ≠ s.heap[x]?) :
    x ∈ xs ∨ ∃ a ∈ xs, x ∈ bufsAt s.heap a := by
  by_cases hx : x ∈ xs
  · exact Or.inl hx
  · by_cases hb : ∃ a ∈ xs, x ∈ bufsAt s.heap a
    · exact Or.inr hb
    · refine absurd (heap_endState s xs x hx fun a ha hm => hb ⟨a, ha, hm⟩) hch

/-! The drop of one cell (`Dead`). -/

theorem topIs_dropState (h : Array (Option Val)) (s : State) (f : Frame) (a : Addr)
    (ht : TopIs s f) : TopIs (dropState h s a) f := by
  rw [dropState_eq]; exact ht

theorem kept_dropState (h : Array (Option Val)) (s : State) (a : Addr) :
    (dropState h s a).kept = s.kept := by
  rw [dropState_eq]

/-- The drop of a cell keeps the invariant: the cell has no value after it and owns
no buffer, and the buffers and values of the other cells stay. -/
theorem own_dropCell {s : State} {a : Addr} (h : OwnInv s) (ha : IsCell s a) :
    OwnInv (dropState s.heap s a) := by
  have hc : ∀ x, IsCell (dropState s.heap s a) x ↔ IsCell s x := by
    intro x; rw [dropState_eq]; exact Iff.rfl
  have hfr := freed_dropState s.heap s a
  have hnone : ∀ v, (dropState s.heap s a).heap[a]? ≠ some (some v) := by
    intro v e
    rw [hfr.2.2 a] at e
    simp only [List.mem_append, List.mem_singleton, or_true, ↓reduceIte] at e
    cases e' : s.heap[a]? with
    | none => rw [e'] at e; cases e
    | some o => rw [e'] at e; cases e
  have hba : bufsAt (dropState s.heap s a).heap a = [] := by
    unfold bufsAt
    cases e : (dropState s.heap s a).heap[a]? with
    | none => rfl
    | some o =>
      cases o with
      | none => rfl
      | some v => exact absurd e (hnone v)
  -- A cell other than `a`, and its buffers, keep their values.
  have same : ∀ x, IsCell s x → x ≠ a → (dropState s.heap s a).heap[x]? = s.heap[x]? :=
    fun x hx hne => heap_dropState _ _ _ _ hne fun hm => (h.out a x ha hm).1 hx
  have keepAt : ∀ c, IsCell s c → c ≠ a → ∀ b ∈ bufsAt s.heap c,
      (dropState s.heap s a).heap[b]? = s.heap[b]? := by
    intro c hc' hne b hb
    refine heap_dropState _ _ _ _ ?_ (h.disj c a hc' ha hne b hb)
    intro e; subst e; exact (h.out c b hc' hb).1 ha
  have keepB : ∀ c, IsCell s c → c ≠ a →
      bufsAt (dropState s.heap s a).heap c = bufsAt s.heap c := by
    intro c hc' hne
    cases hv' : s.heap[c]? with
    | none => simp only [bufsAt, same c hc' hne, hv']
    | some o =>
      cases o with
      | none => simp only [bufsAt, same c hc' hne, hv']
      | some w =>
        obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.mp (h.tree c hc' w hv')
        have hb0 := bufsAt_some hv' hbs
        rw [hb0]
        refine bufsAt_some (by rw [same c hc' hne]; exact hv') ?_
        exact treeBufs_congr _ _ _ _ _ hbs fun b hb => keepAt c hc' hne b (hb0 ▸ hb)
  refine ⟨fun c hc' v hv => ?_, fun c hc' => ?_, fun c c' hc1 hc2 ne b hb hb' => ?_,
    fun c b hc' hb => ?_⟩
  · have hc1 := (hc c).mp hc'
    have hne : c ≠ a := fun e => by subst e; exact hnone v hv
    rw [same c hc1 hne] at hv
    obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.mp (h.tree c hc1 v hv)
    have hb0 := bufsAt_some hv hbs
    rw [treeBufs_congr _ _ _ _ _ hbs fun b hb => keepAt c hc1 hne b (hb0 ▸ hb)]
    rfl
  · by_cases e : c = a
    · subst e; rw [hba]; exact List.nodup_nil
    · rw [keepB c ((hc c).mp hc') e]; exact h.nodup c ((hc c).mp hc')
  · by_cases e : c = a
    · subst e; rw [hba] at hb; cases hb
    · by_cases e' : c' = a
      · subst e'; rw [hba] at hb'; cases hb'
      · rw [keepB c ((hc c).mp hc1) e] at hb; rw [keepB c' ((hc c').mp hc2) e'] at hb'
        exact h.disj c c' ((hc c).mp hc1) ((hc c').mp hc2) ne b hb hb'
  · by_cases e : c = a
    · subst e; rw [hba] at hb; cases hb
    · rw [keepB c ((hc c).mp hc') e] at hb
      obtain ⟨o1, o2, o3⟩ := h.out c b ((hc c).mp hc') hb
      exact ⟨fun hb' => o1 ((hc b).mp hb'), by rw [size_dropState]; exact o2,
        by rw [kept_dropState]; exact o3⟩

/-- `Dead l` of a plain local whose cell is not kept drops the cell: its buffers and
the cell are freed, and the local has no cell after it. -/
theorem run_dead_drop (env : Env) (bd : Body) (s : State) (f : Frame) (l : LocalId) (a : Addr)
    (v : Val) (ht : TopIs s f) (hl : PlainLocal f l a) (hfor : bd.foreign l = false)
    (hk : s.kept.getD a false = false) (hv : s.heap[a]? = some (some v)) (hown : OwnInv s) :
    StateT.run (ExceptT.run (execStmt env bd (.Dead l))) s =
      (.ok (), withTop (dropState s.heap s a) { f with cells := f.cells.set! l none }) := by
  have hsz : l < f.cells.size := by
    have := hl.cell
    rcases Nat.lt_or_ge l f.cells.size with h | h
    · exact h
    · rw [Array.getElem?_eq_none h] at this; cases this
  have hca : IsCell s a := isCell_top ht hl.cell
  obtain ⟨hbt, hnd⟩ := dropCell_bufs s s a v hown hca hv rfl (fun _ _ => rfl)
  show StateT.run (ExceptT.run (if bd.foreign l then pure () else endCell l)) s = _
  rw [hfor]
  simp only [Bool.false_eq_true, ↓reduceIte]
  unfold endCell isKept
  simp only [run_bind, run_top s f ht, hl.cell, run_get, run_pure, hk, Bool.false_eq_true,
    ↓reduceIte, hv, run_dropVal_free v s _ hbt hnd, run_free]
  exact run_setCell _ f l none (topIs_dropState _ s f a ht) hsz

/-- `Dead l`: the drop of the cell of `l`, which the top frame then drops, keeps the
invariant. -/
theorem own_deadDrop {s : State} {f : Frame} {l : LocalId} {a : Addr} (h : OwnInv s)
    (ht : TopIs s f) (ha : f.cells[l]? = some (some a)) :
    OwnInv (withTop (dropState s.heap s a) { f with cells := f.cells.set! l none }) := by
  have h1 := own_dropCell h (isCell_top ht ha)
  refine own_cells h1 (heap_withTop' _ _) (kept_withTop' _ _) fun b hb => Or.inl ?_
  refine isCell_withTop_sub (topIs_dropState _ s f a ht) (fun l' b hb' => ⟨l', ?_⟩) hb
  simp only [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds] at hb'
  split at hb'
  · split at hb' <;> simp_all
  · exact hb'

end Weft.Safety
