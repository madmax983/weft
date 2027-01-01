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
    (hb : freeBufs s.heap treeDepth v = some bs) (hn : bs.Nodup) :
    StateT.run (ExceptT.run (dropVal v)) s = (.ok (), bs.foldl freeState s) := by
  obtain ⟨s', h, hf⟩ := run_dropVal_tree deepFuel treeDepth v s bs hb hn (by decide)
  rw [freed_unique hf (freed_foldl bs s)] at h
  exact h

/-- The buffers of cell `a` (by heap `h`) that `dropVal` frees (`freeBufs`): all its
buffers but the cells that a closure value owns and their buffers (M7 part 5). Empty
if the value of the cell is not a tree. -/
def dropAt (h : Array (Option Val)) (a : Addr) : List Addr :=
  match h[a]? with
  | some (some v) =>
    match treeBufs h treeDepth v, freeBufs h treeDepth v with
    | some _, some fs => fs
    | _, _ => []
  | _ => []

/-- The buffers that the drop frees are buffers of the cell. -/
theorem dropAt_sublist (h : Array (Option Val)) (a : Addr) : (dropAt h a).Sublist (bufsAt h a) := by
  unfold dropAt bufsAt
  cases e : h[a]? with
  | none => exact List.nil_sublist _
  | some o =>
    cases o with
    | none => exact List.nil_sublist _
    | some v =>
      simp only
      cases hb : treeBufs h treeDepth v with
      | none => exact List.nil_sublist _
      | some bs =>
        obtain ⟨fs, hfs, hsub⟩ := freeBufs_sub h treeDepth v bs hb
        simp only [hfs, Option.getD_some]; exact hsub

theorem not_mem_dropAt {h : Array (Option Val)} {a x : Addr} (hx : x ∉ bufsAt h a) :
    x ∉ dropAt h a := fun hm => hx ((dropAt_sublist h a).subset hm)

theorem dropAt_nil {h : Array (Option Val)} {a : Addr} (hb : bufsAt h a = []) :
    dropAt h a = [] := List.eq_nil_of_sublist_nil (hb ▸ dropAt_sublist h a)

theorem dropAt_nodup {h : Array (Option Val)} {a : Addr} (hn : (bufsAt h a).Nodup) :
    (dropAt h a).Nodup := (dropAt_sublist h a).nodup hn

/-- The buffers that the drop of a tree value frees. -/
theorem dropAt_some {h : Array (Option Val)} {a : Addr} {v : Val} {bs : List Addr}
    (hv : h[a]? = some (some v)) (hb : treeBufs h treeDepth v = some bs) :
    freeBufs h treeDepth v = some (dropAt h a) := by
  obtain ⟨fs, hfs, -⟩ := freeBufs_sub h treeDepth v bs hb
  unfold dropAt; simp only [hv, hb, hfs]

/-- The state after the drop of cell `a`: its buffers (by heap `h`, `dropAt`) are
freed, and then the cell. -/
def dropState (h : Array (Option Val)) (t : State) (a : Addr) : State :=
  freeState ((dropAt h a).foldl freeState t) a

theorem freed_dropState (h : Array (Option Val)) (t : State) (a : Addr) :
    Freed t (dropState h t a) (dropAt h a ++ [a]) :=
  freed_trans (freed_foldl _ t) (freed_free _ a)

/-- The drop changes only the cell and its buffers. -/
theorem heap_dropState (h : Array (Option Val)) (t : State) (a x : Addr)
    (hx : x ≠ a) (hb : x ∉ bufsAt h a) : (dropState h t a).heap[x]? = t.heap[x]? := by
  rw [(freed_dropState h t a).2.2 x]
  have : x ∉ dropAt h a ++ [a] := by simp [hx, not_mem_dropAt hb]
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
    (hsame : SameAt s.heap t.heap (bufsAt s.heap a))
    (hnt : ∀ t, v ≠ .task t) :
    treeBufs t.heap treeDepth v = some (bufsAt s.heap a) ∧ (bufsAt s.heap a).Nodup := by
  rw [ht] at hv
  rcases hown.treeC a hc v hv with ⟨bs, hbs⟩ | ⟨tk, htk⟩
  rotate_left
  · exact absurd htk (hnt tk)
  have hb0 := bufsAt_some hv hbs
  rw [hb0]
  exact ⟨treeBufs_congr _ _ _ _ _ hbs (hb0 ▸ hsame), hb0 ▸ hown.nodup a hc⟩

/-- The buffers that `dropVal` frees for a cell of `OwnInv`, if its value is that of
`s`. -/
theorem dropCell_free (s t : State) (a : Addr) (v : Val) (hown : OwnInv s) (hc : IsCell s a)
    (hv : t.heap[a]? = some (some v)) (ht : t.heap[a]? = s.heap[a]?)
    (hsame : SameAt s.heap t.heap (bufsAt s.heap a))
    (hnt : ∀ t, v ≠ .task t) :
    freeBufs t.heap treeDepth v = some (dropAt s.heap a) ∧ (dropAt s.heap a).Nodup := by
  have hv0 := hv
  rw [ht] at hv0
  rcases hown.treeC a hc v hv0 with ⟨bs, hbs⟩ | ⟨tk, htk⟩
  rotate_left
  · exact absurd htk (hnt tk)
  have hf := dropAt_some hv0 hbs
  refine ⟨freeBufs_congr _ _ _ _ _ hf fun x hx => hsame x ((dropAt_sublist _ a).subset hx),
    dropAt_nodup (hown.nodup a hc)⟩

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

theorem capture_dropState (h : Array (Option Val)) (s : State) (a : Addr) :
    (dropState h s a).capture = s.capture := by
  rw [dropState_eq]

theorem lins_dropState (h : Array (Option Val)) (s : State) (a : Addr) :
    (dropState h s a).lins = s.lins := by
  rw [dropState_eq]

theorem tasks_dropState (h : Array (Option Val)) (s : State) (a : Addr) :
    (dropState h s a).tasks = s.tasks := by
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
        rcases h.treeC c hc' w hv' with ⟨bs, hbs⟩ | ⟨tk, htk⟩
        rotate_left
        · subst htk; simp [bufsAt, same c hc' hne, hv', treeDepth, treeBufs]
        have hb0 := bufsAt_some hv' hbs
        rw [hb0]
        refine bufsAt_some (by rw [same c hc' hne]; exact hv') ?_
        exact treeBufs_congr _ _ _ _ _ hbs fun b hb => keepAt c hc' hne b (hb0 ▸ hb)
  refine ⟨fun c hc' v hv => ?_, fun c hc' => ?_, fun c c' hc1 hc2 ne b hb hb' => ?_,
    fun c b hc' hb => ?_, fun c hc' => ?_, fun c b hc' hb => ?_,
    by rw [capture_dropState, size_dropState]; exact h.csz, fun c n hc' hn => ?_,
    fun c n hc' hn => ?_, fun c c' n hc1 hc2 hn hn' => ?_, fun c b hc' hb _ xs hxs y hy => by
      have hc1 := (hc c).mp hc'
      by_cases hne : c = a
      · subst hne; rw [hba] at hb; cases hb
      · rw [keepB c hc1 hne] at hb; rw [keepAt c hc1 hne b hb] at hxs
        exact h.nolin c b hc1 hb xs hxs y hy, fun c k hc' hv => by
      have hc1 := (hc c).mp hc'
      by_cases hne : c = a
      · subst hne; exact absurd hv (hnone _)
      · rw [same c hc1 hne] at hv
        rw [dropState_eq]; exact h.kont c k hc1 hv⟩
  rotate_left 6
  · have hc1 := (hc c).mp hc'
    have hne : c ≠ a := fun e => by
      subst e; unfold cellId at hn; split at hn
      · rename_i v hv; exact hnone v hv
      · cases hn
    rw [cellId_congr (same c hc1 hne)] at hn
    rw [lins_dropState]; exact h.lid c n hc1 hn
  · have hc1 := (hc c).mp hc'
    have hne : c ≠ a := fun e => by
      subst e; unfold cellId at hn; split at hn
      · rename_i v hv; exact hnone v hv
      · cases hn
    rw [cellId_congr (same c hc1 hne)] at hn
    rw [lins_dropState]; exact h.lflag c n hc1 hn
  · have hne : ∀ c, cellId (dropState s.heap s a).heap c = some n → c ≠ a := fun c hn e => by
      subst e; unfold cellId at hn; split at hn
      · rename_i v hv; exact hnone v hv
      · cases hn
    rw [cellId_congr (same c ((hc c).mp hc1) (hne c hn))] at hn
    rw [cellId_congr (same c' ((hc c').mp hc2) (hne c' hn'))] at hn'
    exact h.luniq c c' n ((hc c).mp hc1) ((hc c').mp hc2) hn hn' 
  · have hc1 := (hc c).mp hc'
    have hne : c ≠ a := fun e => by subst e; exact hnone v hv
    rw [same c hc1 hne] at hv
    rcases h.treeC c hc1 v hv with ⟨bs, hbs⟩ | ⟨tk, htk⟩
    rotate_left
    · exact .inr ⟨tk, htk⟩
    have hb0 := bufsAt_some hv hbs
    rw [treeBufs_congr _ _ _ _ _ hbs fun b hb => keepAt c hc1 hne b (hb0 ▸ hb)]
    exact .inl rfl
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
  · rw [capture_dropState]; exact h.capC c ((hc c).mp hc')
  · rw [capture_dropState]
    by_cases e : c = a
    · subst e; rw [hba] at hb; cases hb
    · rw [keepB c ((hc c).mp hc') e] at hb
      exact h.capB c b ((hc c).mp hc') hb

/-- `Dead l` of a plain local whose cell is not kept drops the cell: its buffers and
the cell are freed, and the local has no cell after it. -/
theorem run_dead_drop (env : Env) (bd : Body) (s : State) (f : Frame) (l : LocalId) (a : Addr)
    (v : Val) (ht : TopIs s f) (hl : PlainLocal f l a) (hfor : bd.foreign l = false)
    (hk : s.kept.getD a false = false) (hv : s.heap[a]? = some (some v)) (hown : OwnInv s)
    (hnt : ∀ t, v ≠ .task t) :
    StateT.run (ExceptT.run (execStmt env bd (.Dead l))) s =
      (.ok (), withTop (dropState s.heap s a) { f with cells := f.cells.set! l none }) := by
  have hsz : l < f.cells.size := by
    have := hl.cell
    rcases Nat.lt_or_ge l f.cells.size with h | h
    · exact h
    · rw [Array.getElem?_eq_none h] at this; cases this
  have hca : IsCell s a := isCell_top ht hl.cell
  obtain ⟨hbt, hnd⟩ := dropCell_free s s a v hown hca hv rfl (fun _ _ => rfl) hnt
  show StateT.run (ExceptT.run (if bd.foreign l then pure () else endCell l)) s = _
  rw [hfor]
  simp only [Bool.false_eq_true, ↓reduceIte]
  unfold endCell isKept
  simp only [run_bind, run_top s f ht, hl.cell, run_get, run_pure, hk, Bool.false_eq_true,
    ↓reduceIte, hv, run_dropVal_free v s _ hbt hnd, run_free]
  exact run_setCell _ f l none (topIs_dropState _ s f a ht) hsz

/-- The drop of a task handle puts the task on the list of dropped handles (M10 part 3). -/
theorem run_dropVal_task (s : State) (t : Nat) :
    StateT.run (ExceptT.run (dropVal (.task t))) s =
      (.ok (), { s with droppedTasks := t :: s.droppedTasks }) := by
  simp only [dropVal, deepFuel_succ, dropVal.go]
  rfl

/-- The state after `Dead l` of a cell that holds the task handle `t` (M10 part 3):
the cell is freed (a handle has no buffers), and `t` is on the list of dropped
handles. -/
def taskDropState (s : State) (a : Addr) (t : Nat) : State :=
  { dropState s.heap s a with droppedTasks := t :: s.droppedTasks }

/-- `Dead l` of a plain local whose cell holds a task handle (M10 part 3): the handle is
dropped, the cell is freed, and the local has no cell after it. -/
theorem run_dead_task (env : Env) (bd : Body) (s : State) (f : Frame) (l : LocalId) (a : Addr)
    (t : Nat) (ht : TopIs s f) (hl : PlainLocal f l a) (hfor : bd.foreign l = false)
    (hk : s.kept.getD a false = false) (hv : s.heap[a]? = some (some (.task t))) :
    StateT.run (ExceptT.run (execStmt env bd (.Dead l))) s =
      (.ok (), withTop (taskDropState s a t) { f with cells := f.cells.set! l none }) := by
  have hsz : l < f.cells.size := by
    have := hl.cell
    rcases Nat.lt_or_ge l f.cells.size with h | h
    · exact h
    · rw [Array.getElem?_eq_none h] at this; cases this
  have hd : dropAt s.heap a = [] := by
    simp [dropAt, hv, treeDepth, treeBufs]
  have e : taskDropState s a t = freeState { s with droppedTasks := t :: s.droppedTasks } a := by
    simp only [taskDropState, dropState, hd, List.foldl_nil, freeState]
  show StateT.run (ExceptT.run (if bd.foreign l then pure () else endCell l)) s = _
  rw [hfor]
  simp only [Bool.false_eq_true, ↓reduceIte]
  unfold endCell isKept
  simp only [run_bind, run_top s f ht, hl.cell, run_get, run_pure, hk, Bool.false_eq_true,
    ↓reduceIte, hv, run_dropVal_task, run_free]
  rw [e]
  exact run_setCell _ f l none ht hsz

/-- `Dead l` of a kept cell (a kept capture, M7 part 2): the frame drops the cell, and
the cell keeps its value. -/
theorem run_dead_kept (env : Env) (bd : Body) (s : State) (f : Frame) (l : LocalId) (a : Addr)
    (ht : TopIs s f) (hl : PlainLocal f l a) (hfor : bd.foreign l = false)
    (hk : s.kept.getD a false = true) :
    StateT.run (ExceptT.run (execStmt env bd (.Dead l))) s =
      (.ok (), withTop s { f with cells := f.cells.set! l none }) := by
  have hsz : l < f.cells.size := by
    have := hl.cell
    rcases Nat.lt_or_ge l f.cells.size with h | h
    · exact h
    · rw [Array.getElem?_eq_none h] at this; cases this
  show StateT.run (ExceptT.run (if bd.foreign l then pure () else endCell l)) s = _
  rw [hfor]
  simp only [Bool.false_eq_true, ↓reduceIte]
  unfold endCell isKept
  simp only [run_bind, run_top s f ht, hl.cell, run_get, run_pure, hk, ↓reduceIte]
  rw [run_setCell _ f l none ht hsz]

/-- `Dead l` of a kept cell keeps the ownership invariant: the cell leaves the frame. -/
theorem own_deadKept {s : State} {f : Frame} {l : LocalId} (h : OwnInv s) (ht : TopIs s f) :
    OwnInv (withTop s { f with cells := f.cells.set! l none }) := by
  refine own_cells h (heap_withTop' _ _) (kept_withTop' _ _) (capture_withTop' _ _)
    fun b hb => Or.inl ?_
  refine isCell_withTop_sub ht (fun l' b hb' => ⟨l', ?_⟩) hb
  simp only [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds] at hb'
  split at hb'
  · split at hb' <;> simp_all
  · exact hb'

/-- `Dead l`: the drop of the cell of `l`, which the top frame then drops, keeps the
invariant. -/
theorem own_deadDrop {s : State} {f : Frame} {l : LocalId} {a : Addr} (h : OwnInv s)
    (ht : TopIs s f) (ha : f.cells[l]? = some (some a)) :
    OwnInv (withTop (dropState s.heap s a) { f with cells := f.cells.set! l none }) := by
  have h1 := own_dropCell h (isCell_top ht ha)
  refine own_cells h1 (heap_withTop' _ _) (kept_withTop' _ _) (capture_withTop' _ _)
    fun b hb => Or.inl ?_
  refine isCell_withTop_sub (topIs_dropState _ s f a ht) (fun l' b hb' => ⟨l', ?_⟩) hb
  simp only [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds] at hb'
  split at hb'
  · split at hb' <;> simp_all
  · exact hb'

/-! A store to a cell that drops the old value of the cell (`deliver`, `Assign`). -/

/-- The buffers of cell `a` (by heap `h`) freed. -/
def dropBufs (h : Array (Option Val)) (t : State) (a : Addr) : State :=
  (dropAt h a).foldl freeState t

/-- The heap after a drop of buffers depends only on the heap before it. -/
theorem heap_dropBufs_congr (h : Array (Option Val)) (t t' : State) (a : Addr)
    (ht : t'.heap = t.heap) : (dropBufs h t' a).heap = (dropBufs h t a).heap := by
  unfold dropBufs
  generalize dropAt h a = xs
  induction xs generalizing t t' with
  | nil => exact ht
  | cons x xs ih =>
    simp only [List.foldl_cons]
    exact ih _ _ (by simp only [freeState, ht])

/-- The heap after a store to a cell depends only on the heap before it. -/
theorem heap_storeCell_congr {t t' : State} (ht : t'.heap = t.heap) (a : Addr) (v : Val) :
    (storeCell t' a v).heap = (storeCell t a v).heap := by
  simp only [storeCell, ht]

theorem freed_dropBufs (h : Array (Option Val)) (t : State) (a : Addr) :
    Freed t (dropBufs h t a) (dropAt h a) := freed_foldl _ t

theorem conts_dropBufs (h : Array (Option Val)) (t : State) (a : Addr) :
    (dropBufs h t a).conts = t.conts := by
  rw [(freed_dropBufs h t a).1]

theorem scopes_dropBufs (h : Array (Option Val)) (t : State) (a : Addr) :
    (dropBufs h t a).scopes = t.scopes := by
  rw [(freed_dropBufs h t a).1]

theorem cur_dropBufs (h : Array (Option Val)) (t : State) (a : Addr) :
    (dropBufs h t a).cur = t.cur := by
  rw [(freed_dropBufs h t a).1]

macro_rules
  | `(tactic| cur_eq) => `(tactic| first
    | (simp [cur_dropBufs, cur_withTop, storeCell, allocState, freeState]; done)
    | (simp (config := { zetaDelta := true }) [cur_dropBufs, cur_withTop, storeCell, allocState,
        freeState]; done))

theorem tasks_dropBufs (h : Array (Option Val)) (t : State) (a : Addr) :
    (dropBufs h t a).tasks = t.tasks := by
  rw [(freed_dropBufs h t a).1]

theorem taskFrames_endState (s : State) (xs : List Addr) :
    taskFrames (endState s xs) = taskFrames s := by
  rw [endState_eq]; rfl

theorem taskFrames_dropState (h : Array (Option Val)) (t : State) (a : Addr) :
    taskFrames (dropState h t a) = taskFrames t := by
  rw [dropState_eq]; rfl

theorem taskFrames_storeCell (t : State) (a : Addr) (v : Val) :
    taskFrames (storeCell t a v) = taskFrames t := rfl

theorem taskFrames_dropBufs (h : Array (Option Val)) (t : State) (a : Addr) :
    taskFrames (dropBufs h t a) = taskFrames t := by
  rw [(freed_dropBufs h t a).1]; rfl

macro_rules
  | `(tactic| tasks_eq) => `(tactic| (
      simp (config := { zetaDelta := true }) [taskFrames_withTop, taskFrames_dropBufs,
        taskFrames_storeCell, taskFrames_endState, taskFrames_setFrames, taskFrames_dropState]
      done))

/-- The continuations after a step with a `Calm` hypothesis and a drop of buffers. -/
macro_rules
  | `(tactic| conts_same) => `(tactic| exact ContsSame.eq_right (Calm.conts ‹_›) (by
      simp (config := { zetaDelta := true }) [conts_withTop, conts_dropBufs, storeCell,
        allocState, freeState]
      done))
macro_rules
  | `(tactic| conts_eq) => `(tactic| (
      simp (config := { zetaDelta := true }) [conts_withTop, conts_dropBufs, storeCell,
        allocState, freeState]
      done))

/-- The drop of the buffers of `a` changes only buffers of `a`. -/
theorem heap_dropBufs (h : Array (Option Val)) (t : State) (a x : Addr)
    (hb : x ∉ bufsAt h a) : (dropBufs h t a).heap[x]? = t.heap[x]? := by
  rw [(freed_dropBufs h t a).2.2 x]; simp [not_mem_dropAt hb]

theorem lins_dropBufs (h : Array (Option Val)) (t : State) (a : Addr) :
    (dropBufs h t a).lins = t.lins := by
  rw [(freed_dropBufs h t a).1]

/-- `dropVal` of the value of a cell frees the buffers of the cell. -/
theorem run_dropVal_cell (s : State) (a : Addr) (v : Val) (hown : OwnInv s) (hc : IsCell s a)
    (hv : s.heap[a]? = some (some v)) (hnt : ∀ t, v ≠ .task t) :
    StateT.run (ExceptT.run (dropVal v)) s = (.ok (), dropBufs s.heap s a) := by
  obtain ⟨hbt, hnd⟩ := dropCell_free s s a v hown hc hv rfl (fun _ _ => rfl) hnt
  exact run_dropVal_free v s _ hbt hnd

/-- A heap that changes only at addresses that are not cells and that no cell owns
keeps the invariant. -/
theorem own_change2 {s s' : State} (h : OwnInv s) (hc : ∀ a, IsCell s' a → IsCell s a)
    (hk : s'.kept = s.kept) (hcp : s'.capture = s.capture) (hsz : s'.heap.size = s.heap.size)
    (hch : ∀ x : Addr, s'.heap[x]? ≠ s.heap[x]? → ¬ IsCell s' x ∧
      ∀ a, IsCell s' a → x ∉ bufsAt s.heap a)
    (hlz : LinsUp s s' := by lins_le) (hcz : s.conts.size ≤ s'.conts.size := by own_cz) :
    OwnInv s' := by
  have same : ∀ x : Addr, IsCell s' x → s'.heap[x]? = s.heap[x]? := by
    intro x hx
    by_cases e : s'.heap[x]? = s.heap[x]?
    · exact e
    · exact absurd hx (hch x e).1
  have keepAt : ∀ a, IsCell s' a → ∀ b ∈ bufsAt s.heap a, s'.heap[b]? = s.heap[b]? := by
    intro a ha b hb
    by_cases e : s'.heap[b]? = s.heap[b]?
    · exact e
    · exact absurd hb ((hch b e).2 a ha)
  have keepB : ∀ a, IsCell s' a → bufsAt s'.heap a = bufsAt s.heap a := by
    intro a ha
    have ha' := hc a ha
    cases hv' : s.heap[a]? with
    | none => simp only [bufsAt, same a ha, hv']
    | some o =>
      cases o with
      | none => simp only [bufsAt, same a ha, hv']
      | some w =>
        rcases h.treeC a ha' w hv' with ⟨bs, hbs⟩ | ⟨tk, htk⟩
        rotate_left
        · subst htk; simp [bufsAt, same a ha, hv', treeDepth, treeBufs]
        have hb0 := bufsAt_some hv' hbs
        rw [hb0]
        refine bufsAt_some (by rw [same a ha]; exact hv') ?_
        exact treeBufs_congr _ _ _ _ _ hbs fun b hb => keepAt a ha b (hb0 ▸ hb)
  refine ⟨fun a ha v hv => ?_, fun a ha => ?_, fun a a' ha ha' ne b hb hb' => ?_,
    fun a b ha hb => ?_, fun a ha => by rw [hcp]; exact h.capC a (hc a ha),
    fun a b ha hb => by rw [keepB a ha] at hb; rw [hcp]; exact h.capB a b (hc a ha) hb,
    by rw [hcp, hsz]; exact h.csz, fun a n ha hn => ?_, fun a n ha hn => ?_,
    fun a b n ha hb hna hnb => ?_,
    fun a b ha hb _ xs hxs y hy => by
      rw [keepB a ha] at hb; rw [keepAt a ha b hb] at hxs
      exact h.nolin a b (hc a ha) hb xs hxs y hy, fun a k ha hv => by
      rw [same a ha] at hv
      exact Nat.lt_of_lt_of_le (h.kont a k (hc a ha) hv) hcz⟩
  rotate_left 4
  · rw [cellId_congr (same a ha)] at hn
    exact Nat.lt_of_lt_of_le (h.lid a n (hc a ha) hn) hlz.size
  · rw [cellId_congr (same a ha)] at hn
    obtain ⟨st, e⟩ := h.lflag a n (hc a ha) hn
    exact hlz.flag e
  · rw [cellId_congr (same a ha)] at hna
    rw [cellId_congr (same b hb)] at hnb
    exact h.luniq a b n (hc a ha) (hc b hb) hna hnb
  · have ha' := hc a ha
    rw [same a ha] at hv
    rcases h.treeC a ha' v hv with ⟨bs, hbs⟩ | ⟨tk, htk⟩
    rotate_left
    · exact .inr ⟨tk, htk⟩
    have hb0 := bufsAt_some hv hbs
    rw [treeBufs_congr _ _ _ _ _ hbs fun b hb => keepAt a ha b (hb0 ▸ hb)]
    exact .inl rfl
  · rw [keepB a ha]; exact h.nodup a (hc a ha)
  · rw [keepB a ha] at hb; rw [keepB a' ha'] at hb'
    exact h.disj a a' (hc a ha) (hc a' ha') ne b hb hb'
  · rw [keepB a ha] at hb
    obtain ⟨o1, o2, o3⟩ := h.out a b (hc a ha) hb
    exact ⟨fun hb' => o1 (hc b hb'), hsz ▸ o2, hk ▸ o3⟩

/-- A store to cell `b` keeps the buffers of each other cell. -/
theorem bufsAt_store_other {s : State} {a b : Addr} {x : Val} (h : OwnInv s) (ha : IsCell s a)
    (hb : IsCell s b) (ne : a ≠ b) : bufsAt (storeCell s b x).heap a = bufsAt s.heap a := by
  have e1 : (storeCell s b x).heap[a]? = s.heap[a]? := by
    rw [storeCell_heap]; simp [Ne.symm ne]
  cases hv : s.heap[a]? with
  | none => simp only [bufsAt, e1, hv]
  | some o =>
    cases o with
    | none => simp only [bufsAt, e1, hv]
    | some v =>
      rcases h.treeC a ha v hv with ⟨bs, hbs⟩ | ⟨tk, htk⟩
      rotate_left
      · subst htk; simp [bufsAt, e1, hv, treeDepth, treeBufs]
      have hb0 : bufsAt s.heap a = bs := bufsAt_some hv hbs
      rw [hb0]
      refine bufsAt_some (by rw [e1]; exact hv) (treeBufs_congr _ _ _ _ _ hbs fun y hy => ?_)
      rw [storeCell_heap]
      have : b ≠ y := fun e => (h.out a y ha (hb0 ▸ hy)).1 (e ▸ hb)
      simp [this]

/-- A store of a value with the buffers `bx` to cell `b`: the buffers of `b` are `bx`. -/
theorem bufsAt_store_self {s : State} {b : Addr} {x : Val} {bx : List Addr}
    (hb : IsCell s b) (hsz : b < s.heap.size) (hx : treeBufs s.heap treeDepth x = some bx)
    (ho : ∀ y ∈ bx, ¬ IsCell s y) : bufsAt (storeCell s b x).heap b = bx := by
  have hxa : (storeCell s b x).heap[b]? = some (some x) := by
    rw [storeCell_heap]; simp [hsz]
  refine bufsAt_some hxa (treeBufs_congr _ _ _ _ _ hx fun y hy => ?_)
  rw [storeCell_heap]
  have : b ≠ y := fun e => ho y hy (e ▸ hb)
  simp [this]

/-- The store of `x` to cell `b` after the drop of the old value of `b` keeps the
invariant: the old buffers of `b` are free, and `x` brings its own buffers `bx`. -/
theorem own_store_drop {s : State} {b : Addr} {x : Val} {bx : List Addr} (h : OwnInv s)
    (hb : IsCell s b) (hsz : b < s.heap.size) (hx : treeBufs s.heap treeDepth x = some bx)
    (hn : bx.Nodup) (hd : ∀ a', IsCell s a' → ∀ y ∈ bx, y ∉ bufsAt s.heap a')
    (ho : ∀ y ∈ bx, ¬ IsCell s y ∧ y < s.heap.size ∧ s.kept.getD y false = false)
    (hcp : ∀ y ∈ bx, s.capture.getD y false = false) (hl : LinOk s b x)
    (hfx : BufsFlat s bx) (hkx : KontV s x := by kont_ok) :
    OwnInv (storeCell (dropBufs s.heap s b) b x) := by
  have hT := own_store h hb hsz (.inl hx) hn (fun a' ha' _ => hd a' ha') ho hcp hl hfx hkx
  have hfr := freed_dropBufs s.heap s b
  have hcS : ∀ y, IsCell (storeCell (dropBufs s.heap s b) b x) y ↔ IsCell s y := by
    intro y
    show IsCell (dropBufs s.heap s b) y ↔ IsCell s y
    rw [hfr.1]; exact Iff.rfl
  have hS : ∀ y, y ∉ bufsAt s.heap b →
      (storeCell (dropBufs s.heap s b) b x).heap[y]? = (storeCell s b x).heap[y]? := by
    intro y hy
    rw [storeCell_heap, storeCell_heap, hfr.2.2 y, hfr.2.1]
    simp [not_mem_dropAt hy]
  refine own_change2 hT (fun a ha => (hcS a).mp ha) ?_ ?_ ?_ ?_
    (linsUp_of_eq (by show (dropBufs s.heap s b).lins = s.lins; rw [hfr.1]))
  · show (dropBufs s.heap s b).kept = s.kept
    rw [hfr.1]
  · show (dropBufs s.heap s b).capture = s.capture
    rw [hfr.1]
  · simp [storeCell, hfr.2.1]
  · intro y hy
    have hyB : y ∈ bufsAt s.heap b :=
      Classical.byContradiction fun hyB => hy (hS y hyB)
    refine ⟨fun hc => (h.out b y hb hyB).1 ((hcS y).mp hc), fun a ha hm => ?_⟩
    have ha' := (hcS a).mp ha
    by_cases e : a = b
    · subst e
      rw [bufsAt_store_self hb hsz hx fun y hy => (ho y hy).1] at hm
      exact hd a hb y hm hyB
    · rw [bufsAt_store_other h ha' hb e] at hm
      exact h.disj a b ha' hb e y hm hyB

end Weft.Safety
