/-
The owned buffers of the cells (Track M, stage M6 part 4).

Each cell of a frame holds a value whose buffers (`treeBufs`, to depth `treeDepth`)
are known. `OwnInv s` says: the buffers of one cell are all different, two cells
own no buffer in common, and a buffer is not a cell, is in the heap and is not kept.
So a step that writes a cell keeps the buffers of the other cells, and `dropVal` of
the value of a cell frees only buffers that no other cell owns.
-/
import Weft.Safety.Place
import Weft.Safety.Frame
import Weft.Safety.Bufs

namespace Weft.Safety

open Weft.Sem Weft.IR

/-- A flat value owns no buffer. -/
theorem flat_tree (h : Array (Option Val)) {v : Val} (hv : Flat v) :
    treeBufs h treeDepth v = some [] :=
  data_tree h flatDepth treeDepth v hv (by simp [treeDepth]; omega)

/-- Flat values own no buffer, at each depth above `flatDepth`. -/
theorem flatL_tree (h : Array (Option Val)) {n : Nat} (hn : flatDepth < n) :
    ∀ xs : List Val, (∀ x ∈ xs, Flat x) → treeBufsL h n xs = some []
  | [], _ => by simp [treeBufsL]
  | x :: xs, hx => by
    simp only [treeBufsL, data_tree h flatDepth n x (hx x List.mem_cons_self) hn,
      flatL_tree h hn xs fun y hy => hx y (List.mem_cons_of_mem _ hy)]
    rfl

/-- A `Vec` whose buffer holds flat elements owns only its buffer, at each depth above
`flatDepth + 1` (stage O1). So a `Vec` has the same buffers in a cell and in a field of
a struct in a cell. -/
theorem tree_vec_flat (h : Array (Option Val)) {b : Addr} {xs : List Val}
    {t : Option VTy} (hb : h[b]? = some (some (.list t xs))) (hx : ∀ x ∈ xs, Flat x) {n : Nat}
    (hn : flatDepth < n) : treeBufs h (n + 1) (.vec b t) = some [b] := by
  simp only [treeBufs, bufOf_eq.mpr hb, flatL_tree h hn xs hx]
  rfl

theorem storeCell_heap (s : State) (a b : Addr) (x : Val) :
    (storeCell s a x).heap[b]? = if a = b ∧ a < s.heap.size then some (some x) else s.heap[b]? := by
  simp only [storeCell, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
  by_cases e : a = b
  · subst e
    by_cases ha : a < s.heap.size
    · simp [ha]
    · simp [ha]
  · simp [e]

/-- The linear id of `x` (if it has one) has a record and is in no cell other than `a`
(M8): `x` can go to cell `a`. Its record has the flag "has `on abort`" (U5f.4a). -/
def LinOk (s : State) (a : Addr) (x : Val) : Prop :=
  ∀ n, linIdOf x = some n → n < s.lins.size ∧
    (∀ b, IsCell s b → b ≠ a → cellId s.heap b ≠ some n) ∧ ∃ st, s.lins[n]? = some (st, true)

theorem linOk_none {s : State} {a : Addr} {x : Val} (h : linIdOf x = none) : LinOk s a x :=
  fun n hn => by rw [h] at hn; cases hn

theorem linOk_moved {s : State} {a : Addr} : LinOk s a .moved := linOk_none rfl

/-- The linear id of `v` (if it has one) has a live record (M8 part 1, step 2). Each
owning local with a value holds a value with this property (`FrameInv.owns`). -/
def LinLive (s : State) (v : Val) : Prop :=
  ∀ n, linIdOf v = some n → ∃ oa, s.lins[n]? = some (.live, oa)

theorem linLive_none {s : State} {v : Val} (h : linIdOf v = none) : LinLive s v :=
  fun n hn => by rw [h] at hn; cases hn

theorem linLive_of_eq {s s' : State} {v : Val} (e : s'.lins = s.lins) (h : LinLive s v) :
    LinLive s' v := by
  intro n hn; rw [e]; exact h n hn

/-- The value in cell `a` keeps its linear record from `s` to `s'` (M8): the record of its
linear id stays, with its state and its flag (U5f.4b, U5f.4d). -/
def LinKeepAt (s s' : State) (a : Addr) : Prop :=
  ∀ v, s.heap[a]? = some (some v) → ∀ n (e : LinSt × Bool), linIdOf v = some n →
    s.lins[n]? = some e → s'.lins[n]? = some e

theorem linKeepAt_of_eq {s s' : State} {a : Addr} (e : s'.lins = s.lins) : LinKeepAt s s' a :=
  fun _ _ _ _ _ h => by rw [e]; exact h

theorem LinKeepAt.live {s s' : State} {a : Addr} {v : Val} (h : LinKeepAt s s' a)
    (hv : s.heap[a]? = some (some v)) (hl : LinLive s v) : LinLive s' v := fun n hn => by
  obtain ⟨oa, e⟩ := hl n hn
  exact ⟨oa, h v hv n (.live, oa) hn e⟩

/-- A value of a flat shape has no linear id: a linear struct shape is not flat. -/
theorem linIdOf_flat {k : VTy} {v : Val} (hk : k.flat) (h : ValOk k v) : linIdOf v = none := by
  cases v with
  | strct a vs l =>
    cases k with
    | strct a' ks => exact h.1
    | lin a' ks => exact absurd hk.2 (by simp [VTy.noVec])
    | _ => exact h.elim
  | _ => rfl

theorem cellId_store (s : State) (a b : Addr) (x : Val) (hsz : a < s.heap.size) :
    cellId (storeCell s a x).heap b = if b = a then linIdOf x else cellId s.heap b := by
  unfold cellId
  rw [storeCell_heap]
  by_cases e : b = a
  · subst e; simp [hsz]
  · simp [Ne.symm e, e]

/-- A write of a value `x` to cell `a`. The buffers `bx` of `x` are all different, no
other cell owns them, and none is a cell; then the invariant holds after the write. -/
theorem own_store {s : State} {a : Addr} {x : Val} {bx : List Addr} (h : OwnInv s)
    (ha : IsCell s a) (hsz : a < s.heap.size)
    (hx : treeBufs s.heap treeDepth x = some bx ∨ (∃ t, x = .task t) ∧ bx = [])
    (hn : bx.Nodup) (hd : ∀ a', IsCell s a' → a' ≠ a → ∀ b ∈ bx, b ∉ bufsAt s.heap a')
    (ho : ∀ b ∈ bx, ¬ IsCell s b ∧ b < s.heap.size ∧ s.kept.getD b false = false)
    (hcp : ∀ b ∈ bx, s.capture.getD b false = false) (hl : LinOk s a x)
    (hfx : BufsFlat s bx) (hkx : KontV s x := by kont_ok) :
    OwnInv (storeCell s a x) := by
  have hc : ∀ b, IsCell (storeCell s a x) b ↔ IsCell s b := fun _ => Iff.rfl
  have hkont : ∀ a' k, IsCell (storeCell s a x) a' →
      (storeCell s a x).heap[a']? = some (some (.kont k)) → k < (storeCell s a x).conts.size := by
    intro a' k hc' hv
    show k < s.conts.size
    rw [storeCell_heap] at hv
    split at hv
    · exact hkx k (Option.some.inj (Option.some.inj hv))
    · exact h.kont a' k ((hc a').mp hc') hv
  -- The buffers of `x` and of each other cell keep their contents.
  have same : ∀ bs : List Addr, (∀ b ∈ bs, ¬ IsCell s b) →
      SameAt s.heap (storeCell s a x).heap bs := by
    intro bs hbs b hb
    rw [storeCell_heap]
    have : a ≠ b := fun e => hbs b hb (e ▸ ha)
    simp [this]
  have hx' : treeBufs (storeCell s a x).heap treeDepth x = some bx ∨ (∃ t, x = .task t) ∧ bx = [] := by
    rcases hx with hx | hx
    · exact .inl (treeBufs_congr _ _ _ _ _ hx (same bx fun b hb => (ho b hb).1))
    · exact .inr hx
  have hxa : (storeCell s a x).heap[a]? = some (some x) := by
    rw [storeCell_heap]; simp [hsz]
  have hbA : bufsAt (storeCell s a x).heap a = bx := by
    rcases hx' with hx' | ⟨⟨t, rfl⟩, rfl⟩
    · exact bufsAt_some hxa hx'
    · exact bufsAt_task hxa
  -- Each other cell keeps its value and its buffers.
  have keep : ∀ a', IsCell s a' → a' ≠ a →
      (storeCell s a x).heap[a']? = s.heap[a']? ∧
      bufsAt (storeCell s a x).heap a' = bufsAt s.heap a' := by
    intro a' hc' ne
    have e1 : (storeCell s a x).heap[a']? = s.heap[a']? := by
      rw [storeCell_heap]; simp [Ne.symm ne]
    refine ⟨e1, ?_⟩
    cases hv : s.heap[a']? with
    | none => simp only [bufsAt, e1, hv]
    | some o =>
      cases o with
      | none => simp only [bufsAt, e1, hv]
      | some v =>
        rcases h.treeC a' hc' v hv with ⟨bs, hbs⟩ | ⟨tk, htk⟩
        rotate_left
        · subst htk; simp [bufsAt, e1, hv, treeDepth, treeBufs]
        have hb0 : bufsAt s.heap a' = bs := bufsAt_some hv hbs
        have hbs' : treeBufs (storeCell s a x).heap treeDepth v = some bs :=
          treeBufs_congr _ _ _ _ _ hbs (same bs fun b hb => (h.out a' b hc' (hb0 ▸ hb)).1)
        rw [hb0]
        exact bufsAt_some (by rw [e1]; exact hv) hbs'
  have hflat : ∀ a' b, IsCell (storeCell s a x) a' → b ∈ bufsAt (storeCell s a x).heap a' →
      ∀ {t : Option VTy} xs, (storeCell s a x).heap[b]? = some (some (.list t xs)) → ∀ y ∈ xs, ElemOk t y := by
    intro a' b hc' hb _ xs hxs y hy
    have hc'' := (hc a').mp hc'
    have hbc : ¬ IsCell s b := by
      by_cases e : a' = a
      · subst e; rw [hbA] at hb; exact (ho b hb).1
      · rw [(keep a' hc'' e).2] at hb; exact (h.out a' b hc'' hb).1
    have hne : a ≠ b := fun e => hbc (e ▸ ha)
    have e2 : (storeCell s a x).heap[b]? = s.heap[b]? := by rw [storeCell_heap]; simp [hne]
    rw [e2] at hxs
    by_cases e : a' = a
    · subst e; rw [hbA] at hb; exact (hfx b hb xs hxs y hy).ok
    · rw [(keep a' hc'' e).2] at hb; exact h.nolin a' b hc'' hb xs hxs y hy
  refine ⟨?_, ?_, ?_, ?_, fun a' hc' => h.capC a' ((hc a').mp hc'), ?_,
    by simp only [storeCell, Array.size_set!]; exact h.csz, ?_, ?_, ?_, hflat, hkont⟩
  rotate_left 5
  · intro a' n hc' hn
    rw [cellId_store s a a' x hsz] at hn
    show n < s.lins.size
    by_cases e : a' = a
    · simp only [e, ↓reduceIte] at hn; exact (hl n hn).1
    · simp only [e, ↓reduceIte] at hn; exact h.lid a' n ((hc a').mp hc') hn
  · intro a' n hc' hn
    rw [cellId_store s a a' x hsz] at hn
    show ∃ st, s.lins[n]? = some (st, true)
    by_cases e : a' = a
    · simp only [e, ↓reduceIte] at hn; exact (hl n hn).2.2
    · simp only [e, ↓reduceIte] at hn; exact h.lflag a' n ((hc a').mp hc') hn
  · intro a1 a2 n h1 h2 hn1 hn2
    rw [cellId_store s a a1 x hsz] at hn1
    rw [cellId_store s a a2 x hsz] at hn2
    by_cases e1 : a1 = a <;> by_cases e2 : a2 = a <;> simp only [e1, e2, ↓reduceIte] at hn1 hn2
    · rw [e1, e2]
    · exact absurd hn2 ((hl n hn1).2.1 a2 ((hc a2).mp h2) e2)
    · exact absurd hn1 ((hl n hn2).2.1 a1 ((hc a1).mp h1) e1)
    · exact h.luniq a1 a2 n ((hc a1).mp h1) ((hc a2).mp h2) hn1 hn2
  · intro a' hc' v hv
    by_cases e : a' = a
    · subst e; rw [hxa] at hv; cases hv
      rcases hx' with hx' | ⟨⟨t, rfl⟩, -⟩
      · simp [hx']
      · exact .inr ⟨t, rfl⟩
    · obtain ⟨e1, -⟩ := keep a' ((hc a').mp hc') e
      rw [e1] at hv
      rcases h.treeC a' ((hc a').mp hc') v hv with ⟨bs, hbs⟩ | ⟨tk, htk⟩
      rotate_left
      · exact .inr ⟨tk, htk⟩
      have hb0 : bufsAt s.heap a' = bs := bufsAt_some hv hbs
      rw [treeBufs_congr _ _ _ _ _ hbs (fun b hb => by
        rw [storeCell_heap]
        have : a ≠ b := fun e' => (h.out a' b ((hc a').mp hc') (hb0 ▸ hb)).1 (e' ▸ ha)
        simp [this])]
      exact .inl rfl
  · intro a' hc'
    by_cases e : a' = a
    · subst e; rw [hbA]; exact hn
    · rw [(keep a' ((hc a').mp hc') e).2]; exact h.nodup a' ((hc a').mp hc')
  · intro a1 a2 h1 h2 ne b hb1 hb2
    have h1' := (hc a1).mp h1
    have h2' := (hc a2).mp h2
    by_cases e1 : a1 = a
    · subst e1
      rw [hbA] at hb1
      rw [(keep a2 h2' (Ne.symm ne)).2] at hb2
      exact hd a2 h2' (Ne.symm ne) b hb1 hb2
    · rw [(keep a1 h1' e1).2] at hb1
      by_cases e2 : a2 = a
      · subst e2
        rw [hbA] at hb2
        exact hd a1 h1' e1 b hb2 hb1
      · rw [(keep a2 h2' e2).2] at hb2
        exact h.disj a1 a2 h1' h2' ne b hb1 hb2
  · intro a' b hc' hb
    have hc'' := (hc a').mp hc'
    have hsz' : (storeCell s a x).heap.size = s.heap.size := by simp [storeCell]
    rw [hsz']
    by_cases e : a' = a
    · subst e; rw [hbA] at hb; exact ho b hb
    · rw [(keep a' hc'' e).2] at hb; exact h.out a' b hc'' hb
  · intro a' b hc' hb
    have hc'' := (hc a').mp hc'
    show s.capture.getD b false = false
    by_cases e : a' = a
    · subst e; rw [hbA] at hb; exact hcp b hb
    · rw [(keep a' hc'' e).2] at hb; exact h.capB a' b hc'' hb

/-- A write of a task handle to a cell keeps the invariant (M10 part 3): a handle owns no
buffer and has no linear id. -/
theorem own_store_task {s : State} {a : Addr} (t : Nat) (h : OwnInv s) (ha : IsCell s a)
    (hsz : a < s.heap.size) : OwnInv (storeCell s a (.task t)) :=
  own_store h ha hsz (.inr ⟨⟨t, rfl⟩, rfl⟩) List.nodup_nil (fun _ _ _ _ hb => by cases hb)
    (fun _ hb => by cases hb) (fun _ hb => by cases hb) (linOk_none rfl) (fun _ hb => by cases hb)

/-- A write of a flat value to a cell keeps the invariant. -/
theorem own_store_flat {s : State} {a : Addr} {x : Val} (h : OwnInv s) (ha : IsCell s a)
    (hsz : a < s.heap.size) (hx : Flat x) (hl : LinOk s a x := by exact linOk_none rfl)
    (hkx : KontV s x := by kont_ok) :
    OwnInv (storeCell s a x) :=
  own_store h ha hsz (.inl (flat_tree _ hx)) List.nodup_nil (fun _ _ _ _ hb => by cases hb)
    (fun _ hb => by cases hb) (fun _ hb => by cases hb) hl (fun _ hb => by cases hb) hkx

theorem getD_push_false (xs : Array Bool) (n : Nat) :
    (xs.push false).getD n false = xs.getD n false := by
  simp only [Array.getD]
  by_cases h : n < xs.size
  · simp [h, Nat.lt_succ_of_lt h, Array.getElem_push_lt h]
  · by_cases h2 : n = xs.size
    · subst h2; simp
    · have : ¬ n < xs.size + 1 := by omega
      simp [h, this]

theorem heap_withTop' (s : State) (g : Frame) : (withTop s g).heap = s.heap := by
  unfold withTop; split <;> rfl

theorem kept_withTop' (s : State) (g : Frame) : (withTop s g).kept = s.kept := by
  unfold withTop; split <;> rfl

theorem capture_withTop' (s : State) (g : Frame) : (withTop s g).capture = s.capture := by
  unfold withTop; split <;> rfl

/-- An address with a capture flag is an address of the heap. -/
theorem lt_of_capture {s : State} {a : Addr} (hown : OwnInv s)
    (hc : s.capture.getD a false = true) : a < s.heap.size := by
  rw [← hown.csz]
  rcases Nat.lt_or_ge a s.capture.size with h | h
  · exact h
  · simp [Array.getD, Nat.not_lt.mpr h] at hc

/-- The capture flag of the new address of an allocation is `false`. -/
theorem capture_alloc_new {s : State} {v : Val} (h : OwnInv s) :
    (allocState s v).capture.getD s.heap.size false = false := by
  show (s.capture.push false).getD s.heap.size false = false
  rw [getD_push_false]
  simp only [Array.getD, ← h.csz, Nat.lt_irrefl, dite_false]

theorem isCellS_top {s : State} {f : Frame} {l : LocalId} {a : Addr} (ht : TopIs s f)
    (ha : f.cells[l]? = some (some a)) : IsCellS s a := by
  obtain ⟨fs, hfs⟩ := ht
  exact .inl ⟨.code f, by rw [hfs]; exact List.mem_cons_self .., l, (cellOf_code f l a).mpr ha⟩

theorem isCell_top {s : State} {f : Frame} {l : LocalId} {a : Addr} (ht : TopIs s f)
    (ha : f.cells[l]? = some (some a)) : IsCell s a := by
  obtain ⟨fs, hfs⟩ := ht
  exact .inl ⟨.code f, by rw [hfs]; exact List.mem_cons_self .., l, (cellOf_code f l a).mpr ha⟩

/-- A cell of a frame of a continuation is a cell of a state with the same
continuations. -/
theorem isCell_cont {s s' : State} {a : Addr} (hc : ContsSame s s')
    (h : ∃ w ∈ parkFrames s', ∃ l : LocalId, w.cellOf l = some a) : IsCell s a :=
  .inr (by rw [hc.park] at h; exact h)

/-- The cells of a state with the same frames and continuations. -/
theorem isCell_frames {s s' : State} {a : Addr} (hf : s'.frames = s.frames)
    (hc : ContsSame s s') (h : IsCell s' a) : IsCell s a := by
  rcases h with ⟨w, hw, l, hl⟩ | h
  · exact .inl ⟨w, hf ▸ hw, l, hl⟩
  · exact isCell_cont hc h

/-- With no frame in a continuation, a cell is a cell of a frame of the stack. -/
theorem IsCell.fr {s : State} {a : Addr} (h : IsCell s a) (hn : parkFrames s = []) :
    ∃ w ∈ s.frames, ∃ l : LocalId, w.cellOf l = some a := by
  rcases h with h | ⟨w, hw, -⟩
  · exact h
  · rw [hn] at hw; cases hw

theorem lins_withTop (s : State) (f : Frame) : (withTop s f).lins = s.lins := by
  unfold withTop; split <;> rfl

/-- The linear table stays the same: the default proof for the state changes of the
frame lemmas. -/
macro "lins_eq" : tactic =>
  `(tactic| first
    | rfl
    | (simp [lins_withTop, allocState, freeState, storeCell]; done)
    | simp_all [lins_withTop])

theorem conts_withTop (s : State) (f : Frame) : (withTop s f).conts = s.conts := by
  unfold withTop; split <;> rfl

theorem scopes_withTop (s : State) (f : Frame) : (withTop s f).scopes = s.scopes := by
  unfold withTop; split <;> rfl

theorem cur_withTop (s : State) (f : Frame) : (withTop s f).cur = s.cur := by
  unfold withTop; split <;> rfl

theorem tasks_withTop (s : State) (f : Frame) : (withTop s f).tasks = s.tasks := by
  unfold withTop; split <;> rfl

/-- The continuations stay the same (M9): the default proof for the state changes of
the frame lemmas. `Inv.lean` adds a rule that reads a `Calm` hypothesis. -/
syntax "conts_eq" : tactic
macro_rules
  | `(tactic| conts_eq) => `(tactic| first
    | rfl
    | (simp [conts_withTop, allocState, freeState, storeCell]; done)
    | (simp (config := { zetaDelta := true }) [conts_withTop, allocState, freeState, storeCell];
        done)
    | simp_all [conts_withTop])

macro_rules
  | `(tactic| cur_eq) => `(tactic| first
    | (simp [cur_withTop, allocState, freeState, storeCell]; done)
    | (simp (config := { zetaDelta := true }) [cur_withTop, allocState, freeState, storeCell];
        done))

macro_rules
  | `(tactic| tasks_eq) => `(tactic| first
    | (simp (config := { zetaDelta := true }) only [taskFrames_withTop] <;> rfl)
    | (simp [taskFrames_withTop, allocState, freeState, storeCell]; done)
    | (simp (config := { zetaDelta := true }) [taskFrames_withTop, allocState, freeState,
        storeCell]; done)
    | simp_all [taskFrames_withTop])

/-- The continuations stay the same up to `ContsSame` (M9): the default proof for the
state changes of the frame lemmas. `Inv.lean` adds rules that read a `Calm`
hypothesis. -/
syntax "conts_same" : tactic
macro_rules
  | `(tactic| conts_same) => `(tactic| first
    | exact contsSame_refl _
    | assumption
    | exact contsSame_of_eq (by conts_eq))

macro_rules
  | `(tactic| kmine) => `(tactic| exact ContsSame.kmine (by conts_same))

macro_rules
  | `(tactic| own_cz) => `(tactic| (apply ContsSame.le; assumption))
macro_rules
  | `(tactic| own_cz) => `(tactic|
      (apply Nat.le_of_eq; apply congrArg Array.size; apply Eq.symm; conts_eq; done))
macro_rules
  | `(tactic| own_cz) => `(tactic|
      (apply Nat.le_of_eq; rw [‹State.conts _ = State.conts _›]; first | done | rfl))

/-- Each record of the linear table stays, with its flag "has `on abort`" (U5f.4a). The
machine never changes the flag of a record: it pushes new records, and it changes only the
state of a record. -/
def LinsUp (s s' : State) : Prop :=
  ∀ (n : Nat) (e : LinSt × Bool), s.lins[n]? = some e → ∃ st, s'.lins[n]? = some (st, e.2)

theorem linsUp_refl (s : State) : LinsUp s s := fun _ e h => ⟨e.1, h⟩

theorem linsUp_of_eq {s s' : State} (e : s'.lins = s.lins) : LinsUp s s' :=
  fun _ x h => ⟨x.1, by rw [e]; exact h⟩

theorem lt_of_lins? {xs : Array (LinSt × Bool)} {a : Nat} {x : LinSt × Bool} (h : xs[a]? = some x) :
    a < xs.size := by
  rcases Nat.lt_or_ge a xs.size with h' | h'
  · exact h'
  · rw [Array.getElem?_eq_none h'] at h; cases h

theorem LinsUp.size {s s' : State} (h : LinsUp s s') : s.lins.size ≤ s'.lins.size := by
  by_cases hz : s.lins.size = 0
  · omega
  obtain ⟨st, hs⟩ := h (s.lins.size - 1) _ (Array.getElem?_eq_getElem (by omega))
  have := lt_of_lins? hs
  omega

theorem LinsUp.trans {s1 s2 s3 : State} (h1 : LinsUp s1 s2) (h2 : LinsUp s2 s3) :
    LinsUp s1 s3 := fun n e h => by
  obtain ⟨st, h'⟩ := h1 n e h
  exact h2 n (st, e.2) h'

theorem LinsUp.flag {s s' : State} (h : LinsUp s s') {n : Nat} {st : LinSt}
    (hn : s.lins[n]? = some (st, true)) : ∃ st', s'.lins[n]? = some (st', true) :=
  h n _ hn

theorem linsUp_push (s : State) (x : LinSt × Bool) :
    LinsUp s { s with lins := s.lins.push x } := fun n e h => by
  refine ⟨e.1, ?_⟩
  show (s.lins.push x)[n]? = _
  rw [Array.getElem?_push]; simp [Nat.ne_of_lt (lt_of_lins? h), h]

theorem linsUp_set (s : State) (m : Nat) (st : LinSt) (oa : Bool) (st0 : LinSt)
    (hm : s.lins[m]? = some (st0, oa)) : LinsUp s { s with lins := s.lins.set! m (st, oa) } :=
  fun n e h => by
    show ∃ st', (s.lins.set! m (st, oa))[n]? = some (st', e.2)
    by_cases e1 : m = n
    · subst e1; rw [hm] at h; cases h
      exact ⟨st, by simp [Array.set!, lt_of_lins? hm]⟩
    · exact ⟨e.1, by simp [Array.set!, e1, h]⟩

/-- The linear table keeps its records and flags: the default proof for the state changes
of the ownership lemmas. -/
macro "lins_le" : tactic =>
  `(tactic| first
    | exact linsUp_refl _
    | (apply linsUp_of_eq; simp [lins_withTop, allocState, freeState, storeCell]; done)
    | (apply linsUp_of_eq; lins_eq))

/-- The cells keep their live linear ids: the default proof when the linear table stays
the same. -/
macro "lin_keep" : tactic =>
  `(tactic| first
    | exact fun _ _ _ => linKeepAt_of_eq (by lins_eq)
    | exact fun _ _ _ _ _ => linKeepAt_of_eq (by lins_eq))

theorem cellId_congr {h h' : Array (Option Val)} {a : Addr} (e : h'[a]? = h[a]?) :
    cellId h' a = cellId h a := by
  unfold cellId; rw [e]

/-- An allocation of a value with no linear id keeps the linear id of each address. -/
theorem cellId_alloc (s : State) (v : Val) (hv : linIdOf v = none) (a : Addr) :
    cellId (allocState s v).heap a = cellId s.heap a := by
  rcases Nat.lt_or_ge a s.heap.size with hlt | hge
  · exact cellId_congr (by simp [allocState, Array.getElem?_push, Nat.ne_of_lt hlt])
  · have e0 : cellId s.heap a = none := by simp [cellId, Array.getElem?_eq_none hge]
    rw [e0]
    by_cases e : a = s.heap.size
    · subst e; simp [cellId, allocState, hv]
    · have : (allocState s v).heap[a]? = none := by
        simp [allocState, Array.getElem?_push, e, Array.getElem?_eq_none hge]
      simp [cellId, this]

/-- A free of address `a` leaves no linear id at `a` and keeps the others. -/
theorem cellId_free (s : State) (a b : Addr) :
    cellId (freeState s a).heap b = if b = a then none else cellId s.heap b := by
  unfold cellId
  simp only [freeState, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
  by_cases e : b = a
  · subst e; split <;> simp_all
  · simp [Ne.symm e, e]

/-- A change of the cells with the same heap and `kept` table: each new cell holds
no buffer, and no old cell owns it. -/
theorem own_cells {s s' : State} (h : OwnInv s) (hh : s'.heap = s.heap) (hk : s'.kept = s.kept)
    (hcp : s'.capture = s.capture)
    (hc : ∀ a, IsCell s' a → IsCell s a ∨
      ((∀ v, s.heap[a]? = some (some v) → treeBufs s.heap treeDepth v = some []) ∧
        (∀ a', IsCell s a' → a ∉ bufsAt s.heap a') ∧ s.capture.getD a false = false ∧
        cellId s.heap a = none ∧ ∀ k, s.heap[a]? = some (some (.kont k)) → k < s'.conts.size))
    (hlz : LinsUp s s' := by lins_le) (hcz : s.conts.size ≤ s'.conts.size := by own_cz) :
    OwnInv s' := by
  have nb : ∀ a, (∀ v, s.heap[a]? = some (some v) → treeBufs s.heap treeDepth v = some []) →
      bufsAt s.heap a = [] := by
    intro a hv
    unfold bufsAt
    split
    · rename_i v hv'; simp [hv v hv']
    · rfl
  refine ⟨fun a ha v hv => ?_, fun a ha => ?_, fun a a' ha ha' ne b hb hb' => ?_,
    fun a b ha hb => ?_, fun a ha => ?_, fun a b ha hb => ?_, by rw [hcp, hh]; exact h.csz,
    fun a n ha hn => ?_, fun a n ha hn => ?_, fun a b n ha hb hna hnb => ?_,
    fun a b ha hb _ xs hxs y hy => ?_, fun a k ha hv => ?_⟩
  rotate_left 6
  · rw [hh] at hn
    rcases hc a ha with ha | ⟨-, -, -, h0, -⟩
    · exact Nat.lt_of_lt_of_le (h.lid a n ha hn) hlz.size
    · rw [h0] at hn; cases hn
  · rw [hh] at hn
    rcases hc a ha with ha | ⟨-, -, -, h0, -⟩
    · obtain ⟨st, e⟩ := h.lflag a n ha hn; exact hlz.flag e
    · rw [h0] at hn; cases hn
  · rw [hh] at hna hnb
    rcases hc a ha with ha | ⟨-, -, -, h0, -⟩
    · rcases hc b hb with hb | ⟨-, -, -, h0', -⟩
      · exact h.luniq a b n ha hb hna hnb
      · rw [h0'] at hnb; cases hnb
    · rw [h0] at hna; cases hna
  · rw [hh] at hxs hb
    rcases hc a ha with ha | ⟨ha0, -, -, -⟩
    · exact h.nolin a b ha hb xs hxs y hy
    · rw [nb a ha0] at hb; cases hb
  · rw [hh] at hv
    rcases hc a ha with ha | ⟨-, -, -, -, h0⟩
    · exact Nat.lt_of_lt_of_le (h.kont a k ha hv) hcz
    · exact h0 k hv
  · rw [hh] at hv ⊢
    rcases hc a ha with ha | ⟨h0, -, -⟩
    · exact h.tree a ha v hv
    · simp [h0 v hv]
  · rw [hh]
    rcases hc a ha with ha | ⟨h0, -, -⟩
    · exact h.nodup a ha
    · rw [nb a h0]; exact List.nodup_nil
  · rw [hh] at hb hb'
    rcases hc a ha with ha | ⟨h0, -, -⟩
    · rcases hc a' ha' with ha' | ⟨h0', -, -⟩
      · exact h.disj a a' ha ha' ne b hb hb'
      · rw [nb a' h0'] at hb'; cases hb'
    · rw [nb a h0] at hb; cases hb
  · rw [hh] at hb ⊢
    rcases hc a ha with ha | ⟨h0, -, -⟩
    · obtain ⟨h1, h2, h3⟩ := h.out a b ha hb
      refine ⟨fun hb' => ?_, h2, by rw [hk]; exact h3⟩
      rcases hc b hb' with hb' | ⟨-, h4, -⟩
      · exact h1 hb'
      · exact h4 a ha hb
    · rw [nb a h0] at hb; cases hb
  · rw [hcp]
    rcases hc a ha with ha | ⟨-, -, hcf, -⟩
    · exact h.capC a ha
    · exact hcf
  · rw [hh] at hb; rw [hcp]
    rcases hc a ha with ha | ⟨h0, -, -⟩
    · exact h.capB a b ha hb
    · rw [nb a h0] at hb; cases hb

/-- An allocation of a flat value keeps the invariant. -/
theorem own_alloc {s : State} {v : Val} (h : OwnInv s) (hv : Flat v)
    (hl : linIdOf v = none := by exact rfl) (hkv : KontV s v := by kont_ok) :
    OwnInv (allocState s v) := by
  have hc : ∀ a, IsCell (allocState s v) a ↔ IsCell s a := fun _ => Iff.rfl
  have hget : ∀ b, b < s.heap.size → (allocState s v).heap[b]? = s.heap[b]? := by
    intro b hb; simp [allocState, Array.getElem?_push, Nat.ne_of_lt hb]
  have hnew : (allocState s v).heap[s.heap.size]? = some (some v) := by simp [allocState]
  -- The buffers of an old cell are below the old size, so they keep their contents.
  have keep : ∀ a, IsCell s a → bufsAt (allocState s v).heap a = bufsAt s.heap a := by
    intro a ha
    rcases Nat.lt_or_ge a s.heap.size with hlt | hge
    · cases hv' : s.heap[a]? with
      | none => simp only [bufsAt, hget a hlt, hv']
      | some o =>
        cases o with
        | none => simp only [bufsAt, hget a hlt, hv']
        | some w =>
          rcases h.treeC a ha w hv' with ⟨bs, hbs⟩ | ⟨tk, htk⟩
          rotate_left
          · subst htk; simp [bufsAt, hget a hlt, hv', treeDepth, treeBufs]
          have hb0 := bufsAt_some hv' hbs
          rw [hb0]
          refine bufsAt_some (by rw [hget a hlt]; exact hv') ?_
          exact treeBufs_congr _ _ _ _ _ hbs fun b hb =>
            hget b (h.out a b ha (hb0 ▸ hb)).2.1
    · have e0 : bufsAt s.heap a = [] := by
        simp [bufsAt, Array.getElem?_eq_none hge]
      rw [e0]
      rcases Nat.lt_or_ge a (s.heap.size + 1) with hlt | hge'
      · have : a = s.heap.size := Nat.le_antisymm (Nat.lt_succ_iff.mp hlt) hge
        subst this
        exact bufsAt_some hnew (flat_tree _ hv)
      · have : (allocState s v).heap.size ≤ a := by
          show (s.heap.push (some v)).size ≤ a; rw [Array.size_push]; exact hge'
        simp [bufsAt, Array.getElem?_eq_none this]
  have hflat : ∀ a b, IsCell (allocState s v) a → b ∈ bufsAt (allocState s v).heap a →
      ∀ {t : Option VTy} xs, (allocState s v).heap[b]? = some (some (.list t xs)) → ∀ y ∈ xs, ElemOk t y := by
    intro a b ha hb _ xs hxs
    have ha' := (hc a).mp ha
    rw [keep a ha'] at hb
    rw [hget b (h.out a b ha' hb).2.1] at hxs
    exact h.nolin a b ha' hb xs hxs
  have hkont : ∀ a k, IsCell (allocState s v) a →
      (allocState s v).heap[a]? = some (some (.kont k)) → k < (allocState s v).conts.size := by
    intro a k ha hw
    have ha' := (hc a).mp ha
    rcases Nat.lt_or_ge a s.heap.size with hlt | hge
    · rw [hget a hlt] at hw; exact h.kont a k ha' hw
    · rcases Nat.lt_or_ge a (s.heap.size + 1) with hlt | hge'
      · have : a = s.heap.size := Nat.le_antisymm (Nat.lt_succ_iff.mp hlt) hge
        subst this
        rw [hnew] at hw; cases hw
        exact hkv k rfl
      · have : (allocState s v).heap.size ≤ a := by
          show (s.heap.push (some v)).size ≤ a; rw [Array.size_push]; exact hge'
        rw [Array.getElem?_eq_none this] at hw; cases hw
  refine ⟨fun a ha w hw => ?_, fun a ha => ?_, fun a a' ha ha' ne b hb hb' => ?_,
    fun a b ha hb => ?_, fun a ha => ?_, fun a b ha hb => ?_, ?_,
    fun a n ha hn => ?_, fun a n ha hn => ?_, fun a b n ha hb hna hnb => ?_, hflat, hkont⟩
  rotate_left 7
  · rw [cellId_alloc s v hl] at hn; exact h.lid a n ((hc a).mp ha) hn
  · rw [cellId_alloc s v hl] at hn; exact h.lflag a n ((hc a).mp ha) hn
  · rw [cellId_alloc s v hl] at hna hnb
    exact h.luniq a b n ((hc a).mp ha) ((hc b).mp hb) hna hnb
  · have ha' := (hc a).mp ha
    rcases Nat.lt_or_ge a s.heap.size with hlt | hge
    · rw [hget a hlt] at hw
      rcases h.treeC a ha' w hw with ⟨bs, hbs⟩ | ⟨tk, htk⟩
      rotate_left
      · exact .inr ⟨tk, htk⟩
      have hb0 := bufsAt_some hw hbs
      rw [treeBufs_congr _ _ _ _ _ hbs fun b hb => hget b (h.out a b ha' (hb0 ▸ hb)).2.1]
      exact .inl rfl
    · rcases Nat.lt_or_ge a (s.heap.size + 1) with hlt | hge'
      · have : a = s.heap.size := Nat.le_antisymm (Nat.lt_succ_iff.mp hlt) hge
        subst this
        rw [hnew] at hw; cases hw
        rw [flat_tree _ hv]; exact .inl rfl
      · have : (allocState s v).heap.size ≤ a := by
          show (s.heap.push (some v)).size ≤ a; rw [Array.size_push]; exact hge'
        rw [Array.getElem?_eq_none this] at hw; cases hw
  · rw [keep a ((hc a).mp ha)]; exact h.nodup a ((hc a).mp ha)
  · rw [keep a ((hc a).mp ha)] at hb; rw [keep a' ((hc a').mp ha')] at hb'
    exact h.disj a a' ha ha' ne b hb hb'
  · rw [keep a ((hc a).mp ha)] at hb
    obtain ⟨h1, h2, h3⟩ := h.out a b ha hb
    refine ⟨h1, by show b < (s.heap.push (some v)).size; rw [Array.size_push]; exact Nat.lt_succ_of_lt h2, ?_⟩
    show (s.kept.push false).getD b false = false
    rw [getD_push_false]; exact h3
  · show (s.capture.push false).getD a false = false
    rw [getD_push_false]; exact h.capC a ((hc a).mp ha)
  · rw [keep a ((hc a).mp ha)] at hb
    show (s.capture.push false).getD b false = false
    rw [getD_push_false]; exact h.capB a b ((hc a).mp ha) hb
  · show (s.capture.push false).size = (s.heap.push (some v)).size
    simp only [Array.size_push, h.csz]

/-- An allocation of any value, when each cell is below the heap size: the new
address is not a cell (M6 part 4: a new buffer). -/
theorem own_alloc_lt {s : State} {v : Val} (h : OwnInv s)
    (hlt0 : ∀ a, IsCell s a → a < s.heap.size) :
    OwnInv (allocState s v) := by
  have hc : ∀ a, IsCell (allocState s v) a ↔ IsCell s a := fun _ => Iff.rfl
  have hget : ∀ b, b < s.heap.size → (allocState s v).heap[b]? = s.heap[b]? := by
    intro b hb; simp [allocState, Array.getElem?_push, Nat.ne_of_lt hb]
  -- The buffers of an old cell are below the old size, so they keep their contents.
  have keep : ∀ a, IsCell s a → bufsAt (allocState s v).heap a = bufsAt s.heap a := by
    intro a ha
    rcases Nat.lt_or_ge a s.heap.size with hlt | hge
    · cases hv' : s.heap[a]? with
      | none => simp only [bufsAt, hget a hlt, hv']
      | some o =>
        cases o with
        | none => simp only [bufsAt, hget a hlt, hv']
        | some w =>
          rcases h.treeC a ha w hv' with ⟨bs, hbs⟩ | ⟨tk, htk⟩
          rotate_left
          · subst htk; simp [bufsAt, hget a hlt, hv', treeDepth, treeBufs]
          have hb0 := bufsAt_some hv' hbs
          rw [hb0]
          refine bufsAt_some (by rw [hget a hlt]; exact hv') ?_
          exact treeBufs_congr _ _ _ _ _ hbs fun b hb =>
            hget b (h.out a b ha (hb0 ▸ hb)).2.1
    · have e0 : bufsAt s.heap a = [] := by
        simp [bufsAt, Array.getElem?_eq_none hge]
      exact absurd (hlt0 a ha) (Nat.not_lt.mpr hge)
  have hflat : ∀ a b, IsCell (allocState s v) a → b ∈ bufsAt (allocState s v).heap a →
      ∀ {t : Option VTy} xs, (allocState s v).heap[b]? = some (some (.list t xs)) → ∀ y ∈ xs, ElemOk t y := by
    intro a b ha hb _ xs hxs
    have ha' := (hc a).mp ha
    rw [keep a ha'] at hb
    rw [hget b (h.out a b ha' hb).2.1] at hxs
    exact h.nolin a b ha' hb xs hxs
  have hkont : ∀ a k, IsCell (allocState s v) a →
      (allocState s v).heap[a]? = some (some (.kont k)) → k < (allocState s v).conts.size := by
    intro a k ha hw
    have ha' := (hc a).mp ha
    rw [hget a (hlt0 a ha')] at hw; exact h.kont a k ha' hw
  refine ⟨fun a ha w hw => ?_, fun a ha => ?_, fun a a' ha ha' ne b hb hb' => ?_,
    fun a b ha hb => ?_, fun a ha => ?_, fun a b ha hb => ?_, ?_,
    fun a n ha hn => ?_, fun a n ha hn => ?_, fun a b n ha hb hna hnb => ?_, hflat, hkont⟩
  rotate_left 7
  · rw [cellId_congr (hget a (hlt0 a ((hc a).mp ha)))] at hn; exact h.lid a n ((hc a).mp ha) hn
  · rw [cellId_congr (hget a (hlt0 a ((hc a).mp ha)))] at hn; exact h.lflag a n ((hc a).mp ha) hn
  · rw [cellId_congr (hget a (hlt0 a ((hc a).mp ha)))] at hna
    rw [cellId_congr (hget b (hlt0 b ((hc b).mp hb)))] at hnb
    exact h.luniq a b n ((hc a).mp ha) ((hc b).mp hb) hna hnb
  · have ha' := (hc a).mp ha
    rcases Nat.lt_or_ge a s.heap.size with hlt | hge
    · rw [hget a hlt] at hw
      rcases h.treeC a ha' w hw with ⟨bs, hbs⟩ | ⟨tk, htk⟩
      rotate_left
      · exact .inr ⟨tk, htk⟩
      have hb0 := bufsAt_some hw hbs
      rw [treeBufs_congr _ _ _ _ _ hbs fun b hb => hget b (h.out a b ha' (hb0 ▸ hb)).2.1]
      exact .inl rfl
    · exact absurd (hlt0 a ha') (Nat.not_lt.mpr hge)
  · rw [keep a ((hc a).mp ha)]; exact h.nodup a ((hc a).mp ha)
  · rw [keep a ((hc a).mp ha)] at hb; rw [keep a' ((hc a').mp ha')] at hb'
    exact h.disj a a' ha ha' ne b hb hb'
  · rw [keep a ((hc a).mp ha)] at hb
    obtain ⟨h1, h2, h3⟩ := h.out a b ha hb
    refine ⟨h1, by show b < (s.heap.push (some v)).size; rw [Array.size_push]; exact Nat.lt_succ_of_lt h2, ?_⟩
    show (s.kept.push false).getD b false = false
    rw [getD_push_false]; exact h3
  · show (s.capture.push false).getD a false = false
    rw [getD_push_false]; exact h.capC a ((hc a).mp ha)
  · rw [keep a ((hc a).mp ha)] at hb
    show (s.capture.push false).getD b false = false
    rw [getD_push_false]; exact h.capB a b ((hc a).mp ha) hb
  · show (s.capture.push false).size = (s.heap.push (some v)).size
    simp only [Array.size_push, h.csz]

/-- A free of a cell keeps the invariant: no cell owns a cell. -/
theorem own_freeCell {s : State} {a : Addr} (h : OwnInv s) (ha : IsCell s a) :
    OwnInv (freeState s a) := by
  have hc : ∀ b, IsCell (freeState s a) b ↔ IsCell s b := fun _ => Iff.rfl
  have hget : ∀ b, b ≠ a → (freeState s a).heap[b]? = s.heap[b]? := by
    intro b hb
    simp only [freeState, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
    simp [Ne.symm hb]
  have hnone : ∀ v, (freeState s a).heap[a]? ≠ some (some v) := by
    intro v
    simp only [freeState, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
    split <;> simp_all
  have keep : ∀ b, IsCell s b → b ≠ a → bufsAt (freeState s a).heap b = bufsAt s.heap b := by
    intro b hb ne
    cases hv' : s.heap[b]? with
    | none => simp only [bufsAt, hget b ne, hv']
    | some o =>
      cases o with
      | none => simp only [bufsAt, hget b ne, hv']
      | some w =>
        rcases h.treeC b hb w hv' with ⟨bs, hbs⟩ | ⟨tk, htk⟩
        rotate_left
        · subst htk; simp [bufsAt, hget b ne, hv', treeDepth, treeBufs]
        have hb0 := bufsAt_some hv' hbs
        rw [hb0]
        refine bufsAt_some (by rw [hget b ne]; exact hv') ?_
        exact treeBufs_congr _ _ _ _ _ hbs fun x hx =>
          hget x fun e => (h.out b x hb (hb0 ▸ hx)).1 (e ▸ ha)
  have ea : bufsAt (freeState s a).heap a = [] := by
    unfold bufsAt
    split
    · rename_i v hv; exact absurd hv (hnone v)
    · rfl
  have kb : ∀ b, IsCell s b → bufsAt (freeState s a).heap b ⊆ bufsAt s.heap b := by
    intro b hb x hx
    by_cases e : b = a
    · subst e; rw [ea] at hx; cases hx
    · rw [keep b hb e] at hx; exact hx
  refine ⟨fun b hb w hw => ?_, fun b hb => ?_, fun b b' hb hb' ne x hx hx' => ?_,
    fun b x hb hx => ?_, fun b hb => h.capC b ((hc b).mp hb),
    fun b x hb hx => h.capB b x ((hc b).mp hb) (kb b hb hx),
    by simp only [freeState, Array.size_set!]; exact h.csz, fun b n hb hn => ?_,
    fun b n hb hn => ?_, fun b b' n hb hb' hn hn' => ?_, fun b x hb hx _ xs hxs y hy => ?_,
    fun b k hb hw => ?_⟩
  rotate_left 4
  · rw [cellId_free] at hn
    split at hn
    · cases hn
    · exact h.lid b n hb hn
  · rw [cellId_free] at hn
    split at hn
    · cases hn
    · exact h.lflag b n hb hn
  · rw [cellId_free] at hn hn'
    split at hn
    · cases hn
    · split at hn'
      · cases hn'
      · exact h.luniq b b' n hb hb' hn hn' 
  · have hx0 := kb b hb hx
    have hne : x ≠ a := fun e => (h.out b x hb hx0).1 (e ▸ ha)
    rw [hget x hne] at hxs
    exact h.nolin b x hb hx0 xs hxs y hy
  · by_cases e : b = a
    · subst e; exact absurd hw (hnone _)
    · rw [hget b e] at hw; exact h.kont b k hb hw
  · by_cases e : b = a
    · subst e; exact absurd hw (hnone w)
    · rw [hget b e] at hw
      rcases h.treeC b hb w hw with ⟨bs, hbs⟩ | ⟨tk, htk⟩
      rotate_left
      · exact .inr ⟨tk, htk⟩
      have hb0 := bufsAt_some hw hbs
      rw [treeBufs_congr _ _ _ _ _ hbs fun x hx =>
        hget x fun e' => (h.out b x hb (hb0 ▸ hx)).1 (e' ▸ ha)]
      exact .inl rfl
  · by_cases e : b = a
    · subst e; rw [ea]; exact List.nodup_nil
    · rw [keep b hb e]; exact h.nodup b hb
  · exact h.disj b b' hb hb' ne x (kb b hb hx) (kb b' hb' hx')
  · have := h.out b x hb (kb b hb hx)
    exact ⟨this.1, by simp [freeState]; exact this.2.1, this.2.2⟩

theorem isCell_withTop {s : State} {f g : Frame} {a : Addr} (ht : TopIs s f)
    (h : IsCell (withTop s g) a) :
    IsCell s a ∨ ∃ l : LocalId, g.cells[l]? = some (some a) := by
  obtain ⟨fs, hfs⟩ := ht
  rcases h with ⟨w, hw, l, hl⟩ | hk
  · simp only [withTop, hfs, List.mem_cons] at hw
    rcases hw with rfl | hw
    · exact Or.inr ⟨l, (cellOf_code g l a).mp hl⟩
    · exact Or.inl (.inl ⟨w, by rw [hfs]; exact List.mem_cons_of_mem _ hw, l, hl⟩)
  · refine Or.inl (.inr ?_)
    have : parkFrames (withTop s g) = parkFrames s := by
      unfold withTop; split <;> rfl
    rw [← this]; exact hk

/-- A cell after a change of the top frame to `g`, whose cells are cells of `f`. -/
theorem isCell_withTop_sub {s : State} {f g : Frame} {a : Addr} (ht : TopIs s f)
    (hg : ∀ (l : LocalId) (b : Addr), g.cells[l]? = some (some b) →
      ∃ l' : LocalId, f.cells[l']? = some (some b))
    (h : IsCell (withTop s g) a) : IsCell s a := by
  rcases isCell_withTop ht h with h | ⟨l, hl⟩
  · exact h
  · obtain ⟨l', hl'⟩ := hg l a hl
    exact isCell_top ht hl'

theorem bufsAt_alloc {s : State} {v : Val} {a : Addr} (h : OwnInv s) (hv : Flat v)
    (ha : IsCell s a) : bufsAt (allocState s v).heap a = bufsAt s.heap a := by
  have hget : ∀ b, b < s.heap.size → (allocState s v).heap[b]? = s.heap[b]? := by
    intro b hb; simp [allocState, Array.getElem?_push, Nat.ne_of_lt hb]
  have hnew : (allocState s v).heap[s.heap.size]? = some (some v) := by simp [allocState]
  rcases Nat.lt_or_ge a s.heap.size with hlt | hge
  · cases hv' : s.heap[a]? with
    | none => simp only [bufsAt, hget a hlt, hv']
    | some o =>
      cases o with
      | none => simp only [bufsAt, hget a hlt, hv']
      | some w =>
        rcases h.treeC a ha w hv' with ⟨bs, hbs⟩ | ⟨tk, htk⟩
        rotate_left
        · subst htk; simp [bufsAt, hget a hlt, hv', treeDepth, treeBufs]
        have hb0 := bufsAt_some hv' hbs
        rw [hb0]
        refine bufsAt_some (by rw [hget a hlt]; exact hv') ?_
        exact treeBufs_congr _ _ _ _ _ hbs fun b hb =>
          hget b (h.out a b ha (hb0 ▸ hb)).2.1
  · have e0 : bufsAt s.heap a = [] := by
      simp [bufsAt, Array.getElem?_eq_none hge]
    rw [e0]
    rcases Nat.lt_or_ge a (s.heap.size + 1) with hlt | hge'
    · have : a = s.heap.size := Nat.le_antisymm (Nat.lt_succ_iff.mp hlt) hge
      subst this
      exact bufsAt_some hnew (flat_tree _ hv)
    · have : (allocState s v).heap.size ≤ a := by
        show (s.heap.push (some v)).size ≤ a; rw [Array.size_push]; exact hge'
      simp [bufsAt, Array.getElem?_eq_none this]

/-- An allocation keeps the buffers of a cell below the heap size. -/
theorem bufsAt_alloc_lt {s : State} {v : Val} {a : Addr} (h : OwnInv s)
    (hlt0 : a < s.heap.size)
    (ha : IsCell s a) : bufsAt (allocState s v).heap a = bufsAt s.heap a := by
  have hget : ∀ b, b < s.heap.size → (allocState s v).heap[b]? = s.heap[b]? := by
    intro b hb; simp [allocState, Array.getElem?_push, Nat.ne_of_lt hb]
  rcases Nat.lt_or_ge a s.heap.size with hlt | hge
  · cases hv' : s.heap[a]? with
    | none => simp only [bufsAt, hget a hlt, hv']
    | some o =>
      cases o with
      | none => simp only [bufsAt, hget a hlt, hv']
      | some w =>
        rcases h.treeC a ha w hv' with ⟨bs, hbs⟩ | ⟨tk, htk⟩
        rotate_left
        · subst htk; simp [bufsAt, hget a hlt, hv', treeDepth, treeBufs]
        have hb0 := bufsAt_some hv' hbs
        rw [hb0]
        refine bufsAt_some (by rw [hget a hlt]; exact hv') ?_
        exact treeBufs_congr _ _ _ _ _ hbs fun b hb =>
          hget b (h.out a b ha (hb0 ▸ hb)).2.1
  · exact absurd hlt0 (Nat.not_lt.mpr hge)


/-- A heap that is the same below the old heap size keeps the buffers of a cell (stage C2). -/
theorem bufsAt_of_lt {s : State} {h' : Array (Option Val)} {a : Addr} (h : OwnInv s)
    (ha : IsCell s a) (hlt : a < s.heap.size) (hget : ∀ b, b < s.heap.size → h'[b]? = s.heap[b]?) :
    bufsAt h' a = bufsAt s.heap a := by
  cases hv' : s.heap[a]? with
  | none => simp only [bufsAt, hget a hlt, hv']
  | some o =>
    cases o with
    | none => simp only [bufsAt, hget a hlt, hv']
    | some w =>
      rcases h.treeC a ha w hv' with ⟨bs, hbs⟩ | ⟨tk, htk⟩
      rotate_left
      · subst htk; simp [bufsAt, hget a hlt, hv', treeDepth, treeBufs]
      have hb0 := bufsAt_some hv' hbs
      rw [hb0]
      refine bufsAt_some (by rw [hget a hlt]; exact hv') ?_
      exact treeBufs_congr _ _ _ _ _ hbs fun b hb =>
        hget b (h.out a b ha (hb0 ▸ hb)).2.1

theorem getD_set_other (xs : Array Bool) (n b : Nat) (x : Bool) (h : b ≠ n) :
    (xs.set! n x).getD b false = xs.getD b false := by
  simp only [Array.set!_eq_setIfInBounds, Array.getD_eq_getD_getElem?,
    Array.getElem?_setIfInBounds]
  simp [Ne.symm h]

/-- An allocation of a `ByRef` capture cell (`mkClosure`): a new address with the
capture flag keeps `OwnInv`. -/
theorem own_capAlloc {s : State} {v : Val} (h : OwnInv s)
    (hlt0 : ∀ a, IsCell s a → a < s.heap.size) :
    OwnInv { allocState s v with
      capture := (allocState s v).capture.set! s.heap.size true } := by
  have h' := own_alloc_lt (v := v) h hlt0
  refine ⟨h'.tree, h'.nodup, h'.disj, h'.out, fun a ha => ?_, fun a b ha hb => ?_, ?_,
    h'.lid, h'.lflag, h'.luniq, h'.nolin, h'.kont⟩
  · show ((allocState s v).capture.set! s.heap.size true).getD a false = false
    rw [getD_set_other _ _ _ _ (Nat.ne_of_lt (hlt0 a ha))]; exact h'.capC a ha
  · show ((allocState s v).capture.set! s.heap.size true).getD b false = false
    have hb' : b ∈ bufsAt s.heap a := bufsAt_alloc_lt h (hlt0 a ha) ha ▸ hb
    rw [getD_set_other _ _ _ _ (Nat.ne_of_lt (h.out a b ha hb').2.1)]; exact h'.capB a b ha hb
  · show ((allocState s v).capture.set! s.heap.size true).size = (allocState s v).heap.size
    rw [Array.size_set!]; exact h'.csz

/-- `Live l`: an allocation of a cell with no value that the top frame takes as the
cell of `l` keeps the invariant. -/
theorem own_live {s : State} {f : Frame} {l : LocalId} (h : OwnInv s) (ht : TopIs s f) :
    OwnInv (withTop (allocState s .moved) { f with cells := f.cells.set! l (some s.heap.size) }) := by
  have h1 := own_alloc h flat_moved
  refine own_cells h1 (heap_withTop' _ _) (kept_withTop' _ _) (capture_withTop' _ _)
    fun a ha => ?_
  rcases isCell_withTop (topIs_alloc s f _ ht) ha with ha | ⟨l', hl'⟩
  · exact Or.inl ha
  · simp only [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds] at hl'
    split at hl'
    · rename_i e
      subst e
      split at hl'
      · simp only [Option.some.injEq] at hl'
        subst hl'
        refine Or.inr ⟨fun v hv => ?_, fun a' ha' hn => ?_, capture_alloc_new h,
          by rw [cellId_some (v := .moved) (by simp [allocState])]; rfl,
          fun k hk => by simp [allocState] at hk⟩
        · have : (allocState s Val.moved).heap[s.heap.size]? = some (some .moved) := by
            simp [allocState]
          rw [this] at hv; cases hv; exact flat_tree _ flat_moved
        · rw [bufsAt_alloc h flat_moved ha'] at hn
          exact Nat.lt_irrefl _ (h.out a' _ ha' hn).2.1
      · simp at hl'
    · exact Or.inl (isCell_top (topIs_alloc s f _ ht) hl')

/-- `Dead l`: a free of the cell of `l`, which the top frame then drops, keeps the
invariant. -/
theorem own_dead {s : State} {f : Frame} {l : LocalId} {a : Addr} (h : OwnInv s) (ht : TopIs s f)
    (ha : f.cells[l]? = some (some a)) :
    OwnInv (withTop (freeState s a) { f with cells := f.cells.set! l none }) := by
  have h1 := own_freeCell h (isCell_top ht ha)
  refine own_cells h1 (heap_withTop' _ _) (kept_withTop' _ _) (capture_withTop' _ _)
    fun b hb => Or.inl ?_
  refine isCell_withTop_sub (topIs_free s f a ht) (fun l' b hb' => ⟨l', ?_⟩) hb
  simp only [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds] at hb'
  split at hb'
  · split at hb' <;> simp_all
  · exact hb'

/-- The invariant reads only the heap, the `kept` table and the frames. -/
theorem own_eq {s s' : State} (h : OwnInv s) (hh : s'.heap = s.heap) (hk : s'.kept = s.kept)
    (hcp : s'.capture = s.capture) (hf : s'.frames = s.frames)
    (hlz : LinsUp s s' := by lins_le)
    (hct : ContsSame s s' := by conts_same) : OwnInv s' :=
  own_cells h hh hk hcp (fun _ h => Or.inl (by
    rcases h with ⟨w, hw, l, hl⟩ | ⟨w, hw, l, hl⟩
    · exact .inl ⟨w, hf ▸ hw, l, hl⟩
    · exact .inr ⟨w, by rw [← hct.park]; exact hw, l, hl⟩)) hlz

/-- The cells after a change of the top frame to a frame with the same cells. -/
theorem isCell_same_top {s s' : State} {f g : Frame} {a : Addr} (ht : TopIs s f)
    (ht' : TopIs s' g) (hc : g.cells = f.cells) (htl : s'.frames.tail = s.frames.tail)
    (h : IsCell s' a) (hct : ContsSame s s' := by conts_same) : IsCell s a := by
  obtain ⟨fs, hfs⟩ := ht
  obtain ⟨gs, hgs⟩ := ht'
  rw [hfs] at htl; rw [hgs] at htl
  simp only [List.tail_cons] at htl
  subst htl
  rcases h with ⟨w, hw, l, hl⟩ | ⟨w, hw, l, hl⟩
  · rw [hgs, List.mem_cons] at hw
    rcases hw with rfl | hw
    · refine isCell_top ⟨_, hfs⟩ (l := l) ?_
      rw [← hc]; exact (cellOf_code g l a).mp hl
    · exact .inl ⟨w, by rw [hfs]; exact List.mem_cons_of_mem _ hw, l, hl⟩
  · exact .inr ⟨w, by rw [← hct.park]; exact hw, l, hl⟩

/-- A state that keeps the heap and the `kept` table below the old size, whose new
allocations hold flat values, and whose new cells are new allocations. -/
theorem own_extend {s S : State} (h : OwnInv s) (hsz : s.heap.size ≤ S.heap.size)
    (hold : ∀ a : Addr, a < s.heap.size →
      S.heap[a]? = s.heap[a]? ∧ S.kept.getD a false = s.kept.getD a false)
    (hnew : ∀ a : Addr, s.heap.size ≤ a → ∀ v, S.heap[a]? = some (some v) → Flat v)
    (hc : ∀ a, IsCell S a → IsCell s a ∨ s.heap.size ≤ a)
    (hcpC : ∀ a, IsCell S a → S.capture.getD a false = false)
    (hcpO : ∀ a : Addr, a < s.heap.size → S.capture.getD a false = s.capture.getD a false)
    (hcsz : S.capture.size = S.heap.size)
    (hlid : ∀ a n, IsCell S a → s.heap.size ≤ a → cellId S.heap a = some n →
      n < S.lins.size ∧ (∀ b, IsCell S b → b ≠ a → cellId S.heap b ≠ some n) ∧
        ∃ st, S.lins[n]? = some (st, true))
    (hlz : LinsUp s S)
    (hkn : ∀ a k, s.heap.size ≤ a → S.heap[a]? = some (some (.kont k)) → k < S.conts.size)
    (hcz : s.conts.size ≤ S.conts.size := by own_cz) : OwnInv S := by
  have newB : ∀ a : Addr, s.heap.size ≤ a → bufsAt S.heap a = [] := by
    intro a ha
    unfold bufsAt
    split
    · rename_i v hv; rw [flat_tree _ (hnew a ha v hv)]; rfl
    · rfl
  have oldB : ∀ a, IsCell s a → bufsAt S.heap a = bufsAt s.heap a := by
    intro a ha
    rcases Nat.lt_or_ge a s.heap.size with hlt | hge
    · cases hv' : s.heap[a]? with
      | none => simp only [bufsAt, (hold a hlt).1, hv']
      | some o =>
        cases o with
        | none => simp only [bufsAt, (hold a hlt).1, hv']
        | some w =>
          rcases h.treeC a ha w hv' with ⟨bs, hbs⟩ | ⟨tk, htk⟩
          rotate_left
          · subst htk; simp [bufsAt, (hold a hlt).1, hv', treeDepth, treeBufs]
          have hb0 := bufsAt_some hv' hbs
          rw [hb0]
          refine bufsAt_some (by rw [(hold a hlt).1]; exact hv') ?_
          exact treeBufs_congr _ _ _ _ _ hbs fun b hb =>
            (hold b (h.out a b ha (hb0 ▸ hb)).2.1).1
    · rw [newB a hge]
      simp [bufsAt, Array.getElem?_eq_none hge]
  -- The buffers of each cell of `S`: those of an old cell, or none.
  have sub : ∀ a, IsCell S a → ∀ b ∈ bufsAt S.heap a, IsCell s a ∧ b ∈ bufsAt s.heap a := by
    intro a ha b hb
    rcases hc a ha with ha' | hge
    · exact ⟨ha', by rw [← oldB a ha']; exact hb⟩
    · rw [newB a hge] at hb; cases hb
  have oldI : ∀ a, IsCell S a → a < s.heap.size → IsCell s a ∧ cellId S.heap a = cellId s.heap a :=
    fun a ha hlt => ⟨(hc a ha).resolve_right (Nat.not_le.mpr hlt), cellId_congr (hold a hlt).1⟩
  refine ⟨fun a ha v hv => ?_, fun a ha => ?_, fun a a' ha ha' ne b hb hb' => ?_,
    fun a b ha hb => ?_, hcpC, fun a b ha hb => ?_, hcsz, fun a n ha hn => ?_,
    fun a n ha hn => ?_, fun a b n ha hb hna hnb => ?_, fun a b ha hb _ xs hxs y hy => by
      obtain ⟨h1, hb1⟩ := sub a ha b hb
      rw [(hold b (h.out a b h1 hb1).2.1).1] at hxs
      exact h.nolin a b h1 hb1 xs hxs y hy, fun a k ha hv => by
      rcases Nat.lt_or_ge a s.heap.size with hlt | hge
      · rw [(hold a hlt).1] at hv
        exact Nat.lt_of_lt_of_le (h.kont a k ((hc a ha).resolve_right (Nat.not_le.mpr hlt)) hv) hcz
      · exact hkn a k hge hv⟩
  rotate_left 5
  · rcases Nat.lt_or_ge a s.heap.size with hlt | hge
    · obtain ⟨ha', e⟩ := oldI a ha hlt
      rw [e] at hn; exact Nat.lt_of_lt_of_le (h.lid a n ha' hn) hlz.size
    · exact (hlid a n ha hge hn).1
  · rcases Nat.lt_or_ge a s.heap.size with hlt | hge
    · obtain ⟨ha', e⟩ := oldI a ha hlt
      rw [e] at hn; obtain ⟨st, e2⟩ := h.lflag a n ha' hn; exact hlz.flag e2
    · exact (hlid a n ha hge hn).2.2
  · rcases Nat.lt_or_ge a s.heap.size with hlt | hge
    · rcases Nat.lt_or_ge b s.heap.size with hlt' | hge'
      · obtain ⟨ha', e⟩ := oldI a ha hlt
        obtain ⟨hb', e'⟩ := oldI b hb hlt'
        rw [e] at hna; rw [e'] at hnb
        exact h.luniq a b n ha' hb' hna hnb
      · by_cases ne : a = b
        · exact ne
        · exact absurd hna ((hlid b n hb hge' hnb).2.1 a ha ne)
    · by_cases ne : a = b
      · exact ne
      · exact absurd hnb ((hlid a n ha hge hna).2.1 b hb (Ne.symm ne))
  · rcases hc a ha with ha' | hge
    · rcases Nat.lt_or_ge a s.heap.size with hlt | hge
      · rw [(hold a hlt).1] at hv
        rcases h.treeC a ha' v hv with ⟨bs, hbs⟩ | ⟨tk, htk⟩
        rotate_left
        · exact .inr ⟨tk, htk⟩
        have hb0 := bufsAt_some hv hbs
        rw [treeBufs_congr _ _ _ _ _ hbs fun b hb => (hold b (h.out a b ha' (hb0 ▸ hb)).2.1).1]
        exact .inl rfl
      · rw [flat_tree _ (hnew a hge v hv)]; exact .inl rfl
    · rw [flat_tree _ (hnew a hge v hv)]; exact .inl rfl
  · rcases hc a ha with ha' | hge
    · rw [oldB a ha']; exact h.nodup a ha'
    · rw [newB a hge]; exact List.nodup_nil
  · obtain ⟨h1, hb1⟩ := sub a ha b hb
    obtain ⟨h2, hb2⟩ := sub a' ha' b hb'
    exact h.disj a a' h1 h2 ne b hb1 hb2
  · obtain ⟨h1, hb1⟩ := sub a ha b hb
    obtain ⟨o1, o2, o3⟩ := h.out a b h1 hb1
    refine ⟨fun hcb => ?_, Nat.lt_of_lt_of_le o2 hsz, by rw [(hold b o2).2]; exact o3⟩
    rcases hc b hcb with hcb | hge
    · exact o1 hcb
    · exact absurd (Nat.lt_of_lt_of_le o2 hge) (Nat.lt_irrefl _)
  · obtain ⟨h1, hb1⟩ := sub a ha b hb
    rw [hcpO b (h.out a b h1 hb1).2.1]
    exact h.capB a b h1 hb1

/-- Fewer cells, the same heap and `kept` table. -/
theorem own_sub {s s' : State} (h : OwnInv s) (hh : s'.heap = s.heap) (hk : s'.kept = s.kept)
    (hcp : s'.capture = s.capture)
    (hc : ∀ a, (∃ w ∈ s'.frames, ∃ l : LocalId, w.cellOf l = some a) →
      ∃ w ∈ s.frames, ∃ l : LocalId, w.cellOf l = some a)
    (hlz : LinsUp s s' := by lins_le)
    (hct : ContsSame s s' := by conts_same) : OwnInv s' :=
  own_cells h hh hk hcp (fun a ha => Or.inl (by
    rcases ha with ha | ha
    · exact .inl (hc a ha)
    · exact isCell_cont hct ha)) hlz

/-- `own_sub` where a cell of a frame of `s'` is a cell of `s` in a frame or in a
continuation (M9). -/
theorem own_subC {s s' : State} (h : OwnInv s) (hh : s'.heap = s.heap) (hk : s'.kept = s.kept)
    (hcp : s'.capture = s.capture)
    (hc : ∀ a, (∃ w ∈ s'.frames, ∃ l : LocalId, w.cellOf l = some a) → IsCell s a)
    (hlz : LinsUp s s' := by lins_le)
    (hct : ContsSame s s' := by conts_same) : OwnInv s' :=
  own_cells h hh hk hcp (fun a ha => Or.inl (by
    rcases ha with ha | ha
    · exact hc a ha
    · exact isCell_cont hct ha)) hlz

/-- Fewer cells, and a heap that changes only at the cells of `s` that are not cells
of `s'` and at their buffers (the cells of a frame that ends, a `Dead` cell). -/
theorem own_change {s s' : State} (h : OwnInv s) (hc : ∀ a, IsCell s' a → IsCell s a)
    (hk : s'.kept = s.kept) (hcp : s'.capture = s.capture) (hsz : s'.heap.size = s.heap.size)
    (hch : ∀ x : Addr, s'.heap[x]? ≠ s.heap[x]? → ¬ IsCell s' x ∧
      (IsCell s x ∨ ∃ a, IsCell s a ∧ ¬ IsCell s' a ∧ x ∈ bufsAt s.heap a))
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
    · rcases (hch b e).2 with hc' | ⟨a2, ha2, hn2, hb2⟩
      · exact absurd hc' (h.out a b (hc a ha) hb).1
      · have ne : a ≠ a2 := fun ee => hn2 (ee ▸ ha)
        exact absurd hb2 (h.disj a a2 (hc a ha) ha2 ne b hb)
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
    fun a b ha hb => ?_, fun a ha => ?_, fun a b ha hb => ?_, ?_, ?_, ?_, ?_,
    fun a b ha hb _ xs hxs y hy => by
      rw [keepB a ha] at hb; rw [keepAt a ha b hb] at hxs
      exact h.nolin a b (hc a ha) hb xs hxs y hy, fun a k ha hv => by
      rw [same a ha] at hv
      exact Nat.lt_of_lt_of_le (h.kont a k (hc a ha) hv) hcz⟩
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
  · rw [hcp]; exact h.capC a (hc a ha)
  · rw [keepB a ha] at hb; rw [hcp]; exact h.capB a b (hc a ha) hb
  · rw [hcp, hsz]; exact h.csz
  · intro a n ha hn
    rw [cellId_congr (same a ha)] at hn
    exact Nat.lt_of_lt_of_le (h.lid a n (hc a ha) hn) hlz.size
  · intro a n ha hn
    rw [cellId_congr (same a ha)] at hn
    obtain ⟨st, e⟩ := h.lflag a n (hc a ha) hn
    exact hlz.flag e
  · intro a b n ha hb hna hnb
    rw [cellId_congr (same a ha)] at hna
    rw [cellId_congr (same b hb)] at hnb
    exact h.luniq a b n (hc a ha) (hc b hb) hna hnb

end Weft.Safety
