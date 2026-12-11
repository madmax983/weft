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
  data_tree h flatDepth treeDepth v hv (by simp [treeDepth])

theorem storeCell_heap (s : State) (a b : Addr) (x : Val) :
    (storeCell s a x).heap[b]? = if a = b ∧ a < s.heap.size then some (some x) else s.heap[b]? := by
  simp only [storeCell, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
  by_cases e : a = b
  · subst e
    by_cases ha : a < s.heap.size
    · simp [ha]
    · simp [ha]
  · simp [e]

/-- A write of a value `x` to cell `a`. The buffers `bx` of `x` are all different, no
other cell owns them, and none is a cell; then the invariant holds after the write. -/
theorem own_store {s : State} {a : Addr} {x : Val} {bx : List Addr} (h : OwnInv s)
    (ha : IsCell s a) (hsz : a < s.heap.size) (hx : treeBufs s.heap treeDepth x = some bx)
    (hn : bx.Nodup) (hd : ∀ a', IsCell s a' → a' ≠ a → ∀ b ∈ bx, b ∉ bufsAt s.heap a')
    (ho : ∀ b ∈ bx, ¬ IsCell s b ∧ b < s.heap.size ∧ s.kept.getD b false = false) :
    OwnInv (storeCell s a x) := by
  have hc : ∀ b, IsCell (storeCell s a x) b ↔ IsCell s b := fun _ => Iff.rfl
  -- The buffers of `x` and of each other cell keep their contents.
  have same : ∀ bs : List Addr, (∀ b ∈ bs, ¬ IsCell s b) →
      SameAt s.heap (storeCell s a x).heap bs := by
    intro bs hbs b hb
    rw [storeCell_heap]
    have : a ≠ b := fun e => hbs b hb (e ▸ ha)
    simp [this]
  have hx' : treeBufs (storeCell s a x).heap treeDepth x = some bx :=
    treeBufs_congr _ _ _ _ _ hx (same bx fun b hb => (ho b hb).1)
  have hxa : (storeCell s a x).heap[a]? = some (some x) := by
    rw [storeCell_heap]; simp [hsz]
  have hbA : bufsAt (storeCell s a x).heap a = bx := bufsAt_some hxa hx'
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
        obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.mp (h.tree a' hc' v hv)
        have hb0 : bufsAt s.heap a' = bs := bufsAt_some hv hbs
        have hbs' : treeBufs (storeCell s a x).heap treeDepth v = some bs :=
          treeBufs_congr _ _ _ _ _ hbs (same bs fun b hb => (h.out a' b hc' (hb0 ▸ hb)).1)
        rw [hb0]
        exact bufsAt_some (by rw [e1]; exact hv) hbs'
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a' hc' v hv
    by_cases e : a' = a
    · subst e; rw [hxa] at hv; cases hv; simp [hx']
    · obtain ⟨e1, -⟩ := keep a' ((hc a').mp hc') e
      rw [e1] at hv
      obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.mp (h.tree a' ((hc a').mp hc') v hv)
      have hb0 : bufsAt s.heap a' = bs := bufsAt_some hv hbs
      rw [treeBufs_congr _ _ _ _ _ hbs (fun b hb => by
        rw [storeCell_heap]
        have : a ≠ b := fun e' => (h.out a' b ((hc a').mp hc') (hb0 ▸ hb)).1 (e' ▸ ha)
        simp [this])]
      rfl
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

/-- A write of a flat value to a cell keeps the invariant. -/
theorem own_store_flat {s : State} {a : Addr} {x : Val} (h : OwnInv s) (ha : IsCell s a)
    (hsz : a < s.heap.size) (hx : Flat x) : OwnInv (storeCell s a x) :=
  own_store h ha hsz (flat_tree _ hx) List.nodup_nil (fun _ _ _ _ hb => by cases hb)
    (fun _ hb => by cases hb)

theorem getD_push_false (xs : Array Bool) (n : Nat) :
    (xs.push false).getD n false = xs.getD n false := by
  simp only [Array.getD]
  by_cases h : n < xs.size
  · simp [h, Nat.lt_succ_of_lt h, Array.getElem_push_lt h]
  · by_cases h2 : n = xs.size
    · subst h2; simp
    · have : ¬ n < xs.size + 1 := by omega
      simp [h, this]

theorem isCell_top {s : State} {f : Frame} {l : LocalId} {a : Addr} (ht : TopIs s f)
    (ha : f.cells[l]? = some (some a)) : IsCell s a := by
  obtain ⟨fs, hfs⟩ := ht
  exact ⟨.code f, by rw [hfs]; exact List.mem_cons_self .., l, (cellOf_code f l a).mpr ha⟩

/-- A change of the cells with the same heap and `kept` table: each new cell holds
no buffer, and no old cell owns it. -/
theorem own_cells {s s' : State} (h : OwnInv s) (hh : s'.heap = s.heap) (hk : s'.kept = s.kept)
    (hc : ∀ a, IsCell s' a → IsCell s a ∨
      ((∀ v, s.heap[a]? = some (some v) → treeBufs s.heap treeDepth v = some []) ∧
        ∀ a', IsCell s a' → a ∉ bufsAt s.heap a')) : OwnInv s' := by
  have nb : ∀ a, (∀ v, s.heap[a]? = some (some v) → treeBufs s.heap treeDepth v = some []) →
      bufsAt s.heap a = [] := by
    intro a hv
    unfold bufsAt
    split
    · rename_i v hv'; simp [hv v hv']
    · rfl
  refine ⟨fun a ha v hv => ?_, fun a ha => ?_, fun a a' ha ha' ne b hb hb' => ?_,
    fun a b ha hb => ?_⟩
  · rw [hh] at hv ⊢
    rcases hc a ha with ha | ⟨h0, -⟩
    · exact h.tree a ha v hv
    · simp [h0 v hv]
  · rw [hh]
    rcases hc a ha with ha | ⟨h0, -⟩
    · exact h.nodup a ha
    · rw [nb a h0]; exact List.nodup_nil
  · rw [hh] at hb hb'
    rcases hc a ha with ha | ⟨h0, -⟩
    · rcases hc a' ha' with ha' | ⟨h0', -⟩
      · exact h.disj a a' ha ha' ne b hb hb'
      · rw [nb a' h0'] at hb'; cases hb'
    · rw [nb a h0] at hb; cases hb
  · rw [hh] at hb ⊢
    rcases hc a ha with ha | ⟨h0, -⟩
    · obtain ⟨h1, h2, h3⟩ := h.out a b ha hb
      refine ⟨fun hb' => ?_, h2, by rw [hk]; exact h3⟩
      rcases hc b hb' with hb' | ⟨-, h4⟩
      · exact h1 hb'
      · exact h4 a ha hb
    · rw [nb a h0] at hb; cases hb

/-- An allocation of a flat value keeps the invariant. -/
theorem own_alloc {s : State} {v : Val} (h : OwnInv s) (hv : Flat v) :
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
          obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.mp (h.tree a ha w hv')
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
  refine ⟨fun a ha w hw => ?_, fun a ha => ?_, fun a a' ha ha' ne b hb hb' => ?_,
    fun a b ha hb => ?_⟩
  · have ha' := (hc a).mp ha
    rcases Nat.lt_or_ge a s.heap.size with hlt | hge
    · rw [hget a hlt] at hw
      obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.mp (h.tree a ha' w hw)
      have hb0 := bufsAt_some hw hbs
      rw [treeBufs_congr _ _ _ _ _ hbs fun b hb => hget b (h.out a b ha' (hb0 ▸ hb)).2.1]
      rfl
    · rcases Nat.lt_or_ge a (s.heap.size + 1) with hlt | hge'
      · have : a = s.heap.size := Nat.le_antisymm (Nat.lt_succ_iff.mp hlt) hge
        subst this
        rw [hnew] at hw; cases hw
        rw [flat_tree _ hv]; rfl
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
        obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.mp (h.tree b hb w hv')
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
    fun b x hb hx => ?_⟩
  · by_cases e : b = a
    · subst e; exact absurd hw (hnone w)
    · rw [hget b e] at hw
      obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.mp (h.tree b hb w hw)
      have hb0 := bufsAt_some hw hbs
      rw [treeBufs_congr _ _ _ _ _ hbs fun x hx =>
        hget x fun e' => (h.out b x hb (hb0 ▸ hx)).1 (e' ▸ ha)]
      rfl
  · by_cases e : b = a
    · subst e; rw [ea]; exact List.nodup_nil
    · rw [keep b hb e]; exact h.nodup b hb
  · exact h.disj b b' hb hb' ne x (kb b hb hx) (kb b' hb' hx')
  · have := h.out b x hb (kb b hb hx)
    exact ⟨this.1, by simp [freeState]; exact this.2.1, this.2.2⟩

end Weft.Safety
