/-
The items of a parallel chain (ADR 0029, stage F3).

A chain `v.par_iter()` or `v.par_chunks(size)` runs one task for each item. Item `i` is the
part `[lo + i * size, min (lo + (i + 1) * size) hi)` of the elements `[lo, hi)` of the source
(`itemRange`), and there are `itemCount lo hi size` items. The machine gives the slices of
`itemRange` to the tasks (`Weft.Sem.fanItems`).

The checker does not see `n` tasks. It sees a `fork` of two branches over a split of the
source (`docs/ir.md` 5.29): the first branch gets an item of the low side, the second branch an
item of the high side. The facts do not read the split point, so they hold for each split
point. This file proves that this is enough:

* each pair of items has a split point with one item on each side (`split_between`);
* the items are disjoint and cover the source (`itemRange_disjoint`, `itemRange_cover`);
* a race of `n` tasks is a race of two of them, and a check of each split excludes it
  (`no_race_of_splits`);
* the same holds for the levels of the tree of a `reduce` (`treePairs`, `no_race_tree`).

The facts of the steps do not depend on which item they get: the two branches have the same
steps, and each item task runs a copy of the closure of the last branch with only its slice
captures changed (`Weft.Sem.setCapture`). This file takes that as the hypothesis of the
access function `acc`: the accesses of a task depend only on its item index.
-/

namespace Weft.Sem

/-- The number of items of a chain over the elements `[lo, hi)` with items of `size`
elements (`fan_items`): `⌈(hi - lo) / size⌉`. -/
def itemCount (lo hi size : Nat) : Nat := (hi - lo + size - 1) / size

/-- The elements of item `i`: `[lo + i * size, min (lo + i * size + size) hi)`. -/
def itemRange (lo hi size i : Nat) : Nat × Nat :=
  (lo + i * size, min (lo + i * size + size) hi)

/-- Element `x` is in the range `r`. -/
def InRange (r : Nat × Nat) (x : Nat) : Prop := r.1 ≤ x ∧ x < r.2

theorem itemCount_lt {lo hi size i : Nat} (hs : 0 < size) (hi' : i < itemCount lo hi size) :
    lo + i * size < hi := by
  unfold itemCount at hi'
  have h := (Nat.le_div_iff_mul_le hs).mp (Nat.succ_le_of_lt hi')
  rw [Nat.succ_mul] at h
  generalize i * size = m at h ⊢
  omega

/-- Each item has at least one element and lies in `[lo, hi)`. -/
theorem itemRange_sub {lo hi size i : Nat} (hs : 0 < size) (hi' : i < itemCount lo hi size) :
    lo ≤ (itemRange lo hi size i).1 ∧ (itemRange lo hi size i).1 < (itemRange lo hi size i).2 ∧
      (itemRange lo hi size i).2 ≤ hi := by
  have := itemCount_lt hs hi'
  simp only [itemRange]
  omega

/-- Two items with other numbers have no element in common. -/
theorem itemRange_disjoint {lo hi size i j x : Nat} (hij : i ≠ j)
    (hx : InRange (itemRange lo hi size i) x) : ¬ InRange (itemRange lo hi size j) x := by
  simp only [InRange, itemRange] at hx ⊢
  rintro ⟨h1, h2⟩
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · have : (i + 1) * size ≤ j * size := Nat.mul_le_mul_right size h
    rw [Nat.succ_mul] at this
    omega
  · have : (j + 1) * size ≤ i * size := Nat.mul_le_mul_right size h
    rw [Nat.succ_mul] at this
    omega

/-- Each element of `[lo, hi)` is in an item. -/
theorem itemRange_cover {lo hi size x : Nat} (hs : 0 < size) (h1 : lo ≤ x) (h2 : x < hi) :
    ∃ i, i < itemCount lo hi size ∧ InRange (itemRange lo hi size i) x := by
  have hd := Nat.div_add_mod (x - lo) size
  have hm := Nat.mod_lt (x - lo) hs
  generalize (x - lo) / size = q at hd ⊢
  generalize (x - lo) % size = r at hd hm
  refine ⟨q, ?_, ?_⟩
  · unfold itemCount
    apply (Nat.le_div_iff_mul_le hs).mpr
    rw [Nat.succ_mul, Nat.mul_comm]
    omega
  · simp only [InRange, itemRange]
    rw [Nat.mul_comm] at hd
    omega

/-- A split between two items: for items `i < j`, the split point `lo + (i + 1) * size` of the
elements has item `i` on its low side and item `j` on its high side. -/
theorem split_between {lo hi size i j : Nat} (hs : 0 < size) (hij : i < j)
    (hj : j < itemCount lo hi size) :
    (itemRange lo hi size i).2 ≤ lo + (i + 1) * size ∧
      lo + (i + 1) * size ≤ (itemRange lo hi size j).1 ∧ lo + (i + 1) * size ≤ hi := by
  have h1 := itemCount_lt hs hj
  have h2 : (i + 1) * size ≤ j * size := Nat.mul_le_mul_right size hij
  simp only [itemRange]
  rw [Nat.succ_mul] at h2 ⊢
  omega

section Race

variable {α : Type} (C : α → α → Prop)

/-- A race of the tasks of a chain of `n` items: the accesses `acc i` and `acc j` of two tasks
with other numbers conflict (`C`). A race is always one of two tasks. -/
def ChainRace (n : Nat) (acc : Nat → α) : Prop :=
  ∃ i j, i < n ∧ j < n ∧ i ≠ j ∧ C (acc i) (acc j)

/-- What the facts of the `fork` of a chain give, for each split point `k`: an item `i` of the
low side (`i < k`) and an item `j` of the high side (`k ≤ j`) do not conflict, in either
order, as the two branches run at the same time. The facts do not read `k`. -/
def SplitsOk (n : Nat) (acc : Nat → α) : Prop :=
  ∀ k i j, i < k → k ≤ j → j < n → ¬ C (acc i) (acc j) ∧ ¬ C (acc j) (acc i)

/-- The main claim of stage F3: if the check of the two branches holds for each split, then
no two of the `n` tasks of the chain race. -/
theorem no_race_of_splits {n : Nat} {acc : Nat → α} (h : SplitsOk C n acc) :
    ¬ ChainRace C n acc := by
  rintro ⟨i, j, hi, hj, hij, hc⟩
  rcases Nat.lt_or_gt_of_ne hij with hl | hl
  · exact (h j i j hl (Nat.le_refl _) hj).1 hc
  · exact (h i j i hl (Nat.le_refl _) hi).2 hc

/-- The split at item `k` is a split of the elements: the items of the low side are in
`[lo, lo + k * size)`, and the items of the high side are in `[lo + k * size, hi)`. So the
facts of the `fork` over `split_mut(lo + k * size)` are about these two sides. -/
theorem split_sides {lo hi size k i j : Nat} (hs : 0 < size) (hik : i < k) (hkj : k ≤ j)
    (hj : j < itemCount lo hi size) :
    (itemRange lo hi size i).2 ≤ lo + k * size ∧ lo + k * size ≤ (itemRange lo hi size j).1 ∧
      lo + k * size ≤ hi := by
  have h1 := itemCount_lt hs hj
  have h2 : (i + 1) * size ≤ k * size := Nat.mul_le_mul_right size hik
  have h3 : k * size ≤ j * size := Nat.mul_le_mul_right size hkj
  simp only [itemRange]
  rw [Nat.succ_mul] at h2
  omega

/-- The number of tasks of a level of the tree of a `reduce` over `m` values: one for each
pair of neighbours (`tree_level`). -/
def treePairs (m : Nat) : Nat := m / 2

/-- The number of values of the next level: the result of each pair, and the last value if it
has no neighbour. -/
def treeNext (m : Nat) : Nat := m / 2 + m % 2

/-- The tree ends: a level with two values or more has fewer values after it. Its shape comes
from `m` only. -/
theorem treeNext_lt {m : Nat} (h : 2 ≤ m) : treeNext m < m := by
  unfold treeNext
  omega

/-- The tasks of a level of the tree of a `reduce` do not race: the facts of the second
`fork` are those of two calls of `g` on any two values of the list, so they hold for each
split of the pairs. -/
theorem no_race_tree {m : Nat} {acc : Nat → α} (h : SplitsOk C (treePairs m) acc) :
    ¬ ChainRace C (treePairs m) acc :=
  no_race_of_splits C h

end Race

end Weft.Sem
