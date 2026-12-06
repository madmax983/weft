/-
Finite maps as association lists.

The machine of stage M2 keeps its cells, its heap and its tables in these maps.
A key that is in the list two times is not a problem: `get?` reads the first
entry, and `set` replaces the first entry or adds a new entry at the front.
-/
namespace Weft

/-- A finite map from `α` to `β`, as a list of pairs. -/
structure Assoc (α : Type) (β : Type) where
  /-- The entries. The first entry of a key is its value. -/
  entries : List (α × β)
  deriving Repr, Inhabited

namespace Assoc

variable {α β : Type} [DecidableEq α]

/-- The map with no entries. -/
def empty : Assoc α β := ⟨[]⟩

/-- The value of the first entry of `k`, if one exists. -/
def get? (m : Assoc α β) (k : α) : Option β :=
  match m.entries.find? (fun e => e.1 == k) with
  | some e => some e.2
  | none => none

/-- Replaces the value of `k`, or adds `k` with the value `v`. -/
def set (m : Assoc α β) (k : α) (v : β) : Assoc α β :=
  ⟨(k, v) :: m.entries.filter (fun e => !(e.1 == k))⟩

/-- Removes each entry of `k`. -/
def erase (m : Assoc α β) (k : α) : Assoc α β :=
  ⟨m.entries.filter (fun e => !(e.1 == k))⟩

/-- `k` has a value. -/
def contains (m : Assoc α β) (k : α) : Bool := (m.get? k).isSome

@[simp] theorem get?_empty (k : α) : (empty : Assoc α β).get? k = none := by
  simp [empty, get?]

@[simp] theorem get?_set_same (m : Assoc α β) (k : α) (v : β) :
    (m.set k v).get? k = some v := by
  simp [set, get?]

private theorem find?_filter_ne (l : List (α × β)) (k j : α) (h : j ≠ k) :
    (l.filter (fun e => !(e.1 == k))).find? (fun e => e.1 == j) =
      l.find? (fun e => e.1 == j) := by
  induction l with
  | nil => rfl
  | cons e t ih =>
    rcases e with ⟨a, b⟩
    by_cases hk : a = k
    · subst hk
      have hj : (a == j) = false := by simpa using (Ne.symm h)
      simp [hj, ih]
    · have hk' : (a == k) = false := by simpa using hk
      by_cases hj : a = j
      · subst hj; simp [hk']
      · have hj' : (a == j) = false := by simpa using hj
        simp [hk', hj', ih]

@[simp] theorem get?_set_other (m : Assoc α β) (k j : α) (v : β) (h : j ≠ k) :
    (m.set k v).get? j = m.get? j := by
  have hkj : (k == j) = false := by simpa using (Ne.symm h)
  simp only [set, get?, List.find?_cons, hkj]
  rw [find?_filter_ne m.entries k j h]

@[simp] theorem get?_erase_same (m : Assoc α β) (k : α) : (m.erase k).get? k = none := by
  simp only [erase, get?]
  have : (m.entries.filter (fun e => !(e.1 == k))).find? (fun e => e.1 == k) = none := by
    rw [List.find?_eq_none]
    intro e he
    simp only [List.mem_filter] at he
    simpa using he.2
  rw [this]

@[simp] theorem get?_erase_other (m : Assoc α β) (k j : α) (h : j ≠ k) :
    (m.erase k).get? j = m.get? j := by
  simp only [erase, get?]
  rw [find?_filter_ne m.entries k j h]

theorem contains_iff (m : Assoc α β) (k : α) : m.contains k = true ↔ ∃ v, m.get? k = some v := by
  simp [contains, Option.isSome_iff_exists]

end Assoc
end Weft
