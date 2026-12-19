/-
The binds of the upvar locals of a body (Track M, stage M10, step R2).

`bindsFor` gives each upvar local of the child body the cell of its source local in the
site frame. With no view of a source local, the binds are `siteBinds`: the pairs
`sitePairs` (local, cell), in the order of `bindsFor`, as `.cell` binds.
-/
import Weft.Safety.Lent
import Weft.Safety.Entry

namespace Weft.Safety

open Weft.Sem Weft.IR

/-- The source local of an upvar local `l` of body `cb`. -/
def upOf (cb : Body) (l : LocalId) : Option LocalId :=
  match cb.locals[l]?.map (·.kind) with
  | some (LocalKind.Upvar x) => some x
  | _ => none

theorem upvarL_of_upOf {cb : Body} {l x : LocalId} (h : upOf cb l = some x) :
    upvarL cb l = true := by
  unfold upOf at h; unfold upvarL
  revert h
  generalize cb.locals[l]?.map (·.kind) = ok
  rcases ok with _ | k
  · simp
  · cases k <;> simp

theorem upOf_of_upvarL {cb : Body} {l : LocalId} (h : upvarL cb l = true) :
    ∃ x, upOf cb l = some x := by
  unfold upOf; unfold upvarL at h
  revert h
  generalize cb.locals[l]?.map (·.kind) = ok
  rcases ok with _ | k
  · simp
  · cases k <;> simp

theorem upOf_lt {cb : Body} {l x : LocalId} (h : upOf cb l = some x) : l < cb.locals.size := by
  unfold upOf at h
  cases e : cb.locals[l]? with
  | none => rw [e] at h; cases h
  | some _ => exact lt_of_getElem? e

theorem isEnvL_of_upOf {cb : Body} {l x : LocalId} (h : upOf cb l = some x) :
    isEnvL cb l = false := by
  unfold upOf at h; unfold isEnvL
  revert h
  generalize cb.locals[l]?.map (·.kind) = ok
  rcases ok with _ | k
  · simp
  · cases k <;> simp

/-- The cell of local `x` of the site frame `f` (`0` if it has none). -/
def siteCell (f : Frame) (x : LocalId) : Addr :=
  match f.cells[x]? with
  | some (some a) => a
  | _ => 0

theorem siteCell_eq {f : Frame} {x : LocalId} {a : Addr} (h : f.cells[x]? = some (some a)) :
    siteCell f x = a := by
  simp [siteCell, h]

/-- One step of `sitePairs`. -/
def pairStep (cb : Body) (f : Frame) (out : List (LocalId × Addr)) (l : LocalId) :
    List (LocalId × Addr) :=
  match upOf cb l with
  | some x => (l, siteCell f x) :: out
  | none => out

/-- The upvar locals of `cb` with the cells of the site frame `f`, in the order of
`bindsFor` (the last local first). -/
def sitePairs (cb : Body) (f : Frame) : List (LocalId × Addr) :=
  (List.range cb.locals.size).foldl (pairStep cb f) []

/-- The binds that `bindsFor` gives. -/
def siteBinds (cb : Body) (f : Frame) : List (LocalId × Bind) :=
  (sitePairs cb f).map fun p => (p.1, .cell p.2)

/-- The upvar locals of `cb` and their cells, the first local first. -/
def pairsA (cb : Body) (f : Frame) (xs : List LocalId) : List (LocalId × Addr) :=
  xs.filterMap fun l => (upOf cb l).map fun x => (l, siteCell f x)

theorem foldl_pairStep (cb : Body) (f : Frame) (xs : List LocalId) (acc : List (LocalId × Addr)) :
    xs.foldl (pairStep cb f) acc = (pairsA cb f xs).reverse ++ acc := by
  induction xs generalizing acc with
  | nil => simp [pairsA]
  | cons x xs ih =>
    rw [List.foldl_cons, ih]
    unfold pairStep pairsA
    cases h : upOf cb x with
    | none => simp [h]
    | some y => simp [h]

theorem sitePairs_eq (cb : Body) (f : Frame) :
    sitePairs cb f = (pairsA cb f (List.range cb.locals.size)).reverse := by
  rw [sitePairs, foldl_pairStep, List.append_nil]

theorem pairsA_lookup (cb : Body) (f : Frame) (j : LocalId) :
    ∀ xs : List LocalId, (pairsA cb f xs).lookup j =
      if j ∈ xs then (upOf cb j).map (siteCell f) else none := by
  intro xs
  induction xs with
  | nil => simp [pairsA]
  | cons x xs ih =>
    unfold pairsA at ih ⊢
    rw [List.filterMap_cons]
    by_cases e : j = x
    · subst e
      cases h : upOf cb j with
      | none =>
        simp only [Option.map_none, ih, List.mem_cons, true_or, ↓reduceIte, h]
        split <;> rfl
      | some y => simp
    · have hb : (j == x) = false := by simp [e]
      cases h : upOf cb x with
      | none => simp only [Option.map_none, ih, List.mem_cons, e, false_or]
      | some y => simp only [Option.map_some, List.lookup, hb, ih, List.mem_cons, e, false_or]

theorem pairsA_fst (cb : Body) (f : Frame) (xs : List LocalId) :
    (pairsA cb f xs).map Prod.fst = xs.filter fun l => (upOf cb l).isSome := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold pairsA at ih ⊢
    rw [List.filterMap_cons, List.filter_cons]
    cases upOf cb x <;> simp [ih]

theorem pairsA_mem {cb : Body} {f : Frame} {xs : List LocalId} {p : LocalId × Addr}
    (h : p ∈ pairsA cb f xs) : p.1 ∈ xs ∧ ∃ x, upOf cb p.1 = some x ∧ p.2 = siteCell f x := by
  unfold pairsA at h
  obtain ⟨l, hl, e⟩ := List.mem_filterMap.mp h
  cases hu : upOf cb l with
  | none => rw [hu] at e; cases e
  | some x =>
    rw [hu] at e
    cases e
    exact ⟨hl, x, hu, rfl⟩

/-- The site conditions of `bindsFor`: each source local has a cell and no view. -/
def SiteOk (cb : Body) (f : Frame) : Prop :=
  ∀ l x, upOf cb l = some x → f.views.lookup x = none ∧ ∃ a, f.cells[x]? = some (some a)

/-- One step of the loop of `bindsFor` with the site conditions. -/
def bindStep (cb : Body) (f : Frame) (out : List (LocalId × Bind)) (l : LocalId) :
    List (LocalId × Bind) :=
  match upOf cb l with
  | some x => (l, .cell (siteCell f x)) :: out
  | none => out

theorem foldl_bindStep (cb : Body) (f : Frame) (xs : List LocalId) (acc : List (LocalId × Addr)) :
    xs.foldl (bindStep cb f) (acc.map fun p => (p.1, .cell p.2)) =
      (xs.foldl (pairStep cb f) acc).map fun p => (p.1, .cell p.2) := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons, List.foldl_cons, ← ih]
    unfold bindStep pairStep
    cases upOf cb x <;> rfl

/-- `bindsFor` with the site conditions gives `siteBinds` and does not change the
state. -/
theorem run_bindsFor (env : Env) (b : BodyId) (cb : Body) (s : State) (f : Frame)
    (hb : env.prog.bodies[b]? = some cb) (ht : TopIs s f) (hs : SiteOk cb f) :
    StateT.run (ExceptT.run (bindsFor env b)) s = (.ok (siteBinds cb f), s) := by
  unfold bindsFor
  simp only [run_bind, body, hb, run_pure, run_top s f ht]
  rw [run_forIn_st_mem' _ _ _ (fun l p => (bindStep cb f p.1 l, p.2))]
  · have e : ∀ (xs : List LocalId) (acc : List (LocalId × Bind)) (st : State),
        xs.foldl (fun p l => (bindStep cb f p.1 l, p.2)) (acc, st) = (xs.foldl (bindStep cb f) acc, st) := by
      intro xs; induction xs with
      | nil => intro acc st; rfl
      | cons x xs ih => intro acc st; exact ih _ _
    rw [e]
    have := foldl_bindStep cb f (List.range cb.locals.size) []
    simp only [List.map_nil] at this
    rw [this]; rfl
  · intro l hl acc st
    have hs' := hs l
    unfold bindStep
    unfold upOf at hs' ⊢
    generalize Option.map (fun x => x.kind) cb.locals[l]? = ok at hs' ⊢
    rcases ok with _ | k
    · rfl
    · cases k
      case Upvar x =>
        obtain ⟨hv, a, ha⟩ := hs' x rfl
        simp only [hv, ha, siteCell]
        rfl
      all_goals rfl

/-! ## Lookups -/

theorem nodup_rev {α} {l : List α} (h : l.Nodup) : l.reverse.Nodup :=
  List.pairwise_reverse.mpr (h.imp Ne.symm)

theorem lookup_iff {β} {L : List (LocalId × β)} (hn : (L.map Prod.fst).Nodup) (k : LocalId) (v : β) :
    L.lookup k = some v ↔ (k, v) ∈ L := by
  induction L with
  | nil => simp
  | cons p L ih =>
    obtain ⟨a, b⟩ := p
    rw [List.map_cons, List.nodup_cons] at hn
    by_cases e : k = a
    · subst e
      simp only [List.lookup, beq_self_eq_true, Option.some.injEq, List.mem_cons, Prod.mk.injEq,
        true_and]
      constructor
      · intro h; exact .inl h.symm
      · rintro (h | h)
        · exact h.symm
        · exact absurd (List.mem_map_of_mem (f := Prod.fst) h) hn.1
    · have hb : (k == a) = false := by simp [e]
      simp only [List.lookup, hb, List.mem_cons, Prod.mk.injEq, e, false_and, false_or]
      exact ih hn.2

theorem lookup_reverse {β} {L : List (LocalId × β)} (hn : (L.map Prod.fst).Nodup) (k : LocalId) :
    L.reverse.lookup k = L.lookup k := by
  have hn' : (L.reverse.map Prod.fst).Nodup := by rw [List.map_reverse]; exact nodup_rev hn
  cases h : L.lookup k with
  | some v => exact (lookup_iff hn' k v).mpr (List.mem_reverse.mpr ((lookup_iff hn k v).mp h))
  | none =>
    cases h' : L.reverse.lookup k with
    | none => rfl
    | some v =>
      have := (lookup_iff hn k v).mpr (List.mem_reverse.mp ((lookup_iff hn' k v).mp h'))
      rw [h] at this; cases this

theorem lookup_map_cell (L : List (LocalId × Addr)) (k : LocalId) :
    (L.map fun p => (p.1, Bind.cell p.2)).lookup k = (L.lookup k).map .cell := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    simp only [List.map_cons, List.lookup]
    split <;> simp_all

theorem pairsA_nodup (cb : Body) (f : Frame) (n : Nat) :
    ((pairsA cb f (List.range n)).map Prod.fst).Nodup := by
  rw [pairsA_fst]; exact List.nodup_range.filter _

theorem siteBinds_lookup (cb : Body) (f : Frame) (j : LocalId) :
    (siteBinds cb f).lookup j =
      if j < cb.locals.size then (upOf cb j).map fun x => .cell (siteCell f x) else none := by
  rw [siteBinds, lookup_map_cell, sitePairs_eq, lookup_reverse (pairsA_nodup _ _ _), pairsA_lookup]
  simp only [List.mem_range]
  split
  · rw [Option.map_map]; rfl
  · rfl

/-- The lent locals of the frame of `mkFrame` with `siteBinds`: the upvar locals. -/
theorem lentOf_siteBinds (cb : Body) (f : Frame) :
    lentOf cb (siteBinds cb f) = (List.range cb.locals.size).filter fun l => (upOf cb l).isSome := by
  unfold lentOf
  apply List.filter_congr
  intro l hl
  rw [siteBinds_lookup, ite_eq_left (List.mem_range.mp hl)]
  unfold upOf
  generalize Option.map (fun x => x.kind) cb.locals[l]? = ok
  rcases ok with _ | k
  · rfl
  · cases k <;> rfl

theorem sitePairs_lent (cb : Body) (f : Frame) :
    ((sitePairs cb f).map Prod.fst).reverse = lentOf cb (siteBinds cb f) := by
  rw [lentOf_siteBinds, sitePairs_eq, List.map_reverse, List.reverse_reverse, pairsA_fst]

theorem sitePairs_nodup1 (cb : Body) (f : Frame) : ((sitePairs cb f).map Prod.fst).Nodup := by
  rw [sitePairs_eq, List.map_reverse]; exact nodup_rev (pairsA_nodup _ _ _)

theorem sitePairs_mem {cb : Body} {f : Frame} {p : LocalId × Addr} (h : p ∈ sitePairs cb f) :
    ∃ x, upOf cb p.1 = some x ∧ p.2 = siteCell f x := by
  rw [sitePairs_eq] at h
  exact (pairsA_mem (List.mem_reverse.mp h)).2

theorem sitePairs_reverse_lookup (cb : Body) (f : Frame) (j : LocalId) :
    (sitePairs cb f).reverse.lookup j =
      if j < cb.locals.size then (upOf cb j).map (siteCell f) else none := by
  rw [sitePairs_eq, List.reverse_reverse, pairsA_lookup]
  simp only [List.mem_range]

/-! ## The cells of `mkFrame` -/

/-- One step of the loop of `mkFrame` over the locals of a scope body on the cells: the
scope capability local `scL` gets the cell `a`, an upvar local the cell of its source. -/
def cellStep (cb : Body) (f : Frame) (scL : LocalId) (a : Addr) (c : Array (Option Addr))
    (l : LocalId) : Array (Option Addr) :=
  if l = scL then c.set! l (some a) else
  match upOf cb l with
  | some x => c.set! l (some (siteCell f x))
  | none => c

/-- The value of `cellStep` at local `j`. -/
def cellVal (cb : Body) (f : Frame) (scL : LocalId) (a : Addr) (c : Array (Option Addr))
    (j : LocalId) : Option (Option Addr) :=
  if j = scL then some (some a) else
  match upOf cb j with
  | some x => some (some (siteCell f x))
  | none => c[j]?

theorem cellStep_size (cb : Body) (f : Frame) (scL : LocalId) (a : Addr) (c : Array (Option Addr))
    (l : LocalId) : (cellStep cb f scL a c l).size = c.size := by
  unfold cellStep; split
  · simp
  · split <;> simp

theorem cellStep_get (cb : Body) (f : Frame) (scL : LocalId) (a : Addr) (c : Array (Option Addr))
    (l j : LocalId) (hl : l < c.size) :
    (cellStep cb f scL a c l)[j]? = if l = j then cellVal cb f scL a c j else c[j]? := by
  unfold cellStep cellVal
  by_cases e : l = j
  · subst e
    by_cases e2 : l = scL
    · subst e2; simp only [↓reduceIte]; rw [cells_set _ _ _ _ hl]; simp
    · simp only [e2, ↓reduceIte]
      cases upOf cb l with
      | none => rfl
      | some x => rw [cells_set _ _ _ _ hl]; simp
  · simp only [e, ↓reduceIte]
    by_cases e2 : l = scL
    · simp only [e2, ↓reduceIte]; rw [cells_set _ _ _ _ (e2 ▸ hl)]; simp [← e2, e]
    · simp only [e2, ↓reduceIte]
      cases upOf cb l with
      | none => rfl
      | some x => rw [cells_set _ _ _ _ hl]; simp [e]

theorem foldl_cellStep (cb : Body) (f : Frame) (scL : LocalId) (a : Addr) (j : LocalId) :
    ∀ (xs : List LocalId) (c : Array (Option Addr)), (∀ l ∈ xs, l < c.size) →
    (xs.foldl (cellStep cb f scL a) c)[j]? = if j ∈ xs then cellVal cb f scL a c j else c[j]? := by
  intro xs
  induction xs with
  | nil => intro c _; simp
  | cons x xs ih =>
    intro c hlt
    have hx : x < c.size := hlt x (List.mem_cons_self ..)
    rw [List.foldl_cons, ih _ (fun l hl => by rw [cellStep_size]; exact hlt l (List.mem_cons_of_mem _ hl))]
    have hv : cellVal cb f scL a (cellStep cb f scL a c x) j = cellVal cb f scL a c j := by
      unfold cellVal
      split
      · rfl
      · cases hu : upOf cb j with
        | some y => rfl
        | none =>
          simp only
          rw [cellStep_get _ _ _ _ _ _ _ hx]
          split
          · rename_i e1 e2
            subst e2
            unfold cellVal; simp [e1, hu]
          · rfl
    rw [hv, cellStep_get _ _ _ _ _ _ _ hx]
    by_cases hj : j ∈ xs
    · simp [hj]
    · simp only [hj, ↓reduceIte, List.mem_cons, or_false]
      by_cases e : x = j
      · subst e; simp
      · simp [e, Ne.symm e]

theorem foldl_cellStep_a (cb : Body) (f : Frame) (scL : LocalId) (a a' : Addr) :
    ∀ (xs : List LocalId) (c : Array (Option Addr)), scL ∉ xs →
    xs.foldl (cellStep cb f scL a) c = xs.foldl (cellStep cb f scL a') c := by
  intro xs
  induction xs with
  | nil => intro c _; rfl
  | cons x xs ih =>
    intro c h
    have hx : x ≠ scL := fun e => h (e ▸ List.mem_cons_self ..)
    rw [List.foldl_cons, List.foldl_cons]
    have : cellStep cb f scL a c x = cellStep cb f scL a' c x := by simp [cellStep, hx]
    rw [this]
    exact ih _ (fun hm => h (List.mem_cons_of_mem _ hm))

/-- The cells of the loop of `mkFrame` are the cells of `lendAll` with the pairs of the
site. -/
theorem cellStep_lendAll (cb : Body) (f : Frame) (scL : LocalId) (a : Addr) (g : Frame)
    (hsz : g.cells.size = cb.locals.size) (hscL : upOf cb scL = none) (hs : scL < cb.locals.size)
    (hg : g.cells[scL]? = some (some a)) :
    ∀ c : Array (Option Addr), c.size = cb.locals.size →
    (∀ j, j ≠ scL → c[j]? = g.cells[j]?) →
    (List.range cb.locals.size).foldl (cellStep cb f scL a) c =
      (lendAll g (sitePairs cb f)).cells := by
  intro c hc hcg
  apply Array.ext_getElem?
  intro j
  rw [foldl_cellStep _ _ _ _ _ _ _ (fun l hl => hc ▸ List.mem_range.mp hl),
    lendAll_cells _ _ (fun p hp => by
      obtain ⟨x, hx, -⟩ := sitePairs_mem hp
      rw [hsz]; exact upOf_lt hx),
    sitePairs_reverse_lookup]
  simp only [List.mem_range]
  by_cases hj : j < cb.locals.size
  · simp only [hj, ↓reduceIte]
    unfold cellVal
    by_cases e : j = scL
    · subst e; simp [hscL, hg]
    · simp only [e, ↓reduceIte]
      cases upOf cb j with
      | some x => rfl
      | none => exact hcg j e
  · simp only [hj, ↓reduceIte]
    rw [Array.getElem?_eq_none (by omega), Array.getElem?_eq_none (by omega)]

end Weft.Safety
