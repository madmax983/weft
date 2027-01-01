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

theorem upOf_none {cb : Body} {l : LocalId} (h : upvarL cb l = false) : upOf cb l = none := by
  cases e : upOf cb l with
  | none => rfl
  | some x => rw [upvarL_of_upOf e] at h; cases h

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

/-! ## The frame of a body with lent cells -/

theorem lendAll_eq (g : Frame) (ps : List (LocalId × Addr)) :
    lendAll g ps = { g with cells := (lendAll g ps).cells, lent := (lendAll g ps).lent } := by
  induction ps generalizing g with
  | nil => rfl
  | cons p ps ih =>
    simp only [lendAll, List.foldl_cons] at ih ⊢
    rw [ih]; rfl

section
variable (g : Frame) (ps : List (LocalId × Addr))
@[simp] theorem lendAll_body : (lendAll g ps).body = g.body := by rw [lendAll_eq]
@[simp] theorem lendAll_block : (lendAll g ps).block = g.block := by rw [lendAll_eq]
@[simp] theorem lendAll_stmt : (lendAll g ps).stmt = g.stmt := by rw [lendAll_eq]
@[simp] theorem lendAll_views : (lendAll g ps).views = g.views := by rw [lendAll_eq]
@[simp] theorem lendAll_henv : (lendAll g ps).henv = g.henv := by rw [lendAll_eq]
@[simp] theorem lendAll_owned : (lendAll g ps).owned = g.owned := by rw [lendAll_eq]
@[simp] theorem lendAll_chain : (lendAll g ps).chain = g.chain := by rw [lendAll_eq]
@[simp] theorem lendAll_copyEnvs : (lendAll g ps).copyEnvs = g.copyEnvs := by rw [lendAll_eq]
@[simp] theorem lendAll_saved : (lendAll g ps).saved = g.saved := by rw [lendAll_eq]
@[simp] theorem lendAll_pending : (lendAll g ps).pending = g.pending := by rw [lendAll_eq]
end

/-- One step of the loop of `mkFrame` over the locals of a body on the cells, when the
only binds are the cells of the site: an upvar local gets the cell of its source. -/
def upStep (cb : Body) (f : Frame) (c : Array (Option Addr)) (l : LocalId) :
    Array (Option Addr) :=
  match upOf cb l with
  | some x => c.set! l (some (siteCell f x))
  | none => c

theorem foldl_upStep (cb : Body) (f : Frame) (xs : List LocalId) (c : Array (Option Addr))
    (h : ∀ l ∈ xs, l < cb.locals.size) :
    xs.foldl (upStep cb f) c = xs.foldl (cellStep cb f cb.locals.size 0) c := by
  induction xs generalizing c with
  | nil => rfl
  | cons x xs ih =>
    have hx : x ≠ cb.locals.size := Nat.ne_of_lt (h x (List.mem_cons_self ..))
    have e : upStep cb f c x = cellStep cb f cb.locals.size 0 c x := by
      simp only [upStep, cellStep, hx, ↓reduceIte]
    rw [List.foldl_cons, List.foldl_cons, e]
    exact ih _ fun l hl => h l (List.mem_cons_of_mem _ hl)

/-- The cells of the loop of `mkFrame` are the cells of `lendAll` with the pairs of the
site. -/
theorem upStep_lendAll (cb : Body) (f g : Frame) (hsz : g.cells.size = cb.locals.size) :
    (List.range cb.locals.size).foldl (upStep cb f) g.cells =
      (lendAll g (sitePairs cb f)).cells := by
  rw [foldl_upStep cb f _ _ fun l hl => List.mem_range.mp hl]
  apply Array.ext_getElem?
  intro j
  rw [foldl_cellStep _ _ _ _ _ _ _ (fun l hl => hsz ▸ List.mem_range.mp hl),
    lendAll_cells _ _ (fun p hp => by
      obtain ⟨x, hx, -⟩ := sitePairs_mem hp
      rw [hsz]; exact upOf_lt hx),
    sitePairs_reverse_lookup]
  simp only [List.mem_range]
  by_cases hj : j < cb.locals.size
  · simp only [hj, ↓reduceIte, cellVal, Nat.ne_of_lt hj]
    cases upOf cb j <;> rfl
  · simp only [hj, ↓reduceIte]

/-- The upvar locals of `cb`, the first local first. -/
def upLocals (cb : Body) : List LocalId :=
  (List.range cb.locals.size).filter fun l => (upOf cb l).isSome

/-- The `live` operations of the upvar locals of `cb`, in the order of `lendAll`. -/
def upOps (cb : Body) : List CellOp := (upLocals cb).reverse.map .live

theorem lendOps_sitePairs (cb : Body) (f : Frame) : lendOps (sitePairs cb f) = upOps cb := by
  rw [lendOps, upOps, upLocals, ← pairsA_fst, sitePairs_eq, List.map_reverse, List.map_reverse,
    List.map_map]
  rfl

theorem has_lives (u : Cells) (j : LocalId) :
    ∀ xs : List LocalId, (∀ l ∈ xs, l < u.size) →
    (u.run (xs.map .live)).has j = (decide (j ∈ xs) || u.has j) := by
  intro xs
  induction xs generalizing u with
  | nil => intro _; simp; rfl
  | cons x xs ih =>
    intro hlt
    have hx : x < u.size := hlt x (List.mem_cons_self ..)
    have e : u.run ((x :: xs).map .live) = (u.run [.live x]).run (xs.map .live) := rfl
    rw [e, ih _ (fun l hl => by rw [size_run]; exact hlt l (List.mem_cons_of_mem _ hl)),
      has_live u x j hx]
    by_cases h1 : x = j
    · subst h1; simp
    · simp [h1, Ne.symm h1]

theorem has_upOps (cb : Body) (u : Cells) (hu : u.size = cb.locals.size) (j : LocalId) :
    (u.run (upOps cb)).has j = ((upOf cb j).isSome || u.has j) := by
  rw [upOps, has_lives u j _ (fun l hl => by
    have := (List.mem_filter.mp (List.mem_reverse.mp hl)).1
    rw [hu]; exact List.mem_range.mp this)]
  congr 1
  simp only [upLocals, List.mem_reverse, List.mem_filter, List.mem_range]
  cases h : upOf cb j with
  | none => simp
  | some x => simp [upOf_lt h]

theorem sitePairs_nil {cb : Body} (h : ∀ l, upOf cb l = none) (f : Frame) :
    sitePairs cb f = [] := by
  rw [sitePairs_eq]
  simp [pairsA, h]

theorem upOps_nil {cb : Body} (h : ∀ l, upOf cb l = none) : upOps cb = [] := by
  simp [upOps, upLocals, h]

/-- The site conditions of the lent cells of a body `cb` that starts at frame `f`
in state `s`: each source local has a cell and no view, the sources are distinct, and the
cell of a source has a value of the kind of the upvar local. -/
structure LendOk (tys : Tys) (cb : Body) (s : State) (f : Frame) : Prop where
  site : SiteOk cb f
  src : ∀ l₁ l₂ x, upOf cb l₁ = some x → upOf cb l₂ = some x → l₁ = l₂
  val : ∀ l x a, upOf cb l = some x → f.cells[x]? = some (some a) →
    ∃ k v, kindOf tys cb l = some k ∧ s.heap[a]? = some (some v) ∧ ValOk k v
  distinct : ∀ (x₁ x₂ : LocalId) (a : Addr), f.cells[x₁]? = some (some a) →
    f.cells[x₂]? = some (some a) → x₁ = x₂

/-- The checked conditions on the upvar locals of a body `cb` at a site of body
`bd` with the values `i` (step R2): each source local has a value of the kind of the upvar
local and is not an environment local, and no two upvar locals have the
same source. -/
structure UpSite (tys : Tys) (bd cb : Body) (i : Cells) : Prop where
  init : ∀ l x, upOf cb l = some x → i.has x = true
  kind : ∀ l x, upOf cb l = some x → ∃ k, kindOf tys bd x = some k ∧ kindOf tys cb l = some k
  env : ∀ l x, upOf cb l = some x → isEnvL bd x = false
  src : ∀ l₁ l₂ x, upOf cb l₁ = some x → upOf cb l₂ = some x → l₁ = l₂

/-- The checked conditions and the frame invariant of the site give `LendOk`. -/
theorem lendOk_of_site {tys : Tys} {bd cb : Body} {s : State} {f : Frame} {c i : Cells}
    (hinv : FrameInv tys bd s f c i) (hvw : ViewVals tys bd s f) (hu : UpSite tys bd cb i) :
    LendOk tys cb s f := by
  have hval : ∀ l x, upOf cb l = some x → ∃ a v k, f.cells[x]? = some (some a) ∧
      s.heap[a]? = some (some v) ∧ kindOf tys bd x = some k ∧ kindOf tys cb l = some k ∧
      ValOk k v := by
    intro l x hx
    obtain ⟨k, hk, hk'⟩ := hu.kind l x hx
    obtain ⟨a, v, k', ha, hv, hk2, hvk⟩ := hinv.init x (hu.init l x hx) (refKindOf_of_kind hk)
      (vecOf_of_kind hk) (vrefOf_of_kind hk) (ownOf_of_kind hk) (fnOf_of_kind hk)
      (kontOf_of_kind hk) (scpOf_of_kind hk) (tskOf_of_kind hk) (itrOf_of_kind hk) (srefOf_of_kind hk)
    rw [hk] at hk2; cases hk2
    exact ⟨a, v, k, ha, hv, hk, hk', hvk⟩
  refine ⟨fun l x hx => ⟨?_, ?_⟩, hu.src, fun l x a hx ha => ?_, hinv.distinct⟩
  · cases e : f.views.lookup x with
    | none => rfl
    | some caps => have := hvw.keys x caps e; rw [hu.env l x hx] at this; cases this
  · obtain ⟨a, -, -, ha, -⟩ := hval l x hx
    exact ⟨a, ha⟩
  · obtain ⟨a', v, k, ha', hv, -, hk', hvk⟩ := hval l x hx
    rw [ha] at ha'; cases ha'
    exact ⟨k, v, hk', hv, hvk⟩

/-- The lent cells of the site for a new frame `G1` of body `cb` (the entry of a scope
body or of a handled body). The site frame `f` has the state `s`; `R1` is the state with
`G1` on top, and the cells of `s` have their values in it. Each cell of `G1` is new, and
no upvar local has one. A frame below `G1` has the cells of `f`. Then the frame with the
lent cells has the frame invariant, and each of its cells is a new cell of its own or a
lent cell of `f`. -/
theorem lend_site {tys : Tys} {cb : Body} {s R1 : State} {f G1 : Frame} {C I : Cells}
    (M : FrameInv tys cb R1 G1 C I) (hlend : LendOk tys cb s f)
    (hold : ∀ a : Addr, a < s.heap.size → R1.heap[a]? = s.heap[a]?)
    (hlt : ∀ (x : LocalId) (a : Addr), f.cells[x]? = some (some a) → a < s.heap.size)
    (hl0 : G1.lent = []) (hisz : I.size = cb.locals.size)
    (hnew : ∀ (l : LocalId) (a : Addr), G1.cells[l]? = some (some a) →
      s.heap.size ≤ a ∧ upOf cb l = none)
    (hbelow : ∃ w ∈ R1.frames.tail, ∀ (x : LocalId) (a : Addr), f.cells[x]? = some (some a) →
      w.cellOf x = some a)
    (hni : ∀ r : LocalId, I.has r = true → (refKindOf tys cb r).isSome = false ∧
      (vrefOf tys cb r).isSome = false ∧ fnOf tys cb r = false ∧ (itrOf tys cb r).isSome = false ∧
      (srefOf tys cb r).isSome = false) :
    let G := lendAll G1 (sitePairs cb f)
    FrameInv tys cb (withTop R1 G) G (C.run (upOps cb)) (I.run (upOps cb)) ∧
    ∀ (l : LocalId) (a : Addr), G.cells[l]? = some (some a) →
      (l ∉ G.lent ∧ s.heap.size ≤ a) ∨ (l ∈ G.lent ∧ ∃ x : LocalId, f.cells[x]? = some (some a)) := by
  intro G
  have hG : G = lendAll G1 (sitePairs cb f) := rfl
  have hops : lendOps (sitePairs cb f) = upOps cb := lendOps_sitePairs cb f
  have hn1 := sitePairs_nodup1 cb f
  have hlk := sitePairs_reverse_lookup cb f
  have hlent : ∀ l, l ∈ G.lent ↔ l < cb.locals.size ∧ (upOf cb l).isSome = true := fun l => by
    rw [hG, lendAll_lent, hl0, List.append_nil, sitePairs_lent, lentOf_siteBinds, List.mem_filter,
      List.mem_range]
  have hpair : ∀ p ∈ sitePairs cb f, ∃ x, upOf cb p.1 = some x ∧ f.cells[x]? = some (some p.2) := by
    intro p hp
    obtain ⟨x, hx, e⟩ := sitePairs_mem hp
    obtain ⟨-, a, ha⟩ := hlend.site p.1 x hx
    exact ⟨x, hx, by rw [e, siteCell_eq ha]; exact ha⟩
  have hn2 : ((sitePairs cb f).map Prod.snd).Nodup := by
    refine List.pairwise_map.mpr ((List.pairwise_map.mp hn1).imp_of_mem
      fun {p q} hp hq hne e => hne ?_)
    obtain ⟨x, hx, hxa⟩ := hpair p hp
    obtain ⟨y, hy, hya⟩ := hpair q hq
    rw [e] at hxa
    have := hlend.distinct x y _ hxa hya
    subst this
    exact hlend.src _ _ _ hx hy
  refine ⟨hops ▸ bindAll_inv (tys := tys) (bd := cb) _ R1 G1 _ _ M hn1 hn2 (fun p hp => ?_) hni,
    fun l a hl => ?_⟩
  · obtain ⟨x, hx, hxa⟩ := hpair p hp
    have halt := hlt x p.2 hxa
    obtain ⟨k, v, hk, hv, hvk⟩ := hlend.val p.1 x p.2 hx hxa
    obtain ⟨w, hw, hwc⟩ := hbelow
    refine ⟨by rw [hisz]; exact upOf_lt hx, fun b hb => ?_, upvarL_of_upOf hx, isEnvL_of_upOf hx,
      ⟨k, v, hk, by rw [hold _ halt]; exact hv, hvk⟩,
      fun j hj => absurd (hnew j _ hj).1 (Nat.not_le.mpr halt), w, hw, x, hwc x p.2 hxa⟩
    rw [(hnew _ b hb).2] at hx; cases hx
  · rw [hG, lendAll_cells _ _ fun p hp => by
      obtain ⟨x, hx, -⟩ := hpair p hp
      rw [M.fsz, hisz]; exact upOf_lt hx, hlk] at hl
    by_cases hln : l < cb.locals.size
    · simp only [hln, ↓reduceIte] at hl
      cases hu : upOf cb l with
      | some x =>
        obtain ⟨-, c, hc⟩ := hlend.site l x hu
        simp only [hu, Option.map_some, Option.some.injEq, siteCell_eq hc] at hl
        subst hl
        exact .inr ⟨(hlent l).mpr ⟨hln, by simp [hu]⟩, x, hc⟩
      | none =>
        simp only [hu, Option.map_none] at hl
        exact .inl ⟨fun hm => by have := ((hlent l).mp hm).2; simp [hu] at this, (hnew l a hl).1⟩
    · simp only [hln, ↓reduceIte] at hl
      exact .inl ⟨fun hm => hln ((hlent l).mp hm).1, (hnew l a hl).1⟩

end Weft.Safety
