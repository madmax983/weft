/-
The copy of a `multi` continuation (Track M, stage MM).

A `resume` of a `multi` continuation copies its frames (`copyFrames`). This file gives
the run of the parts of the copy for values with no address (`AddrFree`): `remapVal`
gives back the value, and `ownedCells` adds no cell.
-/
import Weft.Safety.Return
namespace Weft.Safety
open Weft.Sem Weft.IR

/-- A value with no address and no continuation, to depth `n` (stage MM): a copy of
the value is the same value. -/
def AddrFree : Nat → Val → Prop
  | _, .int _ | _, .bool _ | _, .unit | _, .str _ | _, .dur _ | _, .moved
  | _, .fnItem _ | _, .cap _ _ => True
  | n + 1, .tuple vs | n + 1, .strct _ vs _ | n + 1, .enm _ _ vs | n + 1, .list vs =>
    ∀ x ∈ vs, AddrFree n x
  | _, _ => False

/-- A value with no address at depth `n` has no address at a greater depth. -/
theorem addrFree_mono : ∀ (n m : Nat) (v : Val), AddrFree n v → n ≤ m → AddrFree m v := by
  intro n
  induction n with
  | zero => intro m v h _; cases v <;> simp_all [AddrFree]
  | succ n ih =>
    intro m v h hm
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    cases v with
    | tuple vs => exact fun x hx => ih m x (h x hx) (by omega)
    | strct a vs l => exact fun x hx => ih m x (h x hx) (by omega)
    | enm a k vs => exact fun x hx => ih m x (h x hx) (by omega)
    | list vs => exact fun x hx => ih m x (h x hx) (by omega)
    | _ => simp_all [AddrFree]

mutual
/-- A value of a shape with no `Vec` has no address (stage MM). -/
theorem addrFree_of_valOk : ∀ (k : VTy) (v : Val), k.noVec = true → ValOk k v →
    AddrFree k.depth v
  | .int, v, _, h | .bool, v, _, h | .unit, v, _, h | .str, v, _, h | .dur, v, _, h
  | .cap _, v, _, h => by
    cases v <;> first | exact h.elim | simp [AddrFree]
  | .kont, _, hn, _ | .tsk _, _, hn, _ | .scp, _, hn, _ => by simp [VTy.noVec] at hn
  | .tuple ks, v, hn, h => by
    cases v <;> try exact h.elim
    rename_i vs
    exact fun x hx => addrFree_of_valOks ks vs hn h x hx
  | .strct a ks, v, hn, h => by
    cases v <;> try exact h.elim
    rename_i a' vs l
    obtain ⟨rfl, -, h⟩ := h
    exact fun x hx => addrFree_of_valOks ks vs hn h x hx
  | .enm a kss, v, hn, h => by
    cases v <;> try exact h.elim
    rename_i a' j vs
    exact fun x hx => addrFree_of_variantOk kss j vs hn h.2 x hx
  | .vec _, _, hn, _ | .lin _ _, _, hn, _ => by simp [VTy.noVec] at hn
theorem addrFree_of_valOks : ∀ (ks : List VTy) (vs : List Val), noVecs ks = true →
    ValOks ks vs → ∀ x ∈ vs, AddrFree (depths ks) x
  | [], [], _, _, x, hx => by cases hx
  | k :: ks, v :: vs, hn, h, x, hx => by
    simp only [noVecs, Bool.and_eq_true] at hn
    rcases List.mem_cons.mp hx with rfl | hx
    · exact addrFree_mono _ _ _ (addrFree_of_valOk k x hn.1 h.1)
        (by simp only [depths]; exact Nat.le_max_left _ _)
    · exact addrFree_mono _ _ _ (addrFree_of_valOks ks vs hn.2 h.2 x hx)
        (by simp only [depths]; exact Nat.le_max_right _ _)
  | [], _ :: _, _, h, _, _ | _ :: _, [], _, h, _, _ => h.elim
theorem addrFree_of_variantOk : ∀ (kss : List (List VTy)) (j : Nat) (vs : List Val),
    noVecss kss = true → VariantOk kss j vs → ∀ x ∈ vs, AddrFree (depthss kss) x
  | [], _, _, _, h, _, _ => h.elim
  | ks :: kss, 0, vs, hn, h, x, hx => by
    simp only [noVecss, Bool.and_eq_true] at hn
    exact addrFree_mono _ _ _ (addrFree_of_valOks ks vs hn.1 h x hx)
      (by simp only [depthss]; exact Nat.le_max_left _ _)
  | ks :: kss, j + 1, vs, hn, h, x, hx => by
    simp only [noVecss, Bool.and_eq_true] at hn
    exact addrFree_mono _ _ _ (addrFree_of_variantOk kss j vs hn.2 h x hx)
      (by simp only [depthss]; exact Nat.le_max_right _ _)
end

/-- A value of a flat shape has no address at depth `flatDepth` (stage MM). -/
theorem addrFree_of_flat {k : VTy} {v : Val} (hk : k.flat) (h : ValOk k v) :
    AddrFree flatDepth v :=
  addrFree_mono _ _ _ (addrFree_of_valOk k v hk.2 h) hk.1

/-- A `mapM` of a function that gives back its argument and keeps the state. -/
theorem run_mapM_id {α} (g : α → M α) (s : State) :
    (vs : List α) → (∀ x ∈ vs, StateT.run (ExceptT.run (g x)) s = (.ok x, s)) →
    StateT.run (ExceptT.run (vs.mapM g)) s = (.ok vs, s)
  | [], _ => rfl
  | x :: vs, h => by
    simp only [List.mapM_cons, run_bind, h x (List.mem_cons_self ..)]
    simp only [run_mapM_id g s vs (fun y hy => h y (List.mem_cons_of_mem _ hy))]
    rfl

/-- `remapVal` of a value with no address gives back the value and keeps the state. -/
theorem run_remapVal_free (m : List (Addr × Addr)) (km : List (Nat × Nat)) :
    ∀ (n fuel : Nat) (v : Val) (s : State), AddrFree n v → n < fuel →
      StateT.run (ExceptT.run (remapVal.go fuel m km v)) s = (.ok v, s) := by
  intro n
  induction n with
  | zero =>
    intro fuel v s hv hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    cases v <;> simp_all [AddrFree] <;> rfl
  | succ n ih =>
    intro fuel v s hv hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have go : ∀ vs : List Val, (∀ x ∈ vs, AddrFree n x) →
        StateT.run (ExceptT.run (vs.mapM (remapVal.go f m km))) s = (.ok vs, s) :=
      fun vs h => run_mapM_id _ s vs fun x hx => ih f x s (h x hx) (by omega)
    cases v with
    | tuple vs => simp only [remapVal.go, run_bind, go vs hv]; rfl
    | list vs => simp only [remapVal.go, run_bind, go vs hv]; rfl
    | strct a vs l => simp only [remapVal.go, run_bind, go vs hv]; rfl
    | enm a k vs => simp only [remapVal.go, run_bind, go vs hv]; rfl
    | _ => first | rfl | simp [AddrFree] at hv

/-- `ownedCells` of a value with no address adds no cell and keeps the state. -/
theorem run_ownedCells_free :
    ∀ (n fuel : Nat) (v : Val) (acc : List Addr) (s : State), AddrFree n v → n < fuel →
      StateT.run (ExceptT.run (ownedCells.go fuel v acc)) s = (.ok acc, s) := by
  intro n
  induction n with
  | zero =>
    intro fuel v acc s hv hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    cases v <;> simp_all [AddrFree] <;> rfl
  | succ n ih =>
    intro fuel v acc s hv hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have go : ∀ vs : List Val, (∀ x ∈ vs, AddrFree n x) → ∀ acc : List Addr,
        StateT.run (ExceptT.run (forIn vs acc fun x r => do
          let r ← ownedCells.go f x r; pure (ForInStep.yield r) : M (List Addr))) s =
          (.ok acc, s) := by
      intro vs h
      induction vs with
      | nil => intro acc; rfl
      | cons x xs ihx =>
        intro acc
        simp only [List.forIn_cons, run_bind, ih f x acc s (h x (List.mem_cons_self ..)) (by omega)]
        exact ihx (fun y hy => h y (List.mem_cons_of_mem _ hy)) acc
    cases v with
    | tuple vs => simp only [ownedCells.go, run_bind, go vs hv]; rfl
    | list vs => simp only [ownedCells.go, run_bind, go vs hv]; rfl
    | strct a vs l => simp only [ownedCells.go, run_bind, go vs hv]; rfl
    | enm a k vs => simp only [ownedCells.go, run_bind, go vs hv]; rfl
    | _ => first | rfl | simp [AddrFree] at hv

/-- `ownPred` with the cells that have a `kept` mark too (`ownCells` with `withKept`,
for a copy). -/
def ownPredK (s : State) (bd : Body) (f : Frame) (l : LocalId) : Option Addr :=
  if bd.foreign l then none
  else match f.cells[l]? with
    | some (some a) => if s.heap[a]? matches some (some _) then some a else none
    | _ => none

theorem foldl_elim_filterMap (p : Nat → Option Addr) (xs : List Nat) (acc : Array Addr) :
    xs.foldl (fun b l => (p l).elim b b.push) acc = acc ++ (xs.filterMap p).toArray := by
  induction xs generalizing acc with
  | nil => simp
  | cons l xs ih =>
    simp only [List.foldl_cons, List.filterMap_cons]
    rw [ih]
    cases p l <;> simp

theorem run_ownCellsK (env : Env) (s : State) (f : Frame) (bd : Body)
    (hb : env.prog.bodies[f.body]? = some bd) :
    StateT.run (ExceptT.run (ownCells env f true)) s =
      (.ok ((List.range f.cells.size).reverse.filterMap (ownPredK s bd f)), s) := by
  unfold ownCells body
  simp only [run_bind, hb, run_pure]
  rw [run_forIn_yield s _ _ _ (fun l b => (ownPredK s bd f l).elim b b.push)]
  · rw [foldl_elim_filterMap]; simp
  · intro l b
    unfold ownPredK
    by_cases hf : bd.foreign l = true
    · simp [hf]; rfl
    · simp only [hf, Bool.false_eq_true, ↓reduceIte]
      split
      · rename_i a hc
        simp only [run_bind, run_get, isKept, hc]
        cases hv : s.heap[a]? with
        | none => rfl
        | some o =>
          cases o with
          | none => rfl
          | some v => simp; rfl
      · rename_i o ho
        cases hc : f.cells[l]? with
        | none => rfl
        | some o' =>
          cases o' with
          | none => rfl
          | some a => exact absurd hc (ho a)

/-- The cells of a frame that a copy copies (`ownCells` with `withKept`). -/
def copyOwn (env : Env) (s : State) : SFrame → List Addr
  | .code cf => match env.prog.bodies[cf.body]? with
    | some bd => (List.range cf.cells.size).reverse.filterMap (ownPredK s bd cf)
    | none => []
  | _ => []

/-- The cells that a copy of the frames `fs` copies. -/
def ownedOf (env : Env) (s : State) (fs : List SFrame) : List Addr := fs.flatMap (copyOwn env s)

/-- The frames of a template that the first cut copies: code frames with no view and
no closure cell, and handler marks with no bind (stage MM). -/
def CopyShape (env : Env) (fs : List SFrame) : Prop :=
  ∀ w ∈ fs, (∃ cf bd, w = .code cf ∧ cf.views = [] ∧ cf.owned = [] ∧
      env.prog.bodies[cf.body]? = some bd) ∨
    (∃ i cls o, w = .handle i cls o ∧ ∀ c ∈ cls, c.binds = [])

theorem clauseConts_of_shape {env : Env} {fs : List SFrame} (h : CopyShape env fs) :
    clauseConts fs = [] := by
  unfold clauseConts
  refine List.filterMap_eq_nil_iff.mpr fun w hw => ?_
  rcases h w hw with ⟨cf, _, rfl, -⟩ | ⟨i, cls, o, rfl, -⟩ <;> rfl

/-- A loop that adds a list to its accumulator at each element, with no change of the
state. -/
theorem run_forIn_append {α β} (s : State) (g : α → List β) (F : α → List β → M (ForInStep (List β))) :
    (xs : List α) → (acc : List β) →
    (∀ x ∈ xs, ∀ acc, StateT.run (ExceptT.run (F x acc)) s = (.ok (.yield (acc ++ g x)), s)) →
    StateT.run (ExceptT.run (forIn xs acc F)) s = (.ok (acc ++ xs.flatMap g), s)
  | [], acc, _ => by simp; rfl
  | x :: xs, acc, h => by
    simp only [List.forIn_cons, run_bind, h x (List.mem_cons_self ..)]
    rw [run_forIn_append s g F xs (acc ++ g x) (fun y hy => h y (List.mem_cons_of_mem _ hy))]
    simp

/-- The pairs of a copy: cell `c` of `xs` gets the new cell `n + j` at index `j`. -/
def pairsFrom : Nat → List Addr → List (Addr × Addr)
  | _, [] => []
  | n, c :: cs => (c, n) :: pairsFrom (n + 1) cs

/-- The state after the allocation of the copy of cell `c` (`copyFrames`). -/
def copyStep (c : Addr) (t : State) : State :=
  { allocState t .moved with
    kept := (allocState t .moved).kept.set! t.heap.size ((allocState t .moved).kept.getD c false)
    capture := (allocState t .moved).capture.set! t.heap.size
      ((allocState t .moved).capture.getD c false) }

theorem copyStep_size (c : Addr) (t : State) : (copyStep c t).heap.size = t.heap.size + 1 := by
  simp [copyStep, allocState]

theorem lookup_pair_ne {c c' : Addr} {n : Addr} (h : c' ≠ c) :
    List.lookup c' [(c, n)] = none := by
  simp [List.lookup, show (c' == c) = false from beq_false_of_ne h]

/-- The allocation loop of a copy: each cell of the list gets a new cell. -/
theorem run_forIn_alloc (F : Addr → List (Addr × Addr) → M (ForInStep (List (Addr × Addr))))
    (hF : ∀ c acc t, acc.lookup c = none →
      StateT.run (ExceptT.run (F c acc)) t = (.ok (.yield (acc ++ [(c, t.heap.size)])), copyStep c t)) :
    (xs : List Addr) → (acc : List (Addr × Addr)) → (t : State) → xs.Nodup →
    (∀ c ∈ xs, acc.lookup c = none) →
    StateT.run (ExceptT.run (forIn xs acc F)) t =
      (.ok (acc ++ pairsFrom t.heap.size xs), xs.foldl (fun t c => copyStep c t) t)
  | [], acc, t, _, _ => by simp [pairsFrom]; rfl
  | c :: cs, acc, t, hnd, hl => by
    simp only [List.forIn_cons, run_bind, hF c acc t (hl c (List.mem_cons_self ..))]
    have hnd' := List.nodup_cons.mp hnd
    rw [run_forIn_alloc F hF cs _ _ hnd'.2 fun c' hc' => by
      rw [List.lookup_append, hl c' (List.mem_cons_of_mem _ hc'), Option.none_or]
      exact lookup_pair_ne fun e => hnd'.1 (e ▸ hc')]
    simp [pairsFrom, copyStep_size]

/-- The pure part of `copyList` for a frame that is not a timeout mark. -/
def copyFr (m : List (Addr × Addr)) (km : List (Nat × Nat)) (f : SFrame) : SFrame :=
  let a (x : Addr) : Addr := (m.lookup x).getD x
  match f with
  | .code cf => .code { cf with
      cells := cf.cells.map (·.map a)
      views := cf.views.map fun (l, arr) => (l, arr.map a)
      owned := cf.owned.map a }
  | .handle id cls outer => .handle id (cls.map fun c => { c with
      binds := c.binds.map fun (l, b) => (l, match b with
        | .cell x => .cell (a x)
        | .view arr => .view (arr.map a)) }) outer
  | .clause k => .clause ((km.lookup k).getD k)
  | other => other

/-- `copyList` of frames with no timeout mark is pure. -/
theorem run_copyList (m : List (Addr × Addr)) (km : List (Nat × Nat)) (s : State) :
    (fs : List SFrame) → (∀ w ∈ fs, ∀ id h, w ≠ .timeout id h) →
    StateT.run (ExceptT.run (copyList m km fs)) s = (.ok (fs.map (copyFr m km)), s)
  | [], _ => rfl
  | w :: fs, h => by
    have ih := run_copyList m km s fs (fun x hx => h x (List.mem_cons_of_mem _ hx))
    unfold copyList at ih ⊢
    cases w with
    | timeout id h' => exact absurd rfl (h _ (List.mem_cons_self ..) id h')
    | _ => simp only [List.mapM_cons, run_bind, run_pure, ih] <;> rfl

/-- The allocations of a copy keep the fields of the state but the heap tables. -/
theorem copyFold_eq (xs : List Addr) (t : State) :
    ∃ h st k c, xs.foldl (fun t c => copyStep c t) t =
      { t with heap := h, strong := st, kept := k, capture := c } := by
  induction xs generalizing t with
  | nil => exact ⟨_, _, _, _, rfl⟩
  | cons x xs ih =>
    obtain ⟨h, st, k, c, e⟩ := ih (copyStep x t)
    exact ⟨h, st, k, c, by rw [List.foldl_cons, e]; rfl⟩

theorem copyFold_size (xs : List Addr) (t : State) :
    (xs.foldl (fun t c => copyStep c t) t).heap.size = t.heap.size + xs.length := by
  induction xs generalizing t with
  | nil => rfl
  | cons x xs ih => rw [List.foldl_cons, ih, copyStep_size]; simp; omega

theorem copyFold_heap (xs : List Addr) (t : State) (a : Addr) :
    (xs.foldl (fun t c => copyStep c t) t).heap[a]? =
      if a < t.heap.size then t.heap[a]?
      else if a < t.heap.size + xs.length then some (some .moved) else none := by
  induction xs generalizing t with
  | nil =>
    simp only [List.foldl_nil, List.length_nil, Nat.add_zero]
    by_cases h : a < t.heap.size
    · simp [h]
    · simp only [h, ↓reduceIte]
      exact Array.getElem?_eq_none (Nat.not_lt.mp h)
  | cons x xs ih =>
    rw [List.foldl_cons, ih, copyStep_size]
    have e : (copyStep x t).heap = t.heap.push (some .moved) := rfl
    rw [e, Array.getElem?_push]
    simp only [List.length_cons]
    have hs : (a < t.heap.size + (xs.length + 1)) ↔ (a < t.heap.size + 1 + xs.length) :=
      ⟨fun h => Nat.lt_of_lt_of_eq h (by omega), fun h => Nat.lt_of_lt_of_eq h (by omega)⟩
    simp only [hs]
    by_cases h1 : a < t.heap.size
    · have h2 : a < t.heap.size + 1 := Nat.lt_succ_of_lt h1
      have h3 : a ≠ t.heap.size := Nat.ne_of_lt h1
      simp only [h1, h2, h3, ↓reduceIte]
    · by_cases h2 : a = t.heap.size
      · subst h2; simp; omega
      · have h3 : ¬ a < t.heap.size + 1 := fun h => h2 (Nat.le_antisymm (Nat.le_of_lt_succ h)
          (Nat.not_lt.mp h1))
        simp only [h1, h3, ↓reduceIte]

/-- A flag table after the allocation of the copy of `c` at `n`: the old flags stay,
and the flag of `n` is the flag of `c` or false. -/
theorem flag_copy (k : Array Bool) (n c a : Nat) (hn : k.size ≤ n) (hc : c < n) :
    ((k.push false).set! n ((k.push false).getD c false)).getD a false =
      if a < n then k.getD a false else if a = n then
        (if k.size = n then k.getD c false else false) else false := by
  simp only [Array.set!_eq_setIfInBounds, Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds,
    Array.size_push, Array.getElem?_push]
  by_cases han : a < n
  · have : n ≠ a := by omega
    simp only [this, ↓reduceIte, han]
    by_cases hak : a = k.size
    · subst hak; simp
    · simp [hak]
  · by_cases hae : a = n
    · subst hae
      by_cases hks : k.size = a
      · subst hks; simp [show c ≠ k.size by omega]
      · have : ¬ a < k.size + 1 := by omega
        simp [this, hks]
    · have h1 : n ≠ a := Ne.symm hae
      simp only [h1, ↓reduceIte, han, hae]
      by_cases hak : a = k.size
      · omega
      · simp [hak, Array.getElem?_eq_none (show k.size ≤ a by omega)]

/-- A flag table (`kept` or `capture`) after the allocations of a copy: the old flags
stay, and a new cell has a flag only if the cell that it copies has it. -/
theorem flagFold (fl : State → Array Bool)
    (hfl : ∀ c t, fl (copyStep c t) =
      ((fl t).push false).set! t.heap.size (((fl t).push false).getD c false)) :
    ∀ (xs : List Addr) (t : State), (∀ c ∈ xs, c < t.heap.size) → (fl t).size ≤ t.heap.size →
      (∀ a, a < t.heap.size →
        (fl (xs.foldl (fun t c => copyStep c t) t)).getD a false = (fl t).getD a false) ∧
      (∀ (j : Nat) (hj : j < xs.length),
        (fl (xs.foldl (fun t c => copyStep c t) t)).getD (t.heap.size + j) false = true →
          (fl t).getD xs[j] false = true)
  | [], t, _, _ => ⟨fun _ _ => rfl, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  | x :: xs, t, hlt, hsz => by
    have hx : x < t.heap.size := hlt x (List.mem_cons_self ..)
    have hsz1 : (copyStep x t).heap.size = t.heap.size + 1 := copyStep_size x t
    have hfs : (fl (copyStep x t)).size ≤ (copyStep x t).heap.size := by
      rw [hfl, hsz1]; simp; omega
    have hlt' : ∀ c ∈ xs, c < (copyStep x t).heap.size := fun c hc => by
      rw [hsz1]; exact Nat.lt_succ_of_lt (hlt c (List.mem_cons_of_mem _ hc))
    obtain ⟨ih1, ih2⟩ := flagFold fl hfl xs (copyStep x t) hlt' hfs
    have hold : ∀ a, a < t.heap.size → (fl (copyStep x t)).getD a false = (fl t).getD a false :=
      fun a ha => by rw [hfl, flag_copy _ _ _ _ hsz hx]; simp [ha]
    refine ⟨fun a ha => ?_, fun j hj h => ?_⟩
    · rw [List.foldl_cons, ih1 a (by rw [hsz1]; exact Nat.lt_succ_of_lt ha), hold a ha]
    · rw [List.foldl_cons] at h
      cases j with
      | zero =>
        rw [ih1 _ (by rw [hsz1]; exact Nat.lt_succ_self _), hfl, flag_copy _ _ _ _ hsz hx] at h
        simp only [Nat.add_zero, Nat.lt_irrefl, ↓reduceIte] at h
        by_cases e : (fl t).size = t.heap.size
        · simp only [e, ↓reduceIte] at h; exact h
        · simp [e] at h
      | succ j =>
        have hj' : j < xs.length := by simp at hj; omega
        have e : t.heap.size + (j + 1) = (copyStep x t).heap.size + j := by rw [hsz1]; omega
        rw [e] at h
        have h2 := ih2 j hj' h
        rw [hold _ (hlt _ (List.mem_cons_of_mem _ (List.getElem_mem hj')))] at h2
        exact h2

theorem kept_copyStep (c : Addr) (t : State) :
    (copyStep c t).kept = (t.kept.push false).set! t.heap.size ((t.kept.push false).getD c false) := rfl

theorem capture_copyStep (c : Addr) (t : State) :
    (copyStep c t).capture =
      (t.capture.push false).set! t.heap.size ((t.capture.push false).getD c false) := rfl

theorem storeCell_get (t : State) (a b : Addr) (v : Val) :
    (storeCell t a v).heap[b]? = if b = a ∧ a < t.heap.size then some (some v) else t.heap[b]? := by
  simp only [storeCell, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
  by_cases e : a = b
  · subst e; by_cases h : a < t.heap.size <;> simp [h]
  · simp [e, Ne.symm e]

/-- The store of the copy of a value (`copyFrames`, the loop over the cell pairs). -/
def storeStep (p : Addr × Addr) (t : State) : State :=
  match t.heap[p.1]? with
  | some (some v) => storeCell t p.2 v
  | _ => freeState t p.2

theorem storeFold (xs : List Addr) :
    ∀ (H : Nat) (t : State), (∀ c ∈ xs, c < H) → (∀ c ∈ xs, ∃ v, t.heap[c]? = some (some v)) →
      H + xs.length ≤ t.heap.size →
      ((pairsFrom H xs).foldl (fun t p => storeStep p t) t).heap.size = t.heap.size ∧
      (∀ a, a < H → ((pairsFrom H xs).foldl (fun t p => storeStep p t) t).heap[a]? = t.heap[a]?) ∧
      (∀ (j : Nat) (hj : j < xs.length),
        ((pairsFrom H xs).foldl (fun t p => storeStep p t) t).heap[H + j]? = t.heap[xs[j]]?) ∧
      ∃ h, (pairsFrom H xs).foldl (fun t p => storeStep p t) t = { t with heap := h } := by
  induction xs with
  | nil => intro H t _ _ _; exact ⟨rfl, fun _ _ => rfl, fun j hj => absurd hj (Nat.not_lt_zero _), _, rfl⟩
  | cons x xs ih =>
    intro H t hlt hv hsz
    obtain ⟨v, hxv⟩ := hv x (List.mem_cons_self ..)
    have hxH : x < H := hlt x (List.mem_cons_self ..)
    have hHs : H < t.heap.size := by simp at hsz; omega
    let t1 := storeCell t H v
    have e1 : storeStep (x, H) t = t1 := by simp only [storeStep, hxv]; rfl
    have h1sz : t1.heap.size = t.heap.size := by simp [t1, storeCell]
    have h1get : ∀ a, a ≠ H → t1.heap[a]? = t.heap[a]? := fun a ha => by
      simp only [t1, storeCell, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
      simp [Ne.symm ha]
    have h1H : t1.heap[H]? = some (some v) := by
      simp only [t1, storeCell, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
      simp [hHs]
    obtain ⟨i1, i2, i3, h, eh⟩ := ih (H + 1) t1
      (fun c hc => Nat.lt_succ_of_lt (hlt c (List.mem_cons_of_mem _ hc)))
      (fun c hc => by
        rw [h1get c (Nat.ne_of_lt (hlt c (List.mem_cons_of_mem _ hc)))]
        exact hv c (List.mem_cons_of_mem _ hc))
      (by rw [h1sz]; simp at hsz; omega)
    simp only [pairsFrom, List.foldl_cons, e1]
    refine ⟨i1.trans h1sz, fun a ha => ?_, fun j hj => ?_, ⟨h, by rw [eh]; rfl⟩⟩
    · rw [i2 a (Nat.lt_succ_of_lt ha), h1get a (Nat.ne_of_lt ha)]
    · cases j with
      | zero =>
        simp only [Nat.add_zero, List.getElem_cons_zero]
        rw [i2 H (Nat.lt_succ_self _), h1H, hxv]
      | succ j =>
        have hj' : j < xs.length := by simp at hj; omega
        rw [show H + (j + 1) = H + 1 + j by omega, i3 j hj', List.getElem_cons_succ,
          h1get _ (Nat.ne_of_lt (hlt _ (List.mem_cons_of_mem _ (List.getElem_mem hj'))))]

theorem mem_pairsFrom : ∀ {H : Nat} {xs : List Addr} {p : Addr × Addr}, p ∈ pairsFrom H xs →
    ∃ (j : Nat) (hj : j < xs.length), p = (xs[j], H + j)
  | _, [], _, h => by cases h
  | H, x :: xs, p, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨0, by simp, by simp⟩
    · obtain ⟨j, hj, rfl⟩ := mem_pairsFrom h
      exact ⟨j + 1, by simp; omega, by simp; omega⟩

/-- The state after a copy of a flat template: the new cells at the end of the heap hold
the values of the cells that they copy. A new cell has a flag only if the old cell
has it. -/
structure CopyOut (s s' : State) (xs : List Addr) : Prop where
  size : s'.heap.size = s.heap.size + xs.length
  old : ∀ a, a < s.heap.size → s'.heap[a]? = s.heap[a]?
  new : ∀ (j : Nat) (hj : j < xs.length), s'.heap[s.heap.size + j]? = s.heap[xs[j]]?
  keptOld : ∀ a, a < s.heap.size → s'.kept.getD a false = s.kept.getD a false
  keptNew : ∀ (j : Nat) (hj : j < xs.length), s'.kept.getD (s.heap.size + j) false = true →
    s.kept.getD xs[j] false = true
  capOld : ∀ a, a < s.heap.size → s'.capture.getD a false = s.capture.getD a false
  capNew : ∀ (j : Nat) (hj : j < xs.length), s'.capture.getD (s.heap.size + j) false = true →
    s.capture.getD xs[j] false = true
  rest : ∃ h st k c, s' = { s with heap := h, strong := st, kept := k, capture := c }

theorem copyOwn_mem {env : Env} {s : State} {w : SFrame} {a : Addr} (h : a ∈ copyOwn env s w) :
    ∃ v, s.heap[a]? = some (some v) := by
  unfold copyOwn at h
  split at h
  · split at h
    · obtain ⟨l, -, hl⟩ := List.mem_filterMap.mp h
      unfold ownPredK at hl
      split at hl
      · cases hl
      · split at hl
        · split at hl
          · rename_i hm; cases hl
            revert hm; exact fun h => ⟨_, h⟩
          · cases hl
        · cases hl
    · cases h
  · cases h

/-- The run of a copy of a flat template (stage MM): the copy of the frames, with new
cells for the cells that the frames own (`CopyOut`). -/
theorem run_copyFrames_flat (env : Env) (s : State) (fs : List SFrame) (hsh : CopyShape env fs)
    (hnd : (ownedOf env s fs).Nodup)
    (hv : ∀ a ∈ ownedOf env s fs, ∃ v, s.heap[a]? = some (some v) ∧ AddrFree flatDepth v)
    (hks : s.kept.size ≤ s.heap.size) (hcs : s.capture.size ≤ s.heap.size) :
    ∃ s', StateT.run (ExceptT.run (copyFrames env fs)) s =
      (.ok (fs.map (copyFr (pairsFrom s.heap.size (ownedOf env s fs)) [])), s') ∧
      CopyOut s s' (ownedOf env s fs) := by
  have hcc := clauseConts_of_shape hsh
  have hr1 : ∀ (F : Nat → (List (Nat × List SFrame) × List Nat) →
      M (ForInStep (List (Nat × List SFrame) × List Nat))),
      (∀ x, F x ([], []) = pure (ForInStep.done ([], []))) →
      StateT.run (ExceptT.run (forIn [:100000] (([], []) : List (Nat × List SFrame) × List Nat) F)) s =
        (.ok ([], []), s) := by
    intro F hF
    rw [Std.Legacy.Range.forIn_eq_forIn_range']
    simp only [Std.Legacy.Range.size]
    rw [show (100000 - 0 + 1 - 1) / 1 = 99999 + 1 from rfl, List.range'_succ, List.forIn_cons, hF]
    rfl
  unfold copyFrames
  simp only [hcc, run_bind]
  rw [hr1 _ (fun _ => rfl)]
  simp only [List.map_nil, List.forIn_cons, List.forIn_nil, run_bind]
  rw [run_forIn_append s (copyOwn env s) _ fs [] ?_]
  rotate_left
  · intro w hw acc
    rcases hsh w hw with ⟨cf, bd, rfl, hvw, how, hb⟩ | ⟨i, cls, o, rfl, hbn⟩
    · simp only [run_bind, run_ownCellsK env s cf bd hb, hvw, how, List.forIn_nil, List.append_nil]
      simp [copyOwn, hb]
      rfl
    · simp only [run_bind]
      rw [run_forIn_noop s cls acc _ (fun c hc b => by simp [hbn c hc]; rfl)]
      simp [copyOwn]; rfl
  simp only [run_pure, List.nil_append]
  have hown : List.flatMap (copyOwn env s) fs = ownedOf env s fs := rfl
  rw [hown, run_forIn_noop s _ [] _ (fun c hc b => ?_)]
  rotate_left
  · obtain ⟨v, hcv, hfv⟩ := hv c hc
    simp only [run_bind, run_get, hcv]
    rw [ownedCells, run_ownedCells_free flatDepth deepFuel v b s hfv (by decide)]
    rfl
  simp only [List.reverse_nil, List.append_nil]
  rw [run_forIn_alloc _ ?_ (ownedOf env s fs) [] s hnd (fun _ _ => rfl)]
  rotate_left
  · intro c acc t hl
    simp only [hl, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, run_bind, run_alloc, run_get]
    rfl
  simp only [List.nil_append]
  generalize hxs : ownedOf env s fs = xs at hnd hv ⊢
  have hlt : ∀ c ∈ xs, c < s.heap.size := fun c hc => by
    obtain ⟨v, hcv, -⟩ := hv c hc
    exact (Array.getElem?_eq_some_iff.mp hcv).1
  generalize hA : List.foldl (fun t c => copyStep c t) s xs = A
  have hAh : ∀ a, A.heap[a]? = if a < s.heap.size then s.heap[a]?
      else if a < s.heap.size + xs.length then some (some .moved) else none := by
    rw [← hA]; exact copyFold_heap xs s
  have hAsz : A.heap.size = s.heap.size + xs.length := by rw [← hA]; exact copyFold_size xs s
  let P : State → Prop := fun t => (∀ c ∈ xs, t.heap[c]? = s.heap[c]?) ∧
    (∀ (j : Nat), j < xs.length → ∃ w, t.heap[s.heap.size + j]? = some (some w))
  have hPA : P A := by
    refine ⟨fun c hc => by rw [hAh]; simp [hlt c hc], fun j hj => ⟨.moved, ?_⟩⟩
    rw [hAh]
    have h1 : ¬ s.heap.size + j < s.heap.size := by omega
    have h2 : s.heap.size + j < s.heap.size + xs.length := by omega
    simp only [h1, h2, ↓reduceIte]
  rw [run_forIn_unit (pairsFrom s.heap.size xs) _ storeStep P ?_ ?_ A hPA]
  rotate_left
  · intro p hp t hP
    obtain ⟨j, hj, rfl⟩ := mem_pairsFrom hp
    obtain ⟨v, hcv, hfv⟩ := hv _ (List.getElem_mem hj)
    have h1 : t.heap[xs[j]]? = some (some v) := by rw [hP.1 _ (List.getElem_mem hj), hcv]
    obtain ⟨w, hw⟩ := hP.2 j hj
    simp only [run_bind, run_get, h1]
    rw [remapVal, run_remapVal_free _ _ flatDepth deepFuel v t hfv (by decide)]
    simp only [run_store_cell t _ w v hw]
    simp only [storeStep, h1]
    rfl
  · intro p hp t hP
    obtain ⟨j, hj, rfl⟩ := mem_pairsFrom hp
    obtain ⟨v, hcv, -⟩ := hv _ (List.getElem_mem hj)
    have h1 : t.heap[xs[j]]? = some (some v) := by rw [hP.1 _ (List.getElem_mem hj), hcv]
    simp only [storeStep, h1]
    refine ⟨fun c hc => ?_, fun j' hj' => ?_⟩
    · rw [storeCell_get]
      split
      · rename_i e
        exact absurd (e.1 ▸ hlt c hc) (Nat.not_lt.mpr (Nat.le_add_right _ j))
      · exact hP.1 c hc
    · rw [storeCell_get]
      split
      · exact ⟨v, rfl⟩
      · exact hP.2 j' hj'
  simp only [run_copyList _ [] _ fs (fun w hw id h e => by
    rcases hsh w hw with ⟨cf, bd, rfl, -⟩ | ⟨i, cls, o, rfl, -⟩ <;> cases e)]
  refine ⟨_, rfl, ?_⟩
  have hAv : ∀ c ∈ xs, ∃ v, A.heap[c]? = some (some v) := fun c hc => by
    obtain ⟨v, hcv, -⟩ := hv c hc
    exact ⟨v, by rw [hAh]; simp only [hlt c hc, ↓reduceIte]; exact hcv⟩
  obtain ⟨f1, f2, f3, ⟨h, eh⟩⟩ := storeFold xs s.heap.size A hlt hAv (Nat.le_of_eq hAsz.symm)
  have hk := flagFold (·.kept) kept_copyStep xs s hlt hks
  have hc := flagFold (·.capture) capture_copyStep xs s hlt hcs
  obtain ⟨h0, st0, k0, c0, eA⟩ := copyFold_eq xs s
  rw [hA] at hk hc eA
  rw [eh]
  refine ⟨?_, fun a ha => ?_, fun j hj => ?_, fun a ha => hk.1 a ha, fun j hj h' => hk.2 j hj h',
    fun a ha => hc.1 a ha, fun j hj h' => hc.2 j hj h', ⟨h, A.strong, A.kept, A.capture, ?_⟩⟩
  · show h.size = _
    have e1 : ({ A with heap := h } : State).heap.size = A.heap.size := by rw [← eh]; exact f1
    rw [← hAsz]; exact e1
  · have e1 := f2 a ha
    rw [eh] at e1
    show h[a]? = _
    rw [show h[a]? = ({ A with heap := h } : State).heap[a]? from rfl, e1, hAh]; simp [ha]
  · have e1 := f3 j hj
    rw [eh] at e1
    obtain ⟨v, hcv, -⟩ := hv _ (List.getElem_mem hj)
    show h[s.heap.size + j]? = _
    rw [show h[s.heap.size + j]? = ({ A with heap := h } : State).heap[s.heap.size + j]? from rfl, e1,
      hAh]
    simp [hlt _ (List.getElem_mem hj)]
  · rw [eA]

end Weft.Safety
