import Weft.Safety.Copy

/-! # The drop of a flat template (stage MM)

`dropFrames` of the frames of a multi-shot template (code frames and handler marks)
frees only cells of those frames. The values in them have no address, so the drop
frees no other cell. -/

namespace Weft.Safety
open Weft.Sem Weft.IR

/-- A loop whose each step keeps an invariant `P` ends in a state with `P`. -/
theorem run_forIn_inv {α} (xs : List α) (F : α → PUnit → M (ForInStep PUnit)) (P : State → Prop)
    (hF : ∀ x ∈ xs, ∀ t, P t → ∃ t', StateT.run (ExceptT.run (F x ⟨⟩)) t = (.ok (.yield ⟨⟩), t') ∧ P t')
    (t : State) (ht : P t) :
    ∃ t', StateT.run (ExceptT.run (forIn xs ⟨⟩ F)) t = (.ok ⟨⟩, t') ∧ P t' := by
  induction xs generalizing t with
  | nil => exact ⟨t, rfl, ht⟩
  | cons x xs ih =>
    obtain ⟨t1, h1, hP1⟩ := hF x (List.mem_cons_self ..) t ht
    simp only [List.forIn_cons, run_bind, h1]
    exact ih (fun y hy => hF y (List.mem_cons_of_mem _ hy)) t1 hP1

/-- A bind whose two parts keep invariants. -/
theorem run_inv_bind {α β} (x : M α) (k : α → M β) (P Q : State → Prop) {a : α} {b : β} {t : State}
    (hx : ∃ t', StateT.run (ExceptT.run x) t = (.ok a, t') ∧ P t')
    (hk : ∀ t', P t' → ∃ t'', StateT.run (ExceptT.run (k a)) t' = (.ok b, t'') ∧ Q t'') :
    ∃ t'', StateT.run (ExceptT.run (x >>= k)) t = (.ok b, t'') ∧ Q t'' := by
  obtain ⟨t', h1, h2⟩ := hx
  obtain ⟨t'', h3, h4⟩ := hk t' h2
  exact ⟨t'', by simp only [run_bind, h1, h3], h4⟩

/-- `dropVal` of a value with no address changes nothing. -/
theorem run_dropVal_addrFree : ∀ (n fuel : Nat) (v : Val) (s : State), AddrFree n v → n < fuel →
    StateT.run (ExceptT.run (dropVal.go fuel v)) s = (.ok (), s) := by
  intro n
  induction n with
  | zero =>
    intro fuel v s hv hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    cases v with
    | iter it => cases it <;> simp_all [AddrFree] <;> rfl
    | _ => simp_all [AddrFree] <;> rfl
  | succ n ih =>
    intro fuel v s hv hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have go : ∀ vs : List Val, (∀ x ∈ vs, AddrFree n x) →
        StateT.run (ExceptT.run (forIn vs () fun x _ => do
          dropVal.go f x; pure (ForInStep.yield ()) : M Unit)) s = (.ok (), s) := by
      intro vs h
      refine run_forIn_noop s vs () _ ?_
      intro x hx b
      simp only [run_bind, ih f x s (h x hx) (by omega)]
      rfl
    cases v with
    | tuple vs => simp only [dropVal.go, run_bind, go vs hv]; rfl
    | strct a vs l => simp only [dropVal.go, run_bind, go vs hv]; rfl
    | enm a k vs => simp only [dropVal.go, run_bind, go vs hv]; rfl
    | list t vs => simp only [dropVal.go, run_bind, go vs hv]; rfl
    | iter it => cases it <;> first | rfl | simp [AddrFree] at hv
    | _ => first | rfl | simp [AddrFree] at hv

/-- `dropVal` of a value that a template can hold keeps the state (stage MM-g). -/
theorem run_dropVal_rof (v : Val) (s : State) (hv : RefOrFree v) :
    StateT.run (ExceptT.run (dropVal v)) s = (.ok (), s) := by
  rcases hv with hv | ⟨p, rfl⟩
  · exact run_dropVal_addrFree flatDepth deepFuel v s hv (by decide)
  · rfl

/-- The cells of the locals of code frame `w` that are not upvars. -/
def ownLocalCells (env : Env) : SFrame → List Addr
  | .code cf => match env.prog.bodies[cf.body]? with
    | some bd => (List.range cf.cells.size).filterMap fun l =>
        if bd.foreign l then none else cf.cells[l]?.join
    | none => []
  | _ => []

/-- The cells that a drop of frames `fs` can free. -/
def dropCells (env : Env) (fs : List SFrame) : List Addr := fs.flatMap (ownLocalCells env)

/-- What the drop of a flat template keeps: the heap has the same size, cells out of
`S` are the same, a cell in `S` is the same or free, and the values in `S` have no
address. Only the heap changes. -/
structure DropKeep (t0 : State) (S : List Addr) (t : State) : Prop where
  size : t.heap.size = t0.heap.size
  out : ∀ a : Addr, a ∉ S → t.heap[a]? = t0.heap[a]?
  same_or_free : ∀ a : Addr, t.heap[a]? = t0.heap[a]? ∨ t.heap[a]? = some none
  free : ∀ a ∈ S, ∀ v, t.heap[a]? = some (some v) → RefOrFree v
  rest : t = { t0 with heap := t.heap }

theorem dropKeep_refl (t0 : State) (S : List Addr)
    (hv : ∀ a ∈ S, ∀ v, t0.heap[a]? = some (some v) → RefOrFree v) :
    DropKeep t0 S t0 :=
  ⟨rfl, fun _ _ => rfl, fun _ => .inl rfl, hv, rfl⟩

theorem dropKeep_free {t0 t : State} {S : List Addr} {a : Addr} (h : DropKeep t0 S t)
    (ha : a ∈ S) : DropKeep t0 S (freeState t a) := by
  have hg : ∀ b, (freeState t a).heap[b]? = if b = a ∧ a < t.heap.size then some none
      else t.heap[b]? := by
    intro b
    simp only [freeState, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
    by_cases e : a = b
    · subst e; by_cases h : a < t.heap.size <;> simp [h]
    · simp [e, Ne.symm e]
  refine ⟨?_, fun b hb => ?_, fun b => ?_, fun b hbS v hv => ?_, ?_⟩
  · simp only [freeState, Array.set!_eq_setIfInBounds, Array.size_setIfInBounds]; exact h.size
  · rw [hg]; split
    · rename_i e; exact absurd (e.1 ▸ ha) hb
    · exact h.out b hb
  · rw [hg]; split
    · exact .inr rfl
    · exact h.same_or_free b
  · rw [hg] at hv; split at hv
    · cases hv
    · exact h.free b hbS v hv
  · have r := h.rest
    unfold freeState
    conv => lhs; rw [r]

/-- The end of a code frame whose own cells lie in `S` keeps `DropKeep`. -/
theorem run_endFrame_keep (env : Env) (t0 t : State) (S : List Addr) (cf : Frame) (bd : Body)
    (hb : env.prog.bodies[cf.body]? = some bd) (hS : ∀ a ∈ ownLocalCells env (.code cf), a ∈ S)
    (h : DropKeep t0 S t) :
    ∃ t', StateT.run (ExceptT.run (endFrame env cf)) t = (.ok (), t') ∧ DropKeep t0 S t' := by
  unfold endFrame
  refine run_inv_bind _ _ (fun u => u = t) _ ⟨t, run_ownCells env t cf bd hb, rfl⟩ ?_
  intro u hu; subst u
  refine run_inv_bind _ _ (DropKeep t0 S) _ (a := ⟨⟩) ?_ (fun u hu => ⟨u, rfl, hu⟩)
  refine run_forIn_inv _ _ (DropKeep t0 S) (fun a ha u hu => ?_) t h
  have haS : a ∈ S := by
    apply hS
    obtain ⟨l, hl, hp⟩ := List.mem_filterMap.mp ha
    simp only [ownLocalCells, hb]
    refine List.mem_filterMap.mpr ⟨l, List.mem_reverse.mp hl, ?_⟩
    unfold ownPred at hp
    split at hp
    · cases hp
    · rename_i hf
      simp only [hf, Bool.false_eq_true, ↓reduceIte]
      split at hp
      · rename_i a' hc
        have e : a' = a := by
          revert hp
          cases ((t.heap[a']? matches some (some _)) && !(t.kept.getD a' false)) <;> simp
        subst e; rw [hc]; rfl
      · cases hp
  simp only [run_bind, run_get]
  split
  · rename_i v hv
    simp only [run_bind, run_dropVal_rof v u (hu.free a haS v hv), run_free]
    exact ⟨_, rfl, dropKeep_free hu haS⟩
  · simp only [run_bind, run_free]
    exact ⟨_, rfl, dropKeep_free hu haS⟩

/-- The drop of flat template frames keeps `DropKeep` for the cells of the frames. -/
theorem run_dropFrames_flat (env : Env) (t0 : State) (fs : List SFrame) (hsh : CopyShape env fs)
    (hv : ∀ a ∈ dropCells env fs, ∀ v, t0.heap[a]? = some (some v) → RefOrFree v) :
    ∃ t', StateT.run (ExceptT.run (dropFrames env fs)) t0 = (.ok (), t') ∧
      DropKeep t0 (dropCells env fs) t' := by
  unfold dropFrames
  rw [show deepFuel = (deepFuel - 1) + 1 from rfl, dropFrames.go]
  refine run_inv_bind _ _ (DropKeep t0 (dropCells env fs)) _ (a := ⟨⟩) ?_ (fun u hu => ⟨u, rfl, hu⟩)
  refine run_forIn_inv _ _ _ (fun w hw u hu => ?_) t0 (dropKeep_refl t0 _ hv)
  rcases hsh w hw with ⟨cf, bd, rfl, -, -, hb, -⟩ | ⟨i, cls, o, rfl, -⟩
  · obtain ⟨t', h1, h2⟩ := run_endFrame_keep env t0 u (dropCells env fs) cf bd hb
      (fun a ha => List.mem_flatMap.mpr ⟨_, hw, ha⟩) hu
    simp only [run_bind, h1]
    exact ⟨t', rfl, h2⟩
  · exact ⟨u, rfl, hu⟩

end Weft.Safety
