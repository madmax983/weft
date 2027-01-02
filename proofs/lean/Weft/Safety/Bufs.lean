/-
The buffers of a value (Track M, stage M6 part 4).

A `Vec` value is the address of a heap buffer that holds `.list xs`. `bufs h k v`
gives the buffers that value `v` of shape `k` owns in heap `h`: the buffer of each
`Vec` in it, and the buffers of the elements. It is `none` if `v` does not have
shape `k` or a buffer is missing. `run_dropVal_bufs`: `dropVal` frees these buffers
and changes nothing else (`Freed`), if they are all different.
-/
import Weft.Safety.Frame
import Weft.Safety.VTy
import Weft.Safety.Targets

namespace Weft.Safety

open Weft.Sem Weft.IR

/-- The elements of buffer `b` with the ghost tag `t` in heap `h`: none if the address holds
no list or the tag is another one (stage E1). -/
def bufOf (h : Array (Option Val)) (b : Addr) (t : Option VTy) : Option (List Val) :=
  match h[b]? with
  | some (some (.list t' xs)) => if t' = t then some xs else none
  | _ => none

theorem bufOf_eq {h : Array (Option Val)} {b : Addr} {t : Option VTy} {xs : List Val} :
    bufOf h b t = some xs ↔ h[b]? = some (some (.list t xs)) := by
  unfold bufOf
  constructor
  · intro e
    split at e
    · rename_i t' ys hy
      split at e
      · rename_i ht; cases e; rw [hy, ht]
      · cases e
    · cases e
  · intro e; simp [e]

theorem bufOf_congr {h h' : Array (Option Val)} {b : Addr} {t : Option VTy} {xs : List Val}
    (hb : bufOf h b t = some xs) (e : h'[b]? = h[b]?) : bufOf h' b t = some xs := by
  rw [bufOf_eq] at hb ⊢; rw [e]; exact hb

mutual
/-- The buffers that value `v` of shape `k` owns in heap `h`. -/
def bufs (h : Array (Option Val)) : VTy → Val → Option (List Addr)
  | .int, .int _ | .bool, .bool _ | .unit, .unit | .str, .str _ | .dur, .dur _
  | .rng, .iter (.range _ _) => some []
  | .tuple ks, .tuple vs => bufsS h ks vs
  | .strct a ks, .strct a' vs none => if a' = a then bufsS h ks vs else none
  | .enm a kss, .enm a' j vs => if a' = a then bufsV h kss j vs else none
  | .vec k, .vec b t =>
    match bufOf h b t with
    | some xs => (bufsL h k xs).map (b :: ·)
    | none => none
  | _, _ => none
  termination_by k _ => (sizeOf k, 0)
/-- The buffers of the parts `vs` of shapes `ks`. -/
def bufsS (h : Array (Option Val)) : List VTy → List Val → Option (List Addr)
  | [], [] => some []
  | k :: ks, v :: vs =>
    match bufs h k v, bufsS h ks vs with
    | some x, some y => some (x ++ y)
    | _, _ => none
  | _, _ => none
  termination_by ks _ => (sizeOf ks, 0)
/-- The buffers of the parts `vs` of variant `j`. -/
def bufsV (h : Array (Option Val)) : List (List VTy) → Nat → List Val → Option (List Addr)
  | [], _, _ => none
  | ks :: _, 0, vs => bufsS h ks vs
  | _ :: kss, j + 1, vs => bufsV h kss j vs
  termination_by kss _ _ => (sizeOf kss, 0)
/-- The buffers of the elements `xs` of shape `k`. -/
def bufsL (h : Array (Option Val)) (k : VTy) : List Val → Option (List Addr)
  | [] => some []
  | x :: xs =>
    match bufs h k x, bufsL h k xs with
    | some a, some b => some (a ++ b)
    | _, _ => none
  termination_by xs => (sizeOf k, xs.length + 1)
end

/-- From `s` to `s'`, the allocations `bs` are freed and nothing else changes. -/
def Freed (s s' : State) (bs : List Addr) : Prop :=
  s' = { s with heap := s'.heap } ∧ s'.heap.size = s.heap.size ∧
    ∀ x : Addr, s'.heap[x]? = if x ∈ bs then s.heap[x]?.map (fun _ => none) else s.heap[x]?

theorem freed_refl (s : State) : Freed s s [] := by
  refine ⟨rfl, rfl, fun x => ?_⟩
  simp

theorem freed_mem {s s' : State} {bs cs : List Addr} (h : Freed s s' bs)
    (e : ∀ x, x ∈ bs ↔ x ∈ cs) : Freed s s' cs := by
  refine ⟨h.1, h.2.1, fun x => ?_⟩
  rw [h.2.2 x]
  simp only [e x]

theorem freed_free (s : State) (b : Addr) : Freed s (freeState s b) [b] := by
  refine ⟨rfl, by simp [freeState], fun x => ?_⟩
  simp only [freeState, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds,
    List.mem_singleton]
  by_cases e : x = b
  · subst e
    by_cases hx : x < s.heap.size
    · simp [hx]
    · simp [hx]
  · simp [Ne.symm e, e]

theorem freed_trans {s1 s2 s3 : State} {bs cs : List Addr} (h1 : Freed s1 s2 bs)
    (h2 : Freed s2 s3 cs) : Freed s1 s3 (bs ++ cs) := by
  refine ⟨?_, by rw [h2.2.1, h1.2.1], fun x => ?_⟩
  · rw [h2.1, h1.1]
  · rw [h2.2.2 x, h1.2.2 x]
    by_cases hb : x ∈ bs <;> by_cases hc : x ∈ cs <;> simp [hb, hc]
    cases s1.heap[x]? <;> rfl

/-- The heap of `s'` is the heap of `s` at each address of `bs`. -/
def SameAt (h h' : Array (Option Val)) (bs : List Addr) : Prop :=
  ∀ x ∈ bs, h'[x]? = h[x]?

mutual
theorem bufs_congr : ∀ (h h' : Array (Option Val)) (k : VTy) (v : Val) (bs : List Addr),
    bufs h k v = some bs → SameAt h h' bs → bufs h' k v = some bs
  | h, h', k, v, bs, hb, hs => by
    cases k <;> cases v <;> (try (simp [bufs] at hb; done))
    all_goals try (rename IterSt => x; cases x <;> (try (simp [bufs] at hb; done)))
    all_goals first
      | (simp only [bufs] at hb ⊢; exact hb)
      | skip
    case tuple.tuple ks vs =>
      simp only [bufs] at hb ⊢; exact bufsS_congr h h' ks vs bs hb hs
    case strct.strct a ks a' vs l =>
      cases l with
      | some _ => simp [bufs] at hb
      | none =>
        simp only [bufs] at hb ⊢
        split at hb
        · rename_i e; simp only [e, ↓reduceIte]; exact bufsS_congr h h' ks vs bs hb hs
        · cases hb
    case enm.enm a kss a' j vs =>
      simp only [bufs] at hb ⊢
      split at hb
      · rename_i e; simp only [e, ↓reduceIte]; exact bufsV_congr h h' kss j vs bs hb hs
      · cases hb
    case vec.vec k b t =>
      simp only [bufs] at hb ⊢
      split at hb
      · rename_i xs hx
        obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.mp hb
        have hb' : bufOf h' b t = some xs := bufOf_congr hx (hs b (List.mem_cons_self ..))
        simp only [hb']
        rw [bufsL_congr h h' k xs cs hcs (fun x hx => hs x (List.mem_cons_of_mem _ hx))]
        rfl
      · cases hb
  termination_by _ _ k => (sizeOf k, 0)
theorem bufsS_congr : ∀ (h h' : Array (Option Val)) (ks : List VTy) (vs : List Val)
    (bs : List Addr), bufsS h ks vs = some bs → SameAt h h' bs → bufsS h' ks vs = some bs
  | h, h', [], [], bs, hb, _ => by simp only [bufsS] at hb ⊢; exact hb
  | h, h', k :: ks, v :: vs, bs, hb, hs => by
    simp only [bufsS] at hb ⊢
    split at hb
    · rename_i x y hx hy
      cases hb
      rw [bufs_congr h h' k v x hx (fun z hz => hs z (List.mem_append_left _ hz)),
        bufsS_congr h h' ks vs y hy (fun z hz => hs z (List.mem_append_right _ hz))]
    · cases hb
  | _, _, [], _ :: _, _, hb, _ | _, _, _ :: _, [], _, hb, _ => by simp [bufsS] at hb
  termination_by _ _ ks => (sizeOf ks, 0)
theorem bufsV_congr : ∀ (h h' : Array (Option Val)) (kss : List (List VTy)) (j : Nat)
    (vs : List Val) (bs : List Addr), bufsV h kss j vs = some bs → SameAt h h' bs →
    bufsV h' kss j vs = some bs
  | _, _, [], _, _, _, hb, _ => by simp [bufsV] at hb
  | h, h', ks :: _, 0, vs, bs, hb, hs => by
    simp only [bufsV] at hb ⊢; exact bufsS_congr h h' ks vs bs hb hs
  | h, h', _ :: kss, j + 1, vs, bs, hb, hs => by
    simp only [bufsV] at hb ⊢; exact bufsV_congr h h' kss j vs bs hb hs
  termination_by _ _ kss => (sizeOf kss, 0)
theorem bufsL_congr : ∀ (h h' : Array (Option Val)) (k : VTy) (xs : List Val)
    (bs : List Addr), bufsL h k xs = some bs → SameAt h h' bs → bufsL h' k xs = some bs
  | h, h', k, [], bs, hb, _ => by simp only [bufsL] at hb ⊢; exact hb
  | h, h', k, x :: xs, bs, hb, hs => by
    simp only [bufsL] at hb ⊢
    split at hb
    · rename_i a b ha hb'
      cases hb
      rw [bufs_congr h h' k x a ha (fun z hz => hs z (List.mem_append_left _ hz)),
        bufsL_congr h h' k xs b hb' (fun z hz => hs z (List.mem_append_right _ hz))]
    · cases hb
  termination_by _ _ k xs => (sizeOf k, xs.length + 1)
end

/-- The buffers of a list of values, each with its shape. -/
def bufsZ (h : Array (Option Val)) : List (VTy × Val) → Option (List Addr)
  | [] => some []
  | (k, x) :: zs =>
    match bufs h k x, bufsZ h zs with
    | some a, some b => some (a ++ b)
    | _, _ => none

theorem bufsZ_of_bufsS (h : Array (Option Val)) : ∀ (ks : List VTy) (vs : List Val)
    (bs : List Addr), bufsS h ks vs = some bs →
    bufsZ h (ks.zip vs) = some bs ∧ (ks.zip vs).map Prod.snd = vs ∧
      ∀ z ∈ ks.zip vs, z.1.depth ≤ depths ks
  | [], [], bs, hb => by simp only [bufsS] at hb; cases hb; exact ⟨rfl, rfl, by simp⟩
  | k :: ks, v :: vs, bs, hb => by
    simp only [bufsS] at hb
    split at hb
    · rename_i x y hx hy
      cases hb
      obtain ⟨h1, h2, h3⟩ := bufsZ_of_bufsS h ks vs y hy
      refine ⟨by simp only [List.zip_cons_cons, bufsZ, hx, h1], by simp [h2], ?_⟩
      intro z hz
      simp only [List.zip_cons_cons, List.mem_cons] at hz
      rcases hz with rfl | hz
      · simp only [depths]; exact Nat.le_max_left _ _
      · exact Nat.le_trans (h3 z hz) (by simp only [depths]; exact Nat.le_max_right _ _)
    · cases hb
  | [], _ :: _, _, hb | _ :: _, [], _, hb => by simp [bufsS] at hb

theorem bufsZ_of_bufsL (h : Array (Option Val)) (k : VTy) : ∀ (xs : List Val)
    (bs : List Addr), bufsL h k xs = some bs → bufsZ h (xs.map (k, ·)) = some bs
  | [], bs, hb => by simp only [bufsL] at hb; cases hb; rfl
  | x :: xs, bs, hb => by
    simp only [bufsL] at hb
    split at hb
    · rename_i a b ha hb'
      cases hb
      simp only [List.map_cons, bufsZ, ha, bufsZ_of_bufsL h k xs b hb']
    · cases hb

theorem bufsZ_of_bufsV (h : Array (Option Val)) : ∀ (kss : List (List VTy)) (j : Nat)
    (vs : List Val) (bs : List Addr), bufsV h kss j vs = some bs →
    ∃ ks, bufsS h ks vs = some bs ∧ depths ks ≤ depthss kss
  | [], _, _, _, hb => by simp [bufsV] at hb
  | ks :: _, 0, vs, bs, hb => by
    simp only [bufsV] at hb
    exact ⟨ks, hb, by simp only [depthss]; exact Nat.le_max_left _ _⟩
  | _ :: kss, j + 1, vs, bs, hb => by
    simp only [bufsV] at hb
    obtain ⟨ks, h1, h2⟩ := bufsZ_of_bufsV h kss j vs bs hb
    exact ⟨ks, h1, Nat.le_trans h2 (by simp only [depthss]; exact Nat.le_max_right _ _)⟩

theorem bufsZ_congr (h h' : Array (Option Val)) : ∀ (zs : List (VTy × Val)) (bs : List Addr),
    bufsZ h zs = some bs → SameAt h h' bs → bufsZ h' zs = some bs
  | [], bs, hb, _ => hb
  | (k, x) :: zs, bs, hb, hs => by
    simp only [bufsZ] at hb ⊢
    split at hb
    · rename_i a b ha hb'
      cases hb
      rw [bufs_congr h h' k x a ha (fun z hz => hs z (List.mem_append_left _ hz)),
        bufsZ_congr h h' zs b hb' (fun z hz => hs z (List.mem_append_right _ hz))]
    · cases hb

/-- A loop that frees the buffers of each value frees the buffers of the list. -/
theorem run_forIn_freed (F : Val → M Unit) :
    ∀ (zs : List (VTy × Val)) (s : State) (bs : List Addr), bufsZ s.heap zs = some bs →
    bs.Nodup →
    (∀ z ∈ zs, ∀ (s : State) (c : List Addr), bufs s.heap z.1 z.2 = some c → c.Nodup →
      ∃ s', StateT.run (ExceptT.run (F z.2)) s = (.ok (), s') ∧ Freed s s' c) →
    ∃ s', StateT.run (ExceptT.run (forIn (zs.map Prod.snd) () fun x _ => do
        F x; pure (ForInStep.yield ()) : M Unit)) s = (.ok (), s') ∧ Freed s s' bs
  | [], s, bs, hb, _, _ => by
    simp only [bufsZ] at hb; cases hb
    exact ⟨s, rfl, freed_refl s⟩
  | (k, x) :: zs, s, bs, hb, hn, hF => by
    simp only [bufsZ] at hb
    split at hb
    · rename_i a b ha hb'
      cases hb
      have hna := (List.nodup_append.mp hn).1
      have hnb := (List.nodup_append.mp hn).2.1
      have hdis := (List.nodup_append.mp hn).2.2
      obtain ⟨s1, h1, hf1⟩ := hF (k, x) (List.mem_cons_self ..) s a ha hna
      have hb1 : bufsZ s1.heap zs = some b := by
        refine bufsZ_congr s.heap s1.heap zs b hb' fun y hy => ?_
        rw [hf1.2.2 y]
        have : y ∉ a := fun hya => hdis y hya y hy rfl
        simp [this]
      obtain ⟨s2, h2, hf2⟩ := run_forIn_freed F zs s1 b hb1 hnb
        (fun z hz => hF z (List.mem_cons_of_mem _ hz))
      refine ⟨s2, ?_, freed_trans hf1 hf2⟩
      simp only [List.map_cons, List.forIn_cons, run_bind, h1, run_pure]
      exact h2
    · cases hb

/-- `dropVal` on a value whose buffers are all different frees them and changes
nothing else. -/
theorem run_dropVal_bufs : ∀ (fuel : Nat) (k : VTy) (v : Val) (s : State) (bs : List Addr),
    bufs s.heap k v = some bs → bs.Nodup → 2 * k.depth < fuel →
    ∃ s', StateT.run (ExceptT.run (dropVal.go fuel v)) s = (.ok (), s') ∧ Freed s s' bs := by
  intro fuel
  induction fuel using Nat.strongRecOn with
  | ind fuel ih0 =>
    intro k v s bs hb hn hf
    obtain ⟨n, rfl⟩ : ∃ n, fuel = n + 1 := ⟨fuel - 1, by omega⟩
    have ih := ih0 n (Nat.lt_succ_self n)
    have parts : ∀ (ks : List VTy) (vs : List Val), bufsS s.heap ks vs = some bs →
        2 * depths ks < n →
        ∃ s', StateT.run (ExceptT.run (forIn vs () fun x _ => do
          dropVal.go n x; pure (ForInStep.yield ()) : M Unit)) s = (.ok (), s') ∧
          Freed s s' bs := by
      intro ks vs hs hd
      obtain ⟨hz, hm, hdz⟩ := bufsZ_of_bufsS s.heap ks vs bs hs
      have := run_forIn_freed (dropVal.go n) (ks.zip vs) s bs hz hn
        (fun z hz s c hc hnc => ih z.1 z.2 s c hc hnc (by have := hdz z hz; omega))
      rw [hm] at this
      exact this
    cases k <;> cases v <;> (try (simp [bufs] at hb; done))
    all_goals try (rename IterSt => x; cases x <;> (try (simp [bufs] at hb; done)))
    all_goals first
      | (simp only [bufs, Option.some.injEq] at hb; subst hb
         exact ⟨s, rfl, freed_refl s⟩)
      | skip
    case tuple.tuple ks vs =>
      simp only [bufs] at hb
      simp only [VTy.depth] at hf
      simp only [dropVal.go]
      obtain ⟨s', h1, hf1⟩ := parts ks vs hb (by omega)
      exact ⟨s', by rw [run_bind, h1]; rfl, hf1⟩
    case strct.strct a ks a' vs l =>
      cases l with
      | some _ => simp [bufs] at hb
      | none =>
        simp only [bufs] at hb
        split at hb
        · simp only [VTy.depth] at hf
          simp only [dropVal.go]
          obtain ⟨s', h1, hf1⟩ := parts ks vs hb (by omega)
          exact ⟨s', by rw [run_bind, h1]; rfl, hf1⟩
        · cases hb
    case enm.enm a kss a' j vs =>
      simp only [bufs] at hb
      split at hb
      · obtain ⟨ks, hks, hd⟩ := bufsZ_of_bufsV s.heap kss j vs bs hb
        simp only [VTy.depth] at hf
        simp only [dropVal.go]
        obtain ⟨s', h1, hf1⟩ := parts ks vs hks (by omega)
        exact ⟨s', by rw [run_bind, h1]; rfl, hf1⟩
      · cases hb
    case vec.vec k b t =>
      simp only [bufs] at hb
      split at hb
      · rename_i xs hx
        obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.mp hb
        simp only [VTy.depth] at hf
        obtain ⟨g, rfl⟩ : ∃ g, n = g + 1 := ⟨n - 1, by omega⟩
        have hnc := (List.nodup_cons.mp hn).2
        have hbc := (List.nodup_cons.mp hn).1
        have hz := bufsZ_of_bufsL s.heap k xs cs hcs
        obtain ⟨s1, h1, hf1⟩ := run_forIn_freed (dropVal.go g) (xs.map (k, ·)) s cs hz hnc
          (fun z hz s c hc hnc => by
            obtain ⟨x, -, rfl⟩ := List.mem_map.mp hz
            exact ih0 g (by omega) k x s c hc hnc (by omega))
        have hmap : (xs.map (k, ·)).map Prod.snd = xs := by
          rw [List.map_map]; exact List.map_id' xs
        rw [hmap] at h1
        refine ⟨freeState s1 b, ?_, freed_mem (freed_trans hf1 (freed_free s1 b)) ?_⟩
        · simp only [dropVal.go, run_bind, run_get, bufOf_eq.mp hx, h1, free, run_modify]
          rfl
        · intro y; simp [or_comm]
      · cases hb

/-! ## The buffers of a value with no shape

A cell can hold a value with no shape (a local with no value after a join keeps the
old value). `treeBufs h n v` gives the buffers of `v` to depth `n`, with no shape:
`dropVal` frees them at `Dead`, at a write and at the end of the frame. -/

mutual
/-- The buffers of value `v` in heap `h`, to depth `n`. -/
def treeBufs (h : Array (Option Val)) : Nat → Val → Option (List Addr)
  | 0, _ => none
  | n + 1, v =>
    match v with
    | .int _ | .bool _ | .unit | .str _ | .dur _ | .moved | .ref _
    | .fnItem _ | .cap _ _ | .kont _ | .scope _
    | .iter _ => some []
    | .closure _ _ os _ => treeBufsO h n os
    | .tuple vs | .strct _ vs _ | .enm _ _ vs => treeBufsL h n vs
    | .vec b t =>
      match bufOf h b t with
      | some xs => (treeBufsL h n xs).map (b :: ·)
      | none => none
    | _ => none
  termination_by n _ => (n, 0, 0)
/-- The buffers of the values `xs`, each to depth `n`. -/
def treeBufsL (h : Array (Option Val)) (n : Nat) : List Val → Option (List Addr)
  | [] => some []
  | x :: xs =>
    match treeBufs h n x, treeBufsL h n xs with
    | some a, some b => some (a ++ b)
    | _, _ => none
  termination_by xs => (n, 0, xs.length + 1)
/-- The cells `os` that a closure value owns (its `ByMove` captures, M7 part 5): each
cell, then the buffers of its value. The value of an owned cell is a `Vec` (the
captures of part 5), and its elements count to depth `n`, as for a `Vec` in a cell at
depth `n + 1`. A cell with another value is not a tree. The tag of the `Vec` is a shape
with no `Vec` part, or no tag (stage NB): a closure owns no `Vec` of heavy elements. -/
def treeBufsO (h : Array (Option Val)) (n : Nat) : List Addr → Option (List Addr)
  | [] => some []
  | o :: os =>
    match h[o]?, treeBufsO h n os with
    | some (some (.vec b t)), some r =>
      if t.all VTy.noVec then
        match bufOf h b t with
        | some xs => (treeBufsL h n xs).map (fun a => o :: b :: (a ++ r))
        | none => none
      else none
    | _, _ => none
  termination_by os => (n, 1, os.length)
end

/-! `freeBufs h n v`: the buffers that `dropVal` frees. They are the buffers of
`treeBufs`, but `dropVal` does not go into a closure value: the cells that a closure
owns stay (the interpreter does the same). -/

mutual
/-- The buffers of value `v` that `dropVal` frees, to depth `n`. -/
def freeBufs (h : Array (Option Val)) : Nat → Val → Option (List Addr)
  | 0, _ => none
  | n + 1, v =>
    match v with
    | .int _ | .bool _ | .unit | .str _ | .dur _ | .moved | .ref _
    | .fnItem _ | .closure .. | .cap _ _ | .kont _ | .scope _
    | .iter _ => some []
    | .tuple vs | .strct _ vs _ | .enm _ _ vs => freeBufsL h n vs
    | .vec b t =>
      match bufOf h b t with
      | some xs => (freeBufsL h n xs).map (b :: ·)
      | none => none
    | _ => none
  termination_by n _ => (n, 0)
/-- The buffers of the values `xs` that `dropVal` frees, each to depth `n`. -/
def freeBufsL (h : Array (Option Val)) (n : Nat) : List Val → Option (List Addr)
  | [] => some []
  | x :: xs =>
    match freeBufs h n x, freeBufsL h n xs with
    | some a, some b => some (a ++ b)
    | _, _ => none
  termination_by xs => (n, xs.length + 1)
end

/-- The buffers of a closure value: the cells that it owns, with their buffers. -/
theorem treeBufs_closure (h : Array (Option Val)) (n : Nat) (c : ClosureId) (cs os : List Addr)
    (e : HEnv) :
    treeBufs h (n + 1) (.closure c cs os e) = treeBufsO h n os := by
  simp [treeBufs]

theorem treeBufsO_nil (h : Array (Option Val)) (n : Nat) : treeBufsO h n [] = some [] := by
  simp [treeBufsO]

theorem treeBufsO_cons (h : Array (Option Val)) (n : Nat) (o : Addr) (os : List Addr)
    (bs : List Addr) (hb : treeBufsO h n (o :: os) = some bs) :
    ∃ b t xs a r, h[o]? = some (some (.vec b t)) ∧ h[b]? = some (some (.list t xs)) ∧
      treeBufsL h n xs = some a ∧ treeBufsO h n os = some r ∧ bs = o :: b :: (a ++ r) ∧
      t.all VTy.noVec = true := by
  simp only [treeBufsO] at hb
  split at hb
  · rename_i b t r hv hr
    split at hb
    · rename_i htg
      split at hb
      · rename_i xs hx
        obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp hb
        exact ⟨b, _, xs, a, r, hv, bufOf_eq.mp hx, ha, hr, rfl, htg⟩
      · cases hb
    · cases hb
  · cases hb

theorem freeBufsL_cons (h : Array (Option Val)) (n : Nat) (x : Val) (xs : List Val)
    (bs : List Addr) (hb : freeBufsL h n (x :: xs) = some bs) :
    ∃ a b, freeBufs h n x = some a ∧ freeBufsL h n xs = some b ∧ bs = a ++ b := by
  simp only [freeBufsL] at hb
  split at hb
  · rename_i a b ha hb'; cases hb; exact ⟨a, b, ha, hb', rfl⟩
  · cases hb

theorem treeBufsL_cons (h : Array (Option Val)) (n : Nat) (x : Val) (xs : List Val)
    (bs : List Addr) (hb : treeBufsL h n (x :: xs) = some bs) :
    ∃ a b, treeBufs h n x = some a ∧ treeBufsL h n xs = some b ∧ bs = a ++ b := by
  simp only [treeBufsL] at hb
  split at hb
  · rename_i a b ha hb'; cases hb; exact ⟨a, b, ha, hb', rfl⟩
  · cases hb

mutual
theorem treeBufs_congr : ∀ (h h' : Array (Option Val)) (n : Nat) (v : Val) (bs : List Addr),
    treeBufs h n v = some bs → SameAt h h' bs → treeBufs h' n v = some bs
  | _, _, 0, _, _, hb, _ => by simp [treeBufs] at hb
  | h, h', n + 1, v, bs, hb, hs => by
    cases v <;> (try (simp [treeBufs] at hb; done))
    all_goals try (rename IterSt => x; cases x <;> (try (simp [treeBufs] at hb; done)))
    all_goals first
      | (simp only [treeBufs] at hb ⊢; exact hb)
      | skip
    case closure c cs os e =>
      rw [treeBufs_closure] at hb ⊢; exact treeBufsO_congr h h' n os bs hb hs
    case tuple vs =>
      simp only [treeBufs] at hb ⊢; exact treeBufsL_congr h h' n vs bs hb hs
    case strct a vs l =>
      simp only [treeBufs] at hb ⊢; exact treeBufsL_congr h h' n vs bs hb hs
    case enm a j vs =>
      simp only [treeBufs] at hb ⊢; exact treeBufsL_congr h h' n vs bs hb hs
    case vec b t =>
      simp only [treeBufs] at hb ⊢
      split at hb
      · rename_i xs hx
        obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.mp hb
        have hb' : bufOf h' b t = some xs := bufOf_congr hx (hs b (List.mem_cons_self ..))
        simp only [hb']
        rw [treeBufsL_congr h h' n xs cs hcs (fun x hx => hs x (List.mem_cons_of_mem _ hx))]
        rfl
      · cases hb
  termination_by _ _ n => (n, 0, 0)
theorem treeBufsL_congr : ∀ (h h' : Array (Option Val)) (n : Nat) (xs : List Val)
    (bs : List Addr), treeBufsL h n xs = some bs → SameAt h h' bs → treeBufsL h' n xs = some bs
  | h, h', n, [], bs, hb, _ => by simp only [treeBufsL] at hb ⊢; exact hb
  | h, h', n, x :: xs, bs, hb, hs => by
    obtain ⟨a, b, ha, hb', rfl⟩ := treeBufsL_cons h n x xs bs hb
    simp only [treeBufsL]
    rw [treeBufs_congr h h' n x a ha (fun z hz => hs z (List.mem_append_left _ hz)),
      treeBufsL_congr h h' n xs b hb' (fun z hz => hs z (List.mem_append_right _ hz))]
  termination_by _ _ n xs => (n, 0, xs.length + 1)
theorem treeBufsO_congr : ∀ (h h' : Array (Option Val)) (n : Nat) (os : List Addr)
    (bs : List Addr), treeBufsO h n os = some bs → SameAt h h' bs → treeBufsO h' n os = some bs
  | h, h', n, [], bs, hb, _ => by simp only [treeBufsO] at hb ⊢; exact hb
  | h, h', n, o :: os, bs, hb, hs => by
    obtain ⟨b, t, xs, a, r, hv, hx, ha, hr, rfl, htg⟩ := treeBufsO_cons h n o os bs hb
    have hv' : h'[o]? = some (some (.vec b t)) := by rw [hs o (List.mem_cons_self ..)]; exact hv
    have hx' : h'[b]? = some (some (.list t xs)) := by
      rw [hs b (List.mem_cons_of_mem _ (List.mem_cons_self ..))]; exact hx
    simp only [treeBufsO, hv', htg, ↓reduceIte, bufOf_eq.mpr hx',
      treeBufsO_congr h h' n os r hr (fun z hz => hs z (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_append_right _ hz)))),
      treeBufsL_congr h h' n xs a ha (fun z hz => hs z (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_append_left _ hz)))), Option.map_some]
  termination_by _ _ n os => (n, 1, os.length)
end

/-- Address `y` holds a list (the buffer of a `Vec`) or a `Vec` (a cell that a closure
owns): the values that `treeBufs` finds at a buffer (stage C2). -/
def BufV (h : Array (Option Val)) (y : Addr) : Prop :=
  (∃ t xs, h[y]? = some (some (.list t xs))) ∨ ∃ b t, h[y]? = some (some (.vec b t))

mutual
theorem treeBufs_bufV : ∀ (h : Array (Option Val)) (n : Nat) (v : Val) (bs : List Addr),
    treeBufs h n v = some bs → ∀ y ∈ bs, BufV h y
  | _, 0, _, _, hb, _, _ => by simp [treeBufs] at hb
  | h, n + 1, v, bs, hb, y, hy => by
    cases v <;> (try (simp [treeBufs] at hb; done))
    all_goals try (rename IterSt => x; cases x <;> (try (simp [treeBufs] at hb; done)))
    all_goals first
      | (simp only [treeBufs] at hb; cases hb; cases hy; done)
      | skip
    case closure c cs os e =>
      rw [treeBufs_closure] at hb; exact treeBufsO_bufV h n os bs hb y hy
    case tuple vs =>
      simp only [treeBufs] at hb; exact treeBufsL_bufV h n vs bs hb y hy
    case strct a vs l =>
      simp only [treeBufs] at hb; exact treeBufsL_bufV h n vs bs hb y hy
    case enm a j vs =>
      simp only [treeBufs] at hb; exact treeBufsL_bufV h n vs bs hb y hy
    case vec b t =>
      simp only [treeBufs] at hb
      split at hb
      · rename_i xs hx
        obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.mp hb
        rcases List.mem_cons.mp hy with rfl | hy
        · exact .inl ⟨t, xs, bufOf_eq.mp hx⟩
        · exact treeBufsL_bufV h n xs cs hcs y hy
      · cases hb
  termination_by _ n => (n, 0, 0)
theorem treeBufsL_bufV : ∀ (h : Array (Option Val)) (n : Nat) (xs : List Val) (bs : List Addr),
    treeBufsL h n xs = some bs → ∀ y ∈ bs, BufV h y
  | h, n, [], bs, hb, y, hy => by simp only [treeBufsL] at hb; cases hb; cases hy
  | h, n, x :: xs, bs, hb, y, hy => by
    obtain ⟨a, b, ha, hb', rfl⟩ := treeBufsL_cons h n x xs bs hb
    rcases List.mem_append.mp hy with hy | hy
    · exact treeBufs_bufV h n x a ha y hy
    · exact treeBufsL_bufV h n xs b hb' y hy
  termination_by _ n xs => (n, 0, xs.length + 1)
theorem treeBufsO_bufV : ∀ (h : Array (Option Val)) (n : Nat) (os : List Addr) (bs : List Addr),
    treeBufsO h n os = some bs → ∀ y ∈ bs, BufV h y
  | h, n, [], bs, hb, y, hy => by simp only [treeBufsO] at hb; cases hb; cases hy
  | h, n, o :: os, bs, hb, y, hy => by
    obtain ⟨b, t, xs, a, r, hv, hx, ha, hr, rfl, -⟩ := treeBufsO_cons h n o os bs hb
    rcases List.mem_cons.mp hy with rfl | hy
    · exact .inr ⟨b, t, hv⟩
    rcases List.mem_cons.mp hy with rfl | hy
    · exact .inl ⟨t, xs, hx⟩
    rcases List.mem_append.mp hy with hy | hy
    · exact treeBufsL_bufV h n xs a ha y hy
    · exact treeBufsO_bufV h n os r hr y hy
  termination_by _ n os => (n, 1, os.length)
end

mutual
theorem freeBufs_congr : ∀ (h h' : Array (Option Val)) (n : Nat) (v : Val) (bs : List Addr),
    freeBufs h n v = some bs → SameAt h h' bs → freeBufs h' n v = some bs
  | _, _, 0, _, _, hb, _ => by simp [freeBufs] at hb
  | h, h', n + 1, v, bs, hb, hs => by
    cases v <;> (try (simp [freeBufs] at hb; done))
    all_goals try (rename IterSt => x; cases x <;> (try (simp [freeBufs] at hb; done)))
    all_goals first
      | (simp only [freeBufs] at hb ⊢; exact hb)
      | skip
    case tuple vs =>
      simp only [freeBufs] at hb ⊢; exact freeBufsL_congr h h' n vs bs hb hs
    case strct a vs l =>
      simp only [freeBufs] at hb ⊢; exact freeBufsL_congr h h' n vs bs hb hs
    case enm a j vs =>
      simp only [freeBufs] at hb ⊢; exact freeBufsL_congr h h' n vs bs hb hs
    case vec b t =>
      simp only [freeBufs] at hb ⊢
      split at hb
      · rename_i xs hx
        obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.mp hb
        have hb' : bufOf h' b t = some xs := bufOf_congr hx (hs b (List.mem_cons_self ..))
        simp only [hb']
        rw [freeBufsL_congr h h' n xs cs hcs (fun x hx => hs x (List.mem_cons_of_mem _ hx))]
        rfl
      · cases hb
  termination_by _ _ n => (n, 0)
theorem freeBufsL_congr : ∀ (h h' : Array (Option Val)) (n : Nat) (xs : List Val)
    (bs : List Addr), freeBufsL h n xs = some bs → SameAt h h' bs → freeBufsL h' n xs = some bs
  | h, h', n, [], bs, hb, _ => by simp only [freeBufsL] at hb ⊢; exact hb
  | h, h', n, x :: xs, bs, hb, hs => by
    obtain ⟨a, b, ha, hb', rfl⟩ := freeBufsL_cons h n x xs bs hb
    simp only [freeBufsL]
    rw [freeBufs_congr h h' n x a ha (fun z hz => hs z (List.mem_append_left _ hz)),
      freeBufsL_congr h h' n xs b hb' (fun z hz => hs z (List.mem_append_right _ hz))]
  termination_by _ _ n xs => (n, xs.length + 1)
end

mutual
/-- The buffers that `dropVal` frees are buffers of the value, in the same order. -/
theorem freeBufs_sub : ∀ (h : Array (Option Val)) (n : Nat) (v : Val) (bs : List Addr),
    treeBufs h n v = some bs → ∃ fs, freeBufs h n v = some fs ∧ fs.Sublist bs
  | _, 0, _, _, hb => by simp [treeBufs] at hb
  | h, n + 1, v, bs, hb => by
    cases v <;> (try (simp [treeBufs] at hb; done))
    all_goals try (rename IterSt => x; cases x <;> (try (simp [treeBufs] at hb; done)))
    all_goals first
      | (simp only [treeBufs, Option.some.injEq] at hb; subst hb
         exact ⟨[], by simp only [freeBufs], List.Sublist.refl _⟩)
      | skip
    case closure c cs os e => exact ⟨[], by simp only [freeBufs], List.nil_sublist _⟩
    case tuple vs => simp only [treeBufs] at hb; simp only [freeBufs]; exact freeBufsL_sub h n vs bs hb
    case strct a vs l =>
      simp only [treeBufs] at hb; simp only [freeBufs]; exact freeBufsL_sub h n vs bs hb
    case enm a j vs => simp only [treeBufs] at hb; simp only [freeBufs]; exact freeBufsL_sub h n vs bs hb
    case vec b t =>
      simp only [treeBufs] at hb
      split at hb
      · rename_i xs hx
        obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.mp hb
        obtain ⟨fs, hfs, hsub⟩ := freeBufsL_sub h n xs cs hcs
        exact ⟨b :: fs, by simp only [freeBufs, hx, hfs, Option.map_some], hsub.cons_cons b⟩
      · cases hb
  termination_by _ n => (n, 0)
theorem freeBufsL_sub : ∀ (h : Array (Option Val)) (n : Nat) (xs : List Val) (bs : List Addr),
    treeBufsL h n xs = some bs → ∃ fs, freeBufsL h n xs = some fs ∧ fs.Sublist bs
  | h, n, [], bs, hb => by
    simp only [treeBufsL, Option.some.injEq] at hb; subst hb
    exact ⟨[], by simp only [freeBufsL], List.Sublist.refl _⟩
  | h, n, x :: xs, bs, hb => by
    obtain ⟨a, b, ha, hb', rfl⟩ := treeBufsL_cons h n x xs bs hb
    obtain ⟨fa, hfa, sa⟩ := freeBufs_sub h n x a ha
    obtain ⟨fb, hfb, sb⟩ := freeBufsL_sub h n xs b hb'
    exact ⟨fa ++ fb, by simp only [freeBufsL, hfa, hfb], sa.append sb⟩
  termination_by _ n xs => (n, xs.length + 1)
end

/-- `dropVal` on a value whose buffers are all different frees them and changes
nothing else. -/
theorem run_dropVal_tree : ∀ (fuel n : Nat) (v : Val) (s : State) (bs : List Addr),
    freeBufs s.heap n v = some bs → bs.Nodup → 2 * n ≤ fuel →
    ∃ s', StateT.run (ExceptT.run (dropVal.go fuel v)) s = (.ok (), s') ∧ Freed s s' bs := by
  intro fuel
  induction fuel using Nat.strongRecOn with
  | ind fuel ih0 =>
    intro n v s bs hb hn hf
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := by
      cases n with
      | zero => simp [freeBufs] at hb
      | succ m => exact ⟨m, rfl⟩
    obtain ⟨fuel, rfl⟩ : ∃ g, fuel = g + 1 := ⟨fuel - 1, by omega⟩
    have loop : ∀ (xs : List Val) (s : State) (bs : List Addr), freeBufsL s.heap n xs = some bs →
        bs.Nodup → ∀ g, g < fuel + 1 → 2 * n ≤ g →
        ∃ s', StateT.run (ExceptT.run (forIn xs () fun x _ => do
          dropVal.go g x; pure (ForInStep.yield ()) : M Unit)) s = (.ok (), s') ∧
          Freed s s' bs := by
      intro xs
      induction xs with
      | nil =>
        intro s bs hb _ _ _ _
        simp only [freeBufsL] at hb; cases hb
        exact ⟨s, rfl, freed_refl s⟩
      | cons x xs ihx =>
        intro s bs hb hn g hg hgn
        obtain ⟨a, b, ha, hb', rfl⟩ := freeBufsL_cons s.heap n x xs bs hb
        have hna := (List.nodup_append.mp hn).1
        have hnb := (List.nodup_append.mp hn).2.1
        have hdis := (List.nodup_append.mp hn).2.2
        obtain ⟨s1, h1, hf1⟩ := ih0 g hg n x s a ha hna hgn
        have hb1 : freeBufsL s1.heap n xs = some b := by
          refine freeBufsL_congr s.heap s1.heap n xs b hb' fun y hy => ?_
          rw [hf1.2.2 y]
          have : y ∉ a := fun hya => hdis y hya y hy rfl
          simp [this]
        obtain ⟨s2, h2, hf2⟩ := ihx s1 b hb1 hnb g hg hgn
        refine ⟨s2, ?_, freed_trans hf1 hf2⟩
        simp only [List.forIn_cons, run_bind, h1, run_pure]
        exact h2
    cases v <;> (try (simp [freeBufs] at hb; done))
    all_goals try (rename IterSt => x; cases x <;> (try (simp [freeBufs] at hb; done)))
    all_goals first
      | (simp only [freeBufs, Option.some.injEq] at hb; subst hb
         exact ⟨_, by simp only [dropVal.go]; rfl, freed_refl _⟩)
      | skip
    case tuple vs =>
      simp only [freeBufs] at hb
      obtain ⟨s', h1, hf1⟩ := loop vs s bs hb hn fuel (by omega) (by omega)
      exact ⟨s', by simp only [dropVal.go]; rw [run_bind, h1]; rfl, hf1⟩
    case strct a vs l =>
      simp only [freeBufs] at hb
      obtain ⟨s', h1, hf1⟩ := loop vs s bs hb hn fuel (by omega) (by omega)
      exact ⟨s', by simp only [dropVal.go]; rw [run_bind, h1]; rfl, hf1⟩
    case enm a j vs =>
      simp only [freeBufs] at hb
      obtain ⟨s', h1, hf1⟩ := loop vs s bs hb hn fuel (by omega) (by omega)
      exact ⟨s', by simp only [dropVal.go]; rw [run_bind, h1]; rfl, hf1⟩
    case vec b t =>
      simp only [freeBufs] at hb
      split at hb
      · rename_i xs hx
        obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.mp hb
        obtain ⟨g, rfl⟩ : ∃ g, fuel = g + 1 := ⟨fuel - 1, by omega⟩
        have hnc := (List.nodup_cons.mp hn).2
        obtain ⟨s1, h1, hf1⟩ := loop xs s cs hcs hnc g (by omega) (by omega)
        refine ⟨freeState s1 b, ?_, freed_mem (freed_trans hf1 (freed_free s1 b)) ?_⟩
        · simp only [dropVal.go, run_bind, run_get, bufOf_eq.mp hx, h1, free, run_modify]
          rfl
        · intro y; simp [or_comm]
      · cases hb

/-- Data owns no buffer. -/
theorem data_tree (h : Array (Option Val)) : ∀ (m n : Nat) (v : Val), Data m v → m < n →
    treeBufs h n v = some []
  | _, 0, _, _, hmn => absurd hmn (Nat.not_lt_zero _)
  | m, n + 1, v, hv, hmn => by
    have loop : ∀ m' (xs : List Val), (∀ x ∈ xs, Data m' x) → m' < n → treeBufsL h n xs = some [] := by
      intro m' xs hxs hm'
      induction xs with
      | nil => simp [treeBufsL]
      | cons x xs ih =>
        simp only [treeBufsL, data_tree h m' n x (hxs x (List.mem_cons_self ..)) hm',
          ih (fun y hy => hxs y (List.mem_cons_of_mem _ hy))]
        rfl
    cases v <;> (try (simp only [treeBufs]; done))
    all_goals first
      | (cases m <;> simp [Data] at hv; done)
      | skip
    case closure c cs os e =>
      rw [data_closure] at hv; subst hv; simp [treeBufs_closure, treeBufsO_nil]
    case tuple vs =>
      cases m with
      | zero => simp [Data] at hv
      | succ m => simp only [treeBufs]; exact loop m vs hv (by omega)
    case strct a vs l =>
      cases m with
      | zero => simp [Data] at hv
      | succ m => simp only [treeBufs]; exact loop m vs hv (by omega)
    case enm a j vs =>
      cases m with
      | zero => simp [Data] at hv
      | succ m => simp only [treeBufs]; exact loop m vs hv (by omega)
  termination_by _ n => n

mutual
/-- The buffers of a value of a shape are its buffers with no shape. -/
theorem bufs_tree : ∀ (h : Array (Option Val)) (k : VTy) (v : Val) (bs : List Addr) (n : Nat),
    bufs h k v = some bs → k.depth < n → treeBufs h n v = some bs
  | _, _, _, _, 0, _, hn => absurd hn (Nat.not_lt_zero _)
  | h, k, v, bs, n + 1, hb, hn => by
    cases k <;> cases v <;> (try (simp [bufs] at hb; done))
    all_goals try (rename IterSt => x; cases x <;> (try (simp [bufs] at hb; done)))
    all_goals first
      | (simp only [bufs, Option.some.injEq] at hb; subst hb; simp only [treeBufs]; done)
      | skip
    case tuple.tuple ks vs =>
      simp only [bufs] at hb; simp only [treeBufs]
      simp only [VTy.depth] at hn
      exact bufsS_tree h ks vs bs n hb (by omega)
    case strct.strct a ks a' vs l =>
      cases l with
      | some _ => simp [bufs] at hb
      | none =>
        simp only [bufs] at hb
        split at hb
        · simp only [treeBufs]; simp only [VTy.depth] at hn
          exact bufsS_tree h ks vs bs n hb (by omega)
        · cases hb
    case enm.enm a kss a' j vs =>
      simp only [bufs] at hb
      split at hb
      · simp only [treeBufs]; simp only [VTy.depth] at hn
        exact bufsV_tree h kss j vs bs n hb (by omega)
      · cases hb
    case vec.vec k b t =>
      simp only [bufs] at hb
      split at hb
      · rename_i xs hx
        obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.mp hb
        simp only [treeBufs, hx]; simp only [VTy.depth] at hn
        rw [bufsL_tree h k xs cs n hcs (by omega)]
        rfl
      · cases hb
  termination_by _ k => (sizeOf k, 0)
theorem bufsS_tree : ∀ (h : Array (Option Val)) (ks : List VTy) (vs : List Val) (bs : List Addr)
    (n : Nat), bufsS h ks vs = some bs → depths ks < n → treeBufsL h n vs = some bs
  | _, [], [], bs, _, hb, _ => by simp only [bufsS] at hb; cases hb; simp [treeBufsL]
  | h, k :: ks, v :: vs, bs, n, hb, hn => by
    simp only [bufsS] at hb
    split at hb
    · rename_i x y hx hy
      cases hb
      simp only [depths] at hn
      simp only [treeBufsL, bufs_tree h k v x n hx (by omega),
        bufsS_tree h ks vs y n hy (by omega)]
    · cases hb
  | _, [], _ :: _, _, _, hb, _ | _, _ :: _, [], _, _, hb, _ => by simp [bufsS] at hb
  termination_by _ ks => (sizeOf ks, 0)
theorem bufsV_tree : ∀ (h : Array (Option Val)) (kss : List (List VTy)) (j : Nat) (vs : List Val)
    (bs : List Addr) (n : Nat), bufsV h kss j vs = some bs → depthss kss < n →
    treeBufsL h n vs = some bs
  | _, [], _, _, _, _, hb, _ => by simp [bufsV] at hb
  | h, ks :: _, 0, vs, bs, n, hb, hn => by
    simp only [bufsV] at hb; simp only [depthss] at hn
    exact bufsS_tree h ks vs bs n hb (by omega)
  | h, _ :: kss, j + 1, vs, bs, n, hb, hn => by
    simp only [bufsV] at hb; simp only [depthss] at hn
    exact bufsV_tree h kss j vs bs n hb (by omega)
  termination_by _ kss => (sizeOf kss, 0)
theorem bufsL_tree : ∀ (h : Array (Option Val)) (k : VTy) (xs : List Val) (bs : List Addr)
    (n : Nat), bufsL h k xs = some bs → k.depth < n → treeBufsL h n xs = some bs
  | _, _, [], bs, _, hb, _ => by simp only [bufsL] at hb; cases hb; simp [treeBufsL]
  | h, k, x :: xs, bs, n, hb, hn => by
    simp only [bufsL] at hb
    split at hb
    · rename_i a b ha hb'
      cases hb
      simp only [treeBufsL, bufs_tree h k x a n ha hn, bufsL_tree h k xs b n hb' hn]
    · cases hb
  termination_by _ k xs => (sizeOf k, xs.length + 1)
end

/-! ## The owned buffers of the cells -/

/-- The cells of a code frame inside an unwinding (U5f.2). A frame of another kind has no
cells here. -/
def innerCells : SFrame → List Addr
  | .code f => (List.range f.cells.size).filterMap fun j => f.cells[j]?.join
  | _ => []

/-- The own cells of a code frame inside an unwinding (stage UL): the cells of its locals
that are not lent. -/
def innerOwn : SFrame → List Addr
  | .code f => (List.range f.cells.size).filterMap fun j => if j ∈ f.lent then none else f.cells[j]?.join
  | _ => []

/-- The lent cells of a code frame inside an unwinding (stage UL). -/
def innerLent : SFrame → List Addr
  | .code f => (List.range f.cells.size).filterMap fun j => if j ∈ f.lent then f.cells[j]?.join else none
  | _ => []

/-- The cell of local `l` of a stack frame, if it is a code frame. An unwinding has the
cells of the code frames inside it (U5f.2): local `l` of the unwinding names the `l`-th
of them, first the own cells, then the lent cells (stage UL). -/
def _root_.Weft.Sem.SFrame.cellOf : SFrame → LocalId → Option Addr
  | .code f, l => f.cells[l]?.join
  | .unwind W _ _ _ _, l => (W.flatMap innerOwn ++ W.flatMap innerLent)[l]?
  | _, _ => none

/-- The cell of local `l` of a stack frame that the frame owns: not a cell of the site
that an upvar local names (`Frame.lent`). Two frames share only such cells. An unwinding
owns the own cells of the frames inside it (stage UL): a lent cell of a frame inside it
can be a cell of its site below the unwinding. -/
def _root_.Weft.Sem.SFrame.ownCell : SFrame → LocalId → Option Addr
  | .code f, l => if l ∈ f.lent then none else f.cells[l]?.join
  | .unwind W _ _ _ _, l => (W.flatMap innerOwn)[l]?
  | _, _ => none

/-- A cell of `innerOwn` or `innerLent` of a frame is a cell of the frame. -/
theorem mem_inner_cellOf {w : SFrame} {a : Addr} (h : a ∈ innerOwn w ∨ a ∈ innerLent w) :
    ∃ l' : LocalId, w.cellOf l' = some a := by
  cases w with
  | code f =>
    simp only [innerOwn, innerLent, List.mem_filterMap, List.mem_range] at h
    rcases h with ⟨j, -, hj⟩ | ⟨j, -, hj⟩ <;> refine ⟨j, ?_⟩ <;> split at hj <;>
      first | cases hj | exact hj
  | _ => simp [innerOwn, innerLent] at h

/-- An own cell of a frame inside an unwinding is a cell of `innerOwn` of the frame. -/
theorem mem_innerOwn {f : Frame} {l : LocalId} {a : Addr} (hn : l ∉ f.lent)
    (h : f.cells[l]?.join = some a) : a ∈ innerOwn (.code f) := by
  have hl : l < f.cells.size := by
    cases e : f.cells[l]? with
    | none => rw [e] at h; cases h
    | some _ => exact (Array.getElem?_eq_some_iff.mp e).1
  simp only [innerOwn, List.mem_filterMap, List.mem_range]
  exact ⟨l, hl, by simp only [hn, ↓reduceIte]; exact h⟩

/-- A cell of an unwinding is a cell of a code frame inside it. -/
theorem cellOf_unwind_mem {W : List SFrame} {ab : List Val} {af : After} {p : Bool}
    {k : List Nat} {l : LocalId} {a : Addr}
    (h : (SFrame.unwind W ab af p k).cellOf l = some a) :
    ∃ w ∈ W, ∃ l' : LocalId, w.cellOf l' = some a := by
  have hm : a ∈ W.flatMap innerOwn ++ W.flatMap innerLent := List.mem_of_getElem? h
  rcases List.mem_append.mp hm with hm | hm <;> obtain ⟨w, hw, ha⟩ := List.mem_flatMap.mp hm
  · exact ⟨w, hw, mem_inner_cellOf (.inl ha)⟩
  · exact ⟨w, hw, mem_inner_cellOf (.inr ha)⟩

/-- An own cell of an unwinding is an own cell of a code frame inside it. -/
theorem ownCell_unwind_mem {W : List SFrame} {ab : List Val} {af : After} {p : Bool}
    {k : List Nat} {l : LocalId} {a : Addr}
    (h : (SFrame.unwind W ab af p k).ownCell l = some a) :
    ∃ w ∈ W, ∃ l' : LocalId, w.ownCell l' = some a := by
  have hm : a ∈ W.flatMap innerOwn := List.mem_of_getElem? h
  obtain ⟨w, hw, ha⟩ := List.mem_flatMap.mp hm
  cases w with
  | code f =>
    simp only [innerOwn, List.mem_filterMap, List.mem_range] at ha
    obtain ⟨j, -, hj⟩ := ha
    exact ⟨.code f, hw, j, by simp only [SFrame.ownCell]; exact hj⟩
  | _ => simp [innerOwn] at ha

/-- A cell of a code frame inside an unwinding is a cell of the unwinding. -/
theorem cellOf_unwind_of_mem {W : List SFrame} {ab : List Val} {af : After} {p : Bool}
    {k : List Nat} {f : Frame} (hf : SFrame.code f ∈ W) {l : LocalId} {a : Addr}
    (h : (SFrame.code f).cellOf l = some a) :
    ∃ l' : LocalId, (SFrame.unwind W ab af p k).cellOf l' = some a := by
  have hl : l < f.cells.size := by
    simp only [SFrame.cellOf] at h
    cases e : f.cells[l]? with
    | none => rw [e] at h; cases h
    | some _ => exact (Array.getElem?_eq_some_iff.mp e).1
  have hm : a ∈ W.flatMap innerOwn ++ W.flatMap innerLent := by
    by_cases hn : l ∈ f.lent
    · refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, hf, ?_⟩)
      simp only [innerLent, List.mem_filterMap, List.mem_range]
      exact ⟨l, hl, by simp only [hn, ↓reduceIte]; exact h⟩
    · exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨_, hf, mem_innerOwn hn h⟩)
  obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.mp hm
  exact ⟨i, by simp only [SFrame.cellOf]; rw [List.getElem?_eq_getElem hi, e]⟩

/-- An own cell of a code frame inside an unwinding is an own cell of the unwinding. -/
theorem ownCell_unwind_of_mem {W : List SFrame} {ab : List Val} {af : After} {p : Bool}
    {k : List Nat} {f : Frame} (hf : SFrame.code f ∈ W) {l : LocalId} {a : Addr}
    (h : (SFrame.code f).ownCell l = some a) :
    ∃ l' : LocalId, (SFrame.unwind W ab af p k).ownCell l' = some a := by
  have hn : l ∉ f.lent := fun hl => by simp [SFrame.ownCell, hl] at h
  have h' : f.cells[l]?.join = some a := by simpa [SFrame.ownCell, hn] using h
  have hm : a ∈ W.flatMap innerOwn := List.mem_flatMap.mpr ⟨_, hf, mem_innerOwn hn h'⟩
  obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.mp hm
  exact ⟨i, by simp only [SFrame.ownCell]; rw [List.getElem?_eq_getElem hi, e]⟩

theorem ownCell_cellOf {w : SFrame} {l : LocalId} {a : Addr} (h : w.ownCell l = some a) :
    w.cellOf l = some a := by
  cases w with
  | code f =>
    simp only [SFrame.ownCell, SFrame.cellOf] at h ⊢
    split at h
    · cases h
    · exact h
  | unwind W ab af p k =>
    simp only [SFrame.ownCell, SFrame.cellOf] at h ⊢
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1]; exact h
  | _ => cases h

theorem ownCell_of_cellOf {w : SFrame} {l : LocalId} {a : Addr} (h : w.cellOf l = some a)
    (hl : ∀ f, w = .code f → l ∉ f.lent) (hc : ∃ f, w = .code f) : w.ownCell l = some a := by
  obtain ⟨f, rfl⟩ := hc
  simp only [SFrame.ownCell, SFrame.cellOf] at h ⊢
  simp only [hl f rfl, ↓reduceIte]; exact h

theorem ownCell_code {f : Frame} {l : LocalId} {a : Addr} (hn : l ∉ f.lent)
    (h : f.cells[l]? = some (some a)) : (SFrame.code f).ownCell l = some a := by
  simp only [SFrame.ownCell, hn, ↓reduceIte]; simp [h]

theorem ownCell_code_inv {f : Frame} {l : LocalId} {a : Addr}
    (h : (SFrame.code f).ownCell l = some a) : l ∉ f.lent ∧ f.cells[l]? = some (some a) := by
  simp only [SFrame.ownCell] at h
  split at h
  · cases h
  · rename_i hn
    refine ⟨hn, ?_⟩
    cases hc : f.cells[l]? with
    | none => simp [hc] at h
    | some v => simp [hc] at h; rw [h]

theorem ownCell_same {f g : Frame} {l : LocalId} {a : Addr} (hc : g.cells = f.cells)
    (hl : g.lent = f.lent) (h : (SFrame.code g).ownCell l = some a) :
    (SFrame.code f).ownCell l = some a := by
  simp only [SFrame.ownCell, hc, hl] at h ⊢; exact h

theorem cellOf_code (f : Frame) (l : LocalId) (a : Addr) :
    (SFrame.code f).cellOf l = some a ↔ f.cells[l]? = some (some a) := by
  simp only [SFrame.cellOf]
  cases f.cells[l]? with
  | none => simp
  | some x => cases x <;> simp

/-- The depth to which the buffers of the value of a cell are counted. -/
def treeDepth : Nat := 2 * flatDepth + 2

/-- The tactic for `s'.cur = s.cur` (U5g.3): later files add cases with `macro_rules`. -/
syntax "cur_eq" : tactic
macro_rules
  | `(tactic| cur_eq) => `(tactic| first | rfl | assumption)

/-- The frames of a fresh continuation record, or none. -/
def freshFr (r : ContRec) : List SFrame := match r.st with
  | .fresh => r.frames
  | _ => []

/-- The frames of a fresh record of the task `t` (U5g.3): a fresh record of another task
is held by that task. -/
def freshFrT (t : Nat) (r : ContRec) : List SFrame := if r.owner = t then freshFr r else []

/-- The frames of a fresh record that another task than `t` holds (U5g.3). -/
def freshFrO (t : Nat) (r : ContRec) : List SFrame := if r.owner = t then [] else freshFr r

/-- The frames of the fresh records of the tasks that do not run (U5g.3): they are frames
of those tasks. -/
def heldFrames (s : State) : List SFrame := s.conts.toList.flatMap (freshFrO s.cur)

/-- A stack frame with only the cells that it owns (stage MM-g): the cells of its lent
locals are cells of a frame of the stack. -/
def stripC : SFrame → SFrame
  | .code f => .code { f with
      cells := f.cells.mapIdx fun l o => if l ∈ f.lent then none else o, lent := [] }
  | w => w

/-- A stack frame with only the cells that it owns: for an unwinding, the frames inside it
with only their own cells (stage UL). -/
def stripF : SFrame → SFrame
  | .unwind W ab af p k => .unwind (W.map stripC) ab af p k
  | w => stripC w

theorem innerOwn_stripC (w : SFrame) : innerOwn (stripC w) = innerOwn w := by
  cases w with
  | code f =>
    simp only [stripC, innerOwn, Array.size_mapIdx, List.not_mem_nil, ↓reduceIte]
    congr 1
    funext j
    rw [Array.getElem?_mapIdx]
    by_cases hl : j ∈ f.lent <;> cases f.cells[j]? <;> simp [hl]
  | _ => rfl

theorem innerLent_stripC (w : SFrame) : innerLent (stripC w) = [] := by
  cases w with
  | code f => simp [stripC, innerLent]
  | _ => rfl

/-- A cell of a frame with only its own cells is a cell that the frame owns. -/
theorem cellOf_stripF (w : SFrame) (l : LocalId) : (stripF w).cellOf l = w.ownCell l := by
  cases w with
  | code f =>
    simp only [stripF, stripC, SFrame.cellOf, SFrame.ownCell, Array.getElem?_mapIdx]
    by_cases hl : l ∈ f.lent
    · cases f.cells[l]? <;> simp [hl]
    · cases f.cells[l]? <;> simp [hl]
  | unwind W ab af p k =>
    have e1 : (W.map stripC).flatMap innerOwn = W.flatMap innerOwn := by
      simp only [List.flatMap_map, innerOwn_stripC]
    have e2 : (W.map stripC).flatMap innerLent = [] := by
      simp only [List.flatMap_map, innerLent_stripC]; simp
    simp only [stripF, SFrame.cellOf, SFrame.ownCell, e1, e2, List.append_nil]
  | _ => rfl

/-- A code frame with no lent local is its own stripped frame. -/
theorem stripC_of_nil {w : SFrame} (h : ∀ g, w = .code g → g.lent = []) : stripC w = w := by
  cases w with
  | code f =>
    have e := h f rfl
    cases f
    simp only at e
    subst e
    simp only [stripC, List.not_mem_nil, ite_false, SFrame.code.injEq, Frame.mk.injEq, and_true]
    exact ⟨trivial, trivial, trivial, Array.ext (by simp) (fun i _ _ => by simp)⟩
  | _ => rfl

/-- A frame with no lent local is its own stripped frame: for an unwinding, the frames
inside it have no lent local. -/
theorem stripF_of_nil {w : SFrame} (h : ∀ g, w = .code g → g.lent = [])
    (hu : ∀ W ab af p k, w = .unwind W ab af p k → ∀ g, SFrame.code g ∈ W → g.lent = []) :
    stripF w = w := by
  cases w with
  | unwind W ab af p k =>
    simp only [stripF, SFrame.unwind.injEq, and_true]
    conv => rhs; rw [← List.map_id W]
    exact List.map_congr_left fun x hx => stripC_of_nil fun g e => hu W ab af p k rfl g (e ▸ hx)
  | code f => exact stripC_of_nil h
  | _ => rfl

/-- The frames of a continuation record that is not fresh (the template of a `multi`
continuation, stage MM), or none. Only the cells that the frames own count: a lent cell
of a template is a cell of the site frame on the stack (MM-g). -/
def templFr (r : ContRec) : List SFrame := match r.st with
  | .fresh => []
  | _ => r.frames.map stripF

/-- The frames of the template of a record that is not fresh, with their lent cells
(stage MM-g): the frames that a copy copies. -/
def templR (r : ContRec) : List SFrame := match r.st with
  | .fresh => []
  | _ => r.frames

theorem templFr_eq (r : ContRec) : templFr r = (templR r).map stripF := by
  unfold templFr templR; cases r.st <;> rfl

theorem templFr_nil_iff (r : ContRec) : templFr r = [] ↔ templR r = [] := by
  rw [templFr_eq]; exact List.map_eq_nil_iff

theorem templR_of_ne {r : ContRec} (h : r.st ≠ .fresh) : templR r = r.frames := by
  unfold templR; cases e : r.st with
  | fresh => exact absurd e h
  | _ => rfl

theorem templFr_of_ne {r : ContRec} (h : r.st ≠ .fresh) : templFr r = r.frames.map stripF := by
  rw [templFr_eq, templR_of_ne h]

/-- A continuation record that is not fresh (stage MM): a `once` record holds no frames,
and a `multi` record is dropped or holds its template. -/
def Settled (r : ContRec) : Prop :=
  r.st ≠ .fresh ∧ ((r.multi = false ∧ r.frames = []) ∨ (r.multi = true ∧ (r.st = .dropped ∨ r.frames ≠ [])))

/-- A record that is not fresh and holds no frames is settled. -/
theorem settled_of_nil {r : ContRec} (hst : r.st ≠ .fresh) (hf : r.frames = [])
    (hm : r.multi = false) : Settled r := ⟨hst, .inl ⟨hm, hf⟩⟩

/-- A dropped record with no frames is settled, `once` or `multi`. -/
theorem settled_dropped {r : ContRec} (hst : r.st = .dropped) (hf : r.frames = []) : Settled r := by
  refine ⟨by rw [hst]; simp, ?_⟩
  cases hm : r.multi
  · exact .inl ⟨rfl, hf⟩
  · exact .inr ⟨rfl, .inl hst⟩

/-- A settled `once` record holds no frames. -/
theorem Settled.nil {r : ContRec} (h : Settled r) (hm : r.multi = false) : r.frames = [] := by
  rcases h.2 with ⟨_, e⟩ | ⟨e, _⟩
  · exact e
  · rw [hm] at e; cases e

/-- A settled record stays settled when it is dropped (`endCont`). -/
theorem Settled.drop {r : ContRec} (h : Settled r) : Settled { r with st := .dropped } := by
  refine ⟨(fun e => by cases e), ?_⟩
  rcases h.2 with ⟨e1, e2⟩ | ⟨e1, -⟩
  · exact .inl ⟨e1, e2⟩
  · exact .inr ⟨e1, .inl rfl⟩

/-- The frames of the fresh continuations of `s` (M9): a fresh continuation holds the
frames of a performer until a `resume` puts them back on the stack. -/
def contFrames (s : State) : List SFrame := s.conts.toList.flatMap (freshFrT s.cur)

/-- The frames of the continuations of `s` that are not fresh (stage MM): a resumed
`multi` continuation keeps its frames as a template, and each `resume` copies them.
They do not run, as the frames of another task. -/
def templFrames (s : State) : List SFrame := s.conts.toList.flatMap templFr

theorem templFrames_of_conts {s s' : State} (h : s'.conts = s.conts) :
    templFrames s' = templFrames s := by
  unfold templFrames; rw [h]

/-- The frames of the templates with their lent cells (stage MM-g): the frames that a copy
or a drop reads. -/
def templRs (s : State) : List SFrame := s.conts.toList.flatMap templR

theorem templRs_of_conts {s s' : State} (h : s'.conts = s.conts) : templRs s' = templRs s := by
  unfold templRs; rw [h]

theorem templFrames_eq (s : State) : templFrames s = (templRs s).map stripF := by
  unfold templFrames templRs
  rw [List.map_flatMap]
  congr 1; funext r; exact templFr_eq r

theorem templRs_nil {s : State} (h : templFrames s = []) : templRs s = [] := by
  rw [templFrames_eq] at h; exact List.map_eq_nil_iff.mp h

theorem mem_templFrames_iff {s : State} {w : SFrame} :
    w ∈ templFrames s ↔ ∃ w0 ∈ templRs s, stripF w0 = w := by
  rw [templFrames_eq]; exact List.mem_map

theorem contFrames_of_conts {s s' : State} (h : s'.conts = s.conts)
    (hcur : s'.cur = s.cur := by cur_eq) :
    contFrames s' = contFrames s := by
  unfold contFrames; rw [h, hcur]

/-- A frame, after the frames of an unwinding (U5b.2a). -/
def flatW : SFrame → List SFrame
  | .unwind fs ds a p xs => fs ++ [.unwind fs ds a p xs]
  | w => [w]

/-- The frames of a stack with the frames that each unwinding holds before it (U5b.2a):
the cells of those frames are cells of the stack. -/
def flatU (ws : List SFrame) : List SFrame := ws.flatMap flatW

theorem mem_flatU {ws : List SFrame} {w : SFrame} :
    w ∈ flatU ws ↔ w ∈ ws ∨ ∃ fs ds a p xs, SFrame.unwind fs ds a p xs ∈ ws ∧ w ∈ fs := by
  unfold flatU
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨x, hx, hw⟩
    cases x with
    | unwind fs ds a p xs =>
      simp only [flatW, List.mem_append, List.mem_singleton] at hw
      rcases hw with hw | rfl
      · exact .inr ⟨fs, ds, a, p, xs, hx, hw⟩
      · exact .inl hx
    | _ => simp only [flatW, List.mem_singleton] at hw; subst hw; exact .inl hx
  · rintro (hw | ⟨fs, ds, a, p, xs, hx, hw⟩)
    · refine ⟨w, hw, ?_⟩
      cases w <;> simp [flatW]
    · exact ⟨_, hx, by simp [flatW, hw]⟩

theorem mem_flatU_self {ws : List SFrame} {w : SFrame} (h : w ∈ ws) : w ∈ flatU ws :=
  mem_flatU.mpr (.inl h)

/-- A stack with no unwinding is its own `flatU`. -/
theorem flatU_of_noUnwind {ws : List SFrame} (h : ∀ w ∈ ws, isUnwind w = false) :
    flatU ws = ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    have hw := h w (List.mem_cons_self ..)
    have ht := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    unfold flatU at ht ⊢
    rw [List.flatMap_cons, ht]
    cases w <;> first | rfl | simp [isUnwind] at hw

@[simp] theorem flatU_nil : flatU [] = [] := rfl

/-- The frames of the tasks that do not run, but the current task (M10 part 2). -/
def stackFrames (s : State) : List SFrame :=
  (List.range s.tasks.size).flatMap fun i =>
    if i = s.cur then [] else flatU (((s.tasks[i]?).map (·.frames)).getD [])

/-- The frames of the tasks that do not run, but the current task (M10 part 2): their
stacks and their fresh records (U5g.3). -/
def otherTaskFrames (s : State) : List SFrame := stackFrames s ++ heldFrames s

/-- The frames of the fresh records of the running task and of the other tasks are the
frames of all fresh records (U5g.3). -/
theorem mem_cont_held {s : State} {w : SFrame} :
    w ∈ contFrames s ∨ w ∈ heldFrames s ↔ ∃ r ∈ s.conts.toList, w ∈ freshFr r := by
  unfold contFrames heldFrames freshFrT freshFrO
  simp only [List.mem_flatMap]
  constructor
  · rintro (⟨r, hr, hw⟩ | ⟨r, hr, hw⟩) <;> refine ⟨r, hr, ?_⟩ <;> split at hw
    · exact hw
    · cases hw
    · cases hw
    · exact hw
  · rintro ⟨r, hr, hw⟩
    by_cases e : r.owner = s.cur
    · exact .inl ⟨r, hr, by rw [ite_eq_left e]; exact hw⟩
    · exact .inr ⟨r, hr, by rw [ite_eq_right e]; exact hw⟩

/-- The frames of the fresh records do not depend on the running task (U5g.3). -/
theorem mem_cont_held_of {s s' : State} (hc : s'.conts = s.conts) {w : SFrame}
    (h : w ∈ contFrames s' ∨ w ∈ heldFrames s') : w ∈ contFrames s ∨ w ∈ heldFrames s :=
  mem_cont_held.mpr (hc ▸ mem_cont_held.mp h)

theorem heldFrames_of {s s' : State} (hc : s'.conts = s.conts) (hcur : s'.cur = s.cur) :
    heldFrames s' = heldFrames s := by
  unfold heldFrames; rw [hc, hcur]

/-- The tactic for `heldFrames s' = heldFrames s` (U5g.3). -/
syntax "held_eq" : tactic
macro_rules
  | `(tactic| held_eq) => `(tactic| first
    | rfl
    | assumption
    | exact heldFrames_of (by assumption) (by cur_eq)
    | exact heldFrames_of rfl (by cur_eq))

/-- The frames of the tasks that do not run (M10 part 2). The `frames` field of the
current task is stale while it runs, so it is not in the list. The frames that an
unwinding holds are in the list (`flatU`, U5b.2a). The templates of the `multi`
continuations are in the list too (stage MM): they do not run, and a step keeps their
cells as it keeps the cells of another task. -/
def taskFrames (s : State) : List SFrame := otherTaskFrames s ++ templFrames s

@[simp] theorem taskFrames_setFrames (s : State) (w : List SFrame) :
    taskFrames { s with frames := w } = taskFrames s := rfl

theorem taskFrames_withTop (s : State) (f : Frame) : taskFrames (withTop s f) = taskFrames s := by
  unfold withTop; split <;> rfl

/-- The frames of the other tasks stay the same (M10): the default proof for the state
changes of the frame lemmas. `Own.lean` adds rules. -/
syntax "tasks_eq" : tactic
macro_rules
  | `(tactic| tasks_eq) => `(tactic| first
    | rfl
    | (simp only [taskFrames_withTop]; done)
    | simp_all [taskFrames_withTop])

/-- A change of one continuation record that keeps the list of its frames as a template
keeps the templates. -/
theorem map_templFr_set (c : Array ContRec) (k : Nat) (r' : ContRec)
    (h : ∀ x, c[k]? = some x → templFr r' = templFr x) :
    (c.set! k r').toList.map templFr = c.toList.map templFr := by
  apply List.ext_getElem
  · simp
  · intro j h1 h2
    simp only [List.getElem_map, Array.getElem_toList, Array.set!_eq_setIfInBounds]
    have hj : j < c.size := by simpa using h2
    by_cases ej : j = k
    · subst ej
      rw [Array.getElem_setIfInBounds_self]
      exact h _ (Array.getElem?_eq_getElem hj)
    · rw [Array.getElem_setIfInBounds_ne hj (Ne.symm ej)]

/-- A change of one continuation record that keeps its template with the lent cells keeps
those templates. -/
theorem map_templR_set (c : Array ContRec) (k : Nat) (r' : ContRec)
    (h : ∀ x, c[k]? = some x → templR r' = templR x) :
    (c.set! k r').toList.map templR = c.toList.map templR := by
  apply List.ext_getElem
  · simp
  · intro j h1 h2
    simp only [List.getElem_map, Array.getElem_toList, Array.set!_eq_setIfInBounds]
    have hj : j < c.size := by simpa using h2
    by_cases ej : j = k
    · subst ej
      rw [Array.getElem_setIfInBounds_self]
      exact h _ (Array.getElem?_eq_getElem hj)
    · rw [Array.getElem_setIfInBounds_ne hj (Ne.symm ej)]

theorem templRs_eq_of_map {s s' : State}
    (h : s'.conts.toList.map templR = s.conts.toList.map templR) : templRs s' = templRs s := by
  unfold templRs; simp only [List.flatMap_def, h]

theorem templFrames_eq_of_map {s s' : State}
    (h : s'.conts.toList.map templFr = s.conts.toList.map templFr) :
    templFrames s' = templFrames s := by
  unfold templFrames; simp only [List.flatMap_def, h]

/-- Each template of `s'` is the template of the same record in `s` (stage MM, MM-e4b):
a step that does not resume a fresh `multi` continuation makes no new template. -/
def TemplBack (s s' : State) : Prop :=
  ∀ (k : Nat) (r' : ContRec), s'.conts[k]? = some r' → templR r' ≠ [] →
    ∃ r, s.conts[k]? = some r ∧ templR r = templR r'

theorem TemplBack.of_map {s s' : State}
    (h : s'.conts.toList.map templR = s.conts.toList.map templR) : TemplBack s s' := by
  intro k r' hk _
  have hlt : k < s'.conts.size := (Array.getElem?_eq_some_iff.mp hk).1
  have hsz : s'.conts.size = s.conts.size := by
    have := congrArg List.length h; simpa using this
  have hlt2 : k < s.conts.size := hsz ▸ hlt
  refine ⟨s.conts[k], Array.getElem?_eq_getElem hlt2, ?_⟩
  have e := congrArg (fun L => L[k]?) h
  simp only [List.getElem?_map, Array.getElem?_toList, hk, Array.getElem?_eq_getElem hlt2,
    Option.map_some, Option.some.injEq] at e
  exact e.symm

theorem TemplBack.of_conts {s s' : State} (h : s'.conts = s.conts) : TemplBack s s' :=
  .of_map (by rw [h])

theorem TemplBack.refl (s : State) : TemplBack s s := .of_conts rfl

theorem TemplBack.trans {s s' s'' : State} (h1 : TemplBack s s') (h2 : TemplBack s' s'') :
    TemplBack s s'' := by
  intro k r'' hk hne
  obtain ⟨r', hr', e'⟩ := h2 k r'' hk hne
  obtain ⟨r, hr, e⟩ := h1 k r' hr' (by rw [e']; exact hne)
  exact ⟨r, hr, e.trans e'⟩

/-- A push of a record with no template keeps `TemplBack`. -/
theorem TemplBack.push {s s' : State} {rec : ContRec} (h : s'.conts = s.conts.push rec)
    (hr : templR rec = []) : TemplBack s s' := by
  intro k r' hk hne
  rw [h, Array.getElem?_push] at hk
  split at hk
  · cases hk; exact absurd hr hne
  · exact ⟨r', hk, rfl⟩

theorem taskFrames_eq_of_map {s s' : State} (ht : s'.tasks = s.tasks) (hc : s'.cur = s.cur)
    (h : s'.conts.toList.map templFr = s.conts.toList.map templFr)
    (hf : s'.conts.toList.map (freshFrO s.cur) = s.conts.toList.map (freshFrO s.cur)) :
    taskFrames s' = taskFrames s := by
  unfold taskFrames otherTaskFrames stackFrames heldFrames
  rw [ht, hc, templFrames_eq_of_map h]
  simp only [List.flatMap_def, hf]

theorem templFr_drop {r : ContRec} (hst : r.st ≠ .fresh) :
    templFr { r with st := .dropped } = templFr r := by
  unfold templFr
  cases e : r.st with
  | fresh => exact absurd e hst
  | _ => rfl

theorem map_set_of {F : ContRec → List SFrame} (c : Array ContRec) (k : Nat) (r' : ContRec)
    (h : ∀ x, c[k]? = some x → F r' = F x) :
    (c.set! k r').toList.map F = c.toList.map F := by
  apply List.ext_getElem
  · simp
  · intro j h1 h2
    simp only [List.getElem_map, Array.getElem_toList, Array.set!_eq_setIfInBounds]
    have hj : j < c.size := by simpa using h2
    by_cases ej : j = k
    · subst ej
      rw [Array.getElem_setIfInBounds_self]
      exact h _ (Array.getElem?_eq_getElem hj)
    · rw [Array.getElem_setIfInBounds_ne hj (Ne.symm ej)]

theorem freshFrO_of_not {t : Nat} {r r' : ContRec} (hst : r.st ≠ .fresh) (hst' : r'.st ≠ .fresh) :
    freshFrO t r' = freshFrO t r := by
  unfold freshFrO freshFr
  cases e : r.st with
  | fresh => exact absurd e hst
  | _ =>
    cases e' : r'.st with
    | fresh => exact absurd e' hst'
    | _ => simp

theorem otherTF_conts_set {s : State} {k : Nat} {r r' : ContRec} (hr : s.conts[k]? = some r)
    (hf : freshFrO s.cur r' = freshFrO s.cur r) :
    otherTaskFrames { s with conts := s.conts.set! k r' } = otherTaskFrames s := by
  unfold otherTaskFrames heldFrames
  have e := map_set_of (F := freshFrO s.cur) s.conts k r' fun x hx => by
    rw [hr] at hx; cases hx; exact hf
  simp only [List.flatMap_def] at e ⊢
  rw [e]; rfl

theorem taskFrames_conts_set {s : State} {k : Nat} {r r' : ContRec} (hr : s.conts[k]? = some r)
    (h : templFr r' = templFr r) (hf : freshFrO s.cur r' = freshFrO s.cur r) :
    taskFrames { s with conts := s.conts.set! k r' } = taskFrames s :=
  taskFrames_eq_of_map rfl rfl (map_templFr_set _ _ _ fun x hx => by
    rw [hr] at hx; cases hx; exact h) (map_set_of _ _ _ fun x hx => by
    rw [hr] at hx; cases hx; exact hf)

/-- The frames that do not run now: the frames of the continuations and of the other
tasks. -/
def parkFrames (s : State) : List SFrame := contFrames s ++ taskFrames s

/-- With one task at index 0, which runs, no other task has a stack. -/
theorem stackFrames_size_one {s : State} (h : s.tasks.size = 1) (hc : s.cur = 0) :
    stackFrames s = [] := by
  unfold stackFrames; rw [h, hc]; rfl

/-- With one task, which runs, no other task holds frames. -/
theorem taskFrames_one {s : State} {t : Weft.Sem.Task} (h : s.tasks = #[t]) (hc : s.cur = 0)
    (hh : heldFrames s = []) : taskFrames s = templFrames s := by
  unfold taskFrames otherTaskFrames stackFrames; rw [hh, h, hc]; rfl

theorem park_of_cont {s : State} {w : SFrame} (h : w ∈ contFrames s) : w ∈ parkFrames s :=
  List.mem_append_left _ h

/-- With no frames of other tasks, the parked frames are the frames of the
continuations. -/
theorem park_eq {s : State} (h : taskFrames s = []) : parkFrames s = contFrames s := by
  rw [parkFrames, h, List.append_nil]

/-- A continuation keeps its frames and its kind; its state stays, or a continuation
that is not fresh is dropped (M9: the end of a clause). -/
def ContSame (r r' : ContRec) : Prop :=
  r'.frames = r.frames ∧ r'.multi = r.multi ∧ (r'.st = r.st ∨ (r.st ≠ .fresh ∧ r'.st = .dropped)) ∧
    r'.owner = r.owner

/-- The continuations of `s'` are the continuations of `s` up to `ContSame` (M9). -/
def ContsSame (s s' : State) : Prop :=
  s'.conts.size = s.conts.size ∧
    (∀ (k : Nat) (r : ContRec), s.conts[k]? = some r → ∃ r', s'.conts[k]? = some r' ∧ ContSame r r') ∧
    taskFrames s' = taskFrames s ∧ s'.cur = s.cur

theorem contSame_refl (r : ContRec) : ContSame r r := ⟨rfl, rfl, .inl rfl, rfl⟩

/-- A settled record stays settled under `ContSame`. -/
theorem Settled.keep {r r' : ContRec} (h : Settled r) (hc : ContSame r r') : Settled r' := by
  obtain ⟨e1, e2, e3, -⟩ := hc
  refine ⟨?_, ?_⟩
  · rcases e3 with e | ⟨-, e⟩ <;> rw [e]
    · exact h.1
    · intro h; cases h
  · rw [e1, e2]
    rcases h.2 with h2 | ⟨hm, h2⟩
    · exact .inl h2
    · refine .inr ⟨hm, ?_⟩
      rcases e3 with e | ⟨-, e⟩
      · rw [e]; exact h2
      · exact .inl e

theorem ContSame.trans {r1 r2 r3 : ContRec} (h1 : ContSame r1 r2) (h2 : ContSame r2 r3) :
    ContSame r1 r3 := by
  refine ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, ?_, h2.2.2.2.trans h1.2.2.2⟩
  rcases h1.2.2.1 with e1 | ⟨n1, d1⟩ <;> rcases h2.2.2.1 with e2 | ⟨n2, d2⟩
  · exact .inl (e2.trans e1)
  · exact .inr ⟨e1 ▸ n2, d2⟩
  · exact .inr ⟨n1, e2.trans d1⟩
  · exact .inr ⟨n1, d2⟩

theorem contsSame_of_eq {s s' : State} (h : s'.conts = s.conts)
    (ht : taskFrames s' = taskFrames s := by tasks_eq) (hcur : s'.cur = s.cur := by cur_eq) :
    ContsSame s s' :=
  ⟨by rw [h], fun k r hr => ⟨r, by rw [h]; exact hr, contSame_refl r⟩, ht, hcur⟩

theorem contsSame_refl (s : State) : ContsSame s s := contsSame_of_eq rfl

theorem ContsSame.le {s s' : State} (h : ContsSame s s') : s.conts.size ≤ s'.conts.size :=
  Nat.le_of_eq h.1.symm

theorem ContsSame.trans {s1 s2 s3 : State} (h1 : ContsSame s1 s2) (h2 : ContsSame s2 s3) :
    ContsSame s1 s3 := by
  refine ⟨h2.1.trans h1.1, fun k r hr => ?_, h2.2.2.1.trans h1.2.2.1, h2.2.2.2.trans h1.2.2.2⟩
  obtain ⟨r2, hr2, h12⟩ := h1.2.1 k r hr
  obtain ⟨r3, hr3, h23⟩ := h2.2.1 k r2 hr2
  exact ⟨r3, hr3, h12.trans h23⟩

theorem ContsSame.eq_right {s s1 s' : State} (h : ContsSame s s1) (e : s'.conts = s1.conts)
    (ht : taskFrames s' = taskFrames s1 := by tasks_eq) (hcur : s'.cur = s1.cur := by cur_eq) :
    ContsSame s s' := h.trans (contsSame_of_eq e ht hcur)

theorem ContsSame.size {s s' : State} (h : ContsSame s s') : s'.conts.size = s.conts.size := h.1

/-- `ContSame` keeps the frames of a fresh record and the frames of a record that is
not fresh. -/
theorem ContSame.fr {r r' : ContRec} (h : ContSame r r') : freshFr r' = freshFr r ∧
    templFr r' = templFr r := by
  obtain ⟨e1, -, e3, -⟩ := h
  unfold freshFr templFr
  rcases e3 with e | ⟨hn, e⟩
  · rw [e, e1]; exact ⟨rfl, rfl⟩
  · rw [e, e1]
    cases h : r.st with
    | fresh => exact absurd h hn
    | _ => exact ⟨rfl, rfl⟩

theorem ContSame.frT {r r' : ContRec} (h : ContSame r r') (t : Nat) :
    freshFrT t r' = freshFrT t r := by
  unfold freshFrT; rw [h.2.2.2, h.fr.1]

/-- `ContSame` keeps the template of a record with its lent cells. -/
theorem ContSame.frR {r r' : ContRec} (h : ContSame r r') : templR r' = templR r := by
  obtain ⟨e1, -, e3, -⟩ := h
  unfold templR
  rcases e3 with e | ⟨hn, e⟩
  · rw [e, e1]
  · rw [e, e1]
    cases h : r.st with
    | fresh => exact absurd h hn
    | _ => rfl

theorem ContsSame.map {s s' : State} (h : ContsSame s s') (F : ContRec → List SFrame)
    (hF : ∀ r r', ContSame r r' → F r' = F r) :
    s'.conts.toList.map F = s.conts.toList.map F := by
  apply List.ext_getElem
  · simpa using h.1
  · intro k h1 h2
    simp only [List.getElem_map, Array.getElem_toList]
    have hk : k < s.conts.size := by simpa using h2
    obtain ⟨r', hr', hs⟩ := h.2.1 k s.conts[k] (Array.getElem?_eq_getElem hk)
    rw [Array.getElem?_eq_getElem (by simpa using h1)] at hr'
    cases hr'
    exact hF _ _ hs

/-- States with the same continuations up to `ContsSame` have the same continuation
frames. -/
theorem ContsSame.frames {s s' : State} (h : ContsSame s s') : contFrames s' = contFrames s := by
  unfold contFrames
  rw [h.2.2.2]
  simp only [List.flatMap_def, h.map _ fun _ _ hs => hs.frT _]

theorem ContSame.frO {r r' : ContRec} (h : ContSame r r') (t : Nat) :
    freshFrO t r' = freshFrO t r := by
  unfold freshFrO; rw [h.2.2.2, h.fr.1]

/-- `ContsSame` keeps the owner of a record and the running task (U5g.3). -/
theorem ContsSame.owner {s s' : State} (h : ContsSame s s') {k : Nat} {r r' : ContRec}
    (hk : s.conts[k]? = some r) (hk' : s'.conts[k]? = some r') (ho : r.owner = s.cur) :
    r'.owner = s'.cur := by
  obtain ⟨r'', h1, h2⟩ := h.2.1 k r hk
  rw [hk'] at h1; cases h1
  rw [h2.2.2.2, h.2.2.2]; exact ho

/-- States with the same continuations up to `ContsSame` have the same held frames. -/
theorem ContsSame.held {s s' : State} (h : ContsSame s s') : heldFrames s' = heldFrames s := by
  unfold heldFrames
  rw [h.2.2.2]
  simp only [List.flatMap_def, h.map _ fun _ _ hs => hs.frO _]

theorem ContsSame.templ {s s' : State} (h : ContsSame s s') : templFrames s' = templFrames s := by
  unfold templFrames
  simp only [List.flatMap_def, h.map _ fun _ _ hs => hs.fr.2]

theorem ContsSame.tback {s s' : State} (h : ContsSame s s') : TemplBack s s' :=
  .of_map (h.map _ fun _ _ hs => hs.frR)

/-- States with the same continuations and other tasks up to `ContsSame` have the same
parked frames. -/
theorem ContsSame.park {s s' : State} (h : ContsSame s s') : parkFrames s' = parkFrames s := by
  unfold parkFrames; rw [h.frames, h.2.2.1]

/-- `ContSame`, or the end of a record that is not fresh: the record is dropped and loses
its frames (stage MM: the end of a clause drops the template of a `multi` record). -/
def ContSameD (r r' : ContRec) : Prop :=
  ContSame r r' ∨ (r.st ≠ .fresh ∧ r'.st = .dropped ∧ r'.multi = r.multi ∧ r'.frames = [])

/-- The continuations of `s'` are the continuations of `s` up to `ContSameD`, and the
other tasks hold the same frames (stage MM). -/
def ContsSameD (s s' : State) : Prop :=
  s'.conts.size = s.conts.size ∧
    (∀ (k : Nat) (r : ContRec), s.conts[k]? = some r → ∃ r', s'.conts[k]? = some r' ∧ ContSameD r r') ∧
    otherTaskFrames s' = otherTaskFrames s ∧ s'.cur = s.cur

theorem ContsSame.toD {s s' : State} (h : ContsSame s s') (ho : otherTaskFrames s' = otherTaskFrames s) :
    ContsSameD s s' :=
  ⟨h.1, fun k r hr => let ⟨r', h1, h2⟩ := h.2.1 k r hr; ⟨r', h1, .inl h2⟩, ho, h.2.2.2⟩

theorem contsSameD_of_eq {s s' : State} (h : s'.conts = s.conts)
    (ht : otherTaskFrames s' = otherTaskFrames s := by first | rfl | tasks_eq)
    (hcur : s'.cur = s.cur := by cur_eq) : ContsSameD s s' :=
  ⟨by rw [h], fun k r hr => ⟨r, by rw [h]; exact hr, .inl (contSame_refl r)⟩, ht, hcur⟩

theorem ContsSameD.size {s s' : State} (h : ContsSameD s s') : s'.conts.size = s.conts.size := h.1

/-- `ContSameD` keeps the frames of a fresh record, and the template of a record that is
not fresh becomes a sublist of it. -/
theorem ContSameD.fr {r r' : ContRec} (h : ContSameD r r') : freshFr r' = freshFr r ∧
    (templFr r').Sublist (templFr r) := by
  rcases h with h | ⟨hn, hd, -, hf⟩
  · obtain ⟨e1, e2⟩ := h.fr
    exact ⟨e1, e2 ▸ List.Sublist.refl _⟩
  · have e : templFr r' = [] := by unfold templFr; rw [hd, hf]; rfl
    refine ⟨?_, e ▸ List.nil_sublist _⟩
    unfold freshFr; rw [hd]
    cases h : r.st with
    | fresh => exact absurd h hn
    | _ => rfl

theorem ContSameD.frT {r r' : ContRec} (h : ContSameD r r') (t : Nat) :
    freshFrT t r' = freshFrT t r := by
  rcases h with h | h
  · exact h.frT t
  · have e := (ContSameD.fr (.inr h)).1
    unfold freshFrT
    have e1 : freshFr r' = [] := by unfold freshFr; rw [h.2.1]
    have e2 : freshFr r = [] := e ▸ e1
    split <;> split <;> simp [e1, e2]

/-- `ContSameD` keeps the template of a record with its lent cells, or drops it. -/
theorem ContSameD.frR {r r' : ContRec} (h : ContSameD r r') : (templR r').Sublist (templR r) := by
  rcases h with h | ⟨-, hd, -, hf⟩
  · rw [h.frR]; exact List.Sublist.refl _
  · have e : templR r' = [] := by unfold templR; rw [hd, hf]
    rw [e]; exact List.nil_sublist _

/-- The flatten of a list of lists that are sublists of the lists of another list of the
same length is a sublist of its flatten. -/
theorem flatten_sublist_of_get {α : Type} :
    ∀ (A B : List (List α)), A.length = B.length →
      (∀ i (h1 : i < A.length) (h2 : i < B.length), A[i].Sublist B[i]) → A.flatten.Sublist B.flatten
  | [], [], _, _ => .slnil
  | a :: A, b :: B, hl, h => by
    simp only [List.flatten_cons]
    exact (h 0 (by simp) (by simp)).append (flatten_sublist_of_get A B (by simpa using hl)
      fun i h1 h2 => h (i + 1) (by simpa using h1) (by simpa using h2))
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl

theorem ContsSameD.get {s s' : State} (h : ContsSameD s s') (k : Nat) (h1 : k < s'.conts.size)
    (h2 : k < s.conts.size) : ContSameD s.conts[k] s'.conts[k] := by
  obtain ⟨r', hr', hs⟩ := h.2.1 k s.conts[k] (Array.getElem?_eq_getElem h2)
  rw [Array.getElem?_eq_getElem h1] at hr'
  cases hr'
  exact hs

/-- States with the same continuations up to `ContsSameD` have the same continuation
frames. -/
theorem ContsSameD.frames {s s' : State} (h : ContsSameD s s') : contFrames s' = contFrames s := by
  unfold contFrames
  rw [h.2.2.2]
  simp only [List.flatMap_def]
  congr 1
  apply List.ext_getElem
  · simpa using h.1
  · intro k h1 h2
    simp only [List.getElem_map, Array.getElem_toList]
    exact (h.get k (by simpa using h1) (by simpa using h2)).frT _

/-- `ContSameD` keeps the fresh frames of a record of a task that does not run (U5g.3). -/
theorem ContSameD.frO {r r' : ContRec} (h : ContSameD r r') (t : Nat) :
    freshFrO t r' = freshFrO t r := by
  rcases h with h | h
  · exact h.frO t
  · have e := (ContSameD.fr (.inr h)).1
    unfold freshFrO
    have e1 : freshFr r' = [] := by unfold freshFr; rw [h.2.1]
    have e2 : freshFr r = [] := e ▸ e1
    split <;> split <;> simp [e1, e2]

/-- `ContsSameD` keeps the held frames (U5g.3). -/
theorem ContsSameD.held {s s' : State} (h : ContsSameD s s') : heldFrames s' = heldFrames s := by
  unfold heldFrames
  rw [h.2.2.2]
  simp only [List.flatMap_def]
  congr 1
  apply List.ext_getElem
  · simpa using h.1
  · intro k h1 h2
    simp only [List.getElem_map, Array.getElem_toList]
    exact (h.get k (by simpa using h1) (by simpa using h2)).frO _

/-- Under `ContsSameD` the templates of `s'` are a sublist of the templates of `s`. -/
theorem ContsSameD.templ {s s' : State} (h : ContsSameD s s') :
    (templFrames s').Sublist (templFrames s) := by
  unfold templFrames
  simp only [List.flatMap_def]
  refine flatten_sublist_of_get _ _ (by simpa using h.1) fun k h1 h2 => ?_
  simp only [List.getElem_map, Array.getElem_toList]
  exact (h.get k (by simpa using h1) (by simpa using h2)).fr.2

/-- Under `ContsSameD` the templates of `s'` with their lent cells are a sublist of those
of `s`. -/
theorem ContsSameD.templSubR {s s' : State} (h : ContsSameD s s') :
    (templRs s').Sublist (templRs s) := by
  unfold templRs
  simp only [List.flatMap_def]
  refine flatten_sublist_of_get _ _ (by simpa using h.1) fun k h1 h2 => ?_
  simp only [List.getElem_map, Array.getElem_toList]
  exact (h.get k (by simpa using h1) (by simpa using h2)).frR

/-- Under `ContsSameD` each template of `s'` is the template of the same record in `s`. -/
theorem ContsSameD.tback {s s' : State} (h : ContsSameD s s') : TemplBack s s' := by
  intro k r' hk hne
  have hlt : k < s'.conts.size := (Array.getElem?_eq_some_iff.mp hk).1
  have hlt2 : k < s.conts.size := h.1 ▸ hlt
  have hg := h.get k hlt hlt2
  rw [Array.getElem?_eq_getElem hlt] at hk; cases hk
  refine ⟨s.conts[k], Array.getElem?_eq_getElem hlt2, ?_⟩
  rcases hg with hg | ⟨-, hd, -, hf⟩
  · exact hg.frR.symm
  · exact absurd (by unfold templR; rw [hd, hf]) hne

/-- Under `ContsSameD` each frame of the other tasks or of a template of `s'` is such a
frame of `s`. -/
theorem ContsSameD.task {s s' : State} (h : ContsSameD s s') :
    ∀ w ∈ taskFrames s', w ∈ taskFrames s := by
  intro w hw
  unfold taskFrames at hw ⊢
  rcases List.mem_append.mp hw with hw | hw
  · exact List.mem_append_left _ (h.2.2.1 ▸ hw)
  · exact List.mem_append_right _ (h.templ.subset hw)

/-- `ContSameD` keeps a record settled. -/
theorem Settled.keepD {r r' : ContRec} (h : Settled r) (hc : ContSameD r r') : Settled r' := by
  rcases hc with hc | ⟨-, hd, -, hf⟩
  · exact h.keep hc
  · refine ⟨by rw [hd]; exact (fun e => by cases e), ?_⟩
    cases hm : r'.multi
    · exact .inl ⟨rfl, hf⟩
    · exact .inr ⟨rfl, .inl hd⟩

/-- A fresh record at `k` is a record of the running task (U5g.3): a continuation local
of the running task does not hold the continuation of another task. -/
def KMineC (cs : Array ContRec) (cur k : Nat) : Prop :=
  ∀ r, cs[k]? = some r → r.st = .fresh → r.owner = cur

/-- `KMineC` of the records and the running task of a state. -/
abbrev KMine (s : State) (k : Nat) : Prop := KMineC s.conts s.cur k

theorem KMine.rel {s : State} {k : Nat} {r : ContRec} (h : KMine s k) (hr : s.conts[k]? = some r) :
    r.st ≠ .fresh ∨ r.owner = s.cur := by
  by_cases e : r.st = .fresh
  · exact .inr (h r hr e)
  · exact .inl e

/-- A record that is not fresh has `KMine`. -/
theorem KMine.of_st {s : State} {k : Nat} {r : ContRec} (hr : s.conts[k]? = some r)
    (hst : r.st ≠ .fresh) : KMine s k := fun r' hr' he => by
  rw [hr] at hr'; cases hr'; exact absurd he hst

/-- A step keeps `KMine` of the records before it. -/
def KMineUpC (cs : Array ContRec) (cur : Nat) (cs' : Array ContRec) (cur' : Nat) : Prop :=
  ∀ k, k < cs.size → KMineC cs cur k → KMineC cs' cur' k

/-- `KMineUpC` of the records and the running tasks of two states. Only these parts of the
states count, so a change of the frames keeps it by definition. -/
abbrev KMineUp (s s' : State) : Prop := KMineUpC s.conts s.cur s'.conts s'.cur

theorem KMineUp.of_eq {s s' : State} (hc : s'.conts = s.conts) (hcur : s'.cur = s.cur) :
    KMineUp s s' := by
  intro k _ h r hr hst
  rw [hc] at hr; rw [hcur]; exact h r hr hst

theorem KMineUp.trans {s1 s2 s3 : State} (h1 : KMineUp s1 s2) (h2 : KMineUp s2 s3)
    (hsz : s1.conts.size ≤ s2.conts.size) : KMineUp s1 s3 :=
  fun k hk h => h2 k (Nat.lt_of_lt_of_le hk hsz) (h1 k hk h)

/-- `ContSame` keeps a record fresh only if it was fresh, with the same owner. -/
theorem ContSame.fresh_back {r r' : ContRec} (h : ContSame r r') (hst : r'.st = .fresh) :
    r.st = .fresh := by
  rcases h.2.2.1 with e | ⟨-, e⟩
  · rw [← e]; exact hst
  · rw [e] at hst; cases hst

/-- The record before a `ContSame` step is not fresh, or it is of the running task, if
the record after it is (U5g.3). -/
theorem ContSame.rel_back {r r' : ContRec} {t t' : Nat} (h : ContSame r r')
    (ho : r'.st ≠ .fresh ∨ r'.owner = t') (ht : t' = t) : r.st ≠ .fresh ∨ r.owner = t := by
  rcases ho with ho | ho
  · exact .inl fun e => ho (by
      rcases h.2.2.1 with e' | ⟨hn, -⟩
      · rw [e', e]
      · exact absurd e hn)
  · exact .inr (by rw [← h.2.2.2, ho, ht])

/-- A `ContSame` step keeps a fresh record as it is. -/
theorem ContSame.eq_fresh {r r' : ContRec} (h : ContSame r r') (hf : r.st = .fresh) : r' = r := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  rcases h3 with h3 | ⟨hn, -⟩
  · cases r; cases r'
    simp only [ContRec.mk.injEq]
    exact ⟨h2, h3, h1, h4⟩
  · exact absurd hf hn

/-- No step makes an old record fresh, no step changes the owner of a fresh record, and a
new fresh record is of the running task: `KMineUpC` for each task, with the new records
(U5g.3). -/
def KMineAll0 (s s' : State) : Prop :=
  ∀ t k, (k < s.conts.size → KMineC s.conts t k) → (s.conts.size ≤ k → t = s.cur) →
    KMineC s'.conts t k

/-- A step of the running task keeps each fresh record of another task as it is (U5g.3):
the record is held by the other task. -/
def HeldSame (s s' : State) : Prop :=
  ∀ (k : Nat) (r : ContRec), s.conts[k]? = some r → r.st = .fresh → r.owner ≠ s.cur →
    s'.conts[k]? = some r

/-- Each record that is not fresh is settled (U5g.3). -/
def NFSettled (s : State) : Prop :=
  ∀ (k : Nat) (r : ContRec), s.conts[k]? = some r → r.st ≠ .fresh → Settled r

/-- A step keeps `NFSettled` (U5g.3). -/
def SettledUp (s s' : State) : Prop := NFSettled s → NFSettled s'

/-- A `ContSame` step keeps a settled record settled. -/
theorem Settled.of_same {r r' : ContRec} (h : Settled r) (hs : ContSame r r') : Settled r' := by
  obtain ⟨hf, hm, hst, -⟩ := hs
  obtain ⟨hn, hc⟩ := h
  rcases hst with e | ⟨-, e⟩
  · refine ⟨by rw [e]; exact hn, ?_⟩
    rw [hf, hm, e]; exact hc
  · rcases hc with ⟨hm0, hf0⟩ | ⟨hm1, -⟩
    · exact ⟨by rw [e]; simp, .inl ⟨by rw [hm]; exact hm0, by rw [hf]; exact hf0⟩⟩
    · exact ⟨by rw [e]; simp, .inr ⟨by rw [hm]; exact hm1, .inl e⟩⟩

/-- `KMineAll0`, `HeldSame` and `SettledUp` (U5g.3). -/
def KMineAll (s s' : State) : Prop := KMineAll0 s s' ∧ HeldSame s s' ∧ SettledUp s s'

/-- `KMineAll0` gives `KMineUpC` for each task. -/
theorem KMineAll0.at {s s' : State} (h : KMineAll0 s s') (t : Nat) :
    KMineUpC s.conts t s'.conts t :=
  fun k hk hm => h t k (fun _ => hm) fun hle => absurd hk (Nat.not_lt.mpr hle)

/-- `KMineAll` gives `KMineUpC` for each task. -/
theorem KMineAll.at {s s' : State} (h : KMineAll s s') (t : Nat) :
    KMineUpC s.conts t s'.conts t := h.1.at t

theorem KMineAll0.up {s s' : State} (h : KMineAll0 s s') (hcur : s'.cur = s.cur) : KMineUp s s' := by
  show KMineUpC s.conts s.cur s'.conts s'.cur
  rw [hcur]; exact h.at s.cur

/-- A fresh record after a step was fresh before it with the same owner, or it is new and
of the running task (U5g.3). -/
theorem KMineAll0.back {s s' : State} (h : KMineAll0 s s') {k : Nat} {r' : ContRec}
    (hr' : s'.conts[k]? = some r') (hf : r'.st = .fresh) :
    (∃ r : ContRec, s.conts[k]? = some r ∧ r.st = .fresh ∧ r'.owner = r.owner) ∨
      (s.conts.size ≤ k ∧ r'.owner = s.cur) := by
  by_cases hk : k < s.conts.size
  · refine .inl ⟨s.conts[k], Array.getElem?_eq_getElem hk, ?_⟩
    by_cases hrf : s.conts[k].st = .fresh
    · refine ⟨hrf, h s.conts[k].owner k (fun _ r0 hr0 _ => ?_)
        (fun hle => absurd hk (Nat.not_lt.mpr hle)) r' hr' hf⟩
      rw [Array.getElem?_eq_getElem hk] at hr0; cases hr0; rfl
    · have hall : ∀ t, r'.owner = t := fun t =>
        h t k (fun _ r0 hr0 hs0 => by
          rw [Array.getElem?_eq_getElem hk] at hr0; cases hr0; exact absurd hs0 hrf)
          (fun hle => absurd hk (Nat.not_lt.mpr hle)) r' hr' hf
      have h1 := hall (r'.owner + 1)
      omega
  · exact .inr ⟨Nat.not_lt.mp hk, h s.cur k (fun hk' => absurd hk' hk) (fun _ => rfl) r' hr' hf⟩

/-- The flat map of a list where only the element at `i` gives a list. -/
theorem flatMap_single {α β : Type} {L : List α} {F : α → List β} {i : Nat} {x : α}
    (hi : L[i]? = some x) (hz : ∀ (j : Nat) (y : α), j ≠ i → L[j]? = some y → F y = []) :
    L.flatMap F = F x := by
  induction L generalizing i with
  | nil => cases hi
  | cons a L ih =>
    rw [List.flatMap_cons]
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
      subst hi
      have hn : L.flatMap F = [] := List.flatMap_eq_nil_iff.mpr fun y hy => by
        obtain ⟨j, hj, e⟩ := List.getElem_of_mem hy
        exact hz (j + 1) y (by omega) (by rw [List.getElem?_cons_succ, ← e]; exact List.getElem?_eq_getElem hj)
      rw [hn, List.append_nil]
    | succ i =>
      have ha : F a = [] := hz 0 a (by omega) rfl
      rw [ha, List.nil_append]
      exact ih hi fun j y hj hy => hz (j + 1) y (by omega) (by rw [List.getElem?_cons_succ]; exact hy)

/-- The frames of the continuations of the running task are the frames of record `k`
when it is its only fresh record (U5g.3). -/
theorem contFrames_single {s : State} {k : Nat} {r : ContRec} (hk : s.conts[k]? = some r)
    (hst : r.st = .fresh) (ho : r.owner = s.cur)
    (hz : ∀ (j : Nat) (r' : ContRec), j ≠ k → s.conts[j]? = some r' → r'.st = .fresh →
      r'.owner ≠ s.cur) : contFrames s = r.frames := by
  unfold contFrames
  rw [flatMap_single (i := k) (x := r) (by rw [Array.getElem?_toList]; exact hk)
    fun j y hj hy => ?_]
  · unfold freshFrT freshFr; simp [ho, hst]
  · rw [Array.getElem?_toList] at hy
    unfold freshFrT freshFr
    by_cases e : y.owner = s.cur
    · simp only [e, ↓reduceIte]
      cases e' : y.st with
      | fresh => exact absurd e (hz j y hj hy e')
      | _ => rfl
    · simp [e]

theorem KMineAll.up {s s' : State} (h : KMineAll s s') (hcur : s'.cur = s.cur) : KMineUp s s' :=
  h.1.up hcur

/-- A push of a record keeps `KMine` of the records before it. -/
theorem kmineA_push {s R : State} {rec : ContRec} (hRc : R.conts = s.conts.push rec)
    (ho : rec.st = .fresh → rec.owner = s.cur) (hsr : rec.st ≠ .fresh → Settled rec) :
    KMineAll s R := by
  refine ⟨?_, ?_, fun hN j r hr hst => ?_⟩
  rotate_right
  · rw [hRc, Array.getElem?_push] at hr
    split at hr
    · cases hr; exact hsr hst
    · exact hN j r hr hst
  · intro t j hm hn r' hr' hst
    rw [hRc, Array.getElem?_push] at hr'
    split at hr'
    · rename_i e
      cases hr'
      rw [ho hst, hn (Nat.le_of_eq e.symm)]
    · exact hm (Array.getElem?_eq_some_iff.mp hr').1 r' hr' hst
  · intro j r hr _ _
    have hne : j ≠ s.conts.size := Nat.ne_of_lt (Array.getElem?_eq_some_iff.mp hr).1
    rw [hRc, Array.getElem?_push]
    simp only [hne, ↓reduceIte]
    exact hr

theorem KMineAll.of_eq {s s' : State} (hc : s'.conts = s.conts) : KMineAll s s' := by
  refine ⟨?_, fun k r hr _ _ => by rw [hc]; exact hr, fun hN k r hr => hN k r (by rw [← hc]; exact hr)⟩
  intro t k h _ r hr hst
  rw [hc] at hr; exact h (Array.getElem?_eq_some_iff.mp hr).1 r hr hst

theorem KMineAll.trans {s1 s2 s3 : State} (h1 : KMineAll s1 s2) (h2 : KMineAll s2 s3)
    (hsz : s1.conts.size ≤ s2.conts.size) (hcur : s2.cur = s1.cur) : KMineAll s1 s3 :=
  ⟨fun t k hm hn => h2.1 t k (fun _ => h1.1 t k hm hn) fun hle => by
    rw [hcur]; exact hn (Nat.le_trans hsz hle),
    fun k r hr hst ho => h2.2.1 k r (h1.2.1 k r hr hst ho) hst (by rw [hcur]; exact ho),
    fun hN => h2.2.2 (h1.2.2 hN)⟩

/-- `ContsSame` keeps `NFSettled`. -/
theorem ContsSame.setUp {s s' : State} (h : ContsSame s s') : SettledUp s s' := by
  intro hN k r' hr' hst'
  have hlt : k < s.conts.size := by rw [← h.1]; exact (Array.getElem?_eq_some_iff.mp hr').1
  obtain ⟨r'', hr'', hs⟩ := h.2.1 k s.conts[k] (Array.getElem?_eq_getElem hlt)
  rw [hr'] at hr''; cases hr''
  have hsr : s.conts[k].st ≠ .fresh := fun e => hst' (by rw [hs.eq_fresh e]; exact e)
  exact (hN k _ (Array.getElem?_eq_getElem hlt) hsr).of_same hs

theorem ContsSame.kmineA {s s' : State} (h : ContsSame s s') : KMineAll s s' := by
  refine ⟨?_, fun k r hr hst _ => ?_, h.setUp⟩
  · intro t k hm0 _ r' hr' hst
    have hlt : k < s.conts.size := by rw [← h.1]; exact (Array.getElem?_eq_some_iff.mp hr').1
    have hm := hm0 hlt
    obtain ⟨r'', hr'', hs⟩ := h.2.1 k s.conts[k] (Array.getElem?_eq_getElem hlt)
    rw [hr'] at hr''; cases hr''
    rw [hs.2.2.2]
    exact hm _ (Array.getElem?_eq_getElem hlt) (hs.fresh_back hst)
  · obtain ⟨r', hr', hs⟩ := h.2.1 k r hr
    rw [hr', hs.eq_fresh hst]

/-- The owner of each fresh record is a task, and each record that is not fresh is settled
(U5g.3). -/
def OthFree (s : State) : Prop :=
  (∀ (k : Nat) (r : ContRec), s.conts[k]? = some r → r.st = .fresh → r.owner < s.tasks.size) ∧
    NFSettled s

/-- A step of the running task keeps `OthFree`: a new fresh record is of the running task. -/
theorem OthFree.keep {s s' : State} (h : OthFree s) (hk : KMineAll s s')
    (hlt : s.cur < s.tasks.size) (hsz : s.tasks.size ≤ s'.tasks.size) : OthFree s' :=
  ⟨fun k r hr hst => by
    rcases KMineAll0.back hk.1 hr hst with ⟨r0, hr0, hs0, e⟩ | ⟨-, e⟩
    · rw [e]; exact Nat.lt_of_lt_of_le (h.1 k r0 hr0 hs0) hsz
    · rw [e]; exact Nat.lt_of_lt_of_le hlt hsz, hk.2.2 h.2⟩

theorem OthFree.congr {s s' : State} (h : OthFree s) (hc : s'.conts = s.conts)
    (hsz : s.tasks.size ≤ s'.tasks.size) : OthFree s' :=
  ⟨fun k r hr hst => by rw [hc] at hr; exact Nat.lt_of_lt_of_le (h.1 k r hr hst) hsz,
    fun k r hr => h.2 k r (by rw [← hc]; exact hr)⟩

theorem ContsSameD.kmineA {s s' : State} (h : ContsSameD s s') : KMineAll s s' := by
  refine ⟨?_, fun k r hr hst _ => ?_, fun hN k r' hr' hst' => ?_⟩
  rotate_right
  · have hlt : k < s.conts.size := by rw [← h.1]; exact (Array.getElem?_eq_some_iff.mp hr').1
    obtain ⟨r'', hr'', hs⟩ := h.2.1 k s.conts[k] (Array.getElem?_eq_getElem hlt)
    rw [hr'] at hr''; cases hr''
    rcases hs with hs | ⟨-, hd, -, hf⟩
    · have hsr : s.conts[k].st ≠ .fresh := fun e => hst' (by rw [hs.eq_fresh e]; exact e)
      exact (hN k _ (Array.getElem?_eq_getElem hlt) hsr).of_same hs
    · exact settled_dropped hd hf
  · intro t k hm0 _ r' hr' hst
    have hlt : k < s.conts.size := by rw [← h.1]; exact (Array.getElem?_eq_some_iff.mp hr').1
    have hm := hm0 hlt
    obtain ⟨r'', hr'', hs⟩ := h.2.1 k s.conts[k] (Array.getElem?_eq_getElem hlt)
    rw [hr'] at hr''; cases hr''
    rcases hs with hs | ⟨-, hd, -⟩
    · rw [hs.2.2.2]
      exact hm _ (Array.getElem?_eq_getElem hlt) (hs.fresh_back hst)
    · rw [hd] at hst; cases hst
  · obtain ⟨r', hr', hs⟩ := h.2.1 k r hr
    rcases hs with hs | ⟨hn, -⟩
    · rw [hr', hs.eq_fresh hst]
    · exact absurd hst hn

theorem ContsSame.kmine {s s' : State} (h : ContsSame s s') : KMineUp s s' := by
  intro k _ hm r' hr' hst
  have hlt : k < s.conts.size := by rw [← h.1]; exact (Array.getElem?_eq_some_iff.mp hr').1
  obtain ⟨r'', hr'', hs⟩ := h.2.1 k s.conts[k] (Array.getElem?_eq_getElem hlt)
  rw [hr'] at hr''; cases hr''
  rw [hs.2.2.2, h.2.2.2]
  exact hm _ (Array.getElem?_eq_getElem hlt) (hs.fresh_back hst)

theorem ContsSameD.kmine {s s' : State} (h : ContsSameD s s') : KMineUp s s' := by
  intro k _ hm r' hr' hst
  have hlt : k < s.conts.size := by rw [← h.1]; exact (Array.getElem?_eq_some_iff.mp hr').1
  obtain ⟨r'', hr'', hs⟩ := h.2.1 k s.conts[k] (Array.getElem?_eq_getElem hlt)
  rw [hr'] at hr''; cases hr''
  rcases hs with hs | ⟨-, hd, -⟩
  · rw [hs.2.2.2, h.2.2.2]
    exact hm _ (Array.getElem?_eq_getElem hlt) (hs.fresh_back hst)
  · rw [hd] at hst; cases hst

/-- The continuations do not change a fresh record of another task: the default proof
for `KontsAt` (U5g.3). -/
syntax "kmine" : tactic
macro_rules
  | `(tactic| kmine) => `(tactic| first
    | assumption
    | exact ContsSame.kmine (by assumption)
    | exact ContsSameD.kmine (by assumption)
    | exact KMineUp.of_eq (by assumption) (by cur_eq)
    | exact KMineUp.of_eq rfl rfl
    | exact KMineUp.of_eq rfl (by cur_eq))

/-- Address `a` is the cell of a local of a frame of `s`: a frame of the stack, or a
frame of a continuation (M9). -/
def IsCell (s : State) (a : Addr) : Prop :=
  (∃ w ∈ s.frames, ∃ l : LocalId, w.cellOf l = some a) ∨
    ∃ w ∈ parkFrames s, ∃ l : LocalId, w.cellOf l = some a

/-- A cell of the running task (stage C1): a cell of a frame of its stack or of one of its
continuations. The cells of the other tasks are not in it. -/
def IsCellS (s : State) (a : Addr) : Prop :=
  (∃ w ∈ s.frames, ∃ l : LocalId, w.cellOf l = some a) ∨
    ∃ w ∈ contFrames s, ∃ l : LocalId, w.cellOf l = some a

theorem IsCellS.isCell {s : State} {a : Addr} (h : IsCellS s a) : IsCell s a :=
  h.imp id fun ⟨w, hw, l, hl⟩ => ⟨w, List.mem_append_left _ hw, l, hl⟩

/-- The buffers of the value at address `a` (none if it has no value, or if its
value is not a tree). -/
def bufsAt (h : Array (Option Val)) (a : Addr) : List Addr :=
  match h[a]? with
  | some (some v) => (treeBufs h treeDepth v).getD []
  | _ => []

/-- The linear id of the value at address `a` (M8). -/
def cellId (h : Array (Option Val)) (a : Addr) : Option Nat :=
  match h[a]? with
  | some (some v) => linIdOf v
  | _ => none

theorem cellId_some {h : Array (Option Val)} {a : Addr} {v : Val} (hv : h[a]? = some (some v)) :
    cellId h a = linIdOf v := by
  simp [cellId, hv]

/-- Each buffer of `bx` that holds a list holds elements with no linear id (stage O1,
stage U1). -/
def BufsFlat (s : State) (bx : List Addr) : Prop :=
  ∀ y ∈ bx, ∀ {t : Option VTy} xs, s.heap[y]? = some (some (.list t xs)) → ∀ z ∈ xs, ElemF t z

/-- The buffers `bs` have tags of shapes with no `Vec` part, or no tag (stage NB). So their
elements are flat (`OwnInv.flat`). -/
def TagsFlat (h : Array (Option Val)) (bs : List Addr) : Prop :=
  ∀ y ∈ bs, ∀ {t : Option VTy} xs, h[y]? = some (some (.list t xs)) → ∀ k, t = some k → k.noVec = true

/-- The buffers `bx` hold elements of `ElemOk` (stage NB): flat elements, or heavy elements of
a heavy tag. -/
def BufsOk (s : State) (bx : List Addr) : Prop :=
  ∀ y ∈ bx, ∀ {t : Option VTy} xs, s.heap[y]? = some (some (.list t xs)) → ∀ z ∈ xs, ElemOk t z

theorem BufsFlat.ok {s : State} {bx : List Addr} (h : BufsFlat s bx) : BufsOk s bx :=
  fun y hy _ xs hxs z hz => (h y hy xs hxs z hz).ok

theorem BufsFlat.flat {s : State} {bx : List Addr} (h : BufsFlat s bx) :
    ∀ y ∈ bx, ∀ {t : Option VTy} xs, s.heap[y]? = some (some (.list t xs)) → ∀ z ∈ xs, Flat z :=
  fun y hy _ xs hxs z hz => noLinD_data _ _ (h y hy xs hxs z hz).1

/-- The ownership invariant of the buffers. -/
structure OwnInv (s : State) : Prop where
  /-- The value of each cell is a tree: its buffers are known. Or it is a task handle
  (M10 part 3), which owns no buffer. -/
  tree : ∀ a, IsCell s a → ∀ v, s.heap[a]? = some (some v) →
    (treeBufs s.heap treeDepth v).isSome = true ∨ ∃ t, v = .task t
  nodup : ∀ a, IsCell s a → (bufsAt s.heap a).Nodup
  disj : ∀ a a', IsCell s a → IsCell s a' → a ≠ a' → ∀ b ∈ bufsAt s.heap a, b ∉ bufsAt s.heap a'
  out : ∀ a b, IsCell s a → b ∈ bufsAt s.heap a →
    ¬ IsCell s b ∧ b < s.heap.size ∧ s.kept.getD b false = false
  /-- A capture cell (a `ByRef` capture of a closure, M7 part 3) is not a cell of a
  frame. -/
  capC : ∀ a, IsCell s a → s.capture.getD a false = false
  /-- A capture cell is not a buffer of a cell. -/
  capB : ∀ a b, IsCell s a → b ∈ bufsAt s.heap a → s.capture.getD b false = false
  /-- The capture table has a flag for each address of the heap. -/
  csz : s.capture.size = s.heap.size
  /-- The linear id in a cell has a record in the linear table (M8). -/
  lid : ∀ a n, IsCell s a → cellId s.heap a = some n → n < s.lins.size
  /-- The record of the linear id in a cell has the flag "has `on abort`" (U5f.4a): the
  fragment makes no struct of a linear type with no `on abort`. So the unwinder can finish
  each linear value in a cell. -/
  lflag : ∀ a n, IsCell s a → cellId s.heap a = some n → ∃ st, s.lins[n]? = some (st, true)
  /-- Two cells do not hold the same linear id (M8): a linear value is moved, never
  copied. -/
  luniq : ∀ a b n, IsCell s a → IsCell s b → cellId s.heap a = some n →
    cellId s.heap b = some n → a = b
  /-- A buffer of a cell that holds a list holds elements of the shape of its tag (stage E1),
  flat and with no linear id (stage O1, stage U1): the elements of a `Vec` have a flat shape, and a flat shape has no
  linear struct. So the buffers of a value of a shape do not depend on the depth at
  which the value is (`tree_shape`), and the unwinder finds no linear value in them. -/
  nolin : ∀ a b, IsCell s a → b ∈ bufsAt s.heap a → ∀ {t : Option VTy} xs, s.heap[b]? = some (some (.list t xs)) →
    ∀ x ∈ xs, ElemOk t x
  /-- A continuation value in a cell names a continuation of the state (U5g): the
  cleanup statement `UnwindKont` reads the record of the continuation. -/
  kont : ∀ a k, IsCell s a → s.heap[a]? = some (some (.kont k)) → k < s.conts.size

/-- Value `x` is a continuation value only of a continuation of state `s` (U5g). -/
def KontV (s : State) (x : Val) : Prop := ∀ k, x = .kont k → k < s.conts.size

/-- A value of a flat shape is not a continuation. -/
theorem kontV_of_valOk {s : State} {k : VTy} {v : Val} (h : ValOk k v) (hd : k.flat) :
    KontV s v := by
  intro n e; subst e
  cases k <;> simp [ValOk] at h
  simp [VTy.flat, VTy.noVec] at hd

syntax "kont_ok" : tactic
macro_rules
  | `(tactic| kont_ok) => `(tactic| (intro _ h; cases h; done))
macro_rules
  | `(tactic| kont_ok) => `(tactic| (intro _ h; simp at h; done))
macro_rules
  | `(tactic| kont_ok) => `(tactic| assumption)
macro_rules
  | `(tactic| kont_ok) => `(tactic| (intro _ h; cases h; assumption))
macro_rules
  | `(tactic| kont_ok) => `(tactic|
      (exact kontV_of_valOk (by assumption) (kindOf_depth (by assumption)); done))

syntax "own_cz" : tactic
macro_rules
  | `(tactic| own_cz) => `(tactic| exact Nat.le_refl _)
macro_rules
  | `(tactic| own_cz) => `(tactic| (simp; done))

/-- A buffer of a cell that holds a list with a tag of a shape with no `Vec` part (or
with no tag) holds flat elements. -/
theorem OwnInv.flat {s : State} (h : OwnInv s) : ∀ a b, IsCell s a → b ∈ bufsAt s.heap a →
    ∀ {t : Option VTy} xs, s.heap[b]? = some (some (.list t xs)) →
      (∀ k, t = some k → k.noVec = true) → ∀ x ∈ xs, Flat x :=
  fun a b ha hb _ xs hxs ht x hx => noLinD_data _ _ ((h.nolin a b ha hb xs hxs x hx).noLin ht)

/-- The tree of a data value owns no buffer, at each depth (stage NB). -/
theorem data_tree_nil (h : Array (Option Val)) : ∀ (n m : Nat) (v : Val) (bs : List Addr),
    Data m v → treeBufs h n v = some bs → bs = []
  | 0, _, _, _, _, hb => by simp [treeBufs] at hb
  | n + 1, m, v, bs, hv, hb => by
    have loop : ∀ m' (xs : List Val) (bs : List Addr), (∀ x ∈ xs, Data m' x) →
        treeBufsL h n xs = some bs → bs = [] := by
      intro m' xs
      induction xs with
      | nil => intro bs _ hb; simp [treeBufsL] at hb; exact hb
      | cons x xs ih =>
        intro bs hxs hb
        simp only [treeBufsL] at hb
        cases h1 : treeBufs h n x with
        | none => rw [h1] at hb; cases hb
        | some a =>
          cases h2 : treeBufsL h n xs with
          | none => rw [h1, h2] at hb; cases hb
          | some b =>
            rw [h1, h2] at hb
            simp only [Option.some.injEq] at hb
            subst hb
            rw [data_tree_nil h n m' x a (hxs x (List.mem_cons_self ..)) h1,
              ih b (fun y hy => hxs y (List.mem_cons_of_mem _ hy)) h2]
            rfl
    cases v with
    | tuple vs =>
      cases m with
      | zero => simp [Data] at hv
      | succ m => simp only [treeBufs] at hb; exact loop m vs bs hv hb
    | strct a vs l =>
      cases m with
      | zero => simp [Data] at hv
      | succ m => simp only [treeBufs] at hb; exact loop m vs bs hv hb
    | enm a j vs =>
      cases m with
      | zero => simp [Data] at hv
      | succ m => simp only [treeBufs] at hb; exact loop m vs bs hv hb
    | closure c cs os e =>
      rw [data_closure] at hv; subst hv
      simp only [treeBufs, treeBufsO] at hb
      exact (Option.some.inj hb).symm
    | vec _ _ | list _ _ | boxed _ | rc _ | task _ => cases m <;> simp [Data] at hv
    | _ => simp [treeBufs] at hb <;> first | exact hb | exact hb.symm
  termination_by n => n

/-- The trees of data values own no buffer, at each depth (stage NB). -/
theorem data_treeL_nil (h : Array (Option Val)) (n m : Nat) : ∀ (xs : List Val) (bs : List Addr),
    (∀ x ∈ xs, Data m x) → treeBufsL h n xs = some bs → bs = []
  | [], bs, _, hb => by simp [treeBufsL] at hb; exact hb
  | x :: xs, bs, hxs, hb => by
    obtain ⟨a, b, ha, hb', rfl⟩ := treeBufsL_cons h n x xs bs hb
    rw [data_tree_nil h n m x a (hxs x List.mem_cons_self) ha,
      data_treeL_nil h n m xs b (fun y hy => hxs y (List.mem_cons_of_mem _ hy)) hb']
    rfl

mutual
/-- A value of a shape whose `Vec` parts have flat elements (`VTy.ownOk`) has buffers with
tags of shapes with no `Vec` part (stage NB). The elements of its buffers are as the
tags say (`ElemOk`). -/
theorem tagsFlat_tree (h : Array (Option Val)) : ∀ (k : VTy) (n : Nat) (v : Val) (bs : List Addr),
    ValOk k v → k.ownOk = true → treeBufs h n v = some bs →
    (∀ y ∈ bs, ∀ {t : Option VTy} xs, h[y]? = some (some (.list t xs)) → ∀ x ∈ xs, ElemOk t x) →
    TagsFlat h bs
  | .vec e, n, v, bs, hv, hk, hb, hE => by
    cases v <;> try exact hv.elim
    rename_i b t
    cases n with
    | zero => simp [treeBufs] at hb
    | succ n =>
    simp only [ValOk] at hv; subst hv
    have he : e.flat := by simpa [VTy.ownOk] using hk
    simp only [treeBufs] at hb
    cases hxs : bufOf h b (some e) with
    | none => simp only [hxs] at hb; cases hb
    | some xs =>
      simp only [hxs] at hb
      cases hL : treeBufsL h n xs with
      | none => simp only [hL] at hb; cases hb
      | some L =>
        simp only [hL, Option.map_some, Option.some.injEq] at hb
        subst hb
        have hxs' := bufOf_eq.mp hxs
        have hL0 : L = [] := data_treeL_nil h n flatDepth xs L (fun x hx =>
          flat_of_valOk ((hE b List.mem_cons_self xs hxs' x hx).valOk rfl) he) hL
        subst hL0
        intro y hy _ ys hys k' hk'
        simp only [List.mem_singleton] at hy; subst hy
        rw [hxs'] at hys
        simp only [Option.some.injEq, Val.list.injEq] at hys
        obtain ⟨rfl, -⟩ := hys
        cases hk'; exact he.2
  | .tuple ks, n, v, bs, hv, hk, hb, hE => by
    cases v <;> try exact hv.elim
    rename_i vs
    cases n with
    | zero => simp [treeBufs] at hb
    | succ n =>
    simp only [treeBufs] at hb
    exact tagsFlatL_tree h ks n vs bs hv (by simpa [VTy.ownOk] using hk) hb hE
  | .strct a ks, n, v, bs, hv, hk, hb, hE => by
    cases v <;> try exact hv.elim
    rename_i a' vs l
    cases n with
    | zero => simp [treeBufs] at hb
    | succ n =>
    simp only [treeBufs] at hb
    exact tagsFlatL_tree h ks n vs bs hv.2.2 (by simpa [VTy.ownOk] using hk) hb hE
  | .lin a ks, n, v, bs, hv, hk, hb, hE => by
    cases v <;> try exact hv.elim
    rename_i a' vs l
    cases n with
    | zero => simp [treeBufs] at hb
    | succ n =>
    simp only [treeBufs] at hb
    exact tagsFlatL_tree h ks n vs bs hv.2 (by simpa [VTy.ownOk] using hk) hb hE
  | .enm a kss, n, v, bs, hv, hk, hb, _ => by
    have hn : (VTy.enm a kss).noVec = true := by simpa [VTy.ownOk, VTy.noVec] using hk
    rw [data_tree_nil h n _ v bs (data_of_valOk _ v hn hv) hb]
    intro y hy; cases hy
  | .int, n, v, bs, hv, _, hb, _ | .bool, n, v, bs, hv, _, hb, _ | .unit, n, v, bs, hv, _, hb, _
  | .str, n, v, bs, hv, _, hb, _ | .dur, n, v, bs, hv, _, hb, _ | .cap _, n, v, bs, hv, _, hb, _
  | .kont, n, v, bs, hv, _, hb, _ | .scp, n, v, bs, hv, _, hb, _ | .tsk _, n, v, bs, hv, _, hb, _
  | .rng, n, v, bs, hv, _, hb, _ => by
    cases v <;> (try exact hv.elim) <;> (cases n <;> simp [treeBufs] at hb) <;>
      (subst hb; intro y hy; cases hy)
theorem tagsFlatL_tree (h : Array (Option Val)) : ∀ (ks : List VTy) (n : Nat) (vs : List Val) (bs : List Addr),
    ValOks ks vs → ownOks ks = true → treeBufsL h n vs = some bs →
    (∀ y ∈ bs, ∀ {t : Option VTy} xs, h[y]? = some (some (.list t xs)) → ∀ x ∈ xs, ElemOk t x) →
    TagsFlat h bs
  | [], _, [], bs, _, _, hb, _ => by
    simp [treeBufsL] at hb; subst hb; intro y hy; cases hy
  | k :: ks, n, v :: vs, bs, hv, hk, hb, hE => by
    simp only [ownOks, Bool.and_eq_true] at hk
    simp only [treeBufsL] at hb
    cases h1 : treeBufs h n v with
    | none => rw [h1] at hb; cases hb
    | some a =>
      cases h2 : treeBufsL h n vs with
      | none => rw [h1, h2] at hb; cases hb
      | some c =>
        rw [h1, h2] at hb
        simp only [Option.some.injEq] at hb
        subst hb
        have t1 := tagsFlat_tree h k n v a hv.1 hk.1 h1
          (fun y hy => hE y (List.mem_append_left _ hy))
        have t2 := tagsFlatL_tree h ks n vs c hv.2 hk.2 h2
          (fun y hy => hE y (List.mem_append_right _ hy))
        intro y hy
        rcases List.mem_append.mp hy with hy | hy
        · exact t1 y hy
        · exact t2 y hy
  | [], _, _ :: _, _, hv, _, _, _ | _ :: _, _, [], _, hv, _, _, _ => hv.elim
end

/-- No cell of `xs` holds a task handle. -/
def NoTaskIn (s : State) (xs : List Addr) : Prop :=
  ∀ x ∈ xs, ∀ v, s.heap[x]? = some (some v) → ∀ t, v ≠ .task t

/-- The buffers of a cell value that is not a task handle. -/
theorem OwnInv.treeN {s : State} (h : OwnInv s) {a : Addr} (hc : IsCell s a) {v : Val}
    (hv : s.heap[a]? = some (some v)) (hn : ∀ t, v ≠ .task t) :
    ∃ bs, treeBufs s.heap treeDepth v = some bs := by
  rcases h.tree a hc v hv with ht | ⟨t, rfl⟩
  · exact Option.isSome_iff_exists.mp ht
  · exact absurd rfl (hn t)

/-- A cell value that is not a task handle is a tree. -/
theorem OwnInv.treeS {s : State} (h : OwnInv s) {a : Addr} (hc : IsCell s a) {v : Val}
    (hv : s.heap[a]? = some (some v)) (hn : ∀ t, v ≠ .task t) :
    (treeBufs s.heap treeDepth v).isSome = true :=
  Option.isSome_iff_exists.mpr (h.treeN hc hv hn)

/-- The buffers of a cell value, or the value is a task handle. -/
theorem OwnInv.treeC {s : State} (h : OwnInv s) (a : Addr) (hc : IsCell s a) (v : Val)
    (hv : s.heap[a]? = some (some v)) :
    (∃ bs, treeBufs s.heap treeDepth v = some bs) ∨ ∃ t, v = .task t := by
  rcases h.tree a hc v hv with ht | ht
  · exact .inl (Option.isSome_iff_exists.mp ht)
  · exact .inr ht

/-- A task handle has no buffers. -/
theorem bufsAt_task {h : Array (Option Val)} {a : Addr} {t : Nat}
    (hv : h[a]? = some (some (.task t))) : bufsAt h a = [] := by
  simp [bufsAt, hv, treeDepth, treeBufs]

theorem bufsAt_some {h : Array (Option Val)} {a : Addr} {v : Val} {bs : List Addr}
    (hv : h[a]? = some (some v)) (hb : treeBufs h treeDepth v = some bs) : bufsAt h a = bs := by
  simp only [bufsAt, hv, hb, Option.getD_some]

/-- A cell with a value of a shape whose `Vec` parts have flat elements has buffers with
tags of shapes with no `Vec` part (stage NB). -/
theorem OwnInv.tagsFlat {s : State} (h : OwnInv s) {a : Addr} (ha : IsCell s a) {v : Val} {k : VTy}
    (hv : s.heap[a]? = some (some v)) (hk : ValOk k v) (hok : k.ownOk = true) :
    TagsFlat s.heap (bufsAt s.heap a) := by
  rcases h.tree a ha v hv with ht | ⟨t, rfl⟩
  · obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.mp ht
    rw [bufsAt_some hv hbs]
    exact tagsFlat_tree s.heap k treeDepth v bs hk hok hbs fun y hy _ xs hxs x hx =>
      h.nolin a y ha (by rw [bufsAt_some hv hbs]; exact hy) xs hxs x hx
  · simp only [bufsAt, hv, treeBufs, treeDepth]
    intro y hy; cases hy

/-- The buffers of the cells that a closure owns have flat tags (stage NB): `treeBufsO`
reads only a `Vec` with a flat tag. -/
theorem tagsFlat_treeO (h : Array (Option Val)) (n : Nat) : ∀ (os bx : List Addr),
    treeBufsO h n os = some bx →
    (∀ y ∈ bx, ∀ {t : Option VTy} xs, h[y]? = some (some (.list t xs)) → ∀ x ∈ xs, ElemOk t x) →
    TagsFlat h bx
  | [], bx, hb, _ => by simp [treeBufsO] at hb; subst hb; intro y hy; cases hy
  | o :: os, bx, hb, hE => by
    obtain ⟨b, t, xs, a, r, hv, hx, ha, hr, rfl, htg⟩ := treeBufsO_cons h n o os bx hb
    have ht : ∀ k, t = some k → k.noVec = true := by
      intro k hk; subst hk; simpa using htg
    have ha0 : a = [] := data_treeL_nil h n flatDepth xs a (fun z hz =>
        noLinD_data _ _ ((hE b (List.mem_cons_of_mem _ List.mem_cons_self) xs hx z hz).noLin ht)) ha
    subst ha0
    have hr' := tagsFlat_treeO h n os r hr fun y hy => hE y (by simp [hy])
    intro y hy
    simp only [List.nil_append, List.mem_cons] at hy
    rcases hy with rfl | rfl | hy
    · intro _ xs' hxs'; rw [hv] at hxs'; cases hxs'
    · intro _ xs' hxs'; rw [hx] at hxs'
      simp only [Option.some.injEq, Val.list.injEq] at hxs'
      obtain ⟨rfl, -⟩ := hxs'; exact ht
    · exact hr' y hy

/-- A cell with a `Vec` of flat elements has buffers with flat tags (stage NB). -/
theorem OwnInv.tagsFlat_vec {s : State} (h : OwnInv s) {a : Addr} (ha : IsCell s a) {b : Addr} {e : VTy}
    (hv : s.heap[a]? = some (some (.vec b (some e)))) (he : e.flat) :
    TagsFlat s.heap (bufsAt s.heap a) :=
  h.tagsFlat ha hv (k := .vec e) rfl (by simp [VTy.ownOk, he])

/-- A `Vec` with a flat tag has buffers with flat tags (stage NB): its elements are flat,
so it owns only its buffer. -/
theorem tagsFlat_vecTree (h : Array (Option Val)) (n : Nat) (b : Addr) (t : Option VTy) (bs : List Addr)
    (hb : treeBufs h n (.vec b t) = some bs) (htg : t.all VTy.noVec = true)
    (hE : ∀ y ∈ bs, ∀ {t : Option VTy} xs, h[y]? = some (some (.list t xs)) → ∀ x ∈ xs, ElemOk t x) :
    TagsFlat h bs := by
  have ht : ∀ k, t = some k → k.noVec = true := by
    intro k hk; subst hk; simpa using htg
  cases n with
  | zero => simp [treeBufs] at hb
  | succ n =>
  simp only [treeBufs] at hb
  cases hxs : bufOf h b t with
  | none => simp only [hxs] at hb; cases hb
  | some xs =>
    simp only [hxs] at hb
    cases hL : treeBufsL h n xs with
    | none => simp only [hL] at hb; cases hb
    | some L =>
      simp only [hL, Option.map_some, Option.some.injEq] at hb
      subst hb
      have hxs' := bufOf_eq.mp hxs
      have hL0 : L = [] := data_treeL_nil h n flatDepth xs L (fun x hx =>
        noLinD_data _ _ ((hE b List.mem_cons_self xs hxs' x hx).noLin ht)) hL
      subst hL0
      intro y hy _ ys hys k' hk'
      simp only [List.mem_singleton] at hy; subst hy
      rw [hxs'] at hys
      simp only [Option.some.injEq, Val.list.injEq] at hys
      obtain ⟨rfl, -⟩ := hys
      exact ht k' hk'

/-- A cell with a `Vec` with a flat tag has buffers with flat tags (stage NB). -/
theorem OwnInv.tagsFlat_vecT {s : State} (h : OwnInv s) {a : Addr} (ha : IsCell s a) {b : Addr}
    {t : Option VTy} (hv : s.heap[a]? = some (some (.vec b t))) (htg : t.all VTy.noVec = true) :
    TagsFlat s.heap (bufsAt s.heap a) := by
  rcases h.tree a ha _ hv with ht | ⟨_, ht⟩
  · obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.mp ht
    rw [bufsAt_some hv hbs]
    exact tagsFlat_vecTree s.heap _ b t bs hbs htg fun y hy _ xs hxs x hx =>
      h.nolin a y ha (by rw [bufsAt_some hv hbs]; exact hy) xs hxs x hx
  · cases ht

/-- A cell with a data value has no buffer (stage NB). -/
theorem tagsFlat_data {h : Array (Option Val)} {a : Addr} {v : Val} (hv : h[a]? = some (some v))
    (hd : Data flatDepth v) : TagsFlat h (bufsAt h a) := by
  intro y hy
  simp only [bufsAt, hv, data_tree h flatDepth treeDepth v hd (by simp [treeDepth]; omega),
    Option.getD_some] at hy
  cases hy

/-- A cell with a closure has buffers with flat tags (stage NB). -/
theorem OwnInv.tagsFlat_clo {s : State} (h : OwnInv s) {a : Addr} (ha : IsCell s a) {c : ClosureId}
    {cs os : List Addr} {e : HEnv} (hv : s.heap[a]? = some (some (.closure c cs os e))) :
    TagsFlat s.heap (bufsAt s.heap a) := by
  rcases h.tree a ha _ hv with ht | ⟨t, ht⟩
  · obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.mp ht
    rw [bufsAt_some hv hbs]
    have hbs' := hbs
    simp only [treeDepth, treeBufs_closure] at hbs'
    exact tagsFlat_treeO s.heap _ os bs hbs' fun y hy _ xs hxs x hx =>
      h.nolin a y ha (by rw [bufsAt_some hv hbs]; exact hy) xs hxs x hx
  · cases ht

/-- An element of a buffer of a cell whose buffers have flat tags is flat. -/
theorem OwnInv.elemF {s : State} (h : OwnInv s) {a b : Addr} (ha : IsCell s a) (hb : b ∈ bufsAt s.heap a)
    (hT : TagsFlat s.heap (bufsAt s.heap a)) {t : Option VTy} {xs : List Val}
    (hxs : s.heap[b]? = some (some (.list t xs))) : ∀ x ∈ xs, ElemF t x :=
  fun x hx => (h.nolin a b ha hb xs hxs x hx).elemF (hT b hb xs hxs)

/-- A part of a list of values with buffers has buffers among them. -/
theorem treeBufsL_part (h : Array (Option Val)) (n : Nat) : ∀ (vs : List Val) (j : Nat)
    (bs : List Addr) (x : Val), treeBufsL h n vs = some bs → vs[j]? = some x →
    ∃ bx, treeBufs h n x = some bx ∧ ∀ y ∈ bx, y ∈ bs
  | [], _, _, _, _, hx => by simp at hx
  | v :: vs, j, bs, x, hb, hx => by
    obtain ⟨a, b, ha, hb', rfl⟩ := treeBufsL_cons h n v vs bs hb
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hx
      subst hx; exact ⟨a, ha, fun y hy => List.mem_append_left _ hy⟩
    | succ j =>
      simp only [List.getElem?_cons_succ] at hx
      obtain ⟨bx, hbx, hsub⟩ := treeBufsL_part h n vs j b x hb' hx
      exact ⟨bx, hbx, fun y hy => List.mem_append_right _ (hsub y hy)⟩

/-- A `Vec` at a path of a value with buffers `bs`: its buffer is in `bs` and holds a
list (stage O5). -/
theorem get_vec_tree (h : Array (Option Val)) : ∀ (ps : List Nat) (n : Nat) (w : Val)
    (bs : List Addr) (a : Addr) (t : Option VTy), treeBufs h n w = some bs →
    w.get? ps = some (.vec a t) → a ∈ bs ∧ ∃ vs, h[a]? = some (some (.list t vs))
  | [], n, w, bs, a, t, hb, hg => by
    simp only [Val.get?, Option.some.injEq] at hg
    subst hg
    cases n with
    | zero => simp [treeBufs] at hb
    | succ n =>
      simp only [treeBufs] at hb
      split at hb
      · rename_i xs hx
        obtain ⟨L, -, rfl⟩ := Option.map_eq_some_iff.mp hb
        exact ⟨List.mem_cons_self .., xs, bufOf_eq.mp hx⟩
      · cases hb
  | j :: ps, n, w, bs, a, t, hb, hg => by
    cases n with
    | zero => simp [treeBufs] at hb
    | succ n =>
      simp only [Val.get?, Option.bind_eq_bind, Option.bind_eq_some_iff] at hg
      obtain ⟨x, hx, hg⟩ := hg
      cases w <;> simp only [Val.part?] at hx <;> (try (cases hx; done))
      all_goals first
        | (simp [treeBufs] at hb; done)
        | (simp only [treeBufs] at hb
           obtain ⟨bx, hbx, hsub⟩ := treeBufsL_part h n _ j bs x hb hx
           obtain ⟨h1, h2⟩ := get_vec_tree h ps n x bx a t hbx hg
           exact ⟨hsub a h1, h2⟩)

end Weft.Safety
