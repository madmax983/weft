/-
`Vec.push` and `Vec.len` on a receiver local (Track M, stage M6 part 4, step D).

A call `Vec.push(move r, o)` or `Vec.len(move r)`, where `r` is a receiver local that
points to the cell of a `Vec` local of the frame, is one step of the frame. `push`
adds a value of a flat element shape at the end of the buffer of the `Vec`: the
buffers of each cell stay the same (`own_bufStore`). `len` reads the buffer only.
-/
import Weft.Safety.Native

namespace Weft.Safety

open Weft.Sem Weft.IR

variable {O : Addr → Prop}

/-- A value with no buffers at the end of a list keeps the buffers of the list. -/
theorem treeBufsL_snoc (h : Array (Option Val)) (n : Nat) :
    ∀ (xs : List Val) (x : Val) (bs : List Addr), treeBufsL h n xs = some bs →
      treeBufs h n x = some [] → treeBufsL h n (xs ++ [x]) = some bs
  | [], x, bs, hb, hx => by
    simp only [treeBufsL, Option.some.injEq] at hb
    subst hb
    simp [treeBufsL, hx]
  | y :: ys, x, bs, hb, hx => by
    obtain ⟨a, b, ha, hb', rfl⟩ := treeBufsL_cons h n y ys bs hb
    have := treeBufsL_snoc h n ys x b hb' hx
    simp only [List.cons_append, treeBufsL, ha, this]

/-- A new heap that keeps the value of each cell and the tree buffers of the value of
each cell keeps the invariant. -/
theorem own_same_trees {s s' : State} (h : OwnInv s) (hc : ∀ a, IsCell s' a ↔ IsCell s a)
    (hk : s'.kept = s.kept) (hsz : s'.heap.size = s.heap.size)
    (hcell : ∀ a, IsCell s a → s'.heap[a]? = s.heap[a]?)
    (htree : ∀ a, IsCell s a → ∀ w, s.heap[a]? = some (some w) →
      treeBufs s'.heap treeDepth w = treeBufs s.heap treeDepth w) :
    OwnInv s' ∧ ∀ a, IsCell s a → bufsAt s'.heap a = bufsAt s.heap a := by
  have hB : ∀ a, IsCell s a → bufsAt s'.heap a = bufsAt s.heap a := by
    intro a ha
    unfold bufsAt
    rw [hcell a ha]
    split
    · rename_i w hw; rw [htree a ha w hw]
    · rfl
  refine ⟨⟨fun a ha w hw => ?_, fun a ha => ?_, fun a a' ha ha' ne b hb hb' => ?_,
    fun a b ha hb => ?_⟩, hB⟩
  · have ha' := (hc a).mp ha
    rw [hcell a ha'] at hw
    rw [htree a ha' w hw]; exact h.tree a ha' w hw
  · rw [hB a ((hc a).mp ha)]; exact h.nodup a ((hc a).mp ha)
  · rw [hB a ((hc a).mp ha)] at hb; rw [hB a' ((hc a').mp ha')] at hb'
    exact h.disj a a' ((hc a).mp ha) ((hc a').mp ha') ne b hb hb'
  · rw [hB a ((hc a).mp ha)] at hb
    obtain ⟨o1, o2, o3⟩ := h.out a b ((hc a).mp ha) hb
    exact ⟨fun hb' => o1 ((hc b).mp hb'), hsz ▸ o2, hk ▸ o3⟩

/-- The buffer `a` of the `Vec` in cell `b`: the buffers of `b` are `a` and the buffers
of the elements. -/
theorem bufs_vec {s : State} {b a : Addr} {vs : List Val} (h : OwnInv s) (hb : IsCell s b)
    (hv : s.heap[b]? = some (some (.vec a))) (ha : s.heap[a]? = some (some (.list vs))) :
    ∃ L, treeBufsL s.heap flatDepth vs = some L ∧ bufsAt s.heap b = a :: L := by
  obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.mp (h.tree b hb _ hv)
  have e : treeBufs s.heap treeDepth (.vec a) = (treeBufsL s.heap flatDepth vs).map (a :: ·) := by
    simp only [treeDepth, treeBufs, ha]
  rw [e] at hbs
  cases hL : treeBufsL s.heap flatDepth vs with
  | none => rw [hL] at hbs; cases hbs
  | some L =>
    rw [hL] at hbs
    simp only [Option.map_some, Option.some.injEq] at hbs
    exact ⟨L, rfl, by rw [bufsAt_some hv (by rw [e, hL]; rfl)]⟩

/-- The store of the list `vs ++ [x]` to the buffer `a` of the `Vec` in cell `b`, where
`x` has no buffers, keeps the invariant and the buffers of each cell. -/
theorem own_bufStore {s : State} {b a : Addr} {vs : List Val} {x : Val} (h : OwnInv s)
    (hb : IsCell s b) (hv : s.heap[b]? = some (some (.vec a)))
    (ha : s.heap[a]? = some (some (.list vs))) (hx : treeBufs s.heap flatDepth x = some []) :
    OwnInv (storeCell s a (.list (vs ++ [x]))) ∧
      ∀ c, IsCell s c → bufsAt (storeCell s a (.list (vs ++ [x]))).heap c = bufsAt s.heap c := by
  obtain ⟨L, hL, hBb⟩ := bufs_vec h hb hv ha
  have hab : a ∈ bufsAt s.heap b := by rw [hBb]; exact List.mem_cons_self ..
  obtain ⟨hna, hasz, -⟩ := h.out b a hb hab
  have hnd : (a :: L).Nodup := hBb ▸ h.nodup b hb
  have haL : a ∉ L := (List.nodup_cons.mp hnd).1
  have hS : ∀ y, y ≠ a → (storeCell s a (.list (vs ++ [x]))).heap[y]? = s.heap[y]? := by
    intro y hy; rw [storeCell_heap]; simp [Ne.symm hy]
  refine own_same_trees h (fun _ => Iff.rfl) rfl (by simp [storeCell])
    (fun c hc => hS c fun e => hna (e ▸ hc)) fun c hc w hw => ?_
  by_cases ec : c = b
  · subst ec
    rw [hv] at hw; cases hw
    have hL' : treeBufsL (storeCell s a (.list (vs ++ [x]))).heap flatDepth vs = some L :=
      treeBufsL_congr _ _ _ _ _ hL fun y hy => hS y fun e => haL (e ▸ hy)
    have hx' : treeBufs (storeCell s a (.list (vs ++ [x]))).heap flatDepth x = some [] :=
      treeBufs_congr _ _ _ _ _ hx fun _ hy => by cases hy
    have hsa : (storeCell s a (.list (vs ++ [x]))).heap[a]? = some (some (.list (vs ++ [x]))) := by
      rw [storeCell_heap]; simp [hasz]
    simp only [treeDepth, treeBufs, hsa, ha, treeBufsL_snoc _ _ vs x L hL' hx', hL]
  · obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.mp (h.tree c hc w hw)
    rw [hbs]
    have hB0 := bufsAt_some hw hbs
    refine treeBufs_congr _ _ _ _ _ hbs fun y hy => hS y fun e => ?_
    subst e
    exact h.disj b c hb hc (Ne.symm ec) y hab (hB0 ▸ hy)

/-- The store of `vs ++ [x]` to the buffer of a `Vec` of a cell of `f` keeps the frame
invariant. -/
theorem inv_bufStore {tys : Tys} {bd : Body} {s : State} {f : Frame} {c i : Cells}
    {b a : Addr} {vs : List Val} {x : Val} (h : FrameInv tys bd s f c i) (hb : IsCell s b)
    (hv : s.heap[b]? = some (some (.vec a))) (ha : s.heap[a]? = some (some (.list vs)))
    (hx : treeBufs s.heap flatDepth x = some []) :
    FrameInv tys bd (storeCell s a (.list (vs ++ [x]))) f c i := by
  obtain ⟨L, -, hBb⟩ := bufs_vec h.own hb hv ha
  have hab : a ∈ bufsAt s.heap b := by rw [hBb]; exact List.mem_cons_self ..
  obtain ⟨hna, -, -⟩ := h.own.out b a hb hab
  have hS : ∀ y, IsCell s y → (storeCell s a (.list (vs ++ [x]))).heap[y]? = s.heap[y]? := by
    intro y hy
    have : a ≠ y := fun e => hna (e ▸ hy)
    rw [storeCell_heap]; simp [this]
  refine inv_keep h (topIs_storeCell s f a _ h.top)
    (fun l c' hc' => ⟨keeps_of_eq (hS c' (isCell_top h.top hc')), rfl⟩)
    (by simpa [storeCell] using h.ksz) rfl
    (fun w hw l c' hc' => keeps_of_eq (hS c' ⟨w, List.mem_of_mem_tail hw, l, hc'⟩))
    (own_bufStore h.own hb hv ha hx).1

/-- The store to a buffer in `O` has the footprint of `f`. -/
theorem foot_bufStore (f : Frame) (s : State) (a : Addr) (x : Val) (hO : O a) :
    Foot f O s (storeCell s a x) := by
  refine ⟨by simp [storeCell], fun y _ _ hy => ⟨keeps_of_eq ?_, rfl⟩, rfl, calm_same rfl rfl⟩
  have : a ≠ y := fun e => hy (e ▸ hO)
  rw [storeCell_heap]; simp [this]

/-- A call of a native function of the standard library with no body (not `Vec.new`):
the native runs, then the frame waits for its result, which comes back at once. -/
theorem run_callFn_native (env : Env) (fn : FnId) (d : FnDecl) (args : List Val)
    (dest : Place) (next : Option BlockId) (s : State) (f : Frame) (ht : TopIs s f)
    (hd : env.prog.fns[fn]? = some d) (hdb : d.body = none) (hi : d.intrinsic = none)
    (hx : env.externs.find? (·.f == fn) = none) (hn : d.name = "Vec.push" ∨ d.name = "Vec.len") :
    StateT.run (ExceptT.run (callFn env fn args dest next)) s =
      StateT.run (ExceptT.run (native env d.name args >>= fun v =>
        await dest next >>= fun _ => deliver env v)) s := by
  unfold callFn
  simp only [run_bind, hd, hdb, run_top s f ht, hi]
  rcases hn with hn | hn <;> rw [hn] <;> split <;>
    all_goals (try (rename_i h; simp at h; done))
  all_goals simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, hx, run_bind]

/-- `derefVal` of a reference to a cell that holds a `Vec`. -/
theorem run_derefVal_vec (s : State) (b a : Addr) (hb : s.heap[b]? = some (some (.vec a))) :
    StateT.run (ExceptT.run (derefVal (.ref ⟨b, []⟩))) s = (.ok (.vec a), s) := by
  unfold derefVal
  rw [deepFuel_succ]
  unfold derefVal.go
  simp only [run_bind, run_load s b _ hb]
  rfl

theorem run_native_push (env : Env) (s : State) (b a : Addr) (vs : List Val) (x : Val)
    (hb : s.heap[b]? = some (some (.vec a))) (ha : s.heap[a]? = some (some (.list vs))) :
    StateT.run (ExceptT.run (native env "Vec.push" [.ref ⟨b, []⟩, x])) s =
      (.ok .unit, storeCell s a (.list (vs ++ [x]))) := by
  unfold native
  simp only [run_bind, List.getD_cons_zero, List.getD_cons_succ, run_derefVal_vec s b a hb,
    run_load s a _ ha, run_store_cell s a _ _ ha]
  rfl

theorem run_native_len (env : Env) (s : State) (b a : Addr) (vs : List Val)
    (hb : s.heap[b]? = some (some (.vec a))) (ha : s.heap[a]? = some (some (.list vs))) :
    ∃ n : Int, StateT.run (ExceptT.run (native env "Vec.len" [.ref ⟨b, []⟩])) s = (.ok (.int n), s) := by
  refine ⟨(vs.length - 0 : Nat), ?_⟩
  unfold native elemsOf
  simp only [run_bind, List.getD_cons_zero, run_derefVal_vec s b a hb, run_load s a _ ha]
  rfl

end Weft.Safety
