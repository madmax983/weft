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
    (hk : s'.kept = s.kept) (hcp : s'.capture = s.capture) (hsz : s'.heap.size = s.heap.size)
    (hcell : ∀ a, IsCell s a → s'.heap[a]? = s.heap[a]?)
    (htree : ∀ a, IsCell s a → ∀ w, s.heap[a]? = some (some w) →
      treeBufs s'.heap treeDepth w = treeBufs s.heap treeDepth w)
    (hflat : ∀ a b, IsCell s a → b ∈ bufsAt s.heap a → ∀ {t : Option VTy} xs,
      s'.heap[b]? = some (some (.list t xs)) → ∀ x ∈ xs, ElemOk t x)
    (hlz : LinsUp s s' := by lins_le) (hcz : s.conts.size ≤ s'.conts.size := by own_cz) :
    OwnInv s' ∧ ∀ a, IsCell s a → bufsAt s'.heap a = bufsAt s.heap a := by
  have hB : ∀ a, IsCell s a → bufsAt s'.heap a = bufsAt s.heap a := by
    intro a ha
    unfold bufsAt
    rw [hcell a ha]
    split
    · rename_i w hw; rw [htree a ha w hw]
    · rfl
  refine ⟨⟨fun a ha w hw => ?_, fun a ha => ?_, fun a a' ha ha' ne b hb hb' => ?_,
    fun a b ha hb => ?_, fun a ha => by rw [hcp]; exact h.capC a ((hc a).mp ha),
    fun a b ha hb => by
      rw [hB a ((hc a).mp ha)] at hb; rw [hcp]; exact h.capB a b ((hc a).mp ha) hb,
    by rw [hcp, hsz]; exact h.csz, fun a n ha hn => ?_, fun a n ha hn => ?_,
    fun a b n ha hb hna hnb => ?_,
    fun a b ha hb => hflat a b ((hc a).mp ha) (by rw [hB a ((hc a).mp ha)] at hb; exact hb),
    fun a k ha hv => by
      rw [hcell a ((hc a).mp ha)] at hv
      exact Nat.lt_of_lt_of_le (h.kont a k ((hc a).mp ha) hv) hcz⟩, hB⟩
  rotate_left 4
  · rw [cellId_congr (hcell a ((hc a).mp ha))] at hn
    exact Nat.lt_of_lt_of_le (h.lid a n ((hc a).mp ha) hn) hlz.size
  · rw [cellId_congr (hcell a ((hc a).mp ha))] at hn
    obtain ⟨st, e⟩ := h.lflag a n ((hc a).mp ha) hn
    exact hlz.flag e
  · rw [cellId_congr (hcell a ((hc a).mp ha))] at hna
    rw [cellId_congr (hcell b ((hc b).mp hb))] at hnb
    exact h.luniq a b n ((hc a).mp ha) ((hc b).mp hb) hna hnb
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
theorem bufs_vec {s : State} {b a : Addr} {t : Option VTy} {vs : List Val} (h : OwnInv s) (hb : IsCell s b)
    (hv : s.heap[b]? = some (some (.vec a t))) (ha : s.heap[a]? = some (some (.list t vs))) :
    ∃ L, treeBufsL s.heap (2 * flatDepth + 1) vs = some L ∧ bufsAt s.heap b = a :: L := by
  rcases h.treeC b hb _ hv with ⟨bs, hbs⟩ | ⟨tk, htk⟩
  rotate_left
  · cases htk
  have e : treeBufs s.heap treeDepth (.vec a t) = (treeBufsL s.heap (2 * flatDepth + 1) vs).map (a :: ·) := by
    simp only [treeDepth, treeBufs, bufOf_eq.mpr ha]
  rw [e] at hbs
  cases hL : treeBufsL s.heap (2 * flatDepth + 1) vs with
  | none => rw [hL] at hbs; cases hbs
  | some L =>
    rw [hL] at hbs
    simp only [Option.map_some, Option.some.injEq] at hbs
    exact ⟨L, rfl, by rw [bufsAt_some hv (by rw [e, hL]; rfl)]⟩

/-- The `Vec` in cell `b` owns only its buffer `a` (stage O1): its elements are flat. -/
theorem bufs_vec_flat {s : State} {b a : Addr} {t : Option VTy} {vs : List Val} (h : OwnInv s) (hb : IsCell s b)
    (hv : s.heap[b]? = some (some (.vec a t))) (ha : s.heap[a]? = some (some (.list t vs)))
    (ht : ∀ k, t = some k → k.noVec = true) :
    bufsAt s.heap b = [a] := by
  obtain ⟨L, hL, hB⟩ := bufs_vec h hb hv ha
  have hab : a ∈ bufsAt s.heap b := by rw [hB]; exact List.mem_cons_self ..
  rw [flatL_tree s.heap (by omega) vs (h.flat b a hb hab vs ha ht)] at hL
  cases hL
  exact hB

/-- The store of a list `ys` of elements of the tag to a buffer `a` of cell `b`, where the value of
`b` has its parts to `flatDepth` (`OwnD`: a `Vec`, or a value of an owning shape with
`Vec` parts, stage O5) and `x` has no linear id, keeps the invariant and the buffers of each
cell. -/
theorem own_bufSet {s : State} {b a : Addr} {w : Val} {t : Option VTy} {vs ys : List Val} (h : OwnInv s)
    (hb : IsCell s b) (hw : s.heap[b]? = some (some w)) (hd : OwnD flatDepth w)
    (hab : a ∈ bufsAt s.heap b) (ha : s.heap[a]? = some (some (.list t vs))) (hfl : ∀ z ∈ ys, ElemOk t z)
    (hT : TagsFlat s.heap (bufsAt s.heap b)) :
    OwnInv (storeCell s a (.list t (ys))) ∧
      ∀ c, IsCell s c → bufsAt (storeCell s a (.list t (ys))).heap c = bufsAt s.heap c := by
  obtain ⟨hna, hasz, -⟩ := h.out b a hb hab
  have hS : ∀ y, y ≠ a → (storeCell s a (.list t (ys))).heap[y]? = s.heap[y]? := by
    intro y hy; rw [storeCell_heap]; simp [Ne.symm hy]
  have hsa : (storeCell s a (.list t (ys))).heap[a]? = some (some (.list t (ys))) := by
    rw [storeCell_heap]; simp [hasz]
  refine own_same_trees h (fun _ => Iff.rfl) rfl rfl (by simp [storeCell])
    (fun c hc => hS c fun e => hna (e ▸ hc)) (fun c hc w' hw' => ?_) ?_
  rotate_left
  · intro c y hc hy _ xs hxs z hz
    by_cases ey : y = a
    · subst ey
      rw [hsa] at hxs
      simp only [Option.some.injEq, Val.list.injEq] at hxs
      obtain ⟨rfl, rfl⟩ := hxs; exact hfl z hz
    · rw [hS y ey] at hxs; exact h.nolin c y hc hy xs hxs z hz
  rcases h.treeC c hc w' hw' with ⟨bs, hbs⟩ | ⟨tk, htk⟩
  rotate_left
  · subst htk; simp [treeBufs, treeDepth]
  rw [hbs]
  have hB0 := bufsAt_some hw' hbs
  by_cases ec : c = b
  · subst ec
    rw [hw] at hw'; cases hw'
    refine ownD_tree_swap _ _ treeDepth flatDepth treeDepth w bs hd hbs
      (fun y hy _ xs hxs z hz => h.flat c y hc (hB0 ▸ hy) xs hxs (hT y (hB0 ▸ hy) xs hxs) z hz)
      (by simp only [treeDepth]; omega) fun y _ => ?_
    by_cases ey : y = a
    · subst ey; exact .inr ⟨t, vs, _, ha, hsa, fun z hz => noLinD_data _ _ ((hfl z hz).noLin (hT _ hab vs ha))⟩
    · exact .inl (hS y ey)
  · refine treeBufs_congr _ _ _ _ _ hbs fun y hy => hS y fun e => ?_
    subst e
    exact h.disj b c hb hc (Ne.symm ec) y hab (hB0 ▸ hy)

/-- The store of the list `vs ++ [x]` to a buffer `a` of cell `b` (`own_bufSet`). -/
theorem own_bufStore {s : State} {b a : Addr} {w : Val} {t : Option VTy} {vs : List Val} {x : Val} (h : OwnInv s)
    (hb : IsCell s b) (hw : s.heap[b]? = some (some w)) (hd : OwnD flatDepth w)
    (hab : a ∈ bufsAt s.heap b) (ha : s.heap[a]? = some (some (.list t vs))) (hfx : ElemOk t x)
    (hT : TagsFlat s.heap (bufsAt s.heap b)) :
    OwnInv (storeCell s a (.list t (vs ++ [x]))) ∧
      ∀ c, IsCell s c → bufsAt (storeCell s a (.list t (vs ++ [x]))).heap c = bufsAt s.heap c :=
  own_bufSet h hb hw hd hab ha (hT := hT) fun z hz => by
    rcases List.mem_append.mp hz with hz | hz
    · exact h.nolin b a hb hab vs ha z hz
    · simp only [List.mem_singleton] at hz; subst hz; exact hfx

/-- The store of a list `ys` of elements of the tag to a buffer of a cell (`own_bufSet`) keeps the frame
invariant. -/
theorem inv_bufSet {tys : Tys} {bd : Body} {s : State} {f : Frame} {c i : Cells}
    {b a : Addr} {w : Val} {t : Option VTy} {vs ys : List Val} (h : FrameInv tys bd s f c i)
    (hb : IsCell s b) (hw : s.heap[b]? = some (some w)) (hd : OwnD flatDepth w)
    (hab : a ∈ bufsAt s.heap b) (ha : s.heap[a]? = some (some (.list t vs))) (hfl : ∀ z ∈ ys, ElemOk t z)
    (hT : TagsFlat s.heap (bufsAt s.heap b)) (hef : erefFree tys bd i = true) :
    FrameInv tys bd (storeCell s a (.list t (ys))) f c i := by
  obtain ⟨hna, -, -⟩ := h.own.out b a hb hab
  have hS : ∀ y, IsCell s y → (storeCell s a (.list t (ys))).heap[y]? = s.heap[y]? := by
    intro y hy
    have : a ≠ y := fun e => hna (e ▸ hy)
    rw [storeCell_heap]; simp [this]
  refine inv_keep h (topIs_storeCell s f a _ h.top)
    (fun l c' hc' => ⟨keeps_of_eq (hS c' (isCell_top h.top hc')), rfl⟩)
    (by simpa [storeCell] using h.ksz) rfl
    (fun w hw l c' hc' => keeps_of_eq (hS c' (.inl ⟨w, List.mem_of_mem_tail hw, l, hc'⟩)))
    (own_bufSet h.own hb hw hd hab ha hfl hT).1 (fun y hy => by
      have : a ≠ y := fun e => by rw [← e, h.own.capB b a hb hab] at hy; cases hy
      exact ⟨keeps_of_eq (by rw [storeCell_heap]; simp [this]), hy⟩)
    (hbs := fun he => absurd he (erefFree_none hef)) (hot := fun he => absurd he (erefFree_none hef))

/-- The store to a buffer in `O` has the footprint of `f`. -/
theorem foot_bufStore (f : Frame) (s : State) (a : Addr) (x : Val) (hO : O a) :
    Foot f O s (storeCell s a x) := by
  refine ⟨by simp [storeCell], fun y _ _ hy => ⟨keeps_of_eq ?_, rfl, rfl⟩, rfl, calm_same rfl rfl, linFoot_of_eq (by lins_eq)⟩
  have : a ≠ y := fun e => hy (e ▸ hO)
  rw [storeCell_heap]; simp [this]

/-- The store of `vs ++ [x]` to a buffer of a cell keeps the frame invariant
(`inv_bufSet`). -/
theorem inv_bufStore {tys : Tys} {bd : Body} {s : State} {f : Frame} {c i : Cells}
    {b a : Addr} {w : Val} {t : Option VTy} {vs : List Val} {x : Val} (h : FrameInv tys bd s f c i)
    (hb : IsCell s b) (hw : s.heap[b]? = some (some w)) (hd : OwnD flatDepth w)
    (hab : a ∈ bufsAt s.heap b) (ha : s.heap[a]? = some (some (.list t vs))) (hfx : ElemOk t x)
    (hT : TagsFlat s.heap (bufsAt s.heap b)) (hef : erefFree tys bd i = true) :
    FrameInv tys bd (storeCell s a (.list t (vs ++ [x]))) f c i :=
  inv_bufSet h hb hw hd hab ha (fun z hz => by
    rcases List.mem_append.mp hz with hz | hz
    · exact h.own.nolin b a hb hab vs ha z hz
    · simp only [List.mem_singleton] at hz; subst hz; exact hfx) hT hef

/-- A call of a native function of the standard library with no body (not `Vec.new`):
the native runs, then the frame waits for its result, which comes back at once. -/
theorem run_callFn_native (env : Env) (fn : FnId) (d : FnDecl) (args : List Val)
    (dest : Place) (next : Option BlockId) (s : State) (f : Frame) (ht : TopIs s f)
    (hd : env.prog.fns[fn]? = some d) (hdb : d.body = none) (hi : d.intrinsic = none)
    (hx : env.externs.find? (·.f == fn) = none)
    (hn : d.name = "Vec.push" ∨ d.name = "Vec.len" ∨ d.name = "Vec.clear" ∨
      d.name = "Vec.par_any") :
    StateT.run (ExceptT.run (callFn env fn args dest next)) s =
      StateT.run (ExceptT.run (native env d.name args dest >>= fun v =>
        await dest next >>= fun _ => deliver env v)) s := by
  unfold callFn
  simp only [run_bind, hd, hdb, run_top s f ht, hi]
  rcases hn with hn | hn | hn | hn <;> rw [hn] <;> split <;>
    all_goals (try (rename_i h; simp at h; done))
  all_goals simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, hx, run_bind]

/-- `derefVal` of a reference to a `Vec` at a path of the value of a cell. -/
theorem run_derefVal_vec (s : State) (b a : Addr) (t : Option VTy) (w : Val) (ps : List Nat)
    (hb : s.heap[b]? = some (some w)) (hg : w.get? ps = some (.vec a t)) :
    StateT.run (ExceptT.run (derefVal (.ref ⟨b, ps⟩))) s = (.ok (.vec a t), s) := by
  unfold derefVal
  rw [deepFuel_succ]
  unfold derefVal.go
  simp only [run_bind, run_load_path s b w _ ps hb hg]
  rfl

theorem run_native_push (env : Env) (dest : Place) (s : State) (b a : Addr) (t : Option VTy) (w : Val) (ps : List Nat)
    (vs : List Val) (x : Val) (hb : s.heap[b]? = some (some w)) (hg : w.get? ps = some (.vec a t))
    (ha : s.heap[a]? = some (some (.list t vs))) :
    StateT.run (ExceptT.run (native env "Vec.push" [.ref ⟨b, ps⟩, x] dest)) s =
      (.ok .unit, storeCell s a (.list t (vs ++ [x]))) := by
  unfold native
  simp only [run_bind, List.getD_cons_zero, List.getD_cons_succ, run_derefVal_vec s b a t w ps hb hg,
    run_load s a _ ha, run_store_cell s a _ _ ha]
  rfl

theorem run_native_len (env : Env) (dest : Place) (s : State) (b a : Addr) (t : Option VTy) (w : Val) (ps : List Nat)
    (vs : List Val) (hb : s.heap[b]? = some (some w)) (hg : w.get? ps = some (.vec a t))
    (ha : s.heap[a]? = some (some (.list t vs))) :
    ∃ n : Int, StateT.run (ExceptT.run (native env "Vec.len" [.ref ⟨b, ps⟩] dest)) s = (.ok (.int n), s) := by
  refine ⟨(vs.length - 0 : Nat), ?_⟩
  unfold native elemsOf
  simp only [run_bind, List.getD_cons_zero, run_derefVal_vec s b a t w ps hb hg, run_load s a _ ha]
  rfl

/-- The drops of a list of flat values keep the state. -/
theorem run_drop_flats : ∀ (vs : List Val) (s : State), (∀ x ∈ vs, Flat x) →
    StateT.run (ExceptT.run (forIn vs PUnit.unit fun x (_ : PUnit) => do
      dropVal x; pure (ForInStep.yield PUnit.unit) : M PUnit)) s = (.ok PUnit.unit, s)
  | [], s, _ => rfl
  | x :: xs, s, h => by
    simp only [List.forIn_cons, run_bind, run_dropVal_flat x s (h x (List.mem_cons_self ..))]
    exact run_drop_flats xs s fun y hy => h y (List.mem_cons_of_mem _ hy)

/-- `Vec.clear` of a `Vec` with flat elements stores an empty list in its buffer. -/
theorem run_native_clear (env : Env) (dest : Place) (s : State) (b a : Addr) (t : Option VTy) (w : Val) (ps : List Nat)
    (vs : List Val) (hb : s.heap[b]? = some (some w)) (hg : w.get? ps = some (.vec a t))
    (ha : s.heap[a]? = some (some (.list t vs))) (hfl : ∀ x ∈ vs, Flat x) :
    StateT.run (ExceptT.run (native env "Vec.clear" [.ref ⟨b, ps⟩] dest)) s =
      (.ok .unit, storeCell s a (.list t [])) := by
  unfold native elemsOf
  simp only [run_bind, List.getD_cons_zero, run_derefVal_vec s b a t w ps hb hg, run_load s a _ ha,
    run_pure]
  have hfl' : ∀ x ∈ vs, Flat x := hfl
  rw [run_store_cell s a _ _ ha]
  simp only [run_drop_flats vs _ hfl']
/-- `Vec.par_any` of a `Vec` with a first element `x` takes `x` out of its buffer (stage
PA). -/
theorem run_native_any (env : Env) (dest : Place) (s : State) (b a : Addr) (t : Option VTy)
    (w : Val) (ps : List Nat) (x : Val) (xs : List Val) (hb : s.heap[b]? = some (some w))
    (hg : w.get? ps = some (.vec a t)) (ha : s.heap[a]? = some (some (.list t (x :: xs)))) :
    StateT.run (ExceptT.run (native env "Vec.par_any" [.ref ⟨b, ps⟩] dest)) s =
      (.ok x, storeCell s a (.list t xs)) := by
  unfold native elemsOf
  simp only [run_bind, List.getD_cons_zero, run_derefVal_vec s b a t w ps hb hg, run_load s a _ ha,
    run_pure]
  rw [run_store_cell s a _ _ ha]

/-- `Vec.par_any` of an empty `Vec` is a fault, not UB (stage PA). -/
theorem run_native_any_nil (env : Env) (dest : Place) (s : State) (b a : Addr) (t : Option VTy)
    (w : Val) (ps : List Nat) (hb : s.heap[b]? = some (some w))
    (hg : w.get? ps = some (.vec a t)) (ha : s.heap[a]? = some (some (.list t []))) :
    ∃ m, StateT.run (ExceptT.run (native env "Vec.par_any" [.ref ⟨b, ps⟩] dest)) s =
      (.error (.fault m), s) := by
  refine ⟨"internal: a `reduce` has no value", ?_⟩
  unfold native elemsOf
  simp only [run_bind, List.getD_cons_zero, run_derefVal_vec s b a t w ps hb hg, run_load s a _ ha,
    run_pure]
  rfl

/-- The end of a step of a frame at a terminator with a destination local `l` and a
next block `n` (a call of a native function, a `join`): the frame waits for the value `v`
of the kind of the local, the value goes to the cell of the local, and the frame goes on
at block `n`. Only the cell of the destination changes. -/
theorem dest_tail (env : Env) (tys : Tys) (bd : Body) (ca ia : CellAnn) (s : State)
    (f : Frame) (fs : List SFrame) (hfrag : Frag tys bd ca ia)
    (hb : env.prog.bodies[f.body]? = some bd) (hr : NoRegion env f.body) (htys : env.tys = tys)
    (blk : Block) (c0 i0 : Cells) (hblk : bd.blocks[f.block]? = some blk)
    (hc0 : ca[f.block]? = some (some c0)) (hi0 : ia[f.block]? = some (some i0))
    (hcl : blk.cleanup = false) (l : LocalId) (n : BlockId)
    (hug : UsesOnly blk.term.kind.useOps) (hmu : CellOp.use l ∈ blk.term.kind.useOps)
    (henv : isEnvL bd l = false) (hn : n ∈ blk.term.kind.normalSuccs)
    (hed : blk.term.kind.edgeOps n = Place.writeOps ⟨l, #[]⟩)
    (hfr : s.frames = .code f :: fs) (hch : f.chain = false) (hup : upvarL bd l = false)
    (hinv : FrameInv tys bd s f (c0.run (stmtsOps bd blk blk.stmts.size))
      ((i0.run (stmtsInit blk blk.stmts.size)).run (blk.term.kind.initOps bd.ret)))
    (k : VTy) (hkl : kindOf tys bd l = some k) (v : Val) (hv : ValOk k v) :
    Safe (await ⟨l, #[]⟩ (some n) >>= fun _ => deliver env v) s fun _ s' =>
      (∃ g, At env tys bd ca ia s' g ∧ g.cells = f.cells ∧ g.body = f.body ∧
        g.chain = f.chain ∧ Moved bd f g) ∧ FootP f O s s' := by
  have hlt : f.block < bd.blocks.size := lt_of_getElem? hblk
  have hbe : bd.blocks[f.block] = blk := by
    rw [Array.getElem?_eq_getElem hlt] at hblk; exact Option.some.inj hblk
  -- The cell of the destination.
  obtain ⟨-, hops, -, -⟩ := (hbe ▸ hfrag.cells.2.2 f.block hlt) c0 hc0
  rw [blockOpsE, opsOk_append, run_envOps, ← stmtsOps_all] at hops
  have hcl' : (c0.run (stmtsOps bd blk blk.stmts.size)).has l = true := by
    simp only [Bool.and_eq_true] at hops
    refine opsOk_uses bd _ _ (fun op ho => hug op (List.mem_filter.mp ho).1) hops.2 l
      (mem_envOps hmu henv)
  obtain ⟨b, hbc⟩ := hinv.cell l hcl'
  have hsz : l < ((i0.run (stmtsInit blk blk.stmts.size)).run (blk.term.kind.initOps bd.ret)).size := by
    rw [← hinv.fsz]; exact lt_of_getElem? hbc
  -- The frame waits.
  let g1 : Frame := { f with pending := some ⟨⟨l, #[]⟩, some n⟩ }
  let W := withTop s g1
  have hfrW : W.frames = .code g1 :: fs := by
    show (withTop s g1).frames = _
    simp only [withTop, hfr]
  have hinvW : FrameInv tys bd W g1 (c0.run (stmtsOps bd blk blk.stmts.size))
      ((i0.run (stmtsInit blk blk.stmts.size)).run (blk.term.kind.initOps bd.ret)) :=
    inv_move hinv ⟨fs, hfrW⟩ rfl rfl rfl (heap_withTop _ _) (kept_withTop _ _)
      (capture_withTop _ _) (by rw [hfrW]; show fs = s.frames.tail; rw [hfr]; rfl)
      (lins_withTop _ _)
  obtain ⟨-, old, ho, hcv⟩ := hinvW.live l b hbc
  have hold : Flat old := hcv.flat (vecOf_of_kind hkl) (ownOf_of_kind hkl) (fnOf_of_kind hkl) (tskOf_of_kind hkl)
  have hBW : bufsAt W.heap b = [] := by
    simp only [bufsAt, ho, flat_tree _ hold, Option.getD_some]
  have hdrop : dropBufs W.heap W b = W := by simp [dropBufs, dropAt_nil hBW]
  have hst := store_inv hinvW l b hbc k hkl v hv hsz
  have e : StateT.run (ExceptT.run (await ⟨l, #[]⟩ (some n) >>= fun _ => deliver env v)) s =
      StateT.run (ExceptT.run (deliver env v)) W := by
    unfold await
    simp only [run_bind, run_top s f ⟨fs, hfr⟩]
    rw [run_setTop s f g1 ⟨fs, hfr⟩]
  have hd2 := deliver_dropN env W g1 fs v l b old n hfrW hch rfl
    (plain_of_inv hinvW hbc) ho hinvW.own hr hold.notTask
  rw [hdrop] at hd2
  suffices hW : Safe (deliver env v) W fun _ s' =>
      (∃ g, At env tys bd ca ia s' g ∧ g.cells = f.cells ∧ g.body = f.body ∧
        g.chain = f.chain ∧ Moved bd f g) ∧ FootP f O s s' by
    unfold Safe at hW ⊢; rw [e]; exact hW
  refine safe_mono _ _ _ _ hd2 ?_
  rintro _ s' ⟨htop, hheap, hkept, hcapt, htl, hli, hcm, -⟩
  have h3 := inv_move (s' := s')
    (g := { g1 with pending := none, chain := false, block := n, stmt := 0 })
    hst htop rfl rfl rfl hheap (by rw [hkept]; rfl) (by rw [hcapt]; rfl)
    (by rw [htl]; show fs = W.frames.tail; rw [hfrW]; rfl) (by rw [hli]; rfl)
  obtain ⟨-, -, -, hsucc⟩ := (hbe ▸ hfrag.cells.2.2 f.block hlt) c0 hc0
  have hns : n ∈ blk.term.kind.succs := List.mem_append_left _ hn
  obtain ⟨t, ht, hsub⟩ := hsucc n hns
  obtain ⟨-, -, hisucc⟩ := (hbe ▸ hfrag.init.2.2 f.block hlt) i0 hi0
  obtain ⟨t', ht', -, hsub'⟩ := hisucc n hns
  have hnl : n < bd.blocks.size := hfrag.cells.1 ▸ lt_of_getElem? ht
  have hncl : bd.blocks[n].cleanup = false := by
    obtain ⟨b', hb', hc'⟩ := (hfrag.blocks f.block blk c0 i0 hblk hc0 hi0 hcl).2.2.1 n hn
    rw [Array.getElem?_eq_getElem hnl] at hb'; cases hb'; exact hc'
  rw [Body.blockOps, run_append, run_usesOnly _ _ hug, ← stmtsOps_all] at hsub
  rw [Body.initBlockOps, run_append, ← stmtsInit_all, hed] at hsub'
  simp only [Place.writeOps, Array.isEmpty_empty, ↓reduceIte] at hsub'
  have htc := hfrag.tedges f.block blk c0 hblk hc0 n hns t ht
  rw [Body.blockOps, run_append, run_usesOnly _ _ hug, ← stmtsOps_all] at htc
  have h4 := inv_sub h3 hsub hsub' (hfrag.closed n t' ht') htc
  refine ⟨⟨{ g1 with pending := none, chain := false, block := n, stmt := 0 },
    ⟨hb, hr, ⟨bd.blocks[n], t, t', Array.getElem?_eq_getElem hnl, ht, ht', hncl, Nat.zero_le _,
      by simp only [stmtsOps, stmtsInit, List.take_zero, List.flatMap_nil]; exact h4⟩, htys,
      noGuard_start rfl⟩,
    rfl, rfl, by simp [hch],
    ⟨rfl, rfl, rfl, Or.inr ⟨blk, hblk, hns, rfl⟩, rfl⟩⟩, ?_⟩
  -- The footprint: only the cell of `l` changes.
  have hSz : s'.heap.size = s.heap.size := by
    rw [hheap]; simp only [storeCell, Array.size_set!]; exact congrArg Array.size (heap_withTop _ _)
  refine ⟨by rw [hSz]; exact Nat.le_refl _, fun x hx hnf _ => ⟨keeps_of_eq ?_, ?_⟩,
    by rw [htl, hfr]; rfl, hcm.trans (calm_withTop s g1),
    linFoot_of_eq (by rw [hli]; exact lins_withTop _ _)⟩
  · have hxb : x ≠ b := fun e' => hnf l (hinv.notLent hup) (e' ▸ hbc)
    rw [hheap, storeCell_heap]
    simp only [Ne.symm hxb, false_and, ↓reduceIte]
    exact congrArg (·[x]?) (heap_withTop _ _)
  · exact ⟨by rw [hkept]; exact congrArg (·.getD x false) (kept_withTop _ _),
      by rw [hcapt]; exact congrArg (·.getD x false) (capture_withTop' _ _)⟩

/-- The end of a step of a frame at a call of a native function (`dest_tail`). -/
theorem native_tail (env : Env) (tys : Tys) (bd : Body) (ca ia : CellAnn) (s : State)
    (f : Frame) (fs : List SFrame) (hfrag : Frag tys bd ca ia)
    (hb : env.prog.bodies[f.body]? = some bd) (hr : NoRegion env f.body) (htys : env.tys = tys)
    (blk : Block) (c0 i0 : Cells) (hblk : bd.blocks[f.block]? = some blk)
    (hc0 : ca[f.block]? = some (some c0)) (hi0 : ia[f.block]? = some (some i0))
    (hcl : blk.cleanup = false) (fn : FnId) (ty : Array TyId) (args : Array Operand)
    (l : LocalId) (caps : CapArgs) (n : BlockId) (u : Option BlockId)
    (hk : blk.term.kind = .Call (.Fn fn ty) args ⟨l, #[]⟩ caps (some n) u)
    (hfr : s.frames = .code f :: fs) (hch : f.chain = false)
    (hinv : FrameInv tys bd s f (c0.run (stmtsOps bd blk blk.stmts.size))
      ((i0.run (stmtsInit blk blk.stmts.size)).run (operandsInit args)))
    (k : VTy) (hkl : kindOf tys bd l = some k) (v : Val) (hv : ValOk k v) :
    Safe (await ⟨l, #[]⟩ (some n) >>= fun _ => deliver env v) s fun _ s' =>
      (∃ g, At env tys bd ca ia s' g ∧ g.cells = f.cells ∧ g.body = f.body ∧
        g.chain = f.chain ∧ Moved bd f g) ∧ FootP f O s s' :=
  dest_tail env tys bd ca ia s f fs hfrag hb hr htys blk c0 i0 hblk hc0 hi0 hcl l n
    (by
      rw [hk]
      exact usesOnly_append (usesOnly_append (fun _ h => by cases h) (usesOnly_flatMap _))
        (usesOnly_place _))
    (by rw [hk]; simp [TermKind.useOps, Place.useOps]) (hfrag.dests _ _ hblk _ _ _ _ _ _ hk)
    (by rw [hk]; simp [TermKind.normalSuccs]) (by rw [hk]; simp [TermKind.edgeOps])
    hfr hch (hfrag.udests _ _ hblk _ (by rw [hk]; rfl))
    (by rw [hk]; simpa [TermKind.initOps] using hinv) k hkl v hv

/-- The buffer of a `Vec` whose buffers are known holds a list. -/
theorem vec_list {h : Array (Option Val)} {a : Addr} {t : Option VTy} {n : Nat}
    (hv : (treeBufs h (n + 1) (.vec a t)).isSome = true) :
    ∃ vs, h[a]? = some (some (.list t vs)) := by
  simp only [treeBufs] at hv
  split at hv
  · rename_i xs hx; exact ⟨xs, bufOf_eq.mp hx⟩
  · simp at hv

/-- The read of an operand of the fragment changes only the cell of a local of a value
shape (a move). -/
theorem opKindM_keep {tys : Tys} {bd : Body} {s : State} {f : Frame} {c i : Cells}
    (hinv : FrameInv tys bd s f c i) (o : Operand) (k : VTy) (h : opKindM tys bd i o = some k) :
    Safe (readOperand o) s fun _ s' => ∀ y : Addr,
      (∀ l : LocalId, f.cells[l]? = some (some y) → kindOf tys bd l = none) →
        s'.heap[y]? = s.heap[y]? := by
  cases o with
  | Move p =>
    obtain ⟨l, proj⟩ := p
    simp only [opKindM] at h
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true] at hc
      obtain ⟨⟨⟨⟨hp, hi⟩, hfree⟩, hkp⟩, hup⟩ := hc
      have hp' : proj = #[] := by simpa using hp
      subst hp'
      obtain ⟨a, v, k', ha, hv, hk', -, -, -⟩ :=
        move_inv (O := fun _ => True) hinv l hi (refKindOf_of_kind h) (vecOf_of_kind h)
          (vrefOf_of_kind h) (ownOf_of_kind h) (fnOf_of_kind h) (kontOf_of_kind h) (scpOf_of_kind h) (tskOf_of_kind h) (itrOf_of_kind h) (srefOf_of_kind h) hfree (by simpa using hkp) (by simpa using hup)
      unfold Safe
      rw [run_readOperand_move s f l a v hinv.top (plain_of_inv hinv ha) hv]
      intro y hy
      have hya : a ≠ y := fun e => by rw [hy l (e ▸ ha)] at hk'; cases hk'
      rw [heap_storeCell s a y _ (lt_of_getElem? hv)]; simp [hya]
    · cases h
  | Copy p =>
    have h' : opKind tys bd i (.Copy p) = some k := h
    exact safe_mono _ s _ _ (opKind_safe hinv _ k h') fun _ _ ⟨hs, _⟩ => by subst hs; exact fun _ _ => rfl
  | Const cst =>
    have h' : opKind tys bd i (.Const cst) = some k := h
    exact safe_mono _ s _ _ (opKind_safe hinv _ k h') fun _ _ ⟨hs, _⟩ => by subst hs; exact fun _ _ => rfl

/-- The target of a receiver with a value: a cell `b` of the frame (`VRefAt`, each
target has a value) or of a frame below (`VRefBelow`, M7 part 3), whose value `w` has
its parts to `flatDepth` and a `Vec` at the path of the reference (a `Vec` local or a
`Vec` field of an owning local, stage O5). -/
theorem vref_target {tys : Tys} {bd : Body} {s : State} {f : Frame} {c i : Cells}
    {r : LocalId} {e : VTy} {ar : Addr} {v : Val} (hinv : FrameInv tys bd s f c i)
    (hre : vrefOf tys bd r = some (.vec e)) (har : f.cells[r]? = some (some ar))
    (hra : VRefAt tys bd s f i r v ∨ VRefBelow tys bd s f r v)
    (htg : ∀ x ∈ (targets tys bd).getD r [], i.has x = true) :
    ∃ (b : Addr) (ps : List Nat) (w : Val) (a : Addr), v = .ref ⟨b, ps⟩ ∧
      s.heap[b]? = some (some w) ∧ w.get? ps = some (.vec a (some e)) ∧ OwnD flatDepth w ∧
      IsCellS s b ∧ ar ≠ b ∧ (∀ l', f.cells[l']? = some (some b) → kindOf tys bd l' = none) ∧
      ∃ k0, ValOk k0 w ∧ (e.flat → k0.ownOk = true) := by
  have hget : ∀ {b : Addr} {ps : List Nat}, VecIn s b ps (.vec e) → ∃ (w : Val) (a : Addr),
      s.heap[b]? = some (some w) ∧ w.get? ps = some (.vec a (some e)) ∧
        OwnD flatDepth w ∧ ∃ k0, ValOk k0 w ∧ (e.flat → k0.ownOk = true) := by
    rintro b ps ⟨w, hw, -, k0, hh, hwk, hp⟩
    obtain ⟨v, hg, hv⟩ := valOk_heavyPath ps k0 _ w hwk hp
    cases v <;> simp [ValOk] at hv
    subst hv
    refine ⟨w, _, hw, hg, ?_, k0, hwk, ?_⟩
    · rcases hh with ⟨e0, rfl, -⟩ | ⟨e0, rfl, -⟩ | ⟨-, hd, ho, -⟩
      · cases w <;> simp [ValOk] at hwk
        simp [OwnD, flatDepth]
      · cases w <;> simp [ValOk] at hwk
        simp [OwnD, flatDepth]
      · exact ownD_mono _ _ w (ownD_of_valOk k0 w ho hwk) hd
    · rcases hh with ⟨e0, rfl, he0, -⟩ | ⟨e0, rfl, hH⟩ | ⟨-, -, ho, -⟩
      · exact fun _ => by simp [VTy.ownOk, he0]
      · intro hf
        cases ps with
        | nil =>
          simp only [heavyPath, Option.some.injEq, VTy.vec.injEq] at hp
          subst hp
          exact absurd (hf.2.symm.trans hH.2.2) (by simp)
        | cons j ps => simp [heavyPath] at hp
      · exact fun _ => ho
  rcases hra with ⟨e', x, b, ps, hre', hxt, hxe, rfl, hxc⟩ | ⟨e', b, ps, hre', rfl, hbv, hnf, w, hw, y, hy⟩
  · rw [hre] at hre'; cases hre'
    have hxi := htg x hxt
    obtain ⟨hxb, hin⟩ := vecIn_target hinv hxe (vrefOf_heavy hre) hxi hxc
    obtain ⟨w, a, hw, hg, hd, hok⟩ := hget hin
    have hcb := isCellS_top hinv.top hxb
    refine ⟨b, ps, w, a, rfl, hw, hg, hd, hcb, fun e1 => ?_, fun l' hl' => ?_, hok⟩
    · have := hinv.distinct r x b (e1 ▸ har) hxb
      subst this; exact vecPath_none (vecOf_of_vref hre) (ownOf_of_vref hre) hxe
    · have := hinv.distinct l' x b hl' hxb
      subst this
      cases hk' : kindOf tys bd l' with
      | none => rfl
      | some k' => exact (vecPath_none (vecOf_of_kind hk') (ownOf_of_kind hk') hxe).elim
  · rw [hre] at hre'; cases hre'
    obtain ⟨u, a, hu, hg, hd, hok⟩ := hget hbv
    have hcb : IsCellS s b := .inl ⟨w, List.mem_of_mem_tail hw, y, hy⟩
    exact ⟨b, ps, u, a, rfl, hu, hg, hd, hcb, fun e1 => hnf r (e1 ▸ har),
      fun l' hl' => absurd hl' (hnf l'), hok⟩

/-- A call `Vec.push(move r, o)` whose result goes to a whole local of kind `unit`. -/
def PushOk (tys : Tys) (bd : Body) (i : Cells) (args : Array Operand) (l : LocalId) : Prop :=
  ∃ r o e, args = #[.Move ⟨r, #[]⟩, o] ∧ i.has r = true ∧ vrefOf tys bd r = some (.vec e) ∧
    e.flat ∧ freeOf (targets tys bd) i r = true ∧ opKindM tys bd (i.run [.kill r]) o = some e ∧
    kindOf tys bd l = some .unit ∧ (∀ x ∈ (targets tys bd).getD r [], i.has x = true) ∧
    keptL bd r = false ∧ upvarL bd r = false ∧ erefFree tys bd i = true

/-- A step of a frame of the fragment at a call of `Vec.push` has no UB: the element
goes to the end of the buffer of the `Vec`, and the frame goes on at the next block. -/
theorem push_step (env : Env) (tys : Tys) (bd : Body) (ca ia : CellAnn)
    (s : State) (f : Frame) (hfrag : Frag tys bd ca ia) (hat : At env tys bd ca ia s f)
    (blk : Block) (hblk : bd.blocks[f.block]? = some blk) (hend : f.stmt = blk.stmts.size)
    (fn : FnId) (ty : Array TyId) (args : Array Operand) (l : LocalId) (caps : CapArgs)
    (n : BlockId) (u : Option BlockId)
    (hk : blk.term.kind = .Call (.Fn fn ty) args ⟨l, #[]⟩ caps (some n) u)
    (d : FnDecl) (hd : env.prog.fns[fn]? = some d) (hdb : d.body = none)
    (hi : d.intrinsic = none) (hx : env.externs.find? (·.f == fn) = none)
    (hn : d.name = "Vec.push") (hch : f.chain = false)
    (hok : ∀ i0, ia[f.block]? = some (some i0) →
      PushOk tys bd (i0.run (stmtsInit blk blk.stmts.size)) args l)
    (hO : ∀ a : Addr, IsCellS s a → ∀ x ∈ bufsAt s.heap a, O x) :
    Safe (step env) s fun _ s' =>
      (∃ g, At env tys bd ca ia s' g ∧ NewCells f g s ∧ g.body = f.body ∧ g.chain = f.chain ∧ Moved bd f g) ∧
        FootP f O s s' := by
  obtain ⟨hb, hr, ⟨blk', c0, i0, hblk', hc0, hi0, hcl, -, hinv⟩, htys⟩ := hat
  rw [hblk] at hblk'; cases hblk'
  rw [hend] at hinv
  obtain ⟨fs, hfr⟩ := hinv.top
  obtain ⟨r, o, e, rfl, hir, hre, hef0, hfree, ho, hkl, htg, hkr, hur, hef⟩ := hok i0 hi0
  -- The receiver, its target and the buffer.
  obtain ⟨ar, _, har, hvr, hra0⟩ := hinv.vrefs r hir (by simp [hre])
  obtain ⟨b, ps, w, a, rfl, hbv, hga, hdw, hcb, hrb, hxk, k0, hwk0, hok0⟩ := vref_target hinv hre har hra0 htg
  have hab : a ∈ bufsAt s.heap b ∧ ∃ vs, s.heap[a]? = some (some (.list (some e) vs)) := by
    rcases hinv.own.treeC b hcb.isCell w hbv with ⟨bs, hbs⟩ | ⟨tk, htk⟩
    · rw [bufsAt_some hbv hbs]; exact get_vec_tree _ ps _ w bs a _ hbs hga
    · subst htk; cases ps <;> simp [Val.get?, Val.part?] at hga
  obtain ⟨hab, vs, hav⟩ := hab
  have hna : ¬ IsCell s a := (hinv.own.out b a hcb.isCell hab).1
  have hra : ar ≠ a := fun e1 => hna (e1 ▸ isCell_top hinv.top har)
  -- The move of the receiver.
  let s1 := storeCell s ar .moved
  obtain ⟨hinv1, hf1⟩ := kill_inv (O := O) hinv r hir ar har hfree (.inr hkr) hur
  have harz : ar < s.heap.size := addr_lt hinv har
  have h1b : s1.heap[b]? = some (some w) := by
    show (storeCell s ar .moved).heap[b]? = _
    rw [heap_storeCell s ar b _ harz]; simp [hrb, hbv]
  have h1a : s1.heap[a]? = some (some (.list (some e) vs)) := by
    show (storeCell s ar .moved).heap[a]? = _
    rw [heap_storeCell s ar a _ harz]; simp [hra, hav]
  have hak : ∀ l', f.cells[l']? = some (some a) → kindOf tys bd l' = none :=
    fun l' hl' => absurd (isCell_top hinv.top hl') hna
  -- The run of the step.
  refine (safe_congr _ _ s _ (run_step_code env s f fs bd blk hfr hb hblk)).mpr ?_
  simp only [show ¬ f.stmt < blk.stmts.size by omega, ↓reduceDIte, hk]
  show Safe ((#[.Move ⟨r, #[]⟩, o] : Array Operand).toList.mapM readOperand >>= fun vs =>
    callFn env fn vs ⟨l, #[]⟩ (some n)) s _
  simp only [List.mapM_cons, List.mapM_nil, bind_assoc, pure_bind]
  refine safe_bind _ _ s _ (fun v s' => v = .ref ⟨b, ps⟩ ∧ s' = s1) ?_ ?_
  · unfold Safe
    rw [run_readOperand_move s f r ar _ hinv.top (plain_of_inv hinv har) hvr]
    exact ⟨rfl, rfl⟩
  rintro v1 s1' ⟨rfl, hs1⟩
  rw [hs1]
  refine safe_bind _ _ s1 _ _ (safe_and _ _ _ _ (opKindM_step (O := O) hinv1 o e ho)
    (opKindM_keep hinv1 o e ho)) ?_
  rintro xv s2 ⟨⟨hxv, hinv2, hf2⟩, hkeep⟩
  have h2b : s2.heap[b]? = some (some w) := by rw [hkeep b hxk]; exact h1b
  have h2a : s2.heap[a]? = some (some (.list (some e) vs)) := by rw [hkeep a hak]; exact h1a
  have hfr2 : s2.frames = .code f :: fs := by
    obtain ⟨fs2, hfs2⟩ := hinv2.top
    have : s2.frames.tail = s.frames.tail := by rw [hf2.2.2.1, hf1.2.2.1]
    rw [hfs2] at this ⊢; rw [hfr] at this; simp only [List.tail_cons] at this; rw [this]
  have hdepth := vrefOf_depth hre hef0
  have hcb2 : IsCell s2 b := by
    rcases hcb.isCell with ⟨w, hw, y, hy⟩ | hk
    · refine .inl ⟨w, ?_, y, hy⟩
      rw [hfr2]; rw [hfr] at hw; exact hw
    · exact .inr (by rw [(hf1.2.2.2.1.conts.trans hf2.2.2.2.1.conts).park]; exact hk)
  have hab2 : a ∈ bufsAt s2.heap b := by
    rcases hinv2.own.treeC b hcb2 w h2b with ⟨bs, hbs⟩ | ⟨tk, htk⟩
    · rw [bufsAt_some h2b hbs]; exact (get_vec_tree _ ps _ w bs a _ hbs hga).1
    · subst htk; cases ps <;> simp [Val.get?, Val.part?] at hga
  have hinv3 := inv_bufStore hinv2 hcb2 h2b hdw hab2 h2a
    (ElemF.ok ⟨noLin_of_valOk' hxv hdepth.1, fun k hk => by cases hk; exact hxv⟩)
    (hinv2.own.tagsFlat hcb2 h2b hwk0 (hok0 hef0))
    (erefFree_mono hef fun x hr => has_kill_of (has_of_initOps [o] _ x (by simpa using hr)))
  have hops : operandsInit #[.Move ⟨r, #[]⟩, o] = Operand.initOps (.Move ⟨r, #[]⟩) ++ o.initOps := by
    simp [operandsInit]
  have hi3 : ((i0.run (stmtsInit blk blk.stmts.size)).run [.kill r]).run o.initOps =
      (i0.run (stmtsInit blk blk.stmts.size)).run (operandsInit #[.Move ⟨r, #[]⟩, o]) := by
    rw [hops, run_append, run_kill_use]
  rw [hi3] at hinv3
  have ht := native_tail (O := O) env tys bd ca ia _ f fs hfrag hb hr htys blk c0 i0 hblk hc0 hi0 hcl
    fn ty _ l caps n u hk (by simp only [storeCell]; exact hfr2) hch hinv3 .unit hkl .unit trivial
  have e2 : StateT.run (ExceptT.run (callFn env fn [.ref ⟨b, ps⟩, xv] ⟨l, #[]⟩ (some n))) s2 =
      StateT.run (ExceptT.run (await ⟨l, #[]⟩ (some n) >>= fun _ => deliver env .unit))
        (storeCell s2 a (.list (some e) (vs ++ [xv]))) := by
    rw [run_callFn_native env fn d _ _ _ s2 f ⟨fs, hfr2⟩ hd hdb hi hx (.inl hn), hn, run_bind,
      run_native_push env _ s2 b a _ w ps vs xv h2b hga h2a]
  have ht' := safe_mono _ _ _ (fun _ s' =>
      (∃ g, At env tys bd ca ia s' g ∧ NewCells f g s ∧ g.body = f.body ∧ g.chain = f.chain ∧ Moved bd f g) ∧
        FootP f O s s') ht fun _ s' ⟨⟨g, hg, hgc, hgb, hgch⟩, hf4⟩ =>
      ⟨⟨g, hg, fun l' a' h => Or.inl ⟨l', by rw [← hgc]; exact h, fun hm => hgch.2.2.2.2.2 ▸ hm⟩,
        hgb, hgch⟩,
        footP_trans hf1 (footP_trans hf2 (footP_trans
          (foot_bufStore f s2 a _ (hO b hcb a hab)) hf4))⟩
  unfold Safe at ht' ⊢
  rw [e2]; exact ht'

/-- A call `Vec.len(move r)` whose result goes to a whole local of kind `int`. -/
def LenOk (tys : Tys) (bd : Body) (i : Cells) (args : Array Operand) (l : LocalId) : Prop :=
  ∃ r e, args = #[.Move ⟨r, #[]⟩] ∧ i.has r = true ∧ vrefOf tys bd r = some (.vec e) ∧
    freeOf (targets tys bd) i r = true ∧ kindOf tys bd l = some .int ∧
    (∀ x ∈ (targets tys bd).getD r [], i.has x = true) ∧ keptL bd r = false ∧
    upvarL bd r = false

/-- A step of a frame of the fragment at a call of `Vec.len` has no UB: the length of
the `Vec` goes to the destination, and the frame goes on at the next block. -/
theorem len_step (env : Env) (tys : Tys) (bd : Body) (ca ia : CellAnn)
    (s : State) (f : Frame) (hfrag : Frag tys bd ca ia) (hat : At env tys bd ca ia s f)
    (blk : Block) (hblk : bd.blocks[f.block]? = some blk) (hend : f.stmt = blk.stmts.size)
    (fn : FnId) (ty : Array TyId) (args : Array Operand) (l : LocalId) (caps : CapArgs)
    (n : BlockId) (u : Option BlockId)
    (hk : blk.term.kind = .Call (.Fn fn ty) args ⟨l, #[]⟩ caps (some n) u)
    (d : FnDecl) (hd : env.prog.fns[fn]? = some d) (hdb : d.body = none)
    (hi : d.intrinsic = none) (hx : env.externs.find? (·.f == fn) = none)
    (hn : d.name = "Vec.len") (hch : f.chain = false)
    (hok : ∀ i0, ia[f.block]? = some (some i0) →
      LenOk tys bd (i0.run (stmtsInit blk blk.stmts.size)) args l) :
    Safe (step env) s fun _ s' =>
      (∃ g, At env tys bd ca ia s' g ∧ NewCells f g s ∧ g.body = f.body ∧ g.chain = f.chain ∧ Moved bd f g) ∧
        FootP f O s s' := by
  obtain ⟨hb, hr, ⟨blk', c0, i0, hblk', hc0, hi0, hcl, -, hinv⟩, htys⟩ := hat
  rw [hblk] at hblk'; cases hblk'
  rw [hend] at hinv
  obtain ⟨fs, hfr⟩ := hinv.top
  obtain ⟨r, e, rfl, hir, hre, hfree, hkl, htg, hkr, hur⟩ := hok i0 hi0
  -- The receiver, its target and the buffer.
  obtain ⟨ar, _, har, hvr, hra0⟩ := hinv.vrefs r hir (by simp [hre])
  obtain ⟨b, ps, w, a, rfl, hbv, hga, hdw, hcb, hrb, hxk, k0, hwk0, hok0⟩ := vref_target hinv hre har hra0 htg
  have hab : a ∈ bufsAt s.heap b ∧ ∃ vs, s.heap[a]? = some (some (.list (some e) vs)) := by
    rcases hinv.own.treeC b hcb.isCell w hbv with ⟨bs, hbs⟩ | ⟨tk, htk⟩
    · rw [bufsAt_some hbv hbs]; exact get_vec_tree _ ps _ w bs a _ hbs hga
    · subst htk; cases ps <;> simp [Val.get?, Val.part?] at hga
  obtain ⟨hab, vs, hav⟩ := hab
  have hna : ¬ IsCell s a := (hinv.own.out b a hcb.isCell hab).1
  have hra : ar ≠ a := fun e1 => hna (e1 ▸ isCell_top hinv.top har)
  -- The move of the receiver.
  let s1 := storeCell s ar .moved
  obtain ⟨hinv1, hf1⟩ := kill_inv (O := O) hinv r hir ar har hfree (.inr hkr) hur
  have harz : ar < s.heap.size := addr_lt hinv har
  have h1b : s1.heap[b]? = some (some w) := by
    show (storeCell s ar .moved).heap[b]? = _
    rw [heap_storeCell s ar b _ harz]; simp [hrb, hbv]
  have h1a : s1.heap[a]? = some (some (.list (some e) vs)) := by
    show (storeCell s ar .moved).heap[a]? = _
    rw [heap_storeCell s ar a _ harz]; simp [hra, hav]
  -- The run of the step.
  refine (safe_congr _ _ s _ (run_step_code env s f fs bd blk hfr hb hblk)).mpr ?_
  simp only [show ¬ f.stmt < blk.stmts.size by omega, ↓reduceDIte, hk]
  show Safe ((#[.Move ⟨r, #[]⟩] : Array Operand).toList.mapM readOperand >>= fun vs =>
    callFn env fn vs ⟨l, #[]⟩ (some n)) s _
  simp only [List.mapM_cons, List.mapM_nil, bind_assoc, pure_bind]
  refine safe_bind _ _ s _ (fun v s' => v = .ref ⟨b, ps⟩ ∧ s' = s1) ?_ ?_
  · unfold Safe
    rw [run_readOperand_move s f r ar _ hinv.top (plain_of_inv hinv har) hvr]
    exact ⟨rfl, rfl⟩
  rintro v1 s1' ⟨rfl, hs1⟩
  rw [hs1]
  have hfr1 : s1.frames = .code f :: fs := by simp only [s1, storeCell]; exact hfr
  have hops : operandsInit #[.Move ⟨r, #[]⟩] = Operand.initOps (.Move ⟨r, #[]⟩) := by
    simp [operandsInit]
  have hi1 : (i0.run (stmtsInit blk blk.stmts.size)).run [.kill r] =
      (i0.run (stmtsInit blk blk.stmts.size)).run (operandsInit #[.Move ⟨r, #[]⟩]) := by
    rw [hops, run_kill_use]
  rw [hi1] at hinv1
  obtain ⟨m, hm⟩ := run_native_len env ⟨l, #[]⟩ s1 b a _ w ps vs h1b hga h1a
  have ht := native_tail (O := O) env tys bd ca ia _ f fs hfrag hb hr htys blk c0 i0 hblk hc0 hi0 hcl
    fn ty _ l caps n u hk hfr1 hch hinv1 .int hkl (.int m) trivial
  have e2 : StateT.run (ExceptT.run (callFn env fn [.ref ⟨b, ps⟩] ⟨l, #[]⟩ (some n))) s1 =
      StateT.run (ExceptT.run (await ⟨l, #[]⟩ (some n) >>= fun _ => deliver env (.int m))) s1 := by
    rw [run_callFn_native env fn d _ _ _ s1 f ⟨fs, hfr1⟩ hd hdb hi hx (.inr (.inl hn)), hn, run_bind, hm]
  have ht' := safe_mono _ _ _ (fun _ s' =>
      (∃ g, At env tys bd ca ia s' g ∧ NewCells f g s ∧ g.body = f.body ∧ g.chain = f.chain ∧ Moved bd f g) ∧
        FootP f O s s') ht fun _ s' ⟨⟨g, hg, hgc, hgb, hgch⟩, hf4⟩ =>
      ⟨⟨g, hg, fun l' a' h => Or.inl ⟨l', by rw [← hgc]; exact h, fun hm => hgch.2.2.2.2.2 ▸ hm⟩,
        hgb, hgch⟩,
        footP_trans hf1 hf4⟩
  unfold Safe at ht' ⊢
  rw [e2]; exact ht'

/-- A call `Vec.clear(move r)` whose result goes to a whole local of kind `unit` (stage E3). -/
def ClearOk (tys : Tys) (bd : Body) (i : Cells) (args : Array Operand) (l : LocalId) : Prop :=
  ∃ r e, args = #[.Move ⟨r, #[]⟩] ∧ i.has r = true ∧ vrefOf tys bd r = some (.vec e) ∧
    e.flat ∧ freeOf (targets tys bd) i r = true ∧ kindOf tys bd l = some .unit ∧
    (∀ x ∈ (targets tys bd).getD r [], i.has x = true) ∧ keptL bd r = false ∧
    upvarL bd r = false ∧ erefFree tys bd i = true

/-- A step of a frame of the fragment at a call of `Vec.clear` has no UB: the buffer of
the `Vec` gets an empty list (its elements are flat, so their drops do nothing), and the
frame goes on at the next block. -/
theorem clear_step (env : Env) (tys : Tys) (bd : Body) (ca ia : CellAnn)
    (s : State) (f : Frame) (hfrag : Frag tys bd ca ia) (hat : At env tys bd ca ia s f)
    (blk : Block) (hblk : bd.blocks[f.block]? = some blk) (hend : f.stmt = blk.stmts.size)
    (fn : FnId) (ty : Array TyId) (args : Array Operand) (l : LocalId) (caps : CapArgs)
    (n : BlockId) (u : Option BlockId)
    (hk : blk.term.kind = .Call (.Fn fn ty) args ⟨l, #[]⟩ caps (some n) u)
    (d : FnDecl) (hd : env.prog.fns[fn]? = some d) (hdb : d.body = none)
    (hi : d.intrinsic = none) (hx : env.externs.find? (·.f == fn) = none)
    (hn : d.name = "Vec.clear") (hch : f.chain = false)
    (hok : ∀ i0, ia[f.block]? = some (some i0) →
      ClearOk tys bd (i0.run (stmtsInit blk blk.stmts.size)) args l)
    (hO : ∀ a : Addr, IsCellS s a → ∀ x ∈ bufsAt s.heap a, O x) :
    Safe (step env) s fun _ s' =>
      (∃ g, At env tys bd ca ia s' g ∧ NewCells f g s ∧ g.body = f.body ∧ g.chain = f.chain ∧ Moved bd f g) ∧
        FootP f O s s' := by
  obtain ⟨hb, hr, ⟨blk', c0, i0, hblk', hc0, hi0, hcl, -, hinv⟩, htys⟩ := hat
  rw [hblk] at hblk'; cases hblk'
  rw [hend] at hinv
  obtain ⟨fs, hfr⟩ := hinv.top
  obtain ⟨r, e, rfl, hir, hre, hef0, hfree, hkl, htg, hkr, hur, hef⟩ := hok i0 hi0
  -- The receiver, its target and the buffer.
  obtain ⟨ar, _, har, hvr, hra0⟩ := hinv.vrefs r hir (by simp [hre])
  obtain ⟨b, ps, w, a, rfl, hbv, hga, hdw, hcb, hrb, hxk, k0, hwk0, hok0⟩ := vref_target hinv hre har hra0 htg
  have hab : a ∈ bufsAt s.heap b ∧ ∃ vs, s.heap[a]? = some (some (.list (some e) vs)) := by
    rcases hinv.own.treeC b hcb.isCell w hbv with ⟨bs, hbs⟩ | ⟨tk, htk⟩
    · rw [bufsAt_some hbv hbs]; exact get_vec_tree _ ps _ w bs a _ hbs hga
    · subst htk; cases ps <;> simp [Val.get?, Val.part?] at hga
  obtain ⟨hab, vs, hav⟩ := hab
  have hna : ¬ IsCell s a := (hinv.own.out b a hcb.isCell hab).1
  have hra : ar ≠ a := fun e1 => hna (e1 ▸ isCell_top hinv.top har)
  -- The move of the receiver.
  let s1 := storeCell s ar .moved
  obtain ⟨hinv1, hf1⟩ := kill_inv (O := O) hinv r hir ar har hfree (.inr hkr) hur
  have harz : ar < s.heap.size := addr_lt hinv har
  have h1b : s1.heap[b]? = some (some w) := by
    show (storeCell s ar .moved).heap[b]? = _
    rw [heap_storeCell s ar b _ harz]; simp [hrb, hbv]
  have h1a : s1.heap[a]? = some (some (.list (some e) vs)) := by
    show (storeCell s ar .moved).heap[a]? = _
    rw [heap_storeCell s ar a _ harz]; simp [hra, hav]
  -- The run of the step.
  refine (safe_congr _ _ s _ (run_step_code env s f fs bd blk hfr hb hblk)).mpr ?_
  simp only [show ¬ f.stmt < blk.stmts.size by omega, ↓reduceDIte, hk]
  show Safe ((#[.Move ⟨r, #[]⟩] : Array Operand).toList.mapM readOperand >>= fun vs =>
    callFn env fn vs ⟨l, #[]⟩ (some n)) s _
  simp only [List.mapM_cons, List.mapM_nil, bind_assoc, pure_bind]
  refine safe_bind _ _ s _ (fun v s' => v = .ref ⟨b, ps⟩ ∧ s' = s1) ?_ ?_
  · unfold Safe
    rw [run_readOperand_move s f r ar _ hinv.top (plain_of_inv hinv har) hvr]
    exact ⟨rfl, rfl⟩
  rintro v1 s1' ⟨rfl, hs1⟩
  rw [hs1]
  have hfr1 : s1.frames = .code f :: fs := by simp only [s1, storeCell]; exact hfr
  have hops : operandsInit #[.Move ⟨r, #[]⟩] = Operand.initOps (.Move ⟨r, #[]⟩) := by
    simp [operandsInit]
  have hi1 : (i0.run (stmtsInit blk blk.stmts.size)).run [.kill r] =
      (i0.run (stmtsInit blk blk.stmts.size)).run (operandsInit #[.Move ⟨r, #[]⟩]) := by
    rw [hops, run_kill_use]
  rw [hi1] at hinv1
  -- The elements are flat, and the new list is empty.
  have hfl : ∀ x ∈ vs, Flat x := fun x hx =>
    flat_of_valOk ((hinv.own.nolin b a hcb.isCell hab vs hav x hx).valOk rfl) (vrefOf_depth hre hef0).1
  have hcb1 : IsCell s1 b := hcb.isCell
  have hab1 : a ∈ bufsAt s1.heap b := by
    rcases hinv1.own.treeC b hcb1 w h1b with ⟨bs, hbs⟩ | ⟨tk, htk⟩
    · rw [bufsAt_some h1b hbs]; exact (get_vec_tree _ ps _ w bs a _ hbs hga).1
    · subst htk; cases ps <;> simp [Val.get?, Val.part?] at hga
  have hinv2 := inv_bufSet (ys := []) hinv1 hcb1 h1b hdw hab1 h1a (fun z hz => by cases hz)
    (hinv1.own.tagsFlat hcb1 h1b hwk0 (hok0 hef0))
    (erefFree_mono hef fun _ hr => has_kill_of hr)
  have hfr2 : (storeCell s1 a (.list (some e) [])).frames = .code f :: fs := by
    simp only [storeCell]; exact hfr1
  have ht := native_tail (O := O) env tys bd ca ia _ f fs hfrag hb hr htys blk c0 i0 hblk hc0 hi0 hcl
    fn ty _ l caps n u hk hfr2 hch hinv2 .unit hkl .unit trivial
  have e2 : StateT.run (ExceptT.run (callFn env fn [.ref ⟨b, ps⟩] ⟨l, #[]⟩ (some n))) s1 =
      StateT.run (ExceptT.run (await ⟨l, #[]⟩ (some n) >>= fun _ => deliver env .unit))
        (storeCell s1 a (.list (some e) [])) := by
    rw [run_callFn_native env fn d _ _ _ s1 f ⟨fs, hfr1⟩ hd hdb hi hx (.inr (.inr (.inl hn))), hn, run_bind,
      run_native_clear env _ s1 b a _ w ps vs h1b hga h1a hfl]
  have ht' := safe_mono _ _ _ (fun _ s' =>
      (∃ g, At env tys bd ca ia s' g ∧ NewCells f g s ∧ g.body = f.body ∧ g.chain = f.chain ∧ Moved bd f g) ∧
        FootP f O s s') ht fun _ s' ⟨⟨g, hg, hgc, hgb, hgch⟩, hf4⟩ =>
      ⟨⟨g, hg, fun l' a' h => Or.inl ⟨l', by rw [← hgc]; exact h, fun hm => hgch.2.2.2.2.2 ▸ hm⟩,
        hgb, hgch⟩,
        footP_trans hf1 (footP_trans (foot_bufStore f s1 a _ (hO b hcb a hab)) hf4)⟩
  unfold Safe at ht' ⊢
  rw [e2]; exact ht'

/-- A call `Vec.par_any(move r)` whose result goes to a whole local of the element shape of
the `Vec` (stage PA). -/
def AnyOk (tys : Tys) (bd : Body) (i : Cells) (args : Array Operand) (l : LocalId) : Prop :=
  ∃ r e, args = #[.Move ⟨r, #[]⟩] ∧ i.has r = true ∧ vrefOf tys bd r = some (.vec e) ∧
    freeOf (targets tys bd) i r = true ∧ kindOf tys bd l = some e ∧
    (∀ x ∈ (targets tys bd).getD r [], i.has x = true) ∧ keptL bd r = false ∧
    upvarL bd r = false ∧ erefFree tys bd i = true

/-- A step of a frame of the fragment at a call of `Vec.par_any` has no UB (stage PA): the
first element of the `Vec` goes out of its buffer to local `l`, and the frame goes on at the
next block. An empty `Vec` gives a fault. -/
theorem any_step (env : Env) (tys : Tys) (bd : Body) (ca ia : CellAnn)
    (s : State) (f : Frame) (hfrag : Frag tys bd ca ia) (hat : At env tys bd ca ia s f)
    (blk : Block) (hblk : bd.blocks[f.block]? = some blk) (hend : f.stmt = blk.stmts.size)
    (fn : FnId) (ty : Array TyId) (args : Array Operand) (l : LocalId) (caps : CapArgs)
    (n : BlockId) (u : Option BlockId)
    (hk : blk.term.kind = .Call (.Fn fn ty) args ⟨l, #[]⟩ caps (some n) u)
    (d : FnDecl) (hd : env.prog.fns[fn]? = some d) (hdb : d.body = none)
    (hi : d.intrinsic = none) (hx : env.externs.find? (·.f == fn) = none)
    (hn : d.name = "Vec.par_any") (hch : f.chain = false)
    (hok : ∀ i0, ia[f.block]? = some (some i0) →
      AnyOk tys bd (i0.run (stmtsInit blk blk.stmts.size)) args l)
    (hO : ∀ a : Addr, IsCellS s a → ∀ x ∈ bufsAt s.heap a, O x) :
    Safe (step env) s fun _ s' =>
      (∃ g, At env tys bd ca ia s' g ∧ NewCells f g s ∧ g.body = f.body ∧ g.chain = f.chain ∧ Moved bd f g) ∧
        FootP f O s s' := by
  obtain ⟨hb, hr, ⟨blk', c0, i0, hblk', hc0, hi0, hcl, -, hinv⟩, htys⟩ := hat
  rw [hblk] at hblk'; cases hblk'
  rw [hend] at hinv
  obtain ⟨fs, hfr⟩ := hinv.top
  obtain ⟨r, e, rfl, hir, hre, hfree, hkl, htg, hkr, hur, hef⟩ := hok i0 hi0
  -- The receiver, its target and the buffer.
  obtain ⟨ar, _, har, hvr, hra0⟩ := hinv.vrefs r hir (by simp [hre])
  obtain ⟨b, ps, w, a, rfl, hbv, hga, hdw, hcb, hrb, hxk, k0, hwk0, hok0⟩ := vref_target hinv hre har hra0 htg
  have hab : a ∈ bufsAt s.heap b ∧ ∃ vs, s.heap[a]? = some (some (.list (some e) vs)) := by
    rcases hinv.own.treeC b hcb.isCell w hbv with ⟨bs, hbs⟩ | ⟨tk, htk⟩
    · rw [bufsAt_some hbv hbs]; exact get_vec_tree _ ps _ w bs a _ hbs hga
    · subst htk; cases ps <;> simp [Val.get?, Val.part?] at hga
  obtain ⟨hab, vs, hav⟩ := hab
  have hna : ¬ IsCell s a := (hinv.own.out b a hcb.isCell hab).1
  have hra : ar ≠ a := fun e1 => hna (e1 ▸ isCell_top hinv.top har)
  -- The move of the receiver.
  let s1 := storeCell s ar .moved
  obtain ⟨hinv1, hf1⟩ := kill_inv (O := O) hinv r hir ar har hfree (.inr hkr) hur
  have harz : ar < s.heap.size := addr_lt hinv har
  have h1b : s1.heap[b]? = some (some w) := by
    show (storeCell s ar .moved).heap[b]? = _
    rw [heap_storeCell s ar b _ harz]; simp [hrb, hbv]
  have h1a : s1.heap[a]? = some (some (.list (some e) vs)) := by
    show (storeCell s ar .moved).heap[a]? = _
    rw [heap_storeCell s ar a _ harz]; simp [hra, hav]
  -- The run of the step.
  refine (safe_congr _ _ s _ (run_step_code env s f fs bd blk hfr hb hblk)).mpr ?_
  simp only [show ¬ f.stmt < blk.stmts.size by omega, ↓reduceDIte, hk]
  show Safe ((#[.Move ⟨r, #[]⟩] : Array Operand).toList.mapM readOperand >>= fun vs =>
    callFn env fn vs ⟨l, #[]⟩ (some n)) s _
  simp only [List.mapM_cons, List.mapM_nil, bind_assoc, pure_bind]
  refine safe_bind _ _ s _ (fun v s' => v = .ref ⟨b, ps⟩ ∧ s' = s1) ?_ ?_
  · unfold Safe
    rw [run_readOperand_move s f r ar _ hinv.top (plain_of_inv hinv har) hvr]
    exact ⟨rfl, rfl⟩
  rintro v1 s1' ⟨rfl, hs1⟩
  rw [hs1]
  have hfr1 : s1.frames = .code f :: fs := by simp only [s1, storeCell]; exact hfr
  have hops : operandsInit #[.Move ⟨r, #[]⟩] = Operand.initOps (.Move ⟨r, #[]⟩) := by
    simp [operandsInit]
  have hi1 : (i0.run (stmtsInit blk blk.stmts.size)).run [.kill r] =
      (i0.run (stmtsInit blk blk.stmts.size)).run (operandsInit #[.Move ⟨r, #[]⟩]) := by
    rw [hops, run_kill_use]
  rw [hi1] at hinv1
  -- An empty `Vec` gives a fault.
  cases vs with
  | nil =>
    obtain ⟨m, hm⟩ := run_native_any_nil env ⟨l, #[]⟩ s1 b a _ w ps h1b hga h1a
    have e2 : StateT.run (ExceptT.run (callFn env fn [.ref ⟨b, ps⟩] ⟨l, #[]⟩ (some n))) s1 =
        (.error (.fault m), s1) := by
      rw [run_callFn_native env fn d _ _ _ s1 f ⟨fs, hfr1⟩ hd hdb hi hx (.inr (.inr (.inr hn))), hn,
        run_bind, hm]
    unfold Safe; rw [e2]; trivial
  | cons x xs =>
  -- The first element has the element shape, and the rest stay in the buffer.
  have hxv : ValOk e x := (hinv.own.nolin b a hcb.isCell hab _ hav x (List.mem_cons_self ..)).valOk rfl
  have hcb1 : IsCell s1 b := hcb.isCell
  have hab1 : a ∈ bufsAt s1.heap b := by
    rcases hinv1.own.treeC b hcb1 w h1b with ⟨bs, hbs⟩ | ⟨tk, htk⟩
    · rw [bufsAt_some h1b hbs]; exact (get_vec_tree _ ps _ w bs a _ hbs hga).1
    · subst htk; cases ps <;> simp [Val.get?, Val.part?] at hga
  have hinv2 := inv_bufSet (ys := xs) hinv1 hcb1 h1b hdw hab1 h1a (hT := hinv1.own.tagsFlat hcb1 h1b hwk0 (hok0 (kindOf_depth hkl)))
    (fun z hz => hinv.own.nolin b a hcb.isCell hab _ hav z (List.mem_cons_of_mem _ hz))
    (erefFree_mono hef fun _ hr => has_kill_of hr)
  have hfr2 : (storeCell s1 a (.list (some e) xs)).frames = .code f :: fs := by
    simp only [storeCell]; exact hfr1
  have ht := native_tail (O := O) env tys bd ca ia _ f fs hfrag hb hr htys blk c0 i0 hblk hc0 hi0 hcl
    fn ty _ l caps n u hk hfr2 hch hinv2 e hkl x hxv
  have e2 : StateT.run (ExceptT.run (callFn env fn [.ref ⟨b, ps⟩] ⟨l, #[]⟩ (some n))) s1 =
      StateT.run (ExceptT.run (await ⟨l, #[]⟩ (some n) >>= fun _ => deliver env x))
        (storeCell s1 a (.list (some e) xs)) := by
    rw [run_callFn_native env fn d _ _ _ s1 f ⟨fs, hfr1⟩ hd hdb hi hx (.inr (.inr (.inr hn))), hn,
      run_bind, run_native_any env _ s1 b a _ w ps x xs h1b hga h1a]
  have ht' := safe_mono _ _ _ (fun _ s' =>
      (∃ g, At env tys bd ca ia s' g ∧ NewCells f g s ∧ g.body = f.body ∧ g.chain = f.chain ∧ Moved bd f g) ∧
        FootP f O s s') ht fun _ s' ⟨⟨g, hg, hgc, hgb, hgch⟩, hf4⟩ =>
      ⟨⟨g, hg, fun l' a' h => Or.inl ⟨l', by rw [← hgc]; exact h, fun hm => hgch.2.2.2.2.2 ▸ hm⟩,
        hgb, hgch⟩,
        footP_trans hf1 (footP_trans (foot_bufStore f s1 a _ (hO b hcb a hab)) hf4)⟩
  unfold Safe at ht' ⊢
  rw [e2]; exact ht'

end Weft.Safety
