/-
A call of the native function `Vec.new` (Track M, stage M6 part 4, step C).

A call of a function with no body runs in one step of the frame: `native` makes a
new buffer that holds an empty list, and `deliver` drops the old value of the
destination local and stores `.vec a0` in its cell. `store_new_inv` gives the frame
invariant after the store, and `run_callFn_new` the run of the call.
-/
import Weft.Safety.Entry
import Weft.Safety.Block
import Weft.Safety.Return

namespace Weft.Safety

open Weft.Sem Weft.IR

/-- A `Vec` with no elements owns only its buffer. -/
theorem tree_new (h : Array (Option Val)) (a0 : Addr) (ha0 : h[a0]? = some (some (.list []))) :
    treeBufs h treeDepth (.vec a0) = some [a0] := by
  simp [treeBufs, treeDepth, flatDepth, ha0, treeBufsL]

/-- The store of a new empty `Vec` (buffer `a0`) to the cell of a `Vec` local `l`, after
the drop of its old value, keeps the frame invariant, and `l` has a value after it. -/
theorem store_new_inv {tys : Tys} {bd : Body} {s : State} {f : Frame} {c i : Cells}
    (h : FrameInv tys bd s f c i) (l : LocalId) (b : Addr) (hb : f.cells[l]? = some (some b))
    (e : VTy) (he : vecOf tys bd l = some e) (hsz : l < i.size) (a0 : Addr)
    (ha0 : s.heap[a0]? = some (some (.list []))) (hna : ¬ IsCell s a0)
    (hnb : ∀ x, IsCell s x → a0 ∉ bufsAt s.heap x) (hk0 : s.kept.getD a0 false = false) :
    FrameInv tys bd (storeCell (dropBufs s.heap s b) b (.vec a0)) f c (i.run (setOps l)) := by
  have hfr := freed_dropBufs s.heap s b
  have hbsz : b < s.heap.size := addr_lt h hb
  have hcb : IsCell s b := isCell_top h.top hb
  -- A cell of a frame is not a buffer of `b`.
  have hnB : ∀ x, IsCell s x → x ∉ bufsAt s.heap b := fun x hx hm => (h.own.out b x hcb hm).1 hx
  have hSo : ∀ y, y ≠ b → y ∉ bufsAt s.heap b →
      (storeCell (dropBufs s.heap s b) b (.vec a0)).heap[y]? = s.heap[y]? := by
    intro y hy hyB
    rw [storeCell_heap, hfr.2.2 y]
    simp [Ne.symm hy, hyB]
  have hSb : (storeCell (dropBufs s.heap s b) b (.vec a0)).heap[b]? = some (some (.vec a0)) := by
    rw [storeCell_heap, hfr.2.1]; simp [hbsz]
  have hSk : (storeCell (dropBufs s.heap s b) b (.vec a0)).kept = s.kept := by
    show (dropBufs s.heap s b).kept = s.kept
    rw [hfr.1]
  have hSf : (storeCell (dropBufs s.heap s b) b (.vec a0)).frames = s.frames := by
    show (dropBufs s.heap s b).frames = s.frames
    rw [hfr.1]
  have hSz : (storeCell (dropBufs s.heap s b) b (.vec a0)).heap.size = s.heap.size := by
    simp [storeCell, hfr.2.1]
  -- The other cells of the frame keep their values.
  have hcell : ∀ (x : LocalId) (a : Addr), f.cells[x]? = some (some a) → x ≠ l →
      (storeCell (dropBufs s.heap s b) b (.vec a0)).heap[a]? = s.heap[a]? := by
    intro x a hx ne
    exact hSo a (fun e' => ne (h.distinct x l a hx (e' ▸ hb))) (hnB a (isCell_top h.top hx))
  have hvl : (vecOf tys bd l).isSome = true := by simp [he]
  refine ⟨?_, h.noEnv, ?_, h.distinct, h.cell, ?_, ?_, ?_, by rw [size_run]; exact h.fsz,
    by rw [size_run]; exact h.csz, ?_, ?_⟩
  · obtain ⟨fs, hfs⟩ := h.top; exact ⟨fs, by rw [hSf]; exact hfs⟩
  · intro x a hx
    rw [hSk]
    obtain ⟨hk, v, hv, hcv⟩ := h.live x a hx
    by_cases ex : x = l
    · subst ex
      rw [hb] at hx; cases hx
      exact ⟨hk, .vec a0, hSb, .inr ⟨hvl, a0, rfl⟩⟩
    · exact ⟨hk, v, by rw [hcell x a hx ex]; exact hv, hcv⟩
  · intro x hx hn hvn
    have ne : x ≠ l := fun e' => by subst e'; rw [he] at hvn; cases hvn
    rw [has_setOps i l x hsz] at hx
    simp only [Ne.symm ne, ↓reduceIte] at hx
    obtain ⟨a, v, k, ha, hv, hk, hvk⟩ := h.init x hx hn hvn
    exact ⟨a, v, k, ha, by rw [hcell x a ha ne]; exact hv, hk, hvk⟩
  · intro r hr hrk
    have ne : r ≠ l := fun e' => by
      subst e'
      obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hrk
      rw [vecOf_of_ref hk] at he; cases he
    rw [has_setOps i l r hsz] at hr
    simp only [Ne.symm ne, ↓reduceIte] at hr
    obtain ⟨a, v, ha, hv, hra⟩ := h.refs r hr hrk
    refine ⟨a, v, ha, by rw [hcell r a ha ne]; exact hv,
      refAt_frame hra (by rw [hSf]) (fun _ _ => rfl) (fun x b' hb' => Or.inl hb') ?_ ?_⟩
    · intro b' _ _ hnf ⟨w, hw, x, hx⟩
      refine keeps_of_eq (hSo b' (fun e' => hnf l (e' ▸ hb)) (hnB b' ?_))
      exact ⟨w, List.mem_of_mem_tail hw, x, hx⟩
    · intro x _ a k hx hk
      have nx : x ≠ l := fun e' => by subst e'; rw [vecOf_of_kind hk] at he; cases he
      exact keeps_of_eq (hcell x a hx nx)
  · rw [hSk, hSz]; exact h.ksz
  · exact own_store_drop h.own hcb hbsz (tree_new s.heap a0 ha0) (by simp)
      (fun x hx y hy => by simp at hy; subst hy; exact hnb x hx)
      (fun y hy => by simp at hy; subst hy; exact ⟨hna, lt_of_getElem? ha0, hk0⟩)
  · intro x hx hvx
    by_cases ex : x = l
    · subst ex; exact ⟨b, a0, hb, hSb⟩
    · rw [has_setOps i l x hsz] at hx
      simp only [Ne.symm ex, ↓reduceIte] at hx
      obtain ⟨a, b', ha, hv⟩ := h.vecs x hx hvx
      exact ⟨a, b', ha, by rw [hcell x a ha ex]; exact hv⟩

theorem heap_foldl_free_congr (xs : List Addr) :
    ∀ (t t' : State), t.heap = t'.heap → (xs.foldl freeState t).heap = (xs.foldl freeState t').heap := by
  induction xs with
  | nil => intro t t' h; exact h
  | cons a xs ih =>
    intro t t' h
    simp only [List.foldl_cons]
    exact ih _ _ (by simp only [freeState, h])

/-- A value comes back to a frame that waits for it in a whole plain local whose cell
is a cell of `OwnInv`: the old value of the cell is dropped (its buffers are freed),
the value goes to the cell, and the frame goes on at the next block. -/
theorem deliver_drop (env : Env) (s : State) (g : Frame) (rest : List SFrame) (v : Val)
    (l : LocalId) (b : Addr) (old : Val) (n : BlockId)
    (hfr : s.frames = .code g :: rest) (hch : g.chain = false)
    (hp : g.pending = some ⟨⟨l, #[]⟩, some n⟩) (hl : PlainLocal g l b)
    (ho : s.heap[b]? = some (some old)) (hown : OwnInv s) (hr : NoRegion env g.body) :
    Safe (deliver env v) s fun _ s' =>
      TopIs s' { g with pending := none, chain := false, block := n, stmt := 0 } ∧
      s'.heap = (storeCell (dropBufs s.heap s b) b v).heap ∧ s'.kept = s.kept ∧
      s'.frames.tail = rest ∧ Calm s s' := by
  let g1 : Frame := { g with pending := none, chain := false }
  have hs1 : TopIs (withTop s g1) g1 := topIs_withTop s g g1 ⟨rest, hfr⟩
  have hl1 : PlainLocal g1 l b := ⟨hl.copyEnv, hl.view, hl.cell⟩
  have ho1 : (withTop s g1).heap[b]? = some (some old) := by rw [heap_withTop]; exact ho
  have hown1 : OwnInv (withTop s g1) :=
    own_cells hown (heap_withTop' _ _) (kept_withTop' _ _) fun a ha =>
      Or.inl (isCell_same_top ⟨rest, hfr⟩ hs1 rfl (tail_withTop' _ _) ha)
  have hcb1 : IsCell (withTop s g1) b := isCell_top hs1 hl1.cell
  have hfr1 := freed_dropBufs (withTop s g1).heap (withTop s g1) b
  have ho2 : (dropBufs (withTop s g1).heap (withTop s g1) b).heap[b]? = some (some old) := by
    rw [hfr1.2.2 b]
    have : b ∉ bufsAt (withTop s g1).heap b := fun hm => (hown1.out b b hcb1 hm).1 hcb1
    simp [this, ho1]
  have e : StateT.run (ExceptT.run (deliver env v)) s =
      StateT.run (ExceptT.run (goto env n))
        (storeCell (dropBufs (withTop s g1).heap (withTop s g1) b) b v) := by
    unfold deliver
    rw [deepFuel_succ]
    unfold deliver.go
    simp only [run_bind, run_get, hfr, hch, hp, Bool.false_eq_true, ↓reduceIte]
    rw [run_setTop s g g1 ⟨rest, hfr⟩]
    simp only [evalPlace, deepFuel_succ, run_evalPlace_local _ g1 l b 99999 hs1 hl1,
      run_load _ b old ho1, run_dropVal_cell _ b old hown1 hcb1 ho1, run_store_cell _ b old v ho2]
  have hs2 : TopIs (storeCell (dropBufs (withTop s g1).heap (withTop s g1) b) b v) g1 := by
    obtain ⟨fs, hfs⟩ := hs1
    exact ⟨fs, by show (dropBufs _ _ b).frames = _; rw [hfr1.1]; exact hfs⟩
  have h := goto_post env _ g1 n hs2 hr
  have hheap : (storeCell (dropBufs (withTop s g1).heap (withTop s g1) b) b v).heap =
      (storeCell (dropBufs s.heap s b) b v).heap := by
    simp only [storeCell, dropBufs, heap_withTop]
    rw [heap_foldl_free_congr _ (withTop s g1) s (heap_withTop _ _)]
  have hkept : (storeCell (dropBufs (withTop s g1).heap (withTop s g1) b) b v).kept = s.kept := by
    show (dropBufs _ _ b).kept = _
    rw [hfr1.1]; exact kept_withTop _ _
  have htl : (storeCell (dropBufs (withTop s g1).heap (withTop s g1) b) b v).frames.tail = rest := by
    show (dropBufs _ _ b).frames.tail = _
    rw [hfr1.1]; show (withTop s g1).frames.tail = rest
    rw [tail_withTop', hfr]; rfl
  have hcalm : Calm s (storeCell (dropBufs (withTop s g1).heap (withTop s g1) b) b v) := by
    have : Calm (withTop s g1) (storeCell (dropBufs (withTop s g1).heap (withTop s g1) b) b v) := by
      show Calm (withTop s g1) { (dropBufs _ _ b) with heap := _ }
      rw [hfr1.1]; exact calm_same rfl rfl
    exact this.trans (calm_withTop s g1)
  unfold Safe at h ⊢
  rw [e]
  split at h
  · rename_i heq
    rw [heq]
    obtain ⟨ht, hh, hk, htl', hcm⟩ := h
    exact ⟨ht, by rw [hh, hheap], by rw [hk, hkept], by rw [htl', htl], hcm.trans hcalm⟩
  · rename_i heq; rw [heq]; exact h
  · rename_i heq; rw [heq]; split <;> simp_all

/-- A call of the native function `Vec.new`: a new buffer with an empty list, and the
`Vec` goes to the frame, which waits for it. -/
theorem run_callFn_new (env : Env) (fn : FnId) (d : FnDecl)
    (dest : Place) (next : Option BlockId) (s : State) (f : Frame) (ht : TopIs s f)
    (hd : env.prog.fns[fn]? = some d) (hdb : d.body = none) (hi : d.intrinsic = none)
    (hx : env.externs.find? (·.f == fn) = none) (hn : d.name = "Vec.new") :
    StateT.run (ExceptT.run (callFn env fn [] dest next)) s =
      StateT.run (ExceptT.run (deliver env (.vec s.heap.size)))
        (withTop (allocState s (.list [])) { f with pending := some ⟨dest, next⟩ }) := by
  unfold callFn
  simp only [run_bind, hd, hdb, run_top s f ht, hi, hn]
  split
  all_goals (try (rename_i h; simp at h; done))
  simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, hx]
  unfold native await
  simp only [run_bind, run_alloc, run_pure]
  rw [run_top _ f (topIs_alloc s f _ ht)]
  dsimp only
  rw [run_setTop _ f _ (topIs_alloc s f _ ht)]

/-- The frame invariant holds after an allocation, when each cell is below the heap
size. -/
theorem inv_alloc {tys : Tys} {bd : Body} {s : State} {f : Frame} {c i : Cells} (v : Val)
    (h : FrameInv tys bd s f c i) (hlt0 : ∀ a, IsCell s a → a < s.heap.size) :
    FrameInv tys bd (allocState s v) f c i := by
  have hget : ∀ b, b < s.heap.size → (allocState s v).heap[b]? = s.heap[b]? := by
    intro b hb; simp [allocState, Array.getElem?_push, Nat.ne_of_lt hb]
  have hkept : ∀ b, (allocState s v).kept.getD b false = s.kept.getD b false := by
    intro b; exact getD_push_false s.kept b
  refine inv_keep h (topIs_alloc s f v h.top) (fun l a ha => ⟨keeps_of_eq (hget a (addr_lt h ha)),
    hkept a⟩) ?_ rfl (fun w hw l b hb => keeps_of_eq (hget b (hlt0 b ⟨w,
      List.mem_of_mem_tail hw, l, hb⟩))) (own_alloc_lt h.own hlt0)
  show (s.kept.push false).size ≤ (s.heap.push (some v)).size
  simp only [Array.size_push]; exact Nat.succ_le_succ h.ksz

/-- A step of a frame of the fragment at a call of `Vec.new` has no UB: the frame goes
on at the next block, its destination local holds a new empty `Vec`, and the step
changes only cells of the frame, their buffers (`O`) and new addresses. -/
theorem new_step {O : Addr → Prop} (env : Env) (tys : Tys) (bd : Body) (ca ia : CellAnn)
    (s : State) (f : Frame) (hfrag : Frag tys bd ca ia) (hat : At env tys bd ca ia s f)
    (blk : Block) (hblk : bd.blocks[f.block]? = some blk) (hend : f.stmt = blk.stmts.size)
    (fn : FnId) (ty : Array TyId) (l : LocalId) (caps : CapArgs) (n : BlockId)
    (u : Option BlockId)
    (hk : blk.term.kind = .Call (.Fn fn ty) #[] ⟨l, #[]⟩ caps (some n) u)
    (d : FnDecl) (hd : env.prog.fns[fn]? = some d) (hdb : d.body = none)
    (hi : d.intrinsic = none) (hx : env.externs.find? (·.f == fn) = none)
    (hn : d.name = "Vec.new") (e : VTy) (he : vecOf tys bd l = some e) (hch : f.chain = false)
    (hlt0 : ∀ a, IsCell s a → a < s.heap.size) (b : Addr) (hbc : f.cells[l]? = some (some b))
    (hO : ∀ (l : LocalId) (a : Addr), f.cells[l]? = some (some a) → ∀ x ∈ bufsAt s.heap a, O x) :
    Safe (step env) s fun _ s' =>
      (∃ g, At env tys bd ca ia s' g ∧ NewCells f g s ∧ g.body = f.body ∧ g.chain = f.chain) ∧
        Foot f O s s' := by
  obtain ⟨hb, hr, ⟨blk', c0, i0, hblk', hc0, hi0, hcl, -, hinv⟩, htys⟩ := hat
  rw [hblk] at hblk'; cases hblk'
  rw [hend] at hinv
  obtain ⟨fs, hfr⟩ := hinv.top
  have hlt : f.block < bd.blocks.size := lt_of_getElem? hblk
  have hbe : bd.blocks[f.block] = blk := by
    rw [Array.getElem?_eq_getElem hlt] at hblk; exact Option.some.inj hblk
  have hug : UsesOnly blk.term.kind.useOps := by
    rw [hk]
    exact usesOnly_append (usesOnly_append (fun _ h => by cases h) (usesOnly_flatMap _))
      (usesOnly_place _)
  have hsz : l < (i0.run (stmtsInit blk blk.stmts.size)).size := by
    rw [← hinv.fsz]; exact lt_of_getElem? hbc
  -- The states of the step.
  let s1 := allocState s (.list [])
  let g1 : Frame := { f with pending := some ⟨⟨l, #[]⟩, some n⟩ }
  let W := withTop s1 g1
  have hfrW : W.frames = .code g1 :: fs := by
    show (withTop (allocState s (.list [])) g1).frames = _
    simp only [withTop, allocState, hfr]
  have hinv1 := inv_alloc (.list []) hinv hlt0
  have hinvW : FrameInv tys bd W g1 (c0.run (stmtsOps bd blk blk.stmts.size))
      (i0.run (stmtsInit blk blk.stmts.size)) :=
    inv_move hinv1 ⟨fs, hfrW⟩ rfl rfl rfl (heap_withTop _ _) (kept_withTop _ _)
      (by rw [hfrW]; show fs = (allocState s (.list [])).frames.tail; simp [allocState, hfr])
  obtain ⟨hkb, old, ho, -⟩ := hinvW.live l b hbc
  have hlt1 : ∀ a, IsCell s1 a → a < s.heap.size := hlt0
  have ha0 : W.heap[s.heap.size]? = some (some (.list [])) := by
    show (withTop (allocState s (.list [])) g1).heap[s.heap.size]? = _
    rw [heap_withTop]; simp [allocState]
  have hcW : ∀ a, IsCell W a → IsCell s a := fun a ha =>
    isCell_same_top (topIs_alloc s f (.list []) ⟨fs, hfr⟩) ⟨fs, hfrW⟩ rfl
      (by rw [hfrW]; show fs = (allocState s (.list [])).frames.tail; simp [allocState, hfr]) ha
  have hnaW : ¬ IsCell W s.heap.size := fun hc => Nat.lt_irrefl _ (hlt0 _ (hcW _ hc))
  have hbufW : ∀ x, IsCell W x → bufsAt W.heap x = bufsAt s.heap x := by
    intro x hx
    show bufsAt (withTop (allocState s (.list [])) g1).heap x = _
    rw [heap_withTop]; exact bufsAt_alloc_lt hinv.own (hlt0 x (hcW x hx)) (hcW x hx)
  have hnbW : ∀ x, IsCell W x → s.heap.size ∉ bufsAt W.heap x := by
    intro x hx hm
    rw [hbufW x hx] at hm
    exact Nat.lt_irrefl _ (hinv.own.out x _ (hcW x hx) hm).2.1
  have hk0 : W.kept.getD s.heap.size false = false := by
    show (withTop (allocState s (.list [])) g1).kept.getD _ false = false
    rw [kept_withTop]; show (s.kept.push false).getD _ false = false
    rw [getD_push_false]
    simp only [Array.getD, Nat.not_lt.mpr hinv.ksz]; rfl
  have hst := store_new_inv hinvW l b hbc e he hsz s.heap.size ha0 hnaW hnbW hk0
  -- The run of the step.
  refine (safe_congr _ _ s _ (run_step_code env s f fs bd blk hfr hb hblk)).mpr ?_
  simp only [show ¬ f.stmt < blk.stmts.size by omega, ↓reduceDIte, hk]
  show Safe ((#[] : Array Operand).toList.mapM readOperand >>= fun vs =>
    callFn env fn vs ⟨l, #[]⟩ (some n)) s _
  have hd2 := deliver_drop env W g1 fs (.vec s.heap.size) l b old n hfrW hch rfl
    (plain_of_inv hinvW hbc) ho hinvW.own hr
  unfold Safe
  simp only [List.mapM_nil, run_bind, run_pure]
  rw [run_callFn_new env fn d _ _ s f ⟨fs, hfr⟩ hd hdb hi hx hn]
  show Safe (deliver env (.vec s.heap.size)) W _
  refine safe_mono _ _ _ _ hd2 ?_
  rintro _ s' ⟨htop, hheap, hkept, htl, hcm⟩
  have hfrS := freed_dropBufs W.heap W b
  -- The frame at the next block.
  have h3 := inv_move (s' := s')
    (g := { g1 with pending := none, chain := false, block := n, stmt := 0 })
    hst htop rfl rfl rfl hheap (by rw [hkept]; show W.kept = (dropBufs W.heap W b).kept; rw [hfrS.1])
    (by rw [htl]; show fs = (dropBufs W.heap W b).frames.tail; rw [hfrS.1, hfrW]; rfl)
  obtain ⟨-, -, -, hsucc⟩ := (hbe ▸ hfrag.cells.2.2 f.block hlt) c0 hc0
  obtain ⟨t, ht, hsub⟩ := hsucc n (by rw [hk]; simp [TermKind.succs, TermKind.normalSuccs])
  obtain ⟨-, -, hisucc⟩ := (hbe ▸ hfrag.init.2.2 f.block hlt) i0 hi0
  obtain ⟨t', ht', -, hsub'⟩ := hisucc n (by rw [hk]; simp [TermKind.succs, TermKind.normalSuccs])
  have hnl : n < bd.blocks.size := hfrag.cells.1 ▸ lt_of_getElem? ht
  have hncl : bd.blocks[n].cleanup = false := by
    obtain ⟨b', hb', hc'⟩ := (hfrag.blocks f.block blk c0 i0 hblk hc0 hi0 hcl).2.2 n
      (by rw [hk]; simp [TermKind.normalSuccs])
    rw [Array.getElem?_eq_getElem hnl] at hb'; cases hb'; exact hc'
  rw [Body.blockOps, run_append, run_usesOnly _ _ hug, ← stmtsOps_all] at hsub
  rw [Body.initBlockOps, run_append, ← stmtsInit_all, hk] at hsub'
  simp only [TermKind.initOps, List.nil_append, operandsInit, TermKind.edgeOps, ↓reduceIte,
    Place.writeOps, Array.isEmpty_empty, List.flatMap_nil] at hsub'
  have h4 := inv_sub h3 hsub hsub'
  refine ⟨⟨{ g1 with pending := none, chain := false, block := n, stmt := 0 },
    ⟨hb, hr, ⟨bd.blocks[n], t, t', Array.getElem?_eq_getElem hnl, ht, ht', hncl, Nat.zero_le _,
      by simp only [stmtsOps, stmtsInit, List.take_zero, List.flatMap_nil]; exact h4⟩, htys⟩,
    fun l' a h => Or.inl ⟨l', h⟩, rfl, by simp [hch]⟩, ?_⟩
  -- The footprint: the cell of `l`, its old buffers and the new buffer change.
  have hSz : s'.heap.size = s.heap.size + 1 := by
    rw [hheap]
    simp only [storeCell, Array.size_set!]
    rw [hfrS.2.1]
    show (withTop (allocState s (.list [])) g1).heap.size = _
    rw [heap_withTop]; simp [allocState]
  refine ⟨by rw [hSz]; exact Nat.le_succ _, fun x hx hnf hnO => ⟨keeps_of_eq ?_, ?_⟩,
    by rw [htl, hfr]; rfl, hcm.trans ((calm_withTop s1 g1).trans (calm_same rfl rfl))⟩
  · have hxb : x ≠ b := fun e' => hnf l (e' ▸ hbc)
    have hxB : x ∉ bufsAt W.heap b := by
      rw [hbufW b (isCell_top ⟨fs, hfrW⟩ hbc)]; exact fun hm => hnO (hO l b hbc x hm)
    rw [hheap, storeCell_heap, hfrS.2.2 x]
    simp only [Ne.symm hxb, false_and, ↓reduceIte, hxB]
    show (withTop (allocState s (.list [])) g1).heap[x]? = _
    rw [heap_withTop]; simp [allocState, Array.getElem?_push, Nat.ne_of_lt hx]
  · rw [hkept]
    show (withTop (allocState s (.list [])) g1).kept.getD x false = _
    rw [kept_withTop]; exact getD_push_false s.kept x

end Weft.Safety
