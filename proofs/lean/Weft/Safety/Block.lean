/-
The steps of a body of the scalar fragment (Track M, stage M5).

`At` says that the top frame is at a statement or at the terminator of a block of a
body of the fragment, and that the frame invariant holds with the cell state and the
init state that the analyses give there. `step_at` shows that a step of the machine
from such a state has no UB and comes to such a state again, until the frame comes
to a `Return`.
-/
import Weft.Safety.Foot
import Weft.Safety.Term

namespace Weft.Safety

open Weft.Sem Weft.IR

variable {O : Addr → Prop}

/-- A `Goto` in a body with no copy region moves the top frame to the start of the
block, and keeps the heap. -/
theorem goto_post (env : Env) (s : State) (f : Frame) (b : BlockId) (ht : TopIs s f)
    (hr : NoRegion env f.body) :
    Safe (goto env b) s fun _ s' =>
      TopIs s' { f with block := b, stmt := 0 } ∧ s'.heap = s.heap ∧ s'.kept = s.kept ∧
      s'.frames.tail = s.frames.tail ∧ Calm s s' := by
  obtain ⟨fs, hfs⟩ := ht
  unfold Safe goto enterBlock enterAt
  simp only [run_bind, run_top s f ⟨fs, hfs⟩, find_region_none env f f.block hr,
    find_region_none env f b hr, run_pure, setTop, run_modify, run_get]
  rw [hfs]
  by_cases hc : (decide (b ≤ f.block) && !f.chain && decide (s.quantumUsed ≥ env.quantum)) = true
  · simp only [hc, ↓reduceIte, run_modify]
    exact ⟨⟨fs, rfl⟩, trivial, trivial, rfl, rfl, Or.inr rfl⟩
  · simp only [hc, Bool.false_eq_true, ↓reduceIte]
    exact ⟨⟨fs, rfl⟩, rfl, rfl, rfl, calm_same rfl rfl⟩

/-- The frame invariant holds for a frame with the same cells in a state with the
same heap. -/
theorem inv_move {tys : Tys} {bd : Body} {s s' : State} {f g : Frame} {c i : Cells}
    (h : FrameInv tys bd s f c i) (ht : TopIs s' g) (hc : g.cells = f.cells)
    (he : g.copyEnvs = f.copyEnvs) (hv : g.views = f.views)
    (hh : s'.heap = s.heap) (hk : s'.kept = s.kept) (htl : s'.frames.tail = s.frames.tail) :
    FrameInv tys bd s' g c i := by
  refine ⟨ht, h.noEnv.cells he hv (fun l a ha _ => .inl (by rw [← hc]; exact ha)), ?_, ?_, ?_, ?_, ?_, ?_, ?_, h.csz,
    own_cells h.own hh hk (fun a ha => Or.inl (isCell_same_top h.top ht hc htl ha)),
    (fun l hl hv0 => by rw [hc, hh]; exact h.vecs l hl hv0),
    vrefs_keep h hc (fun _ hr => hr) (fun _ a _ => keeps_of_eq (by rw [hh])),
    fun l k hl ho => by rw [hc, hh]; exact h.owns l k hl ho,
    fun l hl ho => by
      obtain ⟨a, v, ha, hv, hfv, hko⟩ := h.fns l hl ho
      exact ⟨a, v, by rw [hc]; exact ha, by rw [hh]; exact hv, hfv,
        hko.mono fun _ x _ _ _ _ hx hxa => ⟨by rw [hc]; exact hxa, hx⟩⟩⟩
  · intro l a ha; rw [hc] at ha; rw [hh, hk]; exact h.live l a ha
  · intro l₁ l₂ a h₁ h₂; rw [hc] at h₁ h₂; exact h.distinct l₁ l₂ a h₁ h₂
  · intro l hl; rw [hc]; exact h.cell l hl
  · intro l hl hn hvn hvr ho hf; rw [hc, hh]; exact h.init l hl hn hvn hvr ho hf
  · intro l hl hr
    obtain ⟨a, v, ha, hv, hra⟩ := h.refs l hl hr
    exact ⟨a, v, by rw [hc]; exact ha, by rw [hh]; exact hv, refAt_congr hh htl hc hra⟩
  · rw [hh, hk]; exact h.ksz
  · rw [hc]; exact h.fsz

theorem has_of_sub {a c : Cells} (h : Cells.Sub a c) (l : LocalId) (hl : a.has l = true) :
    c.has l = true := by
  simp only [Cells.has, Array.getD] at hl
  split at hl
  · rename_i hlt; exact h.2 l hlt hl
  · cases hl

/-- The frame invariant holds for smaller cell and init states of the same size. -/
theorem inv_sub {tys : Tys} {bd : Body} {s : State} {f : Frame} {c i c' i' : Cells}
    (h : FrameInv tys bd s f c i) (hc : Cells.Sub c' c) (hi : Cells.Sub i' i)
    (hkc : keptClosed tys bd i' = true) :
    FrameInv tys bd s f c' i' := by
  refine ⟨h.top, h.noEnv, h.live, h.distinct, ?_, ?_, ?_, h.ksz, ?_, ?_, h.own,
    (fun l hl => h.vecs l (has_of_sub hi l hl)), fun l hl hv => by
      obtain ⟨a, v, ha, hv', hr⟩ := h.vrefs l (has_of_sub hi l hl) hv
      exact ⟨a, v, ha, hv', hr.mono fun y hy => has_of_sub hi y hy⟩,
    fun l k hl ho => h.owns l k (has_of_sub hi l hl) ho,
    fun l hl ho => by
      obtain ⟨a, v, ha, hv, hfv, hko⟩ := h.fns l (has_of_sub hi l hl) ho
      refine ⟨a, v, ha, hv, hfv, hko.mono fun c x _ hex hcx _ hx hxa => ⟨hxa, ?_⟩⟩
      exact keptClosed_has hkc hl ho (fnVal_clo hfv hex) hcx (hi.1 ▸ lt_of_has hx)⟩
  · intro l hl; exact h.cell l (has_of_sub hc l hl)
  · intro l hl; exact h.init l (has_of_sub hi l hl)
  · intro l hl; exact h.refs l (has_of_sub hi l hl)
  · rw [hi.1]; exact h.fsz
  · rw [hc.1, hi.1]; exact h.csz

/-- The cell ops of the first `k` statements of a block. -/
def stmtsOps (bd : Body) (blk : Block) (k : Nat) : List CellOp :=
  (blk.stmts.toList.take k).flatMap (fun st => bd.stmtOps st.kind)

/-- The init ops of the first `k` statements of a block. -/
def stmtsInit (blk : Block) (k : Nat) : List CellOp :=
  (blk.stmts.toList.take k).flatMap (fun st => st.kind.initOps)

theorem run_append (u : Cells) (a b : List CellOp) : u.run (a ++ b) = (u.run a).run b :=
  List.foldl_append ..

theorem stmtsOps_succ (bd : Body) (blk : Block) (k : Nat) (hk : k < blk.stmts.size) :
    stmtsOps bd blk (k + 1) = stmtsOps bd blk k ++ bd.stmtOps blk.stmts[k].kind := by
  simp [stmtsOps, List.take_add_one, hk]

theorem stmtsInit_succ (blk : Block) (k : Nat) (hk : k < blk.stmts.size) :
    stmtsInit blk (k + 1) = stmtsInit blk k ++ blk.stmts[k].kind.initOps := by
  simp [stmtsInit, List.take_add_one, hk]

theorem stmtsOps_all (bd : Body) (blk : Block) :
    stmtsOps bd blk blk.stmts.size = blk.stmts.toList.flatMap (fun st => bd.stmtOps st.kind) := by
  simp only [stmtsOps]
  rw [List.take_of_length_le (by simp)]

theorem stmtsInit_all (blk : Block) :
    stmtsInit blk blk.stmts.size = blk.stmts.toList.flatMap (fun st => st.kind.initOps) := by
  simp only [stmtsInit]
  rw [List.take_of_length_le (by simp)]

/-- A kind that a `Switch` can read: an integer or a bool. -/
def keyKind : Option VTy → Bool
  | some .int | some .bool => true
  | _ => false

theorem keyKind_some {k : Option VTy} (h : keyKind k = true) :
    ∃ k', k = some k' ∧ (k' = .int ∨ k' = .bool) := by
  match k, h with
  | some .int, _ => exact ⟨_, rfl, Or.inl rfl⟩
  | some .bool, _ => exact ⟨_, rfl, Or.inr rfl⟩

/-- A terminator of the fragment in init state `i`: a `Goto`, or a `Switch` on an
integer or a bool of the fragment (a copy, or a move of a whole local). -/
def termFrag (tys : Tys) (bd : Body) (i : Cells) : TermKind → Bool
  | .Goto _ => true
  | .Switch on _ _ => keyKind (opKindM tys bd i on)
  | _ => false

/-- A copy or a move of a whole reference local with a value: an argument for a
reference parameter. -/
def refCopyOk (tys : Tys) (bd : Body) (i : Cells) : Operand → Bool
  | .Copy ⟨r, p⟩ | .Move ⟨r, p⟩ => p.isEmpty && i.has r && (refKindOf tys bd r).isSome
  | _ => false

/-- A move of a whole receiver local (the first argument of `Vec.push` and `Vec.len`). -/
def vrefArgOk (tys : Tys) (bd : Body) : Operand → Bool
  | .Move ⟨r, pr⟩ => pr.isEmpty && (vrefOf tys bd r).isSome
  | _ => false

/-- A move of a whole `Vec` local (a `Vec` argument of a call). -/
def vecArgOk (tys : Tys) (bd : Body) : Operand → Bool
  | .Move ⟨x, px⟩ => px.isEmpty && (vecOf tys bd x).isSome
  | _ => false

/-- A call of the fragment in init state `i`: a call of a function item, or of the value
of a whole function local with a value (M7 part 1), with arguments of the fragment,
whose result goes to a whole local of a shape or a `Vec` local, and that returns to a
block. -/
def callFrag (tys : Tys) (bd : Body) (i : Cells) : TermKind → Bool
  | .Call (.Fn _ _) args dest _ (some _) _ =>
    dest.proj.isEmpty &&
      ((kindOf tys bd dest.local).isSome || (vecOf tys bd dest.local).isSome) &&
      args.all (fun o => (opKindM tys bd i o).isSome || refCopyOk tys bd i o || vrefArgOk tys bd o ||
        vecArgOk tys bd o)
  | .Call (.Value (.Copy ⟨x, px⟩)) args dest _ (some _) _ =>
    px.isEmpty && fnOf tys bd x && i.has x && dest.proj.isEmpty &&
      ((kindOf tys bd dest.local).isSome || (vecOf tys bd dest.local).isSome) &&
      args.all (fun o => (opKindM tys bd i o).isSome || refCopyOk tys bd i o || vrefArgOk tys bd o ||
        vecArgOk tys bd o)
  | _ => false

/-- A terminator that leaves the frame: a `Return` or a call. -/
def _root_.Weft.IR.TermKind.leaves : TermKind → Bool
  | .Return | .Call .. => true
  | _ => false

/-- Each normal successor of the block is a block that is not a cleanup block. A
frame of the fragment does not unwind, so it does not come to a cleanup block. -/
def NormalOk (bd : Body) (blk : Block) : Prop :=
  ∀ k ∈ blk.term.kind.normalSuccs, ∃ b', bd.blocks[k]? = some b' ∧ b'.cleanup = false

/-- A block of the fragment from the cell state `c0` and the init state `i0`: each
statement is of the fragment in the states before it, the terminator is a
`Return`, a call of the fragment, or of the fragment, and no normal edge goes to a
cleanup block. -/
def BlockFrag (tys : Tys) (bd : Body) (c0 i0 : Cells) (blk : Block) : Prop :=
  (∀ k (hk : k < blk.stmts.size), stmtFrag tys bd (c0.run (stmtsOps bd blk k))
    (i0.run (stmtsInit blk k)) blk.stmts[k].kind = true) ∧
  (blk.term.kind = .Return ∨
    callFrag tys bd (i0.run (stmtsInit blk blk.stmts.size)) blk.term.kind = true ∨
    termFrag tys bd (i0.run (stmtsInit blk blk.stmts.size)) blk.term.kind = true) ∧
  NormalOk bd blk

/-- Body `bd` is of the fragment with the cell annotation `ca` and the init
annotation `ia`: each block that is not a cleanup block is of the fragment. -/
structure Frag (tys : Tys) (bd : Body) (ca ia : CellAnn) : Prop where
  cells : CellsOk bd ca
  init : InitOk bd ia
  blocks : ∀ (b : BlockId) (blk : Block) (c0 i0 : Cells), bd.blocks[b]? = some blk →
    ca[b]? = some (some c0) → ia[b]? = some (some i0) → blk.cleanup = false →
    BlockFrag tys bd c0 i0 blk
  /-- Each init annotation keeps the captured locals of its closure values (M7 part
  2). -/
  closed : ∀ (b : BlockId) (i0 : Cells), ia[b]? = some (some i0) → keptClosed tys bd i0 = true

/-- The top frame `f` is in body `bd`, at a block that the analyses reach and that is
not a cleanup block, and the frame invariant holds with the states before its next
statement. -/
structure At (env : Env) (tys : Tys) (bd : Body) (ca ia : CellAnn) (s : State) (f : Frame) :
    Prop where
  body : env.prog.bodies[f.body]? = some bd
  noRegion : NoRegion env f.body
  pos : ∃ (blk : Block) (c0 i0 : Cells), bd.blocks[f.block]? = some blk ∧
    ca[f.block]? = some (some c0) ∧ ia[f.block]? = some (some i0) ∧ blk.cleanup = false ∧
    f.stmt ≤ blk.stmts.size ∧
    FrameInv tys bd s f (c0.run (stmtsOps bd blk f.stmt)) (i0.run (stmtsInit blk f.stmt))
  /-- The type table of the program is the table of the checks. -/
  tyEq : env.tys = tys

theorem run_setTop (s : State) (f g : Frame) (ht : TopIs s f) :
    StateT.run (ExceptT.run (setTop g)) s = (.ok (), withTop s g) := by
  obtain ⟨fs, h⟩ := ht
  simp only [setTop, run_modify, withTop, h]

/-- A `Goto` to a successor of a block of the fragment from the end of the block comes
to the start of the successor. -/
theorem goto_at (env : Env) (tys : Tys) (bd : Body) (ca ia : CellAnn) (s : State)
    (f : Frame) (hfrag : Frag tys bd ca ia) (hb : env.prog.bodies[f.body]? = some bd)
    (hr : NoRegion env f.body) (htys : env.tys = tys) (blk : Block) (c0 i0 : Cells)
    (hblk : bd.blocks[f.block]? = some blk) (hc0 : ca[f.block]? = some (some c0))
    (hi0 : ia[f.block]? = some (some i0)) (b : BlockId) (hs : b ∈ blk.term.kind.succs)
    (hbc : ∀ blk', bd.blocks[b]? = some blk' → blk'.cleanup = false)
    (hinv : FrameInv tys bd s f (c0.run (bd.blockOps blk))
      ((i0.run (bd.initBlockOps blk)).run (blk.term.kind.edgeOps b))) :
    Safe (goto env b) s fun _ s' =>
      (∃ g, At env tys bd ca ia s' g ∧ NewCells f g s ∧ g.body = f.body ∧ g.chain = f.chain ∧ g.views = f.views) ∧
        Foot f O s s' := by
  have hlt : f.block < bd.blocks.size := lt_of_getElem? hblk
  have hbe : bd.blocks[f.block] = blk := by
    rw [Array.getElem?_eq_getElem hlt] at hblk; exact Option.some.inj hblk
  obtain ⟨-, -, -, hcs⟩ := (hbe ▸ hfrag.cells.2.2 f.block hlt) c0 hc0
  obtain ⟨-, -, his⟩ := (hbe ▸ hfrag.init.2.2 f.block hlt) i0 hi0
  obtain ⟨t, ht, hsub⟩ := hcs b hs
  obtain ⟨t', ht', -, hsub'⟩ := his b hs
  have hbl : b < bd.blocks.size := hfrag.cells.1 ▸ lt_of_getElem? ht
  refine safe_mono _ s _ _ (goto_post env s f b hinv.top hr) ?_
  rintro _ s' ⟨htop, hh, hk, htl, hcm⟩
  refine ⟨⟨{ f with block := b, stmt := 0 }, ⟨hb, hr, ⟨bd.blocks[b], t, t',
    Array.getElem?_eq_getElem hbl, ht, ht', hbc _ (Array.getElem?_eq_getElem hbl),
    Nat.zero_le _, ?_⟩, htys⟩,
    fun l a h => Or.inl ⟨l, h⟩, rfl, rfl, rfl⟩, foot_frames f s s' hh hk htl hcm⟩
  have h1 := inv_move hinv htop rfl rfl rfl hh hk htl
  exact inv_sub h1 hsub hsub' (hfrag.closed b t' ht')

theorem run_step_code (env : Env) (s : State) (f : Frame) (fs : List SFrame) (bd : Body)
    (blk : Block) (hfr : s.frames = .code f :: fs) (hb : env.prog.bodies[f.body]? = some bd)
    (hblk : bd.blocks[f.block]? = some blk) :
    StateT.run (ExceptT.run (step env)) s =
      StateT.run (ExceptT.run (if h : f.stmt < blk.stmts.size then
        (setTop { f with stmt := f.stmt + 1 } >>= fun _ => execStmt env bd blk.stmts[f.stmt].kind)
        else execTerm env bd blk.term.kind)) s := by
  unfold step body
  simp only [run_bind, run_get, hfr, hb, hblk, run_pure]

/-- A terminator of the fragment changes no cell state, and its edges set nothing. -/
theorem termFrag_ops {tys : Tys} {bd : Body} {i : Cells} {tk : TermKind}
    (h : termFrag tys bd i tk = true) :
    UsesOnly tk.useOps ∧ ∀ b, tk.edgeOps b = [] := by
  cases tk with
  | Goto _ => exact ⟨fun _ h => (by cases h), fun _ => rfl⟩
  | Switch on _ _ => exact ⟨usesOnly_operand on, fun _ => rfl⟩
  | _ => simp [termFrag] at h

/-- A step of the machine from a state at a body of the fragment, not at a `Return`,
has no UB and comes to a state at the body again. -/
theorem step_at (env : Env) (tys : Tys) (bd : Body) (ca ia : CellAnn) (s : State)
    (f : Frame) (hfrag : Frag tys bd ca ia) (hat : At env tys bd ca ia s f)
    (hnr : ∀ blk, bd.blocks[f.block]? = some blk → f.stmt = blk.stmts.size →
      blk.term.kind.leaves = false)
    (hO : ∀ (l : LocalId) (a : Addr), f.cells[l]? = some (some a) → ∀ b ∈ bufsAt s.heap a, O b)
    (hclo : ∀ blk, bd.blocks[f.block]? = some blk → ∀ (j : Nat) (hj : j < blk.stmts.size),
      StmtClo env blk.stmts[j].kind) :
    Safe (step env) s fun _ s' =>
      (∃ g, At env tys bd ca ia s' g ∧ NewCells f g s ∧ g.body = f.body ∧ g.chain = f.chain ∧ g.views = f.views) ∧
        Foot f O s s' := by
  obtain ⟨hb, hr, ⟨blk, c0, i0, hblk, hc0, hi0, hcl, hle, hinv⟩, htys⟩ := hat
  obtain ⟨fs, hfr⟩ := hinv.top
  have hbf := hfrag.blocks f.block blk c0 i0 hblk hc0 hi0 hcl
  refine (safe_congr _ _ s _ (run_step_code env s f fs bd blk hfr hb hblk)).mpr ?_
  split
  · rename_i hk
    have hst := hbf.1 f.stmt hk
    have h1 := inv_move (s' := withTop s { f with stmt := f.stmt + 1 }) hinv
      (topIs_withTop s f _ ⟨fs, hfr⟩) rfl rfl rfl (heap_withTop _ _) (kept_withTop _ _)
      (tail_withTop' _ _)
    have h2 := safe_and _ _ _ _ (safe_and _ _ _ _ (stmt_inv env tys bd _ _ _ _ htys _ h1 hst
      (hclo blk hblk f.stmt hk))
      (stmt_foot (O := O) env tys bd _ _ _ _ htys _ h1 hst (hclo blk hblk f.stmt hk)
        (fun l a h b hb => hO l a h b (by rwa [heap_withTop] at hb))))
      (stmt_new env tys bd _ _ _ _ htys _ h1 hst (hclo blk hblk f.stmt hk))
    refine safe_bind _ _ s _ (fun _ s' => s' = withTop s { f with stmt := f.stmt + 1 })
      (by unfold Safe; rw [run_setTop s f _ ⟨fs, hfr⟩]) ?_
    rintro _ s1 rfl
    refine safe_mono _ _ _ _ h2 ?_
    rintro _ s' ⟨⟨⟨cs, h3⟩, hft⟩, hnew⟩
    have hpos : f.stmt + 1 ≤ blk.stmts.size := hk
    have hfoot : Foot f O s s' :=
      foot_pre f _ s _ s' (heap_withTop _ _) (kept_withTop _ _) (tail_withTop _ _)
        (calm_withTop _ _) rfl hft
    have hnc : NewCells f { f with stmt := f.stmt + 1, cells := cs } s := by
      intro l a h
      rcases hnew _ h3.top l a h with ⟨l', h'⟩ | h'
      · exact Or.inl ⟨l', h'⟩
      · rw [heap_withTop] at h'; exact Or.inr h'
    refine ⟨⟨{ f with stmt := f.stmt + 1, cells := cs }, ⟨hb, hr, ⟨blk, c0, i0, hblk, hc0, hi0,
      hcl, hpos, ?_⟩, htys⟩, hnc, rfl, rfl, rfl⟩, hfoot⟩
    rw [stmtsOps_succ bd blk f.stmt hk, stmtsInit_succ blk f.stmt hk, run_append, run_append]
    exact h3
  · rename_i hk
    have he : f.stmt = blk.stmts.size := by omega
    have htf : termFrag tys bd (i0.run (stmtsInit blk blk.stmts.size)) blk.term.kind = true := by
      have hl := hnr blk hblk he
      rcases hbf.2.1 with h | h | h
      · rw [h] at hl; cases hl
      · revert hl h
        cases blk.term.kind <;> simp [callFrag, Weft.IR.TermKind.leaves]
      · exact h
    rw [he] at hinv
    obtain ⟨hu, hed⟩ := termFrag_ops htf
    have hinv' : ∀ s1 b, FrameInv tys bd s1 f (c0.run (stmtsOps bd blk blk.stmts.size))
        ((i0.run (stmtsInit blk blk.stmts.size)).run (blk.term.kind.initOps bd.ret)) →
        FrameInv tys bd s1 f (c0.run (bd.blockOps blk))
          ((i0.run (bd.initBlockOps blk)).run (blk.term.kind.edgeOps b)) := by
      intro s1 b h
      rw [hed b, Body.blockOps, Body.initBlockOps, run_append, run_append,
        run_usesOnly _ _ hu, ← stmtsOps_all, ← stmtsInit_all]
      exact h
    -- After the terminator reads its operand (state `s1`), a `Goto` to a normal
    -- successor comes to the start of the successor.
    have hga : ∀ s1, FrameInv tys bd s1 f (c0.run (stmtsOps bd blk blk.stmts.size))
        ((i0.run (stmtsInit blk blk.stmts.size)).run (blk.term.kind.initOps bd.ret)) →
        Foot f O s s1 → ∀ b, b ∈ blk.term.kind.normalSuccs →
        Safe (goto env b) s1 fun _ s' =>
          (∃ g, At env tys bd ca ia s' g ∧ NewCells f g s ∧ g.body = f.body ∧
            g.chain = f.chain ∧ g.views = f.views) ∧ Foot f O s s' := by
      intro s1 h1 hf1 b hs
      refine safe_mono _ s1 _ _ (goto_at (O := O) env tys bd ca ia s1 f hfrag hb hr htys blk c0 i0 hblk
        hc0 hi0 b (List.mem_append_left _ hs) (fun blk' h' => by
          obtain ⟨b', hb', hc'⟩ := hbf.2.2 b hs
          rw [h'] at hb'; cases hb'; exact hc') (hinv' s1 b h1)) ?_
      rintro _ s' ⟨⟨g, hg, hn, hgb, hgc⟩, hf⟩
      exact ⟨⟨g, hg, fun l a h => (hn l a h).imp id (Nat.le_trans hf1.1), hgb, hgc⟩,
        foot_trans hf1 hf⟩
    generalize htk : blk.term.kind = tk at htf hga
    cases tk with
    | Goto b => exact hga s hinv (foot_refl f s) b (by simp [TermKind.normalSuccs])
    | Switch on arms other =>
      simp only [termFrag] at htf
      obtain ⟨k, hk, hku⟩ := keyKind_some htf
      refine (safe_congr _ (readOperand on >>= fun v => switchKey v >>= fun key =>
        match arms.find? (fun (x, _) => x == key) with
        | some (_, b) => goto env b
        | none => goto env other) s _ rfl).mpr ?_
      refine safe_bind _ _ s _ _ (opKindM_step (O := O) hinv on k hk) ?_
      rintro v s1 ⟨hv, hinv1, hf1⟩
      have hsc : Scalar v ∧ v ≠ .unit := by
        rcases hku with rfl | rfl
        · obtain ⟨_, rfl⟩ := valOk_int.mp hv; exact ⟨trivial, by simp⟩
        · obtain ⟨_, rfl⟩ := valOk_bool.mp hv; exact ⟨trivial, by simp⟩
      obtain ⟨key, hkey⟩ := run_switchKey_scalar v s1 hsc.1 hsc.2
      refine safe_bind _ _ s1 _ (fun x s' => s' = s1 ∧ x = key) (by unfold Safe; rw [hkey]; simp) ?_
      rintro key' s2 ⟨hs2, rfl⟩
      rw [hs2]
      split
      · rename_i x b hf
        refine hga s1 hinv1 hf1 b ?_
        simp only [TermKind.normalSuccs, List.mem_append, List.mem_map, List.mem_cons]
        left
        exact ⟨(x, b), Array.mem_toList_iff.mpr (Array.mem_of_find?_eq_some hf), rfl⟩
      · exact hga s1 hinv1 hf1 other (by simp [TermKind.normalSuccs])
    | _ => simp [termFrag] at htf

/-! ### The check -/

/-- `BlockFrag` as a check. -/
def blockFragB (tys : Tys) (bd : Body) (c0 i0 : Cells) (blk : Block) : Bool :=
  (List.finRange blk.stmts.size).all (fun k =>
    stmtFrag tys bd (c0.run (stmtsOps bd blk k)) (i0.run (stmtsInit blk k)) blk.stmts[k].kind) &&
  ((blk.term.kind matches .Return) ||
    callFrag tys bd (i0.run (stmtsInit blk blk.stmts.size)) blk.term.kind ||
    termFrag tys bd (i0.run (stmtsInit blk blk.stmts.size)) blk.term.kind) &&
  blk.term.kind.normalSuccs.all (fun k => match bd.blocks[k]? with
    | some b' => !b'.cleanup
    | none => false)

theorem blockFragB_sound (tys : Tys) (bd : Body) (c0 i0 : Cells) (blk : Block)
    (h : blockFragB tys bd c0 i0 blk = true) : BlockFrag tys bd c0 i0 blk := by
  simp only [blockFragB, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true] at h
  obtain ⟨⟨hs, ht⟩, hn⟩ := h
  refine ⟨fun k hk => hs ⟨k, hk⟩ (List.mem_finRange _), ?_, ?_⟩
  · rcases ht with (ht | ht) | ht
    · left
      revert ht
      cases blk.term.kind <;> simp
    · exact Or.inr (Or.inl ht)
    · exact Or.inr (Or.inr ht)
  · intro k hk
    have := hn k hk
    revert this
    cases bd.blocks[k]? with
    | none => simp
    | some b' => intro h; exact ⟨b', rfl, by simpa using h⟩

/-- `Frag` as a check, with given annotations. -/
def fragB (tys : Tys) (bd : Body) (ca ia : CellAnn) : Bool :=
  cellsOkB bd ca && initOkB bd ia &&
  ((List.range bd.blocks.size).all fun b =>
    match bd.blocks[b]?, ca[b]?, ia[b]? with
    | some blk, some (some c0), some (some i0) => blk.cleanup || blockFragB tys bd c0 i0 blk
    | _, _, _ => true) &&
  (List.range ia.size).all fun b =>
    match ia[b]? with
    | some (some i0) => keptClosed tys bd i0
    | _ => true

theorem fragB_sound (tys : Tys) (bd : Body) (ca ia : CellAnn) (h : fragB tys bd ca ia = true) :
    Frag tys bd ca ia := by
  simp only [fragB, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨hc, hi⟩, hb⟩, hk⟩ := h
  refine ⟨cellsOkB_sound bd ca hc, initOkB_sound bd ia hi, ?_, fun b i0 hi0 => ?_⟩
  rotate_left
  · have := hk b (lt_of_getElem? hi0)
    rw [hi0] at this; exact this
  intro b blk c0 i0 hblk hc0 hi0 hcl
  have := hb b (lt_of_getElem? hblk)
  rw [hblk, hc0, hi0] at this
  simp only [hcl, Bool.false_or] at this
  exact blockFragB_sound tys bd c0 i0 blk this

/-- The check of body `bd` with the annotations of the two analyses. -/
def bodyFrag (tys : Tys) (bd : Body) : Bool := fragB tys bd (cellFix bd) (initFix bd)

theorem bodyFrag_sound (tys : Tys) (bd : Body) (h : bodyFrag tys bd = true) :
    ∃ ca ia, Frag tys bd ca ia :=
  ⟨_, _, fragB_sound tys bd _ _ h⟩

end Weft.Safety
