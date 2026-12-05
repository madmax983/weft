/-
Well-formedness of the core IR (Track M, stage M1 part 2): the rules of
`docs/ir.md` 4 that the proofs of Track M use first.

Each rule has a `Prop` (the specification) and a `Bool` (the check that `weftir`
runs), and a theorem that ties the two. The edge rules copy the Verus
specification of `crates/weft-verified/src/ir_wf.rs` (`spec_edges_wf`).
-/
import Weft.IR.Syntax

namespace Weft.IR

/-! ## Successors (`crates/weft-ir/src/term.rs`) -/

/-- The normal successors of a terminator, in the order of `normal_successors`. -/
def TermKind.normalSuccs : TermKind → List BlockId
  | .Goto b => [b]
  | .Switch _ arms otherwise => (arms.toList.map Prod.snd) ++ [otherwise]
  | .Return | .UnwindExit | .Unreachable => []
  | .Call _ _ _ _ next _ => next.toList
  | .Perform _ _ _ _ next _ | .Resume _ _ _ next _ | .Handle _ _ next _
  | .Scope _ _ next _ | .ScopeWait _ _ next _ | .Spawn _ _ _ _ next
  | .Join _ _ next _ | .Detach _ next | .Fork _ _ _ next _ | .Assert _ next _ => [next]
  | .IterNext _ _ next done => [next, done]

/-- The unwind successor of a terminator (`unwind`). -/
def TermKind.unwindSucc : TermKind → Option BlockId
  | .Call _ _ _ _ _ u | .Perform _ _ _ _ _ u | .Resume _ _ _ _ u | .Handle _ _ _ u
  | .Scope _ _ _ u | .ScopeWait _ _ _ u | .Join _ _ _ u | .Fork _ _ _ _ u
  | .Assert _ _ u => u
  | _ => none

/-- All successors: the normal ones, then the unwind one (`successors`). -/
def TermKind.succs (t : TermKind) : List BlockId :=
  t.normalSuccs ++ t.unwindSucc.toList

/-- The terminator can suspend its frame (`suspends`). -/
def TermKind.suspends : TermKind → Bool
  | .Call .. | .Perform .. | .Resume .. | .Handle .. | .Scope .. | .ScopeWait ..
  | .Join .. | .Fork .. => true
  | _ => false

/-- The terminator can abort its frame (`can_abort`). -/
def TermKind.canAbort (t : TermKind) : Bool :=
  t.suspends || (match t with | .Assert .. => true | _ => false)

/-! ## V1, V2, V3, V7: edges and exits -/

/-- The class of a terminator for the edge rules (`TermClass`). -/
inductive TermClass where
  | goto | unwindExit | other
  deriving DecidableEq

def TermKind.termClass : TermKind → TermClass
  | .Goto _ => .goto
  | .UnwindExit => .unwindExit
  | _ => .other

/-- Block `b` of body `bd`, or `none`. -/
def Body.block? (bd : Body) (b : BlockId) : Option Block := bd.blocks[b]?

/-- A normal edge from block `i` to `s` is well formed (V1, V2): `s` is a block,
and the two blocks are both normal or both cleanup. -/
def NormalOk (bd : Body) (i : Nat) (s : BlockId) : Prop :=
  ∃ bs, bd.blocks[s]? = some bs ∧ ∃ bi, bd.blocks[i]? = some bi ∧ bs.cleanup = bi.cleanup

/-- The unwind edge of block `i` is well formed (V1, V2): it goes to a cleanup block. -/
def UnwindOk (bd : Body) (blk : Block) : Prop :=
  ∀ u, blk.term.kind.unwindSucc = some u → ∃ bu, bd.blocks[u]? = some bu ∧ bu.cleanup = true

/-- The terminator of block `i` is well formed (V3, V7). -/
def TermOk (bd : Body) (i : Nat) (blk : Block) : Prop :=
  match blk.term.kind.termClass with
  | .unwindExit => i = bd.unwind_exit
  | .goto => True
  | .other => blk.cleanup = false ∧ i ≠ bd.unwind_exit

/-- The body has well-formed edges and exits: V1, V2, V3 and V7 (`spec_edges_wf`). -/
def EdgesWf (bd : Body) : Prop :=
  bd.entry < bd.blocks.size ∧ bd.unwind_exit < bd.blocks.size ∧
  ∀ i (h : i < bd.blocks.size),
    (∀ s ∈ bd.blocks[i].term.kind.normalSuccs, NormalOk bd i s) ∧
    UnwindOk bd bd.blocks[i] ∧ TermOk bd i bd.blocks[i]

def normalOkB (bd : Body) (blk : Block) (s : BlockId) : Bool :=
  match bd.blocks[s]? with
  | some bs => bs.cleanup == blk.cleanup
  | none => false

def unwindOkB (bd : Body) (blk : Block) : Bool :=
  match blk.term.kind.unwindSucc with
  | some u => match bd.blocks[u]? with
    | some bu => bu.cleanup
    | none => false
  | none => true

def termOkB (bd : Body) (i : Nat) (blk : Block) : Bool :=
  match blk.term.kind.termClass with
  | .unwindExit => i == bd.unwind_exit
  | .goto => true
  | .other => !blk.cleanup && i != bd.unwind_exit

def blockOkB (bd : Body) (i : Nat) (blk : Block) : Bool :=
  blk.term.kind.normalSuccs.all (normalOkB bd blk) && unwindOkB bd blk && termOkB bd i blk

/-- The check of V1, V2, V3 and V7. -/
def edgesOk (bd : Body) : Bool :=
  decide (bd.entry < bd.blocks.size) && decide (bd.unwind_exit < bd.blocks.size) &&
  (List.range bd.blocks.size).all (fun i => match bd.blocks[i]? with
    | some blk => blockOkB bd i blk
    | none => false)

theorem normalOkB_iff (bd : Body) (i : Nat) (h : i < bd.blocks.size) (s : BlockId) :
    normalOkB bd bd.blocks[i] s = true ↔ NormalOk bd i s := by
  unfold normalOkB NormalOk
  cases hs : bd.blocks[s]? with
  | none => simp
  | some bs => simp [h]

theorem unwindOkB_iff (bd : Body) (blk : Block) :
    unwindOkB bd blk = true ↔ UnwindOk bd blk := by
  unfold unwindOkB UnwindOk
  cases hu : blk.term.kind.unwindSucc with
  | none => simp
  | some u =>
    cases hb : bd.blocks[u]? with
    | none => simp [hb]
    | some bu => simp [hb]

theorem termOkB_iff (bd : Body) (i : Nat) (blk : Block) :
    termOkB bd i blk = true ↔ TermOk bd i blk := by
  unfold termOkB TermOk
  cases blk.term.kind.termClass <;> simp

/-- The check decides the edge rules. -/
theorem edgesOk_iff (bd : Body) : edgesOk bd = true ↔ EdgesWf bd := by
  unfold edgesOk EdgesWf
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
  constructor
  · rintro ⟨⟨he, hu⟩, hall⟩
    refine ⟨he, hu, fun i hi => ?_⟩
    have := hall i hi
    rw [Array.getElem?_eq_getElem hi] at this
    simp only [blockOkB, Bool.and_eq_true, List.all_eq_true] at this
    obtain ⟨⟨hn, hw⟩, ht⟩ := this
    exact ⟨fun s hs => (normalOkB_iff bd i hi s).mp (hn s hs),
      (unwindOkB_iff bd _).mp hw, (termOkB_iff bd i _).mp ht⟩
  · rintro ⟨he, hu, hall⟩
    refine ⟨⟨he, hu⟩, fun i hi => ?_⟩
    rw [Array.getElem?_eq_getElem hi]
    obtain ⟨hn, hw, ht⟩ := hall i hi
    simp only [blockOkB, Bool.and_eq_true, List.all_eq_true]
    exact ⟨⟨fun s hs => (normalOkB_iff bd i hi s).mpr (hn s hs),
      (unwindOkB_iff bd _).mpr hw⟩, (termOkB_iff bd i _).mpr ht⟩

end Weft.IR

/-! ## V4, V5, V6: cells

A must analysis of the cells. This copies `Cx::storage` and `Cx::cell_mirror` of
`crates/weft-ir/src/verify.rs` and the specification of
`crates/weft-verified/src/ir_cells.rs` (`spec_cells_ok`). A state is an array of
flags, one for each local: the flag is set when the local has a cell.
-/

namespace Weft.IR

/-- One cell operation of a block (`CellOp`). -/
inductive CellOp where
  /-- A use: the local must have a cell (V4). -/
  | use (l : LocalId)
  /-- `Live`: the local must have no cell (V5), then it has one. -/
  | live (l : LocalId)
  /-- The cell of the local ends. -/
  | kill (l : LocalId)
  deriving Repr, DecidableEq

/-- The kind of exit of a terminator (`ExitClass`). -/
inductive ExitClass where
  | ret | unwind | other
  deriving DecidableEq

/-- The kind of a local, if it exists. -/
def Body.localKind? (bd : Body) (l : LocalId) : Option LocalKind :=
  (bd.locals[l]?).map (·.kind)

/-- An upvar local or an environment: it keeps its cell (`Cx::foreign`). -/
def Body.foreign (bd : Body) (l : LocalId) : Bool :=
  match bd.localKind? l with
  | some (.Upvar _) | some .Env | some (.CopyEnv _) => true
  | _ => false

/-- A promoted temporary (`Cx::promoted`). -/
def Body.promoted (bd : Body) (l : LocalId) : Bool :=
  match bd.localKind? l with
  | some (.Temp .Promoted) => true
  | _ => false

/-- The locals that have a cell at the entry (`Body::entry_locals`). -/
def Body.entryLocals (bd : Body) : List LocalId :=
  bd.params.toList ++ [bd.ret] ++ (bd.caps.toList.map Prod.snd) ++
    (bd.kont.toList.map Prod.fst) ++
    ((List.range bd.locals.size).filter bd.foreign)

/-- The uses of a place: its local and each index local (`use_locals`). -/
def Place.useOps (p : Place) : List CellOp :=
  .use p.local :: p.proj.toList.filterMap (fun | .Index i => some (.use i) | _ => none)

def Operand.useOps : Operand → List CellOp
  | .Copy p | .Move p => p.useOps
  | .Const _ => []

def Rvalue.useOps : Rvalue → List CellOp
  | .Use o | .Unary _ _ o => o.useOps
  | .Binary _ _ x y | .Iter (.Range x y) => x.useOps ++ y.useOps
  | .Ref p | .Iter (.Elems p) => p.useOps
  | .Len p | .Discriminant p | .ClosureIs p _ => p.useOps
  | .Aggregate _ ops | .Concat ops => ops.toList.flatMap Operand.useOps

/-- The uses of a statement other than `Live`, `Dead` and `UnwindKont` (`stmt_uses`). -/
def StmtKind.useOps : StmtKind → List CellOp
  | .Live _ | .Dead _ | .UnwindKont _ => []
  | .Assign p r => r.useOps ++ p.useOps
  | .Drop p | .Consume p | .Uninit p | .Mention p | .UnwindValue p _ => p.useOps
  | .Bounds p o => p.useOps ++ o.useOps
  | .Print ops => ops.toList.flatMap Operand.useOps

/-- The uses of a terminator (`term_uses`). -/
def TermKind.useOps : TermKind → List CellOp
  | .Switch on _ _ => on.useOps
  | .Call callee args dest _ _ _ =>
    (match callee with | .Value o => o.useOps | .Fn .. => []) ++
      args.toList.flatMap Operand.useOps ++ dest.useOps
  | .Perform cap _ args dest _ _ =>
    (match cap with | .Local p => p.useOps | .Row _ => []) ++
      args.toList.flatMap Operand.useOps ++ dest.useOps
  | .Resume kont arg dest _ _ => kont.useOps ++ arg.useOps ++ dest.useOps
  | .Handle _ dest _ _ | .Scope _ dest _ _ => dest.useOps
  | .ScopeWait scope orphans _ _ => scope.useOps ++ orphans.toList.map CellOp.use
  | .Spawn _ scope task dest _ =>
    scope.useOps ++ task.useOps ++ (match dest with | some d => d.useOps | none => [])
  | .Join task dest _ _ => task.useOps ++ dest.useOps
  | .Detach task _ => task.useOps
  | .Fork _ branches dest _ _ => branches.toList.flatMap Operand.useOps ++ dest.useOps
  | .Assert cond _ _ => cond.useOps
  | .IterNext iter dest _ _ => iter.useOps ++ dest.useOps
  | .Goto _ | .Return | .UnwindExit | .Unreachable => []

/-- The cell operations of a statement (`Cx::cell_mirror`). -/
def Body.stmtOps (bd : Body) : StmtKind → List CellOp
  | .Live l => [.live l]
  | .Dead l =>
    if bd.promoted l then [.kill l]
    else if bd.foreign l then [.use l]
    else [.use l, .kill l]
  | .UnwindKont l => [.use l]
  | k => k.useOps

/-- The cell operations of a block: its statements, then the uses of its terminator. -/
def Body.blockOps (bd : Body) (blk : Block) : List CellOp :=
  blk.stmts.toList.flatMap (fun s => bd.stmtOps s.kind) ++ blk.term.kind.useOps

def TermKind.exitClass : TermKind → ExitClass
  | .Return => .ret
  | .UnwindExit => .unwind
  | _ => .other

/-- A state of the cells: one flag for each local. -/
abbrev Cells := Array Bool

/-- Local `l` has a cell in `s`. -/
def Cells.has (s : Cells) (l : LocalId) : Bool := s.getD l false

/-- The state after one operation (`spec_step`). -/
def Cells.step (s : Cells) : CellOp → Cells
  | .use _ => s
  | .live l => s.setIfInBounds l true
  | .kill l => s.setIfInBounds l false

/-- The state after the operations (`spec_run`). -/
def Cells.run (s : Cells) (ops : List CellOp) : Cells := ops.foldl Cells.step s

/-- Each cell of `a` is a cell of `c` (`spec_sub`). -/
def Cells.Sub (a c : Cells) : Prop :=
  a.size = c.size ∧ ∀ i (h : i < a.size), a[i] = true → c.has i = true

/-- Operation `op` keeps V4 and V5 in state `s` (`spec_op_ok`). -/
def Body.opOk (bd : Body) (s : Cells) : CellOp → Bool
  | .use l => s.has l
  | .live l => !s.has l || bd.promoted l
  | .kill _ => true

/-- Each operation of `ops` keeps V4 and V5, from state `s`. -/
def Body.opsOk (bd : Body) : Cells → List CellOp → Bool
  | _, [] => true
  | s, op :: ops => bd.opOk s op && bd.opsOk (s.step op) ops

/-- The state `s` at an exit keeps V6 (`spec_exit_ok`): at `Return` only `_0`, the
upvar locals and the environment have a cell; at `UnwindExit` only the upvar
locals, the environment and the promoted temporaries. -/
def Body.exitOk (bd : Body) (s : Cells) : ExitClass → Bool
  | .ret => (List.range s.size).all (fun l => !s.has l || bd.foreign l || l == bd.ret)
  | .unwind => (List.range s.size).all (fun l => !s.has l || bd.foreign l || bd.promoted l)
  | .other => true

/-- The cells at the entry. -/
def Body.entryCells (bd : Body) : Cells :=
  bd.entryLocals.foldl (fun s l => s.setIfInBounds l true) (Array.replicate bd.locals.size false)

/-- An annotation: the state at the start of each block, or `none` for a block
that the analysis does not reach. -/
abbrev CellAnn := Array (Option Cells)

/-- Block `i` keeps the rules with its state (`spec_cell_block_ok`). -/
def CellBlockOk (bd : Body) (ann : CellAnn) (i : Nat) (blk : Block) : Prop :=
  ∀ s, ann[i]? = some (some s) →
    s.size = bd.locals.size ∧ bd.opsOk s (bd.blockOps blk) = true ∧
    bd.exitOk (s.run (bd.blockOps blk)) blk.term.kind.exitClass = true ∧
    ∀ k ∈ blk.term.kind.succs, ∃ t, ann[k]? = some (some t) ∧
      Cells.Sub t (s.run (bd.blockOps blk))

/-- `ann` is a valid must annotation, and the body keeps V4, V5 and V6 with it
(`spec_cells_ok`). -/
def CellsOk (bd : Body) (ann : CellAnn) : Prop :=
  ann.size = bd.blocks.size ∧
  (∃ t, ann[bd.entry]? = some (some t) ∧ Cells.Sub t bd.entryCells) ∧
  ∀ i (h : i < bd.blocks.size), CellBlockOk bd ann i bd.blocks[i]

/-! ### The check -/

def Cells.subB (a c : Cells) : Bool :=
  a.size == c.size && (List.range a.size).all (fun i => !a.getD i false || c.has i)

theorem Cells.subB_sound (a c : Cells) (h : Cells.subB a c = true) : Cells.Sub a c := by
  unfold Cells.subB at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at h
  refine ⟨h.1, fun i hi ha => ?_⟩
  have := h.2 i hi
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi] at this
  simp [ha] at this
  exact this

def cellBlockOkB (bd : Body) (ann : CellAnn) (i : Nat) (blk : Block) : Bool :=
  match ann[i]? with
  | some (some s) =>
    let out := s.run (bd.blockOps blk)
    s.size == bd.locals.size && bd.opsOk s (bd.blockOps blk) &&
    bd.exitOk out blk.term.kind.exitClass &&
    blk.term.kind.succs.all (fun k => match ann[k]? with
      | some (some t) => Cells.subB t out
      | _ => false)
  | _ => true

theorem cellBlockOkB_sound (bd : Body) (ann : CellAnn) (i : Nat) (blk : Block)
    (h : cellBlockOkB bd ann i blk = true) : CellBlockOk bd ann i blk := by
  intro s hs
  unfold cellBlockOkB at h
  rw [hs] at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨hsz, hops⟩, hexit⟩, hsucc⟩ := h
  refine ⟨hsz, hops, hexit, fun k hk => ?_⟩
  have := hsucc k hk
  revert this
  cases hk' : ann[k]? with
  | none => simp
  | some o =>
    cases o with
    | none => simp
    | some t => intro ht; exact ⟨t, rfl, Cells.subB_sound _ _ ht⟩

/-- The check of an annotation. -/
def cellsOkB (bd : Body) (ann : CellAnn) : Bool :=
  ann.size == bd.blocks.size &&
  (match ann[bd.entry]? with
    | some (some t) => Cells.subB t bd.entryCells
    | _ => false) &&
  (List.range bd.blocks.size).all (fun i => match bd.blocks[i]? with
    | some blk => cellBlockOkB bd ann i blk
    | none => false)

theorem cellsOkB_sound (bd : Body) (ann : CellAnn) (h : cellsOkB bd ann = true) :
    CellsOk bd ann := by
  unfold cellsOkB at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨hsz, hentry⟩, hall⟩ := h
  refine ⟨hsz, ?_, fun i hi => ?_⟩
  · revert hentry
    cases he : ann[bd.entry]? with
    | none => simp
    | some o =>
      cases o with
      | none => simp
      | some t => intro ht; exact ⟨t, rfl, Cells.subB_sound _ _ ht⟩
  · have := hall i hi
    rw [Array.getElem?_eq_getElem hi] at this
    exact cellBlockOkB_sound bd ann i _ this

/-- The meet of two states: a cell on both sides. -/
def Cells.meet (a c : Cells) : Cells := Array.zipWith (· && ·) a c

/-- One round of the must analysis: each reached block gives its exit state to its
successors, and a successor keeps the meet. -/
def cellRound (bd : Body) (ann : CellAnn) : CellAnn := Id.run do
  let mut out := ann
  for i in [0:bd.blocks.size] do
    match ann[i]?, bd.blocks[i]? with
    | some (some s), some blk =>
      let x := s.run (bd.blockOps blk)
      for k in blk.term.kind.succs do
        match out[k]? with
        | some (some t) => out := out.set! k (some (t.meet x))
        | some none => out := out.set! k (some x)
        | none => pure ()
    | _, _ => pure ()
  return out

/-- The fixpoint of the analysis, by rounds. A state only loses cells, so at most
`blocks × (locals + 1) + 1` rounds change it. -/
def cellFix (bd : Body) : CellAnn :=
  let start : CellAnn := (Array.replicate bd.blocks.size none).set! bd.entry (some bd.entryCells)
  let rec go : Nat → CellAnn → CellAnn
    | 0, a => a
    | n + 1, a =>
      let a' := cellRound bd a
      if a' == a then a else go n a'
  go (bd.blocks.size * (bd.locals.size + 1) + 1) start

/-- The check of V4, V5 and V6: the fixpoint of the analysis keeps the rules. -/
def cellsOk (bd : Body) : Bool := cellsOkB bd (cellFix bd)

/-- If the check passes, a valid annotation exists. The analysis is not trusted: the
check of its result is the proof. -/
theorem cellsOk_sound (bd : Body) (h : cellsOk bd = true) : ∃ ann, CellsOk bd ann :=
  ⟨cellFix bd, cellsOkB_sound bd _ h⟩

end Weft.IR

/-! ### The meaning of V4 on the runs of a body

`ReachState bd b u`: some path of blocks from the entry reaches block `b` with the
cells `u` at its start. With a valid annotation, each such state has each cell of
the annotation (`reach_sub`), so each use of the block finds a cell
(`reach_uses_ok`). This is `bound_before_use` of the link (`proofs/link`).
-/

namespace Weft.IR

/-- The state at the start of a block on a path from the entry. -/
inductive ReachState (bd : Body) : BlockId → Cells → Prop where
  | entry : ReachState bd bd.entry bd.entryCells
  | next {b u blk k} : ReachState bd b u → bd.blocks[b]? = some blk →
      k ∈ blk.term.kind.succs → ReachState bd k (u.run (bd.blockOps blk))

/-- Each use of `ops` finds a cell, from state `s`. -/
def UsesOk : Cells → List CellOp → Prop
  | _, [] => True
  | s, op :: ops => (∀ l, op = .use l → s.has l = true) ∧ UsesOk (s.step op) ops

theorem Cells.has_eq (s : Cells) (l : Nat) :
    s.has l = if h : l < s.size then s[l] else false := by
  unfold Cells.has
  rw [Array.getD_eq_getD_getElem?]
  split
  · rename_i h; rw [Array.getElem?_eq_getElem h]; rfl
  · rename_i h; rw [Array.getElem?_eq_none (by omega)]; rfl

theorem Cells.sub_has {a c : Cells} (h : Cells.Sub a c) (l : Nat) (ha : a.has l = true) :
    c.has l = true := by
  rw [Cells.has_eq] at ha
  split at ha
  · rename_i hl; exact h.2 l hl ha
  · exact absurd ha (by simp)

theorem Cells.sub_trans {a b c : Cells} (h1 : Cells.Sub a b) (h2 : Cells.Sub b c) :
    Cells.Sub a c :=
  ⟨h1.1.trans h2.1, fun i hi ha => Cells.sub_has h2 i (by
    have := h1.2 i hi ha; exact this)⟩

theorem Cells.size_step (s : Cells) (op : CellOp) : (s.step op).size = s.size := by
  cases op <;> simp [Cells.step]

theorem Cells.has_step (s : Cells) (op : CellOp) (l : Nat) :
    (s.step op).has l =
      match op with
      | .use _ => s.has l
      | .live j => if j = l ∧ l < s.size then true else s.has l
      | .kill j => if j = l ∧ l < s.size then false else s.has l := by
  cases op with
  | use j => rfl
  | live j =>
    simp only [Cells.step, Cells.has_eq, Array.size_setIfInBounds]
    by_cases hl : l < s.size
    · simp only [hl, dite_true, Array.getElem_setIfInBounds, and_true]
    · simp [hl]
  | kill j =>
    simp only [Cells.step, Cells.has_eq, Array.size_setIfInBounds]
    by_cases hl : l < s.size
    · simp only [hl, dite_true, Array.getElem_setIfInBounds, and_true]
    · simp [hl]

theorem Cells.sub_step {a c : Cells} (h : Cells.Sub a c) (op : CellOp) :
    Cells.Sub (a.step op) (c.step op) := by
  refine ⟨by rw [Cells.size_step, Cells.size_step, h.1], fun i hi ha => ?_⟩
  have hi' : i < a.size := by rwa [Cells.size_step] at hi
  have ha' : (a.step op).has i = true := by
    rw [Cells.has_eq]; simp [hi, ha]
  rw [Cells.has_step] at ha' ⊢
  cases op with
  | use j => exact Cells.sub_has h i ha'
  | live j =>
    by_cases hj : j = i
    · simp [hj, ← h.1, hi']
    · simp only [hj, false_and, ite_false] at ha' ⊢; exact Cells.sub_has h i ha'
  | kill j =>
    by_cases hj : j = i
    · simp [hj, hi'] at ha'
    · simp only [hj, false_and, ite_false] at ha' ⊢; exact Cells.sub_has h i ha'

theorem Cells.sub_run {a c : Cells} (h : Cells.Sub a c) (ops : List CellOp) :
    Cells.Sub (a.run ops) (c.run ops) := by
  induction ops generalizing a c with
  | nil => exact h
  | cons op ops ih => exact ih (Cells.sub_step h op)

/-- With a valid annotation, the state of each reached block has each cell of the
annotation of the block. -/
theorem reach_sub {bd : Body} {ann : CellAnn} (hok : CellsOk bd ann) {b : BlockId} {u : Cells}
    (hr : ReachState bd b u) : ∃ t, ann[b]? = some (some t) ∧ Cells.Sub t u := by
  induction hr with
  | entry => exact hok.2.1
  | @next b u blk k _ hblk hk ih =>
    obtain ⟨t, ht, hsub⟩ := ih
    have hb : b < bd.blocks.size := by
      rcases Nat.lt_or_ge b bd.blocks.size with h | h
      · exact h
      · rw [Array.getElem?_eq_none h] at hblk; cases hblk
    have hblk' : bd.blocks[b] = blk := by
      rw [Array.getElem?_eq_getElem hb] at hblk; exact Option.some.inj hblk
    have := hok.2.2 b hb t ht
    rw [hblk'] at this
    obtain ⟨_, _, _, hsucc⟩ := this
    obtain ⟨t', ht', hsub'⟩ := hsucc k hk
    exact ⟨t', ht', Cells.sub_trans hsub' (Cells.sub_run hsub _)⟩

/-- `opsOk` from a smaller state gives the uses from a larger state. -/
theorem usesOk_of_opsOk {bd : Body} {t u : Cells} (hs : Cells.Sub t u) (ops : List CellOp)
    (h : bd.opsOk t ops = true) : UsesOk u ops := by
  induction ops generalizing t u with
  | nil => trivial
  | cons op ops ih =>
    simp only [Body.opsOk, Bool.and_eq_true] at h
    refine ⟨fun l hl => ?_, ih (Cells.sub_step hs op) h.2⟩
    subst hl
    exact Cells.sub_has hs l h.1

/-- V4 on the runs: if the check passes, each use in each block finds a cell on each
path from the entry. -/
theorem reach_uses_ok {bd : Body} (hc : cellsOk bd = true) {b : BlockId} {u : Cells}
    {blk : Block} (hr : ReachState bd b u) (hblk : bd.blocks[b]? = some blk) :
    UsesOk u (bd.blockOps blk) := by
  have hok := cellsOkB_sound bd _ hc
  obtain ⟨t, ht, hsub⟩ := reach_sub hok hr
  have hb : b < bd.blocks.size := by
    rcases Nat.lt_or_ge b bd.blocks.size with h | h
    · exact h
    · rw [Array.getElem?_eq_none h] at hblk; cases hblk
  have hblk' : bd.blocks[b] = blk := by
    rw [Array.getElem?_eq_getElem hb] at hblk; exact Option.some.inj hblk
  have := hok.2.2 b hb t ht
  rw [hblk'] at this
  exact usesOk_of_opsOk hsub _ this.2.1

end Weft.IR

/-! ## V10: unwind blocks, and V17: drop pairs -/

namespace Weft.IR

/-- A call of an extern function with an empty stated row and no intrinsic cannot
abort (`Cx::cannot_abort`). -/
def Program.cannotAbort (p : Program) : Callee → Bool
  | .Fn f _ => match p.fns[f]? with
    | some d => d.body.isNone && d.intrinsic.isNone &&
        (match d.stated_row with | some r => r.isEmpty | none => false)
    | none => false
  | .Value _ => false

/-- The terminator has the unwind block that V10 asks for. -/
def Program.unwindPresent (p : Program) (t : TermKind) : Bool :=
  !t.canAbort || t.unwindSucc.isSome ||
    (match t with | .Call callee .. => p.cannotAbort callee | _ => false)

/-- V10: each terminator that can abort has an `unwind` block, except a call that
cannot abort. -/
def UnwindsWf (p : Program) (bd : Body) : Prop :=
  ∀ blk ∈ bd.blocks.toList, p.unwindPresent blk.term.kind = true

def unwindsOk (p : Program) (bd : Body) : Bool :=
  bd.blocks.toList.all (fun blk => p.unwindPresent blk.term.kind)

theorem unwindsOk_iff (p : Program) (bd : Body) : unwindsOk p bd = true ↔ UnwindsWf p bd := by
  simp only [unwindsOk, UnwindsWf, List.all_eq_true]

/-- The place has a `Deref` step. -/
def Place.hasDeref (pl : Place) : Bool :=
  pl.proj.toList.any (fun | .Deref _ => true | _ => false)

/-- The statements keep V17: a `Drop(p)` is on a place with a `Deref`, and the next
statement is `Assign(p, _)`. -/
def dropsOkList : List Stmt → Bool
  | [] => true
  | s :: rest =>
    (match s.kind with
      | .Drop pl => pl.hasDeref &&
          (match rest with
            | n :: _ => (match n.kind with | .Assign q _ => decide (q = pl) | _ => false)
            | [] => false)
      | _ => true) && dropsOkList rest

/-- V17 as a property of the positions of a block. -/
def DropsWf (bd : Body) : Prop :=
  ∀ blk ∈ bd.blocks.toList, ∀ (j : Nat) (pl : Place) (hj : j < blk.stmts.size),
    blk.stmts[j].kind = .Drop pl →
      pl.hasDeref = true ∧ ∃ (h : j + 1 < blk.stmts.size) (r : Rvalue),
        blk.stmts[j + 1].kind = .Assign pl r

theorem dropsOkList_sound (l : List Stmt) (h : dropsOkList l = true) :
    ∀ (j : Nat) (pl : Place) (hj : j < l.length), l[j].kind = .Drop pl →
      pl.hasDeref = true ∧ ∃ (h : j + 1 < l.length) (r : Rvalue), l[j + 1].kind = .Assign pl r := by
  induction l with
  | nil => intro j _ hj; simp at hj
  | cons s rest ih =>
    intro j pl hj hd
    simp only [dropsOkList, Bool.and_eq_true] at h
    obtain ⟨hs, hr⟩ := h
    cases j with
    | zero =>
      simp only [List.getElem_cons_zero] at hd
      rw [hd] at hs
      simp only [Bool.and_eq_true] at hs
      obtain ⟨hdr, hn⟩ := hs
      refine ⟨hdr, ?_⟩
      cases rest with
      | nil => simp at hn
      | cons n rest' =>
        simp only at hn
        revert hn
        cases hk : n.kind with
        | Assign q r =>
          intro hq
          have : q = pl := of_decide_eq_true hq
          subst this
          exact ⟨by simp, r, by simpa using hk⟩
        | _ => simp
    | succ j =>
      simp only [List.getElem_cons_succ] at hd
      obtain ⟨h1, h2, r, h3⟩ := ih hr j pl (by simpa using hj) hd
      exact ⟨h1, by simpa using h2, r, by simpa using h3⟩

def dropsOk (bd : Body) : Bool := bd.blocks.toList.all (fun blk => dropsOkList blk.stmts.toList)

theorem dropsOk_sound (bd : Body) (h : dropsOk bd = true) : DropsWf bd := by
  intro blk hblk j pl hj hd
  simp only [dropsOk, List.all_eq_true] at h
  have := dropsOkList_sound _ (h blk hblk) j pl (by simpa using hj) (by simpa using hd)
  obtain ⟨h1, h2, r, h3⟩ := this
  exact ⟨h1, by simpa using h2, r, by simpa using h3⟩

/-! ## The rules of stage M1 together -/

/-- The rules of M1 for one body: V1 to V7, V10 and V17. -/
def BodyWf (p : Program) (bd : Body) : Prop :=
  EdgesWf bd ∧ (∃ ann, CellsOk bd ann) ∧ UnwindsWf p bd ∧ DropsWf bd

/-- The check of the rules of M1 for one body. -/
def bodyWf (p : Program) (bd : Body) : Bool :=
  edgesOk bd && cellsOk bd && unwindsOk p bd && dropsOk bd

theorem bodyWf_sound (p : Program) (bd : Body) (h : bodyWf p bd = true) : BodyWf p bd := by
  simp only [bodyWf, Bool.and_eq_true] at h
  obtain ⟨⟨⟨he, hc⟩, hu⟩, hd⟩ := h
  exact ⟨(edgesOk_iff bd).mp he, cellsOk_sound bd hc, (unwindsOk_iff p bd).mp hu,
    dropsOk_sound bd hd⟩

/-- The rules of M1 for each body of the program. -/
def ProgramWf (p : Program) : Prop := ∀ bd ∈ p.bodies.toList, BodyWf p bd

def programWf (p : Program) : Bool := p.bodies.toList.all (bodyWf p)

theorem programWf_sound (p : Program) (h : programWf p = true) : ProgramWf p := by
  intro bd hbd
  simp only [programWf, List.all_eq_true] at h
  exact bodyWf_sound p bd (h bd hbd)

/-- The first rule that body `bd` breaks, for the report of `weftir`. -/
def bodyBroken (p : Program) (bd : Body) : Option String :=
  if !edgesOk bd then some "V1, V2, V3 or V7 (edges)"
  else if !cellsOk bd then some "V4, V5 or V6 (cells)"
  else if !unwindsOk p bd then some "V10 (unwind block)"
  else if !dropsOk bd then some "V17 (drop pair)"
  else none

end Weft.IR
