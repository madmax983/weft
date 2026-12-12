/-
The init analysis of the IR (Track M, stage M5): each read of a local finds a value
in it, on each path from the entry.

A local has a value after an assignment of the whole local, and loses it at `Live`,
`Dead`, a move of the local or of a part of it, and a `Drop`. The analysis works on
whole locals, so the first move of a part ends the value of the whole local: a
later read of another part is out of this part (a body with partial moves is out
of the fragment of M5). The state is the `Cells` of `Weft.IR.Wf`: `use l` is a read,
`kill l` ends the value, and `kill l; live l` gives it a value. So the lemmas of the
cells (`Cells.sub_run`) hold here too.

The analysis is not trusted: `initOkB` checks an annotation, and `initOk_sound`
gives a valid one. `reach_init_ok` gives the meaning on the runs: each read finds a
value on each path from the entry.
-/
import Weft.IR.Wf

namespace Weft.IR

/-- A read of a place: its local and its index locals. -/
def Place.readOps (p : Place) : List CellOp :=
  .use p.local :: p.proj.toList.filterMap (fun | .Index i => some (.use i) | _ => none)

/-- The value of local `l` is set. -/
def setOps (l : LocalId) : List CellOp := [.kill l, .live l]

/-- The ops of an operand: a read, and the end of the value for a move. -/
def Operand.initOps : Operand → List CellOp
  | .Copy p => p.readOps
  | .Move p => p.readOps ++ [.kill p.local]
  | .Const _ => []

def operandsInit (os : Array Operand) : List CellOp := os.toList.flatMap Operand.initOps

/-- The ops of an rvalue. -/
def Rvalue.initOps : Rvalue → List CellOp
  | .Use o | .Unary _ _ o => o.initOps
  | .Binary _ _ x y | .Iter (.Range x y) => x.initOps ++ y.initOps
  | .Ref p | .Iter (.Elems p) | .Len p | .Discriminant p | .ClosureIs p _ => p.readOps
  | .Aggregate _ ops | .Concat ops => operandsInit ops

/-- The write of a destination: a whole local gets a value; a part needs the value of
the local. -/
def Place.writeOps (p : Place) : List CellOp :=
  if p.proj.isEmpty then setOps p.local else p.readOps

/-- The ops of a statement. -/
def StmtKind.initOps : StmtKind → List CellOp
  | .Live l | .Dead l => [.kill l]
  | .Assign p rv => rv.initOps ++ p.writeOps
  | .Drop p => p.readOps ++ [.kill p.local]
  | .Consume p => p.readOps ++ (if p.proj.isEmpty then [.kill p.local] else [])
  | .Bounds p o => p.readOps ++ o.initOps
  | .Mention p => if p.proj.isEmpty then [] else p.readOps
  | .Print ops => operandsInit ops
  | .Uninit _ | .UnwindValue _ _ | .UnwindKont _ => []

/-- The ops of a terminator before it leaves the block. -/
def TermKind.initOps (ret : LocalId) : TermKind → List CellOp
  | .Switch on _ _ => on.initOps
  | .Return => [.use ret]
  | .Call callee args _ _ _ _ =>
    (match callee with | .Value o => o.initOps | .Fn .. => []) ++ operandsInit args
  | .Perform cap _ args _ _ _ =>
    (match cap with | .Local p => p.readOps | .Row _ => []) ++ operandsInit args
  | .Resume kont arg _ _ _ => kont.readOps ++ arg.initOps
  | .ScopeWait scope _ _ _ => scope.readOps
  | .Spawn _ scope task _ _ => scope.initOps ++ task.initOps
  | .Join task _ _ _ | .Detach task _ => task.initOps
  | .Fork _ branches _ _ _ => operandsInit branches
  | .Assert cond _ _ => cond.initOps
  | .IterNext iter _ _ _ => iter.readOps
  | .Goto _ | .UnwindExit | .Unreachable | .Handle .. | .Scope .. => []

/-- The ops of the edge to successor `k`: the destination of the terminator gets its
value on the normal edge. -/
def TermKind.edgeOps (t : TermKind) (k : BlockId) : List CellOp :=
  let dest : Option Place := match t with
    | .Call _ _ d _ next _ => if next = some k then some d else none
    | .Perform _ _ _ d next _ | .Resume _ _ d next _ | .Handle _ d next _
    | .Scope _ d next _ | .Join _ d next _ | .Fork _ _ d next _ | .IterNext _ d next _ =>
      if next = k then some d else none
    | .Spawn _ _ _ d next => if next = k then d else none
    | _ => none
  match dest with
  | some d => d.writeOps
  | none => []

/-- The ops of a block. -/
def Body.initBlockOps (bd : Body) (blk : Block) : List CellOp :=
  blk.stmts.toList.flatMap (fun s => s.kind.initOps) ++ blk.term.kind.initOps bd.ret

/-- The locals with a value at the entry: the cells of the entry but the result. -/
def Body.entryInit (bd : Body) : Cells :=
  bd.entryCells.setIfInBounds bd.ret false

/-- Each read of `ops` finds a value, from state `s` (as `Body.opsOk`, with no rule
for `live`). -/
def readsOk : Cells → List CellOp → Bool
  | _, [] => true
  | s, op :: ops =>
    (match op with | .use l => s.has l | _ => true) && readsOk (s.step op) ops

/-- Block `i` keeps the init rule with its state. -/
def InitBlockOk (bd : Body) (ann : CellAnn) (i : Nat) (blk : Block) : Prop :=
  ∀ s, ann[i]? = some (some s) →
    s.size = bd.locals.size ∧ readsOk s (bd.initBlockOps blk) = true ∧
    ∀ k ∈ blk.term.kind.succs, ∃ t, ann[k]? = some (some t) ∧
      readsOk (s.run (bd.initBlockOps blk)) (blk.term.kind.edgeOps k) = true ∧
      Cells.Sub t ((s.run (bd.initBlockOps blk)).run (blk.term.kind.edgeOps k))

/-- `ann` is a valid init annotation. -/
def InitOk (bd : Body) (ann : CellAnn) : Prop :=
  ann.size = bd.blocks.size ∧
  (∃ t, ann[bd.entry]? = some (some t) ∧ Cells.Sub t bd.entryInit) ∧
  ∀ i (h : i < bd.blocks.size), InitBlockOk bd ann i bd.blocks[i]

/-! ### The check -/

def initBlockOkB (bd : Body) (ann : CellAnn) (i : Nat) (blk : Block) : Bool :=
  match ann[i]? with
  | some (some s) =>
    let out := s.run (bd.initBlockOps blk)
    s.size == bd.locals.size && readsOk s (bd.initBlockOps blk) &&
    blk.term.kind.succs.all (fun k => match ann[k]? with
      | some (some t) =>
        readsOk out (blk.term.kind.edgeOps k) && Cells.subB t (out.run (blk.term.kind.edgeOps k))
      | _ => false)
  | _ => true

theorem initBlockOkB_sound (bd : Body) (ann : CellAnn) (i : Nat) (blk : Block)
    (h : initBlockOkB bd ann i blk = true) : InitBlockOk bd ann i blk := by
  intro s hs
  unfold initBlockOkB at h
  rw [hs] at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨⟨hsz, hops⟩, hsucc⟩ := h
  refine ⟨hsz, hops, fun k hk => ?_⟩
  have := hsucc k hk
  revert this
  cases hk' : ann[k]? with
  | none => simp
  | some o =>
    cases o with
    | none => simp
    | some t =>
      intro ht
      simp only [Bool.and_eq_true] at ht
      exact ⟨t, rfl, ht.1, Cells.subB_sound _ _ ht.2⟩

def initOkB (bd : Body) (ann : CellAnn) : Bool :=
  ann.size == bd.blocks.size &&
  (match ann[bd.entry]? with
    | some (some t) => Cells.subB t bd.entryInit
    | _ => false) &&
  (List.range bd.blocks.size).all (fun i => match bd.blocks[i]? with
    | some blk => initBlockOkB bd ann i blk
    | none => false)

theorem initOkB_sound (bd : Body) (ann : CellAnn) (h : initOkB bd ann = true) :
    InitOk bd ann := by
  unfold initOkB at h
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
    exact initBlockOkB_sound bd ann i _ this

/-- One round of the must analysis. -/
def initRound (bd : Body) (ann : CellAnn) : CellAnn := Id.run do
  let mut out := ann
  for i in [0:bd.blocks.size] do
    match ann[i]?, bd.blocks[i]? with
    | some (some s), some blk =>
      let x := s.run (bd.initBlockOps blk)
      for k in blk.term.kind.succs do
        let y := x.run (blk.term.kind.edgeOps k)
        match out[k]? with
        | some (some t) => out := out.set! k (some (t.meet y))
        | some none => out := out.set! k (some y)
        | none => pure ()
    | _, _ => pure ()
  return out

/-- The fixpoint of the analysis, by rounds. -/
def initFix (bd : Body) : CellAnn :=
  let start : CellAnn := (Array.replicate bd.blocks.size none).set! bd.entry (some bd.entryInit)
  let rec go : Nat → CellAnn → CellAnn
    | 0, a => a
    | n + 1, a =>
      let a' := initRound bd a
      if a' == a then a else go n a'
  go (bd.blocks.size * (bd.locals.size + 1) + 1) start

/-- The init check of a body. -/
def initOk (bd : Body) : Bool := initOkB bd (initFix bd)

theorem initOk_sound (bd : Body) (h : initOk bd = true) : ∃ ann, InitOk bd ann :=
  ⟨initFix bd, initOkB_sound bd _ h⟩

/-! ### The meaning on the runs -/

/-- The state at the start of a block on a path from the entry. -/
inductive InitReach (bd : Body) : BlockId → Cells → Prop where
  | entry : InitReach bd bd.entry bd.entryInit
  | next {b u blk k} : InitReach bd b u → bd.blocks[b]? = some blk →
      k ∈ blk.term.kind.succs →
      InitReach bd k ((u.run (bd.initBlockOps blk)).run (blk.term.kind.edgeOps k))

theorem readsOk_sub {t u : Cells} (hs : Cells.Sub t u) (ops : List CellOp)
    (h : readsOk t ops = true) : readsOk u ops = true := by
  induction ops generalizing t u with
  | nil => rfl
  | cons op ops ih =>
    simp only [readsOk, Bool.and_eq_true] at h ⊢
    refine ⟨?_, ih (Cells.sub_step hs op) h.2⟩
    cases op with
    | use l => exact Cells.sub_has hs l h.1
    | live _ | kill _ => rfl

/-- With a valid annotation, the state of each reached block has each value of the
annotation of the block. -/
theorem init_reach_sub {bd : Body} {ann : CellAnn} (hok : InitOk bd ann) {b : BlockId}
    {u : Cells} (hr : InitReach bd b u) : ∃ t, ann[b]? = some (some t) ∧ Cells.Sub t u := by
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
    obtain ⟨_, _, hsucc⟩ := this
    obtain ⟨t', ht', _, hsub'⟩ := hsucc k hk
    exact ⟨t', ht', Cells.sub_trans hsub' (Cells.sub_run (Cells.sub_run hsub _) _)⟩

/-- The init rule on the runs: if the check passes, each read of each block, and of
each edge, finds a value on each path from the entry. -/
theorem reach_init_ok {bd : Body} (hc : initOk bd = true) {b : BlockId} {u : Cells}
    {blk : Block} (hr : InitReach bd b u) (hblk : bd.blocks[b]? = some blk) :
    readsOk u (bd.initBlockOps blk) = true ∧
    ∀ k ∈ blk.term.kind.succs,
      readsOk (u.run (bd.initBlockOps blk)) (blk.term.kind.edgeOps k) = true := by
  obtain ⟨ann, hok⟩ := initOk_sound bd hc
  obtain ⟨t, ht, hsub⟩ := init_reach_sub hok hr
  have hb : b < bd.blocks.size := by
    rcases Nat.lt_or_ge b bd.blocks.size with h | h
    · exact h
    · rw [Array.getElem?_eq_none h] at hblk; cases hblk
  have hblk' : bd.blocks[b] = blk := by
    rw [Array.getElem?_eq_getElem hb] at hblk; exact Option.some.inj hblk
  have := hok.2.2 b hb t ht
  rw [hblk'] at this
  obtain ⟨_, hops, hsucc⟩ := this
  refine ⟨readsOk_sub hsub _ hops, fun k hk => ?_⟩
  obtain ⟨_, _, hr', _⟩ := hsucc k hk
  exact readsOk_sub (Cells.sub_run hsub _) _ hr'

end Weft.IR
