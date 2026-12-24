/-
`FactsOf` (Track M, stage M4 part 2): the facts of a component describe its IR.

`weft facts --frame` prints the IR that the facts are of, and for each component its
facts and its frame: the node of each IR location (`frame_node`), the locals that the
variables hold parts of (`frame_owner`) and the root place of each local
(`frame_root`). The frame is the map of `docs/ir.md` 6.2 and 6.3.

Each template of `docs/ir.md` 6.4 that this file states gives a list of requirements.
A requirement is a list of facts, and the facts meet it if they hold one of them.
`FactsOf` is the proposition that the facts meet each requirement; `missing` is its
decision procedure (`missing_eq_nil_iff`).

The templates of this part, on the normal path (abort destination 0):

* T-USE: an operand `copy q` or `move q` at a node uses a variable of the local of `q`;
  not a later bind of a pattern (`laterBind`). After a copy of another part of the same
  local by the pattern (`copyBinds`), the fact that this copy moves the variable meets
  the requirement too: a copy of a `once` closure is a move (`docs/ir.md` 5.22).
* T-READ: such an operand with no `Deref` in `q` reads a place at or below the root
  of the local of `q` (not a capture operand of a closure aggregate).
* T-MOVE: `move q` of a whole local whose type is not plain data (`STy.notCopy`)
  moves a variable of the local. A move of plain data is a copy (oracle D1).
* T-DEAD: `Dead l` ends a variable of `l`: `scope_end` on a normal block,
  `unwound_at` on a cleanup block.
* T-NEXT: the node of a statement has an edge to a node of the next statement (or of
  the terminator) of the block.
* T-GOTO: the node of a `Goto` has an edge to a node of the first location of its
  target.

The templates do not cover an operand of a local of the environment of a closure
(`Env`, `Upvar`, `CopyEnv`): its variables and places are those of the maker.

Each template applies only where the frame names the local (it has a variable or a
root): the facts give no variable to a local that no rule reads. The templates apply
only to the blocks that the analysis reaches (`frame_reached`): a block with no state
of the analysis gets no facts but its edges. That the machine does not reach such a
block either is a claim of the analysis; a later stage proves it.
-/
import Weft.IR.Syntax
import Weft.IR.Typed
import Weft.Spec.Facts
import Std.Data.HashSet

namespace Weft.Facts

open Weft.IR
open Weft.Spec (Value Tuple)

/-- The location of a terminator in `frame_node`. -/
def termAt : Nat := 4294967295

/-- A node of the frame. -/
structure FNode where
  node : Nat
  body : Nat
  block : Nat
  loc : Nat
  phase : String
  dest : Nat
  deriving Repr, BEq, Inhabited

/-- The frame of one component. -/
structure Frame where
  nodes : List FNode := []
  /-- `(v, body, local)`: variable `v` holds a part of the local. -/
  owners : List (Nat × Nat × Nat) := []
  /-- `(p, body, local)`: place `p` is the root of the local. -/
  roots : List (Nat × Nat × Nat) := []
  /-- `(child, parent)` of the `parent` facts. -/
  parents : List (Nat × Nat) := []
  /-- `(body, block)`: the analysis reaches the block, and its templates ran. -/
  reached : List (Nat × Nat) := []
  deriving Inhabited

/-- One fact. -/
abbrev Fact := String × Tuple

/-- A requirement: the facts must hold one of these. -/
abbrev Req := List Fact

def nodeV (n : Nat) : Value := .sym s!"n{n}"
def varV (v : Nat) : Value := .sym s!"v{v}"
def placeV (p : Nat) : Value := .sym s!"p{p}"

/-- The nodes of a location on the normal path, in phase `main`. -/
def Frame.mainAt (fr : Frame) (b blk loc : Nat) : List Nat :=
  (fr.nodes.filter fun x => x.body == b && x.block == blk && x.loc == loc &&
    x.phase == "main" && x.dest == 0).map (·.node)

/-- The nodes of a location on the normal path, in any phase. -/
def Frame.allAt (fr : Frame) (b blk loc : Nat) : List Nat :=
  (fr.nodes.filter fun x => x.body == b && x.block == blk && x.loc == loc && x.dest == 0).map
    (·.node)

def Frame.varsOf (fr : Frame) (b l : Nat) : List Nat :=
  (fr.owners.filter fun (_, b', l') => b' == b && l' == l).map (·.1)

def Frame.rootOf (fr : Frame) (b l : Nat) : Option Nat :=
  (fr.roots.find? fun (_, b', l') => b' == b && l' == l).map (·.1)

/-- The places at or below place `p`: the closure of `parent` under `p`. `fuel`
bounds the depth. -/
def Frame.below (fr : Frame) : Nat → Nat → List Nat
  | 0, p => [p]
  | fuel + 1, p =>
    p :: (fr.parents.filter (·.2 == p)).flatMap fun (c, _) => fr.below fuel c

/-! ## The templates -/

def operandPlace : Operand → Option (Place × Bool)
  | .Copy q => some (q, false)
  | .Move q => some (q, true)
  | .Const _ => none

def hasDeref (q : Place) : Bool :=
  q.proj.any fun | .Deref _ => true | _ => false

/-- A local of the environment of a closure: α names its places with the places of
the maker, so the templates of this part do not cover it. -/
def envLocal (bd : Body) (l : Nat) : Bool :=
  match bd.locals[l]? with
  | some d =>
    match d.kind with
    | .Env | .Upvar _ | .CopyEnv _ => true
    | _ => false
  | none => false

/-- T-USE at the nodes `ns` for the variables `vs`: one of the variables has a use at the
node, or one of the nodes `moved` moved it before (`copyBinds`). -/
def useReqs (vs ns moved : List Nat) : List Req :=
  ns.map fun n =>
    let uses : Req := vs.map fun v => ("uses", [varV v, nodeV n])
    let before : Req := vs.flatMap fun v => moved.map fun m => ("moved_at", [varV v, nodeV m])
    uses ++ before

/-- T-USE, T-READ and T-MOVE for operand `o` at the nodes `ns` of body `b`. -/
def operandReqs (tys : Tys) (bd : Body) (fr : Frame) (b : Nat) (ns : List Nat) (o : Operand) (reads : Bool := true) (uses : Bool := true)
    (moved : List Nat := []) : List Req :=
  match operandPlace o with
  | none => []
  | some (q, mv) =>
    if envLocal bd q.local then [] else
    let vs := fr.varsOf b q.local
    let use : List Req :=
      if vs.isEmpty || !uses then [] else useReqs vs ns moved
    let read : List Req :=
      match fr.rootOf b q.local with
      | some r =>
        if hasDeref q || !reads then []
        else ns.map fun n => (fr.below 16 r).map fun a => ("reads_at", [nodeV n, placeV a])
      | none => []
    let move : List Req :=
      let notCopy := match bd.locals[q.local]? with
        | some d => STy.notCopy tys 32 (.mk d.ty []) == some true
        | none => false
      if mv && q.proj.isEmpty && !vs.isEmpty && notCopy then
        ns.map fun n => vs.map fun v => ("moved_at", [varV v, nodeV n])
      else []
    use ++ read ++ move

/-- The operands of a statement that T-USE covers, each with `true` if T-READ covers
it too. The capture operands of a closure aggregate read nothing at the aggregate:
the run of the closure reads them. -/
def stmtOps : StmtKind → List (Operand × Bool)
  | .Assign _ rv =>
    match rv with
    | .Use o | .Unary _ _ o => [(o, true)]
    | .Binary _ _ a b => [(a, true), (b, true)]
    | .Aggregate (.Closure _) os => os.toList.map (·, false)
    | .Aggregate _ os | .Concat os => os.toList.map (·, true)
    | _ => []
  | .Print os => os.toList.map (·, true)
  | _ => []

/-- Two projections are disjoint: neither is a prefix of the other. -/
def disjoint (a c : Array Proj) : Bool :=
  !(a.toList.isPrefixOf c.toList || c.toList.isPrefixOf a.toList)

/-- A statement that the binds of a pattern can have between them, or a bind. -/
def bindStep : StmtKind → Bool
  | .Live _ | .Dead _ | .Consume _ => true
  | .Assign _ (.Use (.Move _)) | .Assign _ (.Use (.Copy _)) | .Assign _ (.Ref _) => true
  | _ => false

/-- The part of a local that a statement moves for a pattern: `move q` or `Consume q`
of a part. -/
def movedPart : StmtKind → Option Place
  | .Assign _ (.Use (.Move q)) | .Consume q => if q.proj.isEmpty then none else some q
  | _ => none

/-- T-USE exception: a bind of part `q` of a pattern after the bind that moved another
part of the same local (`docs/ir.md` 5.13; `pattern_bind` of the fact generator). The
binds of a pattern are one move of the local: the later binds do not use `S(l)`,
else the use would read a moved value. The statements before statement `j` back to
the earlier bind must all be binds or `Live`, `Dead`, `Consume`. -/
def laterBind (sts : List Stmt) (j : Nat) (q : Place) : Bool :=
  let before := (sts.take j).reverse
  let run := before.takeWhile fun st => bindStep st.kind
  !q.proj.isEmpty && run.any fun st =>
    match movedPart st.kind with
    | some q' => q'.local == q.local && disjoint q.proj q'.proj
    | none => false

/-- The statements before statement `j` that copy another part of the local of `q` for
the same pattern. A copy of a part that can be a `once` closure moves the part
(`docs/ir.md` 5.22, stage F12), and the IR keeps `copy`. Only the facts say which copy
that is (`moved_at` at the node of the copy), so these copies are not in `laterBind`:
with no such fact, the bind at `j` must have its use. -/
def copyBinds (sts : List Stmt) (j : Nat) (q : Place) : List Nat :=
  let run := (sts.take j).reverse.takeWhile fun st => bindStep st.kind
  if q.proj.isEmpty then [] else
  (List.range run.length).filterMap fun i =>
    match run[i]? with
    | some st =>
      match st.kind with
      | .Assign d (.Use (.Copy q')) =>
        if d.proj.isEmpty && !q'.proj.isEmpty && q'.local == q.local && disjoint q.proj q'.proj
        then some (j - 1 - i) else none
      | _ => none
    | none => none

/-- The requirements of statement `j` of block `blk` of body `b`. -/
def stmtReqs (tys : Tys) (bd : Body) (fr : Frame) (b blk : Nat) (cleanup : Bool)
    (sts : List Stmt) (j : Nat) (st : Stmt) (nextAt : Nat) : List Req :=
  let ns := fr.mainAt b blk j
  let ops := (stmtOps st.kind).flatMap fun (o, r) =>
    let later := match st.kind, operandPlace o with
      | .Assign d (.Use _), some (q, _) => d.proj.isEmpty && laterBind sts j q
      | _, _ => false
    let moved := match st.kind, operandPlace o with
      | .Assign d (.Use _), some (q, _) =>
        if d.proj.isEmpty then (copyBinds sts j q).flatMap (fr.mainAt b blk) else []
      | _, _ => []
    operandReqs tys bd fr b ns o r (!later) moved
  let dead : List Req :=
    match st.kind with
    | .Dead l =>
      let vs := fr.varsOf b l
      if vs.isEmpty then []
      else ns.map fun n => vs.map fun v =>
        (if cleanup then "unwound_at" else "scope_end", [varV v, nodeV n])
    | _ => []
  let succ := fr.allAt b blk nextAt
  let next : List Req :=
    if succ.isEmpty then [] else ns.map fun n => succ.map fun m => ("cfg_edge", [nodeV n, nodeV m])
  ops ++ dead ++ next

/-- The first location of block `blk`. -/
def firstAt (bd : Body) (blk : Nat) : Nat :=
  match bd.blocks[blk]? with
  | some x => if x.stmts.isEmpty then termAt else 0
  | none => termAt

/-- The requirements of the terminator of block `blk` of body `b`. -/
def termReqs (tys : Tys) (fr : Frame) (bd : Body) (b blk : Nat) (k : TermKind) : List Req :=
  let ns := fr.mainAt b blk termAt
  match k with
  | .Goto t =>
    let succ := fr.allAt b t (firstAt bd t)
    if succ.isEmpty then [] else ns.map fun n => succ.map fun m => ("cfg_edge", [nodeV n, nodeV m])
  | .Switch o _ _ => operandReqs tys bd fr b ns o
  | _ => []

/-- The requirements of body `b`. -/
def bodyReqs (tys : Tys) (fr : Frame) (b : Nat) (bd : Body) : List Req :=
  (List.range bd.blocks.size).flatMap fun blk =>
    match bd.blocks[blk]? with
    | none => []
    | some x =>
      if !fr.reached.contains (b, blk) then [] else
      let n := x.stmts.size
      let sts := (List.range n).flatMap fun j =>
        match x.stmts[j]? with
        | some st => stmtReqs tys bd fr b blk x.cleanup x.stmts.toList j st (if j + 1 < n then j + 1 else termAt)
        | none => []
      sts ++ termReqs tys fr bd b blk x.term.kind

/-- The bodies that a frame names. -/
def Frame.bodies (fr : Frame) : List Nat :=
  (fr.nodes.map (·.body)).eraseDups

/-- The requirements of a component. -/
def required (tys : Tys) (prog : Program) (fr : Frame) : List Req :=
  fr.bodies.flatMap fun b =>
    match prog.bodies[b]? with
    | some bd => bodyReqs tys fr b bd
    | none => []

/-! ## The relation and its decision procedure -/

/-- The facts `facts` meet requirement `r`. -/
def Meets (facts : List Fact) (r : Req) : Prop := ∃ f ∈ r, f ∈ facts

/-- `FactsOf`: the facts meet each requirement of the templates of this part. -/
def FactsOf (tys : Tys) (prog : Program) (fr : Frame) (facts : List Fact) : Prop :=
  ∀ r ∈ required tys prog fr, Meets facts r

/-- The requirements that the facts do not meet. `mem` is the membership test of the
facts (a hash set in `weftir factsof`). -/
def missing (tys : Tys) (prog : Program) (fr : Frame) (mem : Fact → Bool) : List Req :=
  (required tys prog fr).filter fun r => !r.any mem

/-- The decision procedure: no requirement is missing exactly when `FactsOf` holds,
for a membership test `mem` of the facts. -/
theorem missing_eq_nil_iff (tys : Tys) (prog : Program) (fr : Frame) (facts : List Fact)
    (mem : Fact → Bool) (hmem : ∀ f, mem f = true ↔ f ∈ facts) :
    missing tys prog fr mem = [] ↔ FactsOf tys prog fr facts := by
  unfold missing FactsOf
  rw [List.filter_eq_nil_iff]
  refine forall_congr' fun r => imp_congr_right fun _ => ?_
  simp only [Bool.not_eq_true', Bool.not_eq_false, List.any_eq_true, Meets]
  constructor
  · rintro ⟨f, hf, hm⟩; exact ⟨f, hf, (hmem f).mp hm⟩
  · rintro ⟨f, hf, hm⟩; exact ⟨f, hf, (hmem f).mpr hm⟩

/-- `FactsOf` holds for more facts too: a template only asks for facts. -/
theorem factsOf_mono (tys : Tys) (prog : Program) (fr : Frame) (facts more : List Fact)
    (h : FactsOf tys prog fr facts) (hsub : ∀ f ∈ facts, f ∈ more) : FactsOf tys prog fr more := by
  intro r hr
  obtain ⟨f, hf, hin⟩ := h r hr
  exact ⟨f, hf, hsub f hin⟩

/-- A fact that is the only fact of a requirement that the facts hold: if it goes,
the check finds the loss. -/
theorem drop_found (tys : Tys) (prog : Program) (fr : Frame) (facts : List Fact) (r : Req)
    (hr : r ∈ required tys prog fr) (f : Fact)
    (honly : ∀ g ∈ r, g ∈ facts → g = f) :
    ¬ FactsOf tys prog fr (facts.filter (· != f)) := by
  intro h
  obtain ⟨g, hg, hin⟩ := h r hr
  have hgf := honly g hg (List.mem_filter.mp hin).1
  have := (List.mem_filter.mp hin).2
  simp [hgf] at this

/-! ## Reading the frame -/

def natOf : Value → Option Nat
  | .int i => if i ≥ 0 then some i.toNat else none
  | .sym s =>
    match s.toList with
    | c :: rest => if c == 'n' || c == 'v' || c == 'p' then (String.ofList rest).toNat? else none
    | [] => none

def strOf : Value → Option String
  | .sym s => some s
  | .int _ => none

/-- Splits the facts of a block of `weft facts --frame` into the facts and the frame. -/
def readFrame (all : Array Fact) : Frame × List Fact := Id.run do
  let mut fr : Frame := {}
  let mut facts : List Fact := []
  for (rel, t) in all.toList.reverse do
    match rel, t with
    | "frame_node", [n, b, blk, loc, ph, d] =>
      match natOf n, natOf b, natOf blk, natOf loc, strOf ph, natOf d with
      | some n, some b, some blk, some loc, some ph, some d =>
        fr := { fr with nodes := ⟨n, b, blk, loc, ph, d⟩ :: fr.nodes }
      | _, _, _, _, _, _ => pure ()
    | "frame_owner", [v, b, l] =>
      match natOf v, natOf b, natOf l with
      | some v, some b, some l => fr := { fr with owners := (v, b, l) :: fr.owners }
      | _, _, _ => pure ()
    | "frame_reached", [b, blk] =>
      match natOf b, natOf blk with
      | some b, some blk => fr := { fr with reached := (b, blk) :: fr.reached }
      | _, _ => pure ()
    | "frame_root", [p, b, l] =>
      match natOf p, natOf b, natOf l with
      | some p, some b, some l => fr := { fr with roots := (p, b, l) :: fr.roots }
      | _, _, _ => pure ()
    | _, _ =>
      if rel == "parent" then
        match t with
        | [c, p] =>
          match natOf c, natOf p with
          | some c, some p => fr := { fr with parents := (c, p) :: fr.parents }
          | _, _ => pure ()
        | _ => pure ()
      facts := (rel, t) :: facts
  return (fr, facts)

end Weft.Facts
