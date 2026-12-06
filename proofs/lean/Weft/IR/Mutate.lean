/-
Self-tests of the well-formedness check (Track M, stage M1 part 2): small changes to
a well-formed program that the check must reject. `weftir mutate` runs them on the
corpus.
-/
import Weft.IR.Wf

namespace Weft.IR.Mutate

/-- Replaces block `i` of body `b`. -/
def setBlock (p : Program) (b i : Nat) (blk : Block) : Program :=
  match p.bodies[b]? with
  | some bd => { p with bodies := p.bodies.set! b { bd with blocks := bd.blocks.set! i blk } }
  | none => p

/-- The first block of a body that satisfies `f`, with its index. -/
def findBlock (bd : Body) (f : Block → Bool) : Option (Nat × Block) :=
  (List.range bd.blocks.size).findSome? fun i =>
    match bd.blocks[i]? with
    | some blk => if f blk then some (i, blk) else none
    | none => none

/-- A `Goto` to a block that does not exist (V1). -/
def gotoMissing (p : Program) (b : Nat) (bd : Body) : Option Program := do
  let (i, blk) ← findBlock bd (fun blk => match blk.term.kind with | .Goto _ => true | _ => false)
  return setBlock p b i { blk with term := { kind := .Goto bd.blocks.size } }

/-- A normal block that goes to a cleanup block (V2). -/
def gotoCleanup (p : Program) (b : Nat) (bd : Body) : Option Program := do
  let (c, _) ← findBlock bd (·.cleanup)
  let (i, blk) ← findBlock bd (fun blk => !blk.cleanup &&
    (match blk.term.kind with | .Goto _ => true | _ => false))
  return setBlock p b i { blk with term := { kind := .Goto c } }

/-- A `Live` that goes away, of a local whose `Dead` uses its cell (V4). -/
def dropLive (p : Program) (b : Nat) (bd : Body) : Option Program := do
  let usedByDead (l : Nat) := bd.blocks.any (fun blk => blk.stmts.any
    (fun s => match s.kind with | .Dead m => m == l | _ => false))
  let pick (blk : Block) : Option Nat := blk.stmts.toList.findIdx? (fun s => match s.kind with
    | .Live l => !bd.promoted l && !bd.foreign l && usedByDead l
    | _ => false)
  let (i, blk) ← findBlock bd (fun blk => (pick blk).isSome)
  let j ← pick blk
  return setBlock p b i { blk with stmts := blk.stmts.eraseIdxIfInBounds j }

/-- A call that can abort loses its `unwind` block (V10). -/
def dropUnwind (p : Program) (b : Nat) (bd : Body) : Option Program := do
  let (i, blk) ← findBlock bd (fun blk => match blk.term.kind with
    | .Call callee _ _ _ _ (some _) => !p.cannotAbort callee
    | _ => false)
  match blk.term.kind with
  | .Call callee args dest caps next _ =>
    return setBlock p b i { blk with term := { kind := .Call callee args dest caps next none } }
  | _ => none

/-- The mutations, with their names. -/
def all : List (String × (Program → Nat → Body → Option Program)) :=
  [("goto-missing", gotoMissing), ("goto-cleanup", gotoCleanup),
   ("drop-live", dropLive), ("drop-unwind", dropUnwind)]

/-- Runs each mutation on the first body where it applies. Returns the number of
mutations that applied and the names of those that the check did not reject. -/
def run (p : Program) : Nat × List String := Id.run do
  let mut applied := 0
  let mut missed : List String := []
  for (name, m) in all do
    let found := (List.range p.bodies.size).findSome? fun b =>
      match p.bodies[b]? with
      | some bd => m p b bd
      | none => none
    match found with
    | some q =>
      applied := applied + 1
      if programWf q then missed := missed ++ [name]
    | none => pure ()
  return (applied, missed)

end Weft.IR.Mutate
