/-
Read the JSON form of `weft ir --json` (Track M, stage M1).
-/
import Weft.IR.Syntax

namespace Weft.IR.Json

open Lean (Json FromJson ToJson fromJson? toJson)

/-- The version of the JSON form that this reader knows (`weft_ir::json::VERSION`). -/
def version : Nat := 2

/-- Reads a document. Fails on a parse error, a shape error or another version. -/
def parseDoc (text : String) : Except String Doc := do
  let j ← Json.parse text
  let d : Doc ← fromJson? j
  if d.version != version then
    throw s!"the JSON form has version {d.version}; this reader knows version {version}"
  return d

/-- Reads a document and writes it again. The result is `ok` only if the two JSON
values are equal: the reader keeps each field of the form. -/
def roundTrip (text : String) : Except String Doc := do
  let j ← Json.parse text
  let d ← parseDoc text
  let back := toJson d
  if back.compress != j.compress then
    throw "the JSON form changes when Lean reads it and writes it again"
  return d

/-- The number of blocks of all bodies. -/
def blockCount (p : Program) : Nat :=
  p.bodies.foldl (fun n b => n + b.blocks.size) 0

end Weft.IR.Json
