/-
Vacuity guards of the Datalog evaluator (Track M, stage M3). `eval_correct` only
speaks about a run that gives a database, so these runs show that the evaluator
gives one on a small spec with recursion and negation, that it gives the right
tuples, and that it refuses a spec that is not range restricted or not stratified.
-/
import Weft.Spec.Datalog
import Weft.Spec.Gen

namespace Weft.Examples

open Weft.Spec

private def v (x : String) : Term := .var x
private def s (x : String) : Value := .sym x

/-- `path` is the closure of `edge`; `far(X, Y)` holds when `path(X, Y)` and not
`edge(X, Y)`. -/
private def small : Spec where
  rules := [
    ⟨⟨"path", [v "X", v "Y"]⟩, [.pos ⟨"edge", [v "X", v "Y"]⟩]⟩,
    ⟨⟨"path", [v "X", v "Z"]⟩, [.pos ⟨"path", [v "X", v "Y"]⟩, .pos ⟨"edge", [v "Y", v "Z"]⟩]⟩,
    ⟨⟨"far", [v "X", v "Y"]⟩,
      [.pos ⟨"path", [v "X", v "Y"]⟩, .neg ⟨"edge", [v "X", v "Y"]⟩, .ne (v "X") (v "Y")]⟩]
  strata := [["path"], ["far"]]
  arities := [("edge", 2), ("path", 2), ("far", 2)]

private def edges : List (String × Tuple) :=
  [("edge", [s "a", s "b"]), ("edge", [s "b", s "c"]), ("edge", [s "c", s "a"])]

private def has (d : Option DB) (r : String) (t : Tuple) : Bool :=
  match d with
  | some d => (d.rel r).contains t
  | none => false

#guard has (small.eval edges) "path" [s "a", s "a"]
#guard has (small.eval edges) "far" [s "a", s "c"]
#guard !has (small.eval edges) "far" [s "a", s "b"]
#guard !has (small.eval edges) "far" [s "a", s "a"]
#guard (small.eval edges).map (fun d => (d.rel "path").size) == some 9
#guard (small.eval edges).map (fun d => (d.rel "far").size) == some 3

/-- A head variable that no positive atom binds: not range restricted. -/
private def unsafeSpec : Spec :=
  { small with rules := [⟨⟨"path", [v "X", v "W"]⟩, [.pos ⟨"edge", [v "X", v "Y"]⟩]⟩] }

#guard (unsafeSpec.eval edges).isNone

/-- `far` in the stratum of `path`, and `path` negates `far`: not stratified. -/
private def unstratified : Spec :=
  { small with
    rules := small.rules ++ [⟨⟨"path", [v "X", v "Y"]⟩,
      [.pos ⟨"edge", [v "X", v "Y"]⟩, .neg ⟨"far", [v "X", v "Y"]⟩]⟩] }

#guard (unstratified.eval edges).isNone

-- The generated spec passes the checks of the evaluator.
#guard Gen.spec.rules.all Rule.wf && Gen.spec.stratOk

/-- The generated spec derives a W0301 error on a small set of facts: a reference
`v1` into `p1`, a write to `p1` at `n1`, a use of `v1` at `n2`. -/
private def w0301 : List (String × Tuple) :=
  [("place", [s "p0"]), ("place", [s "p1"]), ("parent", [s "p1", s "p0"]),
   ("unstable", [s "p1"]), ("points_into", [s "v1", s "p1"]),
   ("mutates_at", [s "n1", s "p0"]), ("cfg_edge", [s "n1", s "n2"]),
   ("uses", [s "v1", s "n2"])]

#guard has (Gen.spec.eval w0301) "error" [s "v1", s "n2"]

end Weft.Examples
