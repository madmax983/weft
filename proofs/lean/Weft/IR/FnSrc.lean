/-
A source of the value of a function local (Track M, stage M7). It is not a type of
`crates/weft-ir`: the checker computes the sources (`Weft.Safety.fnSrcs`), and
`Tys.pars` holds the sources of the function parameters (`Weft.Safety.withPars`).
-/
import Lean.Data.Json

namespace Weft.IR

open Lean (ToJson FromJson)

/-- A source of the value of a function local: a function item (a `FnId`) or a closure
(a `ClosureId`). -/
inductive FnSrc where
  | item (f : Nat)
  | clo (c : Nat)
  deriving DecidableEq, Repr, ToJson, FromJson

end Weft.IR
