/-
Weft Track M: the core IR, its machine and the proof of M-SAFE in Lean 4.
See `docs/adr/0018-lean-language-soundness.md` and `docs/plan/lean-soundness.md`.
-/
import Weft.Util.Assoc
import Weft.IR.Syntax
import Weft.IR.Json
import Weft.IR.Wf
import Weft.IR.Typed
import Weft.IR.Init
import Weft.IR.Mutate
import Weft.Sem.Value
import Weft.Sem.Machine
import Weft.Spec.Datalog
import Weft.Spec.Gen
import Weft.Spec.Facts
import Weft.Examples.Datalog
import Weft.Examples.Typed
import Weft.Examples.Init
import Weft.Facts.FactsOf
import Weft.Examples.FactsOf
import Weft.Safety.Triple
import Weft.Safety.Place
import Weft.Safety.Term
import Weft.Safety.VTy
import Weft.Safety.Frame
import Weft.Safety.Bufs
import Weft.Safety.Own
import Weft.Safety.Drop
import Weft.Safety.Targets
import Weft.Safety.OwnOf
import Weft.Safety.Inv
import Weft.Safety.Path
import Weft.Safety.Show
import Weft.Safety.Rv
import Weft.Safety.Uses
import Weft.Safety.RvMove
import Weft.Safety.RefStmt
import Weft.Safety.RefWrite
import Weft.Safety.Stmt
import Weft.Safety.Block
import Weft.Safety.Return
import Weft.Safety.Foot
import Weft.Safety.Entry
import Weft.Safety.Stack
import Weft.Safety.ProgCheck
import Weft.Safety.Task
import Weft.Safety.Run
