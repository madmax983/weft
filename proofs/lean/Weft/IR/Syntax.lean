/-
The core IR of Weft in Lean (Track M, stage M1).

Each type copies a type of `crates/weft-ir` (`docs/ir.md` 3.2) with the same names,
so that the JSON form of `weft ir --json` (`crates/weft-ir/src/json.rs`) reads with
the derived `FromJson`. A constructor with unnamed fields reads `{"Name": v}` (one
field) or `{"Name": [a, b]}` (more fields); a constructor with named fields reads
`{"Name": {"field": v}}`; a constructor with no fields reads `"Name"`. These are the
forms of `serde`. An id is a number. The source origins are not in the JSON form.

`Weft.IR.Json.version` must equal `weft_ir::json::VERSION`.
-/
import Lean.Data.Json
import Weft.IR.FnSrc

namespace Weft.IR

open Lean (ToJson FromJson)

/-! ## Ids -/

abbrev BodyId := Nat
abbrev BlockId := Nat
abbrev LocalId := Nat
abbrev FnId := Nat
abbrev ClosureId := Nat
abbrev HandlerId := Nat
abbrev ScopeId := Nat
abbrev TestId := Nat
abbrev SpawnId := Nat
abbrev OpIdx := Nat
abbrev FieldIdx := Nat
abbrev VariantIdx := Nat
abbrev SplitId := Nat
abbrev CapEnvId := Nat
abbrev TyId := Nat
abbrev AdtId := Nat
abbrev EffectId := Nat

/-! ## Types (`crates/weft-ir/src/ty.rs`) -/

inductive IntTy where
  | U8 | U16 | U32 | U64 | Usize | I8 | I16 | I32 | I64
  deriving Repr, BEq, DecidableEq, ToJson, FromJson

structure FnTy where
  params : Array TyId
  ret : TyId
  row : Option (Array EffectId)
  deriving Repr, BEq, ToJson, FromJson

inductive Ty where
  | Unit
  | Bool
  | Never
  | Int : IntTy → Ty
  | Tuple : Array TyId → Ty
  | Array : TyId → Nat → Ty
  | Slice : TyId → Ty
  | Ref : TyId → Ty
  | Adt : AdtId → Array TyId → Ty
  | Fn : FnTy → Ty
  | Param : Nat → Ty
  | Scope
  | Cap : EffectId → Ty
  | Cont : TyId → TyId → Ty
  | Iter : TyId → Ty
  deriving Repr, BEq, ToJson, FromJson

inductive Lang where
  | Vec | Box | Rc | Weak | String | Duration | Task | Scope | Ptr
  deriving Repr, BEq, DecidableEq, ToJson, FromJson

inductive ExternDeref where
  | Stable | Unstable | Group
  deriving Repr, BEq, DecidableEq, ToJson, FromJson

structure FieldDecl where
  name : String
  ty : TyId
  place : Bool
  deriving Repr, BEq, ToJson, FromJson

structure VariantDecl where
  name : String
  fields : Array TyId
  deriving Repr, BEq, ToJson, FromJson

inductive AdtKind where
  | Struct : Array FieldDecl → AdtKind
  | Enum : Array VariantDecl → AdtKind
  | Extern (elem_unstable : Option Bool) (deref : Option ExternDeref)
  deriving Repr, BEq, ToJson, FromJson

structure PropRow where
  always : Bool
  params : Array Nat
  deriving Repr, BEq, ToJson, FromJson

structure AdtDecl where
  name : String
  generics : Nat
  kind : AdtKind
  lang : Option Lang
  linear : Bool
  on_abort : Option String
  has_on_abort : Bool
  immovable : Bool
  copy : Bool
  nonportable : Bool
  props : Array PropRow
  deriving Repr, BEq, ToJson, FromJson

structure OpDecl where
  name : String
  params : Array TyId
  ret : TyId
  multi : Bool
  deriving Repr, BEq, ToJson, FromJson

structure EffectDecl where
  name : String
  identity : String
  ops : Array OpDecl
  deriving Repr, BEq, ToJson, FromJson

/-- The properties of a local (`ty.rs`, `Props`). -/
structure Props where
  copy : Bool
  linear : Bool
  on_abort : Bool
  once : Bool
  immovable : Bool
  nonportable : Bool
  uniq : Bool
  callable : Bool
  generic : Bool
  holds_refs : Bool
  deriving Repr, BEq, ToJson, FromJson

/-- The type table: the type of each `TyId`, in order. -/
structure Tys where
  tys : Array Ty
  adts : Array AdtDecl
  effects : Array EffectDecl
  /-- The type of each field of the environment of each closure, where the IR verifier
  finds it (`weft_ir::verify::env_tys`). -/
  envs : Array (Array (Option TyId))
  /-- The sources of the parameters of each function type (M7 part 4): the function
  values that the calls of the program can give to a parameter of the type. The JSON
  form does not have this field: the checker computes it (`Weft.Safety.withPars`). The
  machine does not read it. -/
  pars : Option (Array (TyId × List FnSrc)) := none
  deriving Repr, BEq, FromJson

/-- The JSON form of the type table, with no `pars` field. -/
instance : ToJson Tys where
  toJson t := Lean.Json.mkObj [("tys", Lean.toJson t.tys), ("adts", Lean.toJson t.adts),
    ("effects", Lean.toJson t.effects), ("envs", Lean.toJson t.envs)]

/-! ## Places and operands (`place.rs`) -/

inductive DerefKind where
  | Ref | Box | Rc
  deriving Repr, BEq, DecidableEq, ToJson, FromJson

inductive Side where
  | Left | Right
  deriving Repr, BEq, DecidableEq, ToJson, FromJson

inductive Proj where
  | Deref : DerefKind → Proj
  | Field : FieldIdx → Proj
  | Variant : VariantIdx → Proj
  | Index : LocalId → Proj
  | Elems
  | Split : SplitId → Side → Proj
  deriving Repr, BEq, DecidableEq, ToJson, FromJson

structure Place where
  «local» : LocalId
  proj : Array Proj
  deriving Repr, BEq, DecidableEq, Inhabited, ToJson, FromJson

inductive Const where
  | Unit
  | Bool : Bool → Const
  | Int : Int → IntTy → Const
  | Str : String → Const
  | Duration : Nat → Const
  | Fn : FnId → Array TyId → Const
  deriving Repr, BEq, ToJson, FromJson

inductive Operand where
  | Copy : Place → Operand
  | Move : Place → Operand
  | Const : Const → Operand
  deriving Repr, BEq, ToJson, FromJson

/-! ## Statements (`stmt.rs`) -/

inductive BinOp where
  | Add | Sub | Mul | Div | Rem | Eq | Ne | Lt | Le | Gt | Ge
  deriving Repr, BEq, DecidableEq, ToJson, FromJson

inductive UnOp where
  | Neg | Not
  deriving Repr, BEq, DecidableEq, ToJson, FromJson

inductive AggKind where
  | Tuple
  | Array
  | Vec
  | Struct : TyId → AggKind
  | Variant : TyId → VariantIdx → AggKind
  | Closure : ClosureId → AggKind
  deriving Repr, BEq, ToJson, FromJson

inductive IterSource where
  | Elems : Place → IterSource
  | Range : Operand → Operand → IterSource
  deriving Repr, BEq, ToJson, FromJson

inductive Rvalue where
  | Use : Operand → Rvalue
  | Ref : Place → Rvalue
  | Binary : BinOp → Option IntTy → Operand → Operand → Rvalue
  | Unary : UnOp → Option IntTy → Operand → Rvalue
  | Aggregate : AggKind → Array Operand → Rvalue
  | Len : Place → Rvalue
  | Discriminant : Place → Rvalue
  | ClosureIs : Place → Array ClosureId → Rvalue
  | Concat : Array Operand → Rvalue
  | Iter : IterSource → Rvalue
  deriving Repr, BEq, ToJson, FromJson

inductive UnwindAction where
  | OnAbort : FnId → UnwindAction
  | Drop
  | Fault
  deriving Repr, BEq, ToJson, FromJson

inductive StmtKind where
  | Live : LocalId → StmtKind
  | Dead : LocalId → StmtKind
  | Assign : Place → Rvalue → StmtKind
  | Drop : Place → StmtKind
  | Consume : Place → StmtKind
  | Uninit : Place → StmtKind
  | Bounds : Place → Operand → StmtKind
  | Mention : Place → StmtKind
  | Print : Array Operand → StmtKind
  | UnwindValue : Place → UnwindAction → StmtKind
  | UnwindKont : LocalId → StmtKind
  deriving Repr, BEq, ToJson, FromJson

structure Stmt where
  kind : StmtKind
  deriving Repr, BEq, ToJson, FromJson

/-! ## Terminators (`term.rs`) -/

inductive CapOperand where
  | Local : Place → CapOperand
  | Row : EffectId → CapOperand
  deriving Repr, BEq, ToJson, FromJson

inductive CapArgs where
  | Lexical : CapEnvId → CapArgs
  | Root
  deriving Repr, BEq, ToJson, FromJson

inductive Callee where
  | Fn : FnId → Array TyId → Callee
  | Value : Operand → Callee
  deriving Repr, BEq, ToJson, FromJson

inductive TermKind where
  | Goto : BlockId → TermKind
  | Switch (on : Operand) (arms : Array (Nat × BlockId)) (otherwise : BlockId)
  | Return
  | UnwindExit
  | Unreachable
  | Call (callee : Callee) (args : Array Operand) (dest : Place) (caps : CapArgs)
      (next : Option BlockId) (unwind : Option BlockId)
  | Perform (cap : CapOperand) (op : OpIdx) (args : Array Operand) (dest : Place)
      (next : BlockId) (unwind : Option BlockId)
  | Resume (kont : Place) (arg : Operand) (dest : Place) (next : BlockId)
      (unwind : Option BlockId)
  | Handle (handler : HandlerId) (dest : Place) (next : BlockId) (unwind : Option BlockId)
  | Scope (scope : ScopeId) (dest : Place) (next : BlockId) (unwind : Option BlockId)
  | ScopeWait (scope : Place) (orphans : Array LocalId) (next : BlockId)
      (unwind : Option BlockId)
  | Spawn (site : SpawnId) (scope : Operand) (task : Operand) (dest : Option Place)
      (next : BlockId)
  | Join (task : Operand) (dest : Place) (next : BlockId) (unwind : Option BlockId)
  | Detach (task : Operand) (next : BlockId)
  | Fork (sites : Array SpawnId) (branches : Array Operand) (dest : Place) (next : BlockId)
      (unwind : Option BlockId)
  | Assert (cond : Operand) (next : BlockId) (unwind : Option BlockId)
  | IterNext (iter : Place) (dest : Place) (next : BlockId) (done : BlockId)
  deriving Repr, BEq, ToJson, FromJson

structure Term where
  kind : TermKind
  deriving Repr, BEq, ToJson, FromJson

structure Block where
  stmts : Array Stmt
  term : Term
  cleanup : Bool
  deriving Repr, BEq, ToJson, FromJson

/-! ## Bodies (`body.rs`) -/

inductive BodyKind where
  | Fn : FnId → BodyKind
  | Test : TestId → BodyKind
  | Closure : ClosureId → BodyKind
  | Clause : HandlerId → OpIdx → BodyKind
  | Handled : HandlerId → BodyKind
  | Scope : ScopeId → BodyKind
  deriving Repr, BEq, ToJson, FromJson

inductive TempKind where
  | Operand | Callee | Receiver | Scrutinee | Borrowed | Promoted | Discarded | Value
  deriving Repr, BEq, DecidableEq, ToJson, FromJson

inductive LocalKind where
  | Return
  | Param : Nat → LocalKind
  | Env
  | User
  | Temp : TempKind → LocalKind
  | Iterator
  | Cap : EffectId → LocalKind
  | Kont : Bool → LocalKind
  | ScopeCap
  | TaskResult : SpawnId → LocalKind
  | Upvar : LocalId → LocalKind
  | CopyEnv : ClosureId → LocalKind
  deriving Repr, BEq, ToJson, FromJson

structure LocalDecl where
  ty : TyId
  kind : LocalKind
  name : Option String
  props : Props
  in_place : Bool
  deriving Repr, BEq, ToJson, FromJson

structure Body where
  kind : BodyKind
  parent : Option BodyId
  locals : Array LocalDecl
  ret : LocalId
  params : Array LocalId
  caps : Array (EffectId × LocalId)
  kont : Option (LocalId × Bool)
  blocks : Array Block
  entry : BlockId
  unwind_exit : BlockId
  cap_env : CapEnvId
  deriving Repr, BEq, ToJson, FromJson

/-! ## Declarations (`decl.rs`) -/

inductive Intrinsic where
  | SimRun | WithTimeout
  deriving Repr, BEq, DecidableEq, ToJson, FromJson

structure FnDecl where
  name : String
  body : Option BodyId
  params : Array TyId
  ret : TyId
  generics : Nat
  stated_row : Option (Array EffectId)
  intrinsic : Option Intrinsic
  deriving Repr, BEq, ToJson, FromJson

inductive CaptureMode where
  | ByRef | ByMove | Kept | Cap | Kont
  deriving Repr, BEq, DecidableEq, ToJson, FromJson

structure Capture where
  source : Place
  mode : CaptureMode
  deriving Repr, BEq, ToJson, FromJson

structure ClosureDecl where
  body : BodyId
  maker : BodyId
  captures : Array Capture
  once : Bool
  cap_env : CapEnvId
  deriving Repr, BEq, ToJson, FromJson

structure HandlerDecl where
  effect : EffectId
  clauses : Array (OpIdx × BodyId)
  handled : BodyId
  site : BodyId
  multi : Bool
  deriving Repr, BEq, ToJson, FromJson

structure ScopeDecl where
  body : BodyId
  site : BodyId
  deriving Repr, BEq, ToJson, FromJson

inductive FanJoin where
  | Unit | List | Tree
  deriving Repr, BEq, DecidableEq, ToJson, FromJson

structure FanPart where
  part : Nat
  size : Option Nat
  deriving Repr, BEq, ToJson, FromJson

/-- The items of a parallel chain (ADR 0029): the capture of each source (`part`) with the
capture of its chunk size, the capture of the index, and the join. The machine starts one
task for each item (`fanItems`, stage F3). -/
structure Fan where
  parts : Array FanPart
  index : Option Nat
  join : FanJoin
  deriving Repr, BEq, ToJson, FromJson

structure SpawnDecl where
  scope : Option ScopeId
  fork : Bool
  fan : Option Fan
  deriving Repr, BEq, ToJson, FromJson

structure CapEnv where
  parent : Option CapEnvId
  adds : Array (EffectId × Place)
  deriving Repr, BEq, ToJson, FromJson

structure TestDecl where
  name : String
  body : BodyId
  deriving Repr, BEq, ToJson, FromJson

structure CopyRegion where
  body : BodyId
  entry : BlockId
  blocks : Array BlockId
  env : CapEnvId
  value : Place
  closure : ClosureId
  sole : Bool
  env_local : Option LocalId
  env_fns : Array (Nat × ClosureId)
  also : Array ClosureId
  kont : Option Nat
  slot : Option LocalId
  deriving Repr, BEq, ToJson, FromJson

structure DispatchArm where
  closures : Array ClosureId
  test : BlockId
  entry : BlockId
  region : Option Nat
  killable : Bool
  deriving Repr, BEq, ToJson, FromJson

structure Dispatch where
  body : BodyId
  value : Place
  arms : Array DispatchArm
  miss : BlockId
  deriving Repr, BEq, ToJson, FromJson

structure ResumeRun where
  body : BodyId
  block : BlockId
  closure : ClosureId
  kont : Nat
  deriving Repr, BEq, ToJson, FromJson

structure ResumeHandle where
  handler : HandlerId
  clause : BodyId
  deriving Repr, BEq, ToJson, FromJson

structure CopiedCall where
  body : BodyId
  block : BlockId
  call : TermKind
  closure : Option ClosureId
  value : Option LocalId
  also : Array ClosureId
  deriving Repr, BEq, ToJson, FromJson

structure Program where
  bodies : Array Body
  fns : Array FnDecl
  closures : Array ClosureDecl
  handlers : Array HandlerDecl
  scopes : Array ScopeDecl
  spawns : Array SpawnDecl
  cap_envs : Array CapEnv
  tests : Array TestDecl
  regions : Array CopyRegion
  dispatches : Array Dispatch
  resume_runs : Array ResumeRun
  resume_handles : Array ResumeHandle
  unrun : Array ClosureId
  copied_calls : Array CopiedCall
  first_copy : Option Nat
  deriving Repr, BEq, ToJson, FromJson

/-- A user `extern fn` (`weft_ir::json::UserExtern`). The runtime has no code
for it: a call gives the default value of its result type. -/
structure UserExtern where
  f : FnId
  /-- The signature states `Blocking`: a call runs on the blocking pool. -/
  blocking : Bool
  deriving Repr, BEq, ToJson, FromJson

/-- The JSON document of `weft ir --json`. -/
structure Doc where
  version : Nat
  /-- No root handlers (`--no-runtime`). -/
  no_runtime : Bool
  /-- The user `extern fn` items. -/
  user_externs : Array UserExtern
  tys : Tys
  program : Program
  deriving Repr, BEq, ToJson, FromJson

end Weft.IR
