/-
The Lean machine for the core IR (Track M, stage M2). It runs function items,
closures, places, references, `Vec`, `Box` and `Rc` buffers, aggregates, `match`,
loops and iterators, `assert` and `print`, and effects: `handle`, `perform`,
`resume` of a `once` continuation, the abort of a continuation, cleanup chains,
linear values and `on abort`. `multi` continuations and tasks come in the next
parts: a program that reaches one of them stops with `unsupported`, and the
differential test counts it out.

The stack holds code frames and marks, as `machine::Frame` does: a `handle` mark,
a clause mark with its continuation, and an unwinding. A value that a frame gets
(a call result, a `resume` value) goes to the destination of the terminator that
the frame waits at (`Frame.pending`).

The machine is a small-step machine: `step` runs one statement or one terminator
of the top frame, or one step of an unwinding. `run` repeats it with fuel.
-/
import Weft.Sem.Value
import Weft.IR.Wf

namespace Weft.Sem

open Weft.IR

/-- Why a run stops before the end. -/
inductive Stop where
  /-- A defined stop of the language: a failed `assert`, an index out of bounds, an
  integer overflow, a division by zero, a `match` with no arm. -/
  | fault (msg : String)
  /-- Undefined behavior: a read of a freed allocation, a value of a wrong shape, a
  read of a moved value. M-SAFE says that no checked program comes here. -/
  | ub (msg : String)
  /-- The program uses a construct that this part of the machine does not run. -/
  | unsupported (what : String)
  /-- The fuel ran out. -/
  | fuel
  deriving Repr, BEq, Inhabited

/-- Where a value that a frame gets goes: the destination of the terminator
that the frame waits at, and the next block (`none`: the callee cannot return). -/
structure Ret where
  dest : Place
  next : Option BlockId
  deriving Repr, Inhabited

/-- A frame: one run of one body. -/
structure Frame where
  body : BodyId
  block : BlockId
  /-- The index of the next statement; the size of the statements is the terminator. -/
  stmt : Nat
  /-- The cell of each local, if it has one. A whole upvar local has the cell of
  the local of the site. -/
  cells : Array (Option Addr)
  /-- The terminator that the frame waits at: where a value goes when it comes. -/
  pending : Option Ret := none
  /-- The environment local of a closure body, and each upvar local that views a
  closure environment: field `k` is cell `k` of the array. -/
  views : List (LocalId × Array Addr) := []
  /-- The environment local of each copy region, and the place of its closure
  value: `e.k` is capture cell `k` of that value. -/
  copyEnvs : List (LocalId × Place) := []
  /-- The cells that a closure moved a capture into, which this frame took. -/
  owned : List Addr := []
  /-- The lexical handlers. -/
  henv : HEnv := []
  /-- The handlers of the frame at the entry of each open copy region, the
  innermost first. -/
  saved : List HEnv := []
  /-- The frame runs its cleanup chain (unwind mode, `docs/ir.md` 8.2). -/
  chain : Bool := false
  deriving Repr, Inhabited

/-- How a handled body or a clause names a local of its site. -/
inductive Bind where
  /-- The cell of a local. -/
  | cell (a : Addr)
  /-- The capture cells of a closure environment (a view). -/
  | view (cells : Array Addr)
  deriving Repr, Inhabited

/-- One clause of a handler: the operation, the body and its upvar locals. -/
structure Clause where
  op : OpIdx
  body : BodyId
  binds : List (LocalId × Bind)
  deriving Repr, Inhabited

/-- What happens when an unwinding ends (`After`). -/
inductive After where
  /-- Give a value to the frame below. -/
  | deliver (v : Val)
  /-- End the run with a failure. -/
  | fail (msg : String)
  deriving Repr, Inhabited

/-- One frame of the stack (`machine::Frame`). -/
inductive SFrame where
  | code (f : Frame)
  /-- A `handle` mark: the delimiter of a continuation. -/
  | handle (id : Nat) (clauses : List Clause) (outer : HEnv)
  /-- A running clause and its continuation. -/
  | clause (k : Nat)
  /-- An unwinding: the frames that remain (the innermost first), the linear
  values that wait for `on abort`, and what happens at the end. -/
  | unwind (frames : List SFrame) (aborts : List Val) (after : After)
  deriving Repr, Inhabited

/-- The state of a continuation (`ContState`). -/
inductive ContSt where
  | fresh | resumed | dropped
  deriving Repr, BEq, Inhabited

/-- A captured continuation: its frames, the innermost first (the mark last). -/
structure ContRec where
  multi : Bool
  st : ContSt
  frames : List SFrame
  deriving Repr, Inhabited

/-- The state of a linear value (`LinState`). -/
inductive LinSt where
  | live | consumed | aborted
  deriving Repr, BEq, Inhabited

/-- The state of the machine. -/
structure State where
  heap : Array (Option Val)
  /-- The strong count of each `Rc` allocation. -/
  strong : Array Nat
  /-- The cells that a closure keeps (`CaptureMode::Kept`): the end of the
  variable does not end them, so the closure can read them later. -/
  kept : Array Bool := #[]
  /-- The cells that a closure value holds for a `ByRef`, `Cap` or copied `Kont`
  capture (`SlotKind::Capture`): a copy of a `multi` continuation copies them. -/
  capture : Array Bool := #[]
  /-- The stack, the top first. -/
  frames : List SFrame
  conts : Array ContRec := #[]
  /-- Each linear value: its state, and if its type has `on abort`. -/
  lins : Array (LinSt × Bool) := #[]
  /-- The next handler instance. -/
  nextId : Nat := 0
  out : Array String
  steps : Nat
  deriving Inhabited

/-- The program and its types. -/
structure Env where
  prog : Program
  tys : Tys
  /-- No root handlers (`--no-runtime`). -/
  noRuntime : Bool := false

abbrev M := ExceptT Stop (StateM State)

def fault {α} (m : String) : M α := throw (.fault m)
def ub {α} (m : String) : M α := throw (.ub m)
def unsupported {α} (m : String) : M α := throw (.unsupported m)

/-! ## The heap -/

def alloc (v : Val) : M Addr := do
  let s ← get
  set { s with
    heap := s.heap.push (some v), strong := s.strong.push 0
    kept := s.kept.push false, capture := s.capture.push false }
  return s.heap.size

def free (a : Addr) : M Unit :=
  modify fun s => { s with heap := s.heap.set! a none }

def load (p : Ptr) : M Val := do
  match (← get).heap[p.addr]? with
  | some (some v) => match v.get? p.path with
    | some x => return x
    | none => ub s!"a path that the value does not have ({repr p.path})"
  | _ => ub "a read of a freed allocation (a dangling reference)"

def store (p : Ptr) (x : Val) : M Unit := do
  let s ← get
  match s.heap[p.addr]? with
  | some (some v) => match v.set? p.path x with
    | some v' => set { s with heap := s.heap.set! p.addr (some v') }
    | none => ub "a write to a path that the value does not have"
  | _ => ub "a write to a freed allocation (a dangling reference)"

/-- Frees the buffers that a value owns: a `Vec` buffer and a `Box`, and the
buffers inside them. An `Rc` buffer stays: other handles can share it. -/
partial def dropVal (v : Val) : M Unit := do
  match v with
  | .tuple vs | .strct _ vs _ | .enm _ _ vs | .list vs => for x in vs do dropVal x
  | .vec a | .boxed a =>
    match (← get).heap[a]? with
    | some (some inner) => dropVal inner; free a
    | _ => pure ()
  | .rc a =>
    let n := (← get).strong.getD a 0
    modify fun s => { s with strong := s.strong.set! a (n - 1) }
    if n == 1 then
      match (← get).heap[a]? with
      | some (some inner) => dropVal inner
      | _ => pure ()
  | _ => pure ()

/-! ## Frames and places -/

def top : M Frame := do
  match (← get).frames with
  | .code f :: _ => return f
  | _ => ub "no code frame on top"

def setTop (f : Frame) : M Unit :=
  modify fun s => match s.frames with
    | .code _ :: fs => { s with frames := .code f :: fs }
    | _ => s

def push (f : SFrame) : M Unit :=
  modify fun s => { s with frames := f :: s.frames }

def pop : M (Option SFrame) := do
  match (← get).frames with
  | f :: fs => modify (fun s => { s with frames := fs }); return some f
  | [] => return none

def body (env : Env) (b : BodyId) : M Body :=
  match env.prog.bodies[b]? with
  | some bd => return bd
  | none => ub s!"no body b{b}"

def cellOf (l : LocalId) : M Addr := do
  match (← top).cells[l]? with
  | some (some a) => return a
  | _ => ub s!"local _{l} has no cell"

/-- Follows references, boxes and `Rc` handles to a value that is not one. -/
partial def derefVal (v : Val) : M Val := do
  match v with
  | .ref p => derefVal (← load p)
  | .boxed a | .rc a => derefVal (← load ⟨a, []⟩)
  | x => return x

def intOf (v : Val) : M Int := do
  match ← derefVal v with
  | .int i => return i
  | _ => ub "an integer was expected"

/-- The run-time place of an IR place. -/
partial def evalPlace (pl : Place) : M Ptr := do
  let f ← top
  let (start, rest) ← match f.copyEnvs.lookup pl.local, pl.proj.toList with
    | some v, .Field k :: rest =>
      match ← load (← evalPlace v) with
      | .closure _ cells _ _ => match cells[k]? with
        | some a => pure ((⟨a, []⟩ : Ptr), rest)
        | none => ub "a copy environment names no capture cell"
      | _ => ub "the value of a copy region is not a closure"
    | some _, _ => ub "the environment of a copy region is used as a whole"
    | none, proj =>
      match f.views.lookup pl.local, proj with
      | some caps, .Field k :: rest => match caps[k]? with
        | some a => pure (⟨a, []⟩, rest)
        | none => ub s!"the environment has no capture {k}"
      | some _, _ => ub "the environment is used as a whole"
      | none, _ => pure (⟨← cellOf pl.local, []⟩, proj)
  let mut p : Ptr := start
  for pr in rest do
    match pr with
    | .Field i => p := { p with path := p.path ++ [i] }
    | .Variant k =>
      match ← load p with
      | .enm _ k' _ => if k != k' then fault "this value is another variant: it has no such field"
      | _ => ub "a variant step on a value that is not an enum"
    | .Deref .Ref =>
      match ← load p with
      | .ref q => p := q
      | _ => ub "a dereference of a value that is not a reference"
    | .Deref .Box | .Deref .Rc =>
      match ← load p with
      | .boxed a | .rc a => p := ⟨a, []⟩
      | .ref q => match ← load q with
        | .boxed a | .rc a => p := ⟨a, []⟩
        | _ => ub "a dereference of a value that is not a box"
      | _ => ub "a dereference of a value that is not a box"
    | .Index l =>
      let i ← intOf (← load ⟨← cellOf l, []⟩)
      match ← derefVal (← load p) with
      | .vec a =>
        if i < 0 then fault "a negative index"
        p := ⟨a, [i.toNat]⟩
      | .slice a lo _ =>
        if i < 0 then fault "a negative index"
        p := ⟨a, [lo + i.toNat]⟩
      | _ => ub "an index of a value that is not a Vec"
    | .Elems => pure ()
    | .Split .. => unsupported "a split place"
  return p

/-- The elements of a `Vec` or a slice place: its buffer and the range. -/
def elemsOf (v : Val) : M (Addr × Nat × Nat) := do
  match ← derefVal v with
  | .vec a => match ← load ⟨a, []⟩ with
    | .list vs => return (a, 0, vs.length)
    | _ => ub "a Vec buffer that is not a list"
  | .slice a lo hi => return (a, lo, hi)
  | _ => ub "elements of a value that is not a Vec"

/-! ## Values -/

def readOperand (o : Operand) : M Val := do
  match o with
  | .Copy pl => load (← evalPlace pl)
  | .Move pl =>
    let p ← evalPlace pl
    let v ← load p
    store p .moved
    return v
  | .Const c => match c with
    | .Unit => return .unit
    | .Bool b => return .bool b
    | .Int i _ => return .int i
    | .Str s => return .str s
    | .Duration ms => return .dur ms
    | .Fn f _ => return .fnItem f

def intTyRange : IntTy → Int × Int
  | .U8 => (0, 255) | .U16 => (0, 65535) | .U32 => (0, 4294967295)
  | .U64 | .Usize => (0, 18446744073709551615)
  | .I8 => (-128, 127) | .I16 => (-32768, 32767) | .I32 => (-2147483648, 2147483647)
  | .I64 => (-9223372036854775808, 9223372036854775807)

def checkInt (t : Option IntTy) (i : Int) : M Val := do
  -- The interpreter keeps an integer in an `i64`.
  if i < -9223372036854775808 || i > 9223372036854775807 then fault "integer overflow"
  match t with
  | some t =>
    let (lo, hi) := intTyRange t
    if i < lo || i > hi then fault "integer overflow"
    return .int i
  | none => return .int i

/-- Structural equality of two values (the interpreter compares through references). -/
partial def valEq (a b : Val) : M Bool := do
  let a ← derefVal a
  let b ← derefVal b
  match a, b with
  | .unit, .unit => return true
  | .bool x, .bool y => return x == y
  | .int x, .int y => return x == y
  | .str x, .str y => return x == y
  | .dur x, .dur y => return x == y
  | .tuple xs, .tuple ys | .strct _ xs _, .strct _ ys _ | .list xs, .list ys =>
    if xs.length != ys.length then return false
    for (x, y) in xs.zip ys do
      unless ← valEq x y do return false
    return true
  | .enm _ k xs, .enm _ l ys =>
    if k != l || xs.length != ys.length then return false
    for (x, y) in xs.zip ys do
      unless ← valEq x y do return false
    return true
  | .vec p, .vec q => valEq (← load ⟨p, []⟩) (← load ⟨q, []⟩)
  | _, _ => unsupported "an equality of these values"

def binary (op : BinOp) (t : Option IntTy) (a b : Val) : M Val := do
  match op with
  | .Eq => return .bool (← valEq a b)
  | .Ne => return .bool !(← valEq a b)
  | _ =>
  match ← derefVal a, ← derefVal b with
  | .int x, .int y =>
    match op with
    | .Add => checkInt t (x + y)
    | .Sub => checkInt t (x - y)
    | .Mul => checkInt t (x * y)
    | .Div => if y == 0 then fault "division by zero" else checkInt t (x.tdiv y)
    | .Rem => if y == 0 then fault "division by zero" else checkInt t (x.tmod y)
    | .Lt => return .bool (x < y)
    | .Le => return .bool (x ≤ y)
    | .Gt => return .bool (x > y)
    | .Ge => return .bool (x ≥ y)
    | _ => ub "a bad operator"
  | .dur x, .dur y =>
    match op with
    | .Add => return .dur (x + y)
    | .Sub => if y > x then fault "integer overflow" else return .dur (x - y)
    | .Lt => return .bool (x < y)
    | .Le => return .bool (x ≤ y)
    | .Gt => return .bool (x > y)
    | .Ge => return .bool (x ≥ y)
    | _ => unsupported "this operator on durations"
  | .str x, .str y =>
    match op with
    | .Add => return .str (x ++ y)
    | .Lt => return .bool (x < y)
    | .Gt => return .bool (y < x)
    | _ => unsupported "this operator on strings"
  | _, _ => unsupported "this operator on these values"

/-! ## Display (`machine/show.rs`) -/

def debugStr (s : String) : String :=
  let esc := s.foldl (fun acc c =>
    acc ++ match c with
    | '"' => "\\\"" | '\\' => "\\\\" | '\n' => "\\n" | '\t' => "\\t" | '\r' => "\\r"
    | '\x00' => "\\0"
    | c => if c.toNat < 32 || c.toNat == 127 then
        "\\u{" ++ String.ofList (Nat.toDigits 16 c.toNat) ++ "}" else c.toString) ""
  "\"" ++ esc ++ "\""

partial def showVal (env : Env) (v : Val) (topLevel : Bool) (depth : Nat) : M String := do
  if depth > 24 then return "..."
  let list (vs : List Val) : M String := do
    let parts ← vs.mapM (fun x => showVal env x false (depth + 1))
    return "[" ++ ", ".intercalate parts ++ "]"
  match v with
  | .unit => return "()"
  | .bool b => return toString b
  | .int i => return toString i
  | .str s => return if topLevel then s else debugStr s
  | .dur ms => return if ms % 1000 == 0 then s!"{ms / 1000}s" else s!"{ms}ms"
  | .tuple vs =>
    let parts ← vs.mapM (fun x => showVal env x false (depth + 1))
    return "(" ++ ", ".intercalate parts ++ (if vs.length == 1 then "," else "") ++ ")"
  | .strct adt fs _ =>
    let some d := env.tys.adts[adt]? | ub "no such type"
    if fs.isEmpty then return d.name
    let names : List String := match d.kind with
      | .Struct fds => fds.toList.map (fun (x : FieldDecl) => x.name)
      | _ => []
    let mut parts := #[]
    for (f, i) in fs.zipIdx do
      let s ← showVal env f false (depth + 1)
      parts := parts.push (match names[i]? with | some n => n ++ ": " ++ s | none => s)
    return d.name ++ " { " ++ ", ".intercalate parts.toList ++ " }"
  | .enm adt k fs =>
    let some d := env.tys.adts[adt]? | ub "no such type"
    let name := match d.kind with
      | .Enum vds => (vds[k]?.map (fun (x : VariantDecl) => x.name)).getD ""
      | _ => ""
    if fs.isEmpty then return name
    let parts ← fs.mapM (fun x => showVal env x false (depth + 1))
    return name ++ "(" ++ ", ".intercalate parts ++ ")"
  | .list vs => list vs
  | .vec a => match (← get).heap[a]? with
    | some (some (.list vs)) => list vs
    | _ => ub "a read of a freed buffer (a dangling reference)"
  | .slice a lo hi => match (← get).heap[a]? with
    | some (some (.list vs)) => list ((vs.drop lo).take (hi - lo))
    | _ => ub "a read of a freed buffer (a dangling reference)"
  | .boxed a | .rc a => match (← get).heap[a]? with
    | some (some x) => showVal env x topLevel (depth + 1)
    | _ => ub "a read of a freed cell (a dangling reference)"
  | .weak _ => return "Weak"
  | .ref p => showVal env (← load p) topLevel (depth + 1)
  | .fnItem f => return s!"<fn {(env.prog.fns[f]?.map (·.name)).getD "?"}>"
  | .iter _ => return "<iterator>"
  | .cap .. => return "<capability>"
  | .kont _ => return "<continuation>"
  | .closure .. => return "<closure>"
  | .moved => ub "a read of a moved value"

/-! ## Right sides -/

/-- The variant of `Option` with this name, and the id of `Option`. -/
def optionVariant (env : Env) (name : String) : M (AdtId × Nat) := do
  match env.tys.adts.toList.zipIdx.find? (fun (d, _) => d.name == "Option") with
  | some (d, a) => match d.kind with
    | .Enum vds => match vds.toList.zipIdx.find? (fun (v, _) => v.name == name) with
      | some (_, k) => return (a, k)
      | none => ub "Option has no such variant"
    | _ => ub "Option is not an enum"
  | none => ub "no Option type"

def mkOption (env : Env) (x : Option Val) : M Val := do
  match x with
  | some v => let (a, k) ← optionVariant env "Some"; return .enm a k [v]
  | none => let (a, k) ← optionVariant env "None"; return .enm a k []

def adtOf (env : Env) (t : TyId) : M AdtId := do
  match env.tys.tys[t]? with
  | some (.Adt a _) => return a
  | _ => ub "an aggregate of a type that is not a definition"

/-- A closure value (`compile_ir::closure`, `MakeClosureIr`). A `Kept` capture
shares the cell of the variable. A `ByMove` capture and a moved `once`
continuation get a cell that the closure owns. A `ByRef` capture and a copied
capability or continuation get a cell of their own. -/
def mkClosure (env : Env) (c : ClosureId) (ops : List Operand) : M Val := do
  let some d := env.prog.closures[c]? | ub s!"no closure c{c}"
  if d.captures.size != ops.length then ub "a closure has a wrong number of operands"
  let mut cells : Array Addr := #[]
  let mut owned : Array Addr := #[]
  for (cap, o) in d.captures.toList.zip ops do
    match cap.mode, o with
    | .Kept, .Copy pl =>
      let p ← evalPlace pl
      if !p.path.isEmpty then ub "a kept capture is not a whole cell"
      modify fun s => { s with kept := s.kept.set! p.addr true }
      cells := cells.push p.addr
    | .Kept, _ => ub "a kept capture is not a place"
    | .ByMove, o | .Kont, o@(.Move _) =>
      let a ← alloc (← readOperand o)
      cells := cells.push a
      owned := owned.push a
    | .ByRef, o | .Cap, o@(.Copy _) | .Kont, o@(.Copy _) =>
      let a ← alloc (← readOperand o)
      modify fun s => { s with capture := s.capture.set! a true }
      cells := cells.push a
    | _, _ => ub "a capability or a continuation capture is not a place"
  return .closure c cells.toList owned.toList (← top).henv

/-- The place of `&v[]`: the place before the `Elems` step. -/
def elemsBase (pl : Place) : Option Place :=
  if pl.proj.back? == some .Elems then some { pl with proj := pl.proj.pop } else none

def evalRvalue (env : Env) (rv : Rvalue) : M Val := do
  match rv with
  | .Use o => readOperand o
  | .Ref pl =>
    match elemsBase pl with
    | some base =>
      let (a, lo, hi) ← elemsOf (← load (← evalPlace base))
      return .slice a lo hi
    | none => return .ref (← evalPlace pl)
  | .Binary op t a b =>
    let x ← readOperand a
    let y ← readOperand b
    binary op t x y
  | .Unary .Neg t a =>
    match ← derefVal (← readOperand a) with
    | .int i => checkInt t (-i)
    | _ => ub "a negation of a value that is not an integer"
  | .Unary .Not _ a =>
    match ← derefVal (← readOperand a) with
    | .bool b => return .bool !b
    | _ => ub "a `not` of a value that is not a bool"
  | .Aggregate (.Closure c) ops => mkClosure env c ops.toList
  | .Aggregate k ops =>
    let vs ← ops.toList.mapM readOperand
    match k with
    | .Tuple => return .tuple vs
    | .Array | .Vec => return .vec (← alloc (.list vs))
    | .Struct t =>
      let a ← adtOf env t
      match env.tys.adts[a]? with
      | some d =>
        if d.linear then
          let n := (← get).lins.size
          modify fun s => { s with lins := s.lins.push (.live, d.on_abort.isSome) }
          return .strct a vs (some n)
        else return .strct a vs none
      | none => ub "no such type"
    | .Variant t v => return .enm (← adtOf env t) v vs
    | .Closure _ => ub "unreachable: a closure aggregate"
  | .Len pl =>
    let base := (elemsBase pl).getD pl
    let (_, lo, hi) ← elemsOf (← load (← evalPlace base))
    return .int (hi - lo)
  | .Discriminant pl =>
    match ← derefVal (← load (← evalPlace pl)) with
    | .enm _ k _ => return .int k
    | .bool b => return .int (if b then 1 else 0)
    | .int i => return .int i
    | _ => ub "a discriminant of a value that is not an enum"
  | .Concat ops =>
    let mut acc := ""
    for o in ops do
      acc := acc ++ (← showVal env (← readOperand o) true 0)
    return .str acc
  | .Iter (.Elems pl) =>
    let base := (elemsBase pl).getD pl
    let (a, lo, hi) ← elemsOf (← load (← evalPlace base))
    return .iter (.elems a lo hi)
  | .Iter (.Range x y) =>
    let a ← intOf (← readOperand x)
    let b ← intOf (← readOperand y)
    return .iter (.range a b)
  | .ClosureIs pl cs =>
    match ← load (← evalPlace pl) with
    | .closure c _ _ _ => return .bool (cs.contains c)
    | .moved => ub "a closure test of a moved value"
    | _ => return .bool false

/-! ## Statements -/

def setCell (l : LocalId) (a : Option Addr) : M Unit := do
  let f ← top
  if l < f.cells.size then setTop { f with cells := f.cells.set! l a }
  else ub s!"no local _{l}"

def isKept (a : Addr) : M Bool := return (← get).kept.getD a false

def endCell (l : LocalId) : M Unit := do
  match (← top).cells[l]? with
  | some (some a) =>
    if ← isKept a then setCell l none; return
    match (← get).heap[a]? with
    | some (some v) => dropVal v
    | _ => pure ()
    free a
    setCell l none
  | _ => pure ()

/-! ## Linear values and continuations -/

/-- Takes the live linear values out of a value (`extract_linear`): the rest of the
value, and the values that it took. -/
partial def extractLinear (v : Val) : M (Val × List Val) := do
  let many (vs : List Val) : M (List Val × List Val) := do
    let mut out : Array Val := #[]
    let mut found : List Val := []
    for x in vs do
      let (r, f) ← extractLinear x
      out := out.push r
      found := found ++ f
    return (out.toList, found)
  match v with
  | .strct a fs l =>
    match l with
    | some id =>
      if (← get).lins[id]?.map (·.1) == some LinSt.live then return (.moved, [v])
      let (fs', f) ← many fs
      return (.strct a fs' l, f)
    | none =>
      let (fs', f) ← many fs
      return (.strct a fs' l, f)
  | .enm a k fs => let (fs', f) ← many fs; return (.enm a k fs', f)
  | .tuple vs => let (vs', f) ← many vs; return (.tuple vs', f)
  | .list vs => let (vs', f) ← many vs; return (.list vs', f)
  | .vec c | .boxed c =>
    match (← get).heap[c]? with
    | some (some inner) =>
      let (r, f) ← extractLinear inner
      store ⟨c, []⟩ r
      return (v, f)
    | _ => return (v, [])
  | .closure _ _ owned _ =>
    let mut found : List Val := []
    for c in owned do
      match (← get).heap[c]? with
      | some (some inner) =>
        let (r, f) ← extractLinear inner
        store ⟨c, []⟩ r
        found := found ++ f
      | _ => pure ()
    return (v, found)
  | _ => return (v, [])

/-- Marks a live linear value as finished by the unwinder (`unwind_lin`). True if
its `on abort` must run. A live value with no `on abort` is a fault. -/
def unwindLin (env : Env) (v : Val) : M Bool := do
  match v with
  | .strct a _ (some id) =>
    match (← get).lins[id]? with
    | some (.live, true) =>
      modify fun s => { s with lins := s.lins.set! id (.aborted, true) }
      return true
    | some (.live, false) =>
      let ty := (env.tys.adts[a]?.map (·.name)).getD "?"
      fault s!"a linear value of type `{ty}` has no `on abort`, so the unwinder cannot finish it"
    | _ => return false
  | _ => return false

/-- The values whose `on abort` must run; the others are dropped (`abort_found`). -/
def abortFound (env : Env) (found : List Val) : M (List Val) := do
  let mut live : Array Val := #[]
  for v in found do
    if ← unwindLin env v then live := live.push v else dropVal v
  return live.toList

def takeFrames (k : Nat) : M (List SFrame) := do
  match (← get).conts[k]? with
  | some r =>
    modify fun s => { s with conts := s.conts.set! k { r with frames := [] } }
    return r.frames
  | none => ub "no such continuation"

/-- Drops a fresh continuation (`drop_now`): true if it was fresh (an abort). -/
def dropNow (k : Nat) : M Bool := do
  match (← get).conts[k]? with
  | some r =>
    if r.st == .fresh then
      modify fun s => { s with conts := s.conts.set! k { r with st := .dropped } }
      return true
    return false
  | none => ub "no such continuation"

def endCont (k : Nat) : M Unit := do
  match (← get).conts[k]? with
  | some r => modify fun s => { s with conts := s.conts.set! k { r with st := .dropped } }
  | none => ub "no such continuation"

/-! ## Statements -/

/-- The cell of a local and the path of an unwind place (`unwind_place`), or `none`
if the place names no value. -/
def unwindPlace (pl : Place) : M (Option Ptr) := do
  let some a := (← top).cells[pl.local]?.join | return none
  let mut p : Ptr := ⟨a, []⟩
  for pr in pl.proj do
    match pr with
    | .Field i => p := { p with path := p.path ++ [i] }
    | .Variant k =>
      match (← get).heap[p.addr]?.join.bind (·.get? p.path) with
      | some (.enm _ k' _) => if k != k' then return none
      | _ => return none
    | .Deref .Box =>
      match (← get).heap[p.addr]?.join.bind (·.get? p.path) with
      | some (.boxed c) => p := ⟨c, []⟩
      | _ => return none
    | .Elems => return some p
    | _ => ub "an unwind place with a step that it cannot have"
  return some p

def execStmt (env : Env) (bd : Body) (k : StmtKind) : M Unit := do
  match k with
  | .Live l => setCell l (some (← alloc .moved))
  | .Dead l => if bd.foreign l then pure () else endCell l
  | .Assign pl rv =>
    let v ← evalRvalue env rv
    let p ← evalPlace pl
    let old ← load p
    dropVal old
    store p v
  | .Drop pl =>
    let p ← evalPlace pl
    dropVal (← load p)
    store p .moved
  | .Consume pl =>
    match ← load (← evalPlace pl) with
    | .strct _ _ (some id) =>
      match (← get).lins[id]? with
      | some (.live, oa) => modify fun s => { s with lins := s.lins.set! id (.consumed, oa) }
      | some (.aborted, _) => fault "a linear value was consumed after `on abort` finished it"
      | some (.consumed, _) => fault "a linear value was consumed twice"
      | none => ub "no such linear value"
    | _ => pure ()
  | .Uninit _ => pure ()
  | .Bounds pl i =>
    let base := (elemsBase pl).getD pl
    let (_, lo, hi) ← elemsOf (← load (← evalPlace base))
    let i ← intOf (← readOperand i)
    if i < 0 || lo + i.toNat ≥ hi then fault s!"index {i} is out of bounds (length {hi - lo})"
  | .Mention pl => let _ ← evalPlace pl
  | .Print ops =>
    let vs ← ops.toList.mapM readOperand
    let parts ← vs.mapM (fun v => showVal env v true 0)
    modify fun s => { s with out := s.out.push (" ".intercalate parts) }
    for v in vs do dropVal v
  | .UnwindValue pl _ =>
    let some p ← unwindPlace pl | return
    let some v := (← get).heap[p.addr]?.join.bind (·.get? p.path) | return
    let (rest, found) ← extractLinear v
    store p rest
    let live ← abortFound env found
    unless live.isEmpty do push (.unwind [] live (.deliver .unit))
  | .UnwindKont l =>
    let some a := (← top).cells[l]?.join | return
    match (← get).heap[a]?.join with
    | some (.kont k) =>
      if ← dropNow k then
        let frames ← takeFrames k
        unless frames.isEmpty do push (.unwind frames [] (.deliver .unit))
    | _ => pure ()

/-! ## Calls -/

/-- The receiver: references are followed, a handle stays (`recv_value`). -/
partial def derefRecv (v : Val) : M Val := do
  match v with
  | .ref p => derefRecv (← load p)
  | x => return x

/-- A native function of the standard library (`machine/natives.rs`). -/
def native (env : Env) (name : String) (args : List Val) : M Val := do
  let arg (i : Nat) : Val := args.getD i .unit
  match name with
  | "Vec.new" => return .vec (← alloc (.list []))
  | "Vec.push" =>
    match ← derefVal (arg 0) with
    | .vec a => match ← load ⟨a, []⟩ with
      | .list vs => store ⟨a, []⟩ (.list (vs ++ [arg 1])); return .unit
      | _ => ub "a Vec buffer that is not a list"
    | _ => fault "cannot push to a slice"
  | "Vec.pop" =>
    let (a, _, _) ← elemsOf (arg 0)
    match ← load ⟨a, []⟩ with
    | .list vs => match vs.getLast? with
      | some x => store ⟨a, []⟩ (.list vs.dropLast); mkOption env (some x)
      | none => mkOption env none
    | _ => ub "a Vec buffer that is not a list"
  | "Vec.clear" =>
    let (a, _, _) ← elemsOf (arg 0)
    match ← load ⟨a, []⟩ with
    | .list vs => store ⟨a, []⟩ (.list []); for x in vs do dropVal x
    | _ => ub "a Vec buffer that is not a list"
    return .unit
  | "Vec.len" => let (_, lo, hi) ← elemsOf (arg 0); return .int (hi - lo)
  | "Vec.get" =>
    let i ← intOf (arg 1)
    let (a, lo, hi) ← elemsOf (arg 0)
    if i < 0 || lo + i.toNat ≥ hi then fault s!"index {i} is out of bounds"
    return .ref ⟨a, [lo + i.toNat]⟩
  | "Vec.split_at" | "Vec.split_mut" =>
    let m ← intOf (arg 1)
    let (a, lo, hi) ← elemsOf (arg 0)
    if m < 0 || lo + m.toNat > hi then fault "the split point is out of bounds"
    return .tuple [.slice a lo (lo + m.toNat), .slice a (lo + m.toNat) hi]
  | "Box.new" => return .boxed (← alloc (arg 0))
  | "Rc.new" =>
    let a ← alloc (arg 0)
    modify fun s => { s with strong := s.strong.set! a 1 }
    return .rc a
  | "Rc.clone" =>
    match ← derefRecv (arg 0) with
    | .rc a => modify (fun s => { s with strong := s.strong.set! a (s.strong.getD a 0 + 1) }); return .rc a
    | _ => fault "`clone` needs an `Rc`"
  | "Rc.downgrade" =>
    match ← derefRecv (arg 0) with
    | .rc a => return .weak a
    | _ => fault "`downgrade` needs an `Rc`"
  | "Weak.upgrade" =>
    match ← derefRecv (arg 0) with
    | .weak a =>
      let n := (← get).strong.getD a 0
      if n > 0 then
        modify fun s => { s with strong := s.strong.set! a (n + 1) }
        mkOption env (some (.rc a))
      else mkOption env none
    | _ => fault "`upgrade` needs a `Weak`"
  | "String.len" =>
    match ← derefVal (arg 0) with
    | .str s => return .int s.utf8ByteSize
    | _ => fault "`len` needs a `String`"
  | n => unsupported s!"the native function `{n}`"

/-! ## Frames -/

/-- Enters block `b` of the top frame. At the entry of a copy region the code runs
with the handlers of the closure value of the region (`PushHenv`). -/
def enterBlock (env : Env) (b : BlockId) : M Unit := do
  let f ← top
  let f := { f with block := b, stmt := 0 }
  setTop f
  let region := env.prog.regions.toList.find? fun r => r.body == f.body && r.blocks.contains b
  match region with
  | some r =>
    if r.entry == b then
      let h ← match f.cells[r.value.local]?.join with
        | some a => match (← get).heap[a]?.join with
          | some (.closure _ _ _ h) => pure h
          | _ => pure f.henv
        | none => ub "the closure value of a copy region has no cell"
      setTop { f with henv := h, saved := f.henv :: f.saved }
  | none => pure ()

/-- A `Goto` that leaves a copy region gives the frame its own handlers back. -/
def goto (env : Env) (b : BlockId) : M Unit := do
  let f ← top
  let region := env.prog.regions.toList.find? fun r => r.body == f.body && r.blocks.contains f.block
  if let some r := region then
    if !r.blocks.contains b then
      match f.saved with
      | h :: rest => setTop { f with henv := h, saved := rest }
      | [] => pure ()
  enterBlock env b

/-- The cells of a frame that it owns: not the cells of the site or of a kept
capture, the last local first. -/
def ownCells (env : Env) (f : Frame) (withKept : Bool := false) : M (List Addr) := do
  let bd ← body env f.body
  let mut out : Array Addr := #[]
  for l in (List.range f.cells.size).reverse do
    if bd.foreign l then continue
    if let some (some a) := f.cells[l]? then
      if (← get).heap[a]? matches some (some _) then
        if withKept || !(← isKept a) then out := out.push a
  return out.toList

/-- Ends the cells of a frame that ends (`cleanup_frame`). -/
def endFrame (env : Env) (f : Frame) : M Unit := do
  for a in ← ownCells env f do
    if let some (some v) := (← get).heap[a]? then dropVal v
    free a

/-- Drops the frames of a continuation that will not run (`drop_frames`). -/
partial def dropFrames (env : Env) (fs : List SFrame) : M Unit := do
  for f in fs do
    match f with
    | .code cf => endFrame env cf
    | .clause k =>
      let inner ← takeFrames k
      endCont k
      dropFrames env inner
    | .unwind inner _ _ => dropFrames env inner
    | .handle .. => pure ()

/-- Makes a frame of body `b` (`code_frame`). The arguments go to the parameters.
`envCaps` are the capture cells of a closure; `binds` name the cells of the site
for the upvar locals; `capVal` is the capability of a handled body, and `kontVal`
the continuation of a clause. -/
def mkFrame (env : Env) (b : BodyId) (args : List Val) (henv : HEnv)
    (envCaps : Array Addr := #[]) (binds : List (LocalId × Bind) := [])
    (capVal : Option Val := none) (kontVal : Option Val := none) (owned : List Addr := []) :
    M Frame := do
  let bd ← body env b
  let kind (l : LocalId) : Option LocalKind := bd.locals[l]?.map (·.kind)
  let mut cells : Array (Option Addr) := Array.replicate bd.locals.size none
  let params := bd.params.toList.filter fun l => kind l matches some (LocalKind.Param _)
  if params.length != args.length then
    fault s!"a body takes {params.length} arguments, found {args.length}"
  for (l, v) in params.zip args do
    if l < cells.size then cells := cells.set! l (some (← alloc v))
  if bd.ret < cells.size then cells := cells.set! bd.ret (some (← alloc .moved))
  for (_, l) in bd.caps do
    match capVal with
    | some c => if l < cells.size then cells := cells.set! l (some (← alloc c))
    | none => ub "a body with a capability local gets no capability"
  if let some (l, _) := bd.kont then
    match kontVal with
    | some kv => if l < cells.size then cells := cells.set! l (some (← alloc kv))
    | none => ub "a clause gets no continuation"
  let mut views : List (LocalId × Array Addr) := []
  for l in List.range bd.locals.size do
    match kind l with
    | some LocalKind.Env => views := (l, envCaps) :: views
    | some (LocalKind.Upvar _) =>
      match binds.lookup l with
      | some (.cell a) => cells := cells.set! l (some a)
      | some (.view arr) => views := (l, arr) :: views
      | none => ub s!"the upvar local _{l} has no cell of the site"
    | _ => pure ()
  let copyEnvs := env.prog.regions.toList.filterMap fun r =>
    if r.body == b then r.env_local.map (·, r.value) else none
  return { body := b, block := bd.entry, stmt := 0, cells, views, copyEnvs, henv, owned }

/-- Pushes a code frame and enters its first block. -/
def pushCode (env : Env) (f : Frame) : M Unit := do
  push (.code f)
  enterBlock env f.block

/-- The upvar locals of body `child`, with the cells of the top frame (its site)
that they name. -/
def bindsFor (env : Env) (child : BodyId) : M (List (LocalId × Bind)) := do
  let cb ← body env child
  let f ← top
  let mut out : List (LocalId × Bind) := []
  for l in List.range cb.locals.size do
    match cb.locals[l]?.map (·.kind) with
    | some (LocalKind.Upvar s) =>
      match f.views.lookup s with
      | some arr => out := (l, .view arr) :: out
      | none => match f.cells[s]? with
        | some (some a) => out := (l, .cell a) :: out
        | _ => ub s!"an upvar local names _{s}, which has no cell"
    | _ => pure ()
  return out

/-- Sets where the value that the top frame gets goes. -/
def await (dest : Place) (next : Option BlockId) : M Unit := do
  let f ← top
  setTop { f with pending := some ⟨dest, next⟩ }

/-- Adds frames and linear values to the unwinding on top (`unwind_top`). -/
def addToUnwind (frames : List SFrame) (aborts : List Val) : M Unit := do
  match (← get).frames with
  | .unwind fs ab after :: rest =>
    modify fun s => { s with frames := .unwind (frames ++ fs) (ab ++ aborts) after :: rest }
  | _ => ub "no unwinding on top"

/-- Aborts the whole run (`abort_task`): each frame unwinds, then the run fails. -/
def abortTask (msg : String) : M Unit :=
  modify fun s => { s with frames := [.unwind s.frames [] (.fail msg)] }

/-- Gives a value to the frame on top (`deliver`). Marks pass it down. A clause that
ends with no `resume` aborts its continuation. -/
partial def deliver (env : Env) (v : Val) : M Unit := do
  match (← get).frames with
  | [] => dropVal v
  | .code f :: _ =>
    if f.chain then dropVal v
    else match f.pending with
      | some r =>
        setTop { f with pending := none }
        let p ← evalPlace r.dest
        dropVal (← load p)
        store p v
        match r.next with
        | some n => goto env n
        | none => fault "a call that does not return returned"
      | none => ub "a value comes to a frame that waits for none"
  | .unwind .. :: _ => dropVal v
  | .handle .. :: _ => let _ ← pop; deliver env v
  | .clause k :: _ =>
    let _ ← pop
    let frames ← takeFrames k
    if ← dropNow k then push (.unwind frames [] (.deliver v))
    else
      endCont k
      dropFrames env frames
      deliver env v

/-! ## Calls -/

/-- Calls function `f` with the arguments (`call_fn`). -/
def callFn (env : Env) (f : FnId) (args : List Val) (dest : Place) (next : Option BlockId) :
    M Unit := do
  let some d := env.prog.fns[f]? | ub s!"no function f{f}"
  match d.body with
  | some b =>
    await dest next
    pushCode env (← mkFrame env b args (← top).henv)
  | none =>
    if d.intrinsic.isSome then unsupported s!"the intrinsic `{d.name}` (stage M2 part 3)"
    let v ← native env d.name args
    store (← evalPlace dest) v
    match next with
    | some n => goto env n
    | none => fault "a call that does not return returned"

/-- Calls a closure value (`call_value`). The frame takes the value of each cell
that the closure owns into a new cell (`take_captures`), so a second call finds a
moved value there. -/
def callClosure (env : Env) (c : ClosureId) (cells owned : List Addr) (h : HEnv)
    (args : List Val) (dest : Place) (next : Option BlockId) : M Unit := do
  let some d := env.prog.closures[c]? | ub s!"no closure c{c}"
  let mut caps : Array Addr := #[]
  let mut mine : List Addr := []
  for a in cells do
    if owned.contains a then
      let v ← load ⟨a, []⟩
      store ⟨a, []⟩ .moved
      let a' ← alloc v
      caps := caps.push a'
      mine := mine ++ [a']
    else caps := caps.push a
  await dest next
  pushCode env (← mkFrame env d.body args h (envCaps := caps) (owned := mine))

/-! ## Effects -/

def isStd (env : Env) (e : EffectId) : Bool :=
  match env.tys.effects[e]? with
  | some d => !d.identity.contains '.'
  | none => false

/-- The mark and the clause for an operation (`find_handler`): the index of the
mark on the stack, the clause, and the handlers outside the mark. -/
def findHandler (eff : EffectId) (op : OpIdx) (henv : HEnv) :
    M (Option (Nat × Clause × HEnv)) := do
  let frames := (← get).frames
  for (e, h) in henv do
    if e != eff then continue
    let idx? := frames.findIdx? fun f => match f with
      | .handle id _ _ => id == h
      | _ => false
    let some idx := idx? | continue
    if let some (.handle _ cls outer) := frames[idx]? then
      if let some cl := cls.find? (·.op == op) then return some (idx, cl, outer)
  return none

/-- An operation that no handler takes (`root_op`): the root handlers. -/
def rootOp (env : Env) (eff : EffectId) (op : OpIdx) (args : List Val) : M Unit := do
  let some d := env.tys.effects[eff]? | ub "no such effect"
  let opName := (d.ops[op]?.map (·.name)).getD ""
  if !isStd env eff then fault s!"no handler for `{d.name}.{opName}` on this task"
  if env.noRuntime then fault s!"no runtime: nothing handles `{d.name}.{opName}`"
  match d.name with
  | "Log" => deliver env .unit
  | "Fail" =>
    let msg ← match args with
      | a :: _ => showVal env a true 0
      | [] => pure ""
    abortTask msg
  | _ => unsupported s!"the runtime operation `{d.name}.{opName}` (stage M2 part 3)"

/-- Performs an operation (`perform`): the frames from the mark up become a
continuation, and the clause runs above a clause mark. -/
def perform (env : Env) (eff : EffectId) (op : OpIdx) (args : List Val) (henv : HEnv) :
    M Unit := do
  match ← findHandler eff op henv with
  | none => rootOp env eff op args
  | some (idx, cl, outer) =>
    let multi := ((env.tys.effects[eff]?.bind (·.ops[op]?)).map (·.multi)).getD false
    let frames := (← get).frames
    let k := (← get).conts.size
    modify fun s => { s with
      conts := s.conts.push { multi, st := .fresh, frames := frames.take (idx + 1) }
      frames := frames.drop (idx + 1) }
    push (.clause k)
    pushCode env (← mkFrame env cl.body args outer (binds := cl.binds) (kontVal := some (.kont k)))

/-! ## Copies of `multi` continuations -/

/-- The continuations of the clause marks in a list of frames. -/
def clauseConts (fs : List SFrame) : List Nat :=
  fs.filterMap fun f => match f with
    | .clause k => some k
    | _ => none

def isCapture (a : Addr) : M Bool := return (← get).capture.getD a false

/-- The buffers that a value owns, and the capture cells of its closures
(`owned_cells`). -/
partial def ownedCells (v : Val) (acc : List Addr) : M (List Addr) := do
  match v with
  | .tuple vs | .list vs | .strct _ vs _ | .enm _ _ vs =>
    let mut acc := acc
    for x in vs do acc ← ownedCells x acc
    return acc
  | .vec c | .boxed c =>
    if acc.contains c then return acc
    match (← get).heap[c]? with
    | some (some inner) => ownedCells inner (c :: acc)
    | _ => return acc
  | .closure _ cells _ _ =>
    let mut acc := acc
    for c in cells do
      if (← isCapture c) && !acc.contains c then acc := c :: acc
    return acc
  | _ => return acc

/-- A value with each address of `m` and each continuation of `km` replaced by
its copy (`Heap::remap`, `remap_conts`). A copied `Rc` handle counts. -/
partial def remapVal (m : List (Addr × Addr)) (km : List (Nat × Nat)) (v : Val) : M Val := do
  let a (x : Addr) : Addr := (m.lookup x).getD x
  match v with
  | .tuple vs => return .tuple (← vs.mapM (remapVal m km))
  | .list vs => return .list (← vs.mapM (remapVal m km))
  | .strct ad fs l => return .strct ad (← fs.mapM (remapVal m km)) l
  | .enm ad k fs => return .enm ad k (← fs.mapM (remapVal m km))
  | .vec c => return .vec (a c)
  | .boxed c => return .boxed (a c)
  | .slice c lo hi => return .slice (a c) lo hi
  | .rc c =>
    modify fun s => { s with strong := s.strong.set! c (s.strong.getD c 0 + 1) }
    return .rc c
  | .ref p => return .ref { p with addr := a p.addr }
  | .iter (.elems b i h) => return .iter (.elems (a b) i h)
  | .closure c cells owned h => return .closure c (cells.map a) (owned.map a) h
  | .kont k => return .kont ((km.lookup k).getD k)
  | x => return x

/-- Copies a list of frames with the cell map and the continuation map. -/
def copyList (m : List (Addr × Addr)) (km : List (Nat × Nat)) (fs : List SFrame) :
    List SFrame :=
  let a (x : Addr) : Addr := (m.lookup x).getD x
  fs.map fun f => match f with
    | .code cf => .code { cf with
        cells := cf.cells.map (·.map a)
        views := cf.views.map fun (l, arr) => (l, arr.map a)
        owned := cf.owned.map a }
    | .handle id cls outer => .handle id (cls.map fun c => { c with
        binds := c.binds.map fun (l, b) => (l, match b with
          | .cell x => .cell (a x)
          | .view arr => .view (arr.map a)) }) outer
    | .clause k => .clause ((km.lookup k).getD k)
    | other => other

/-- Copies the frames of a `multi` continuation (`copy_frames`). The cells that
the frames own get fresh copies, so each resume starts from the captured state.
A clause mark in them gets a copy of its continuation. The copies share each
other cell: a local of the site, an `Rc` object, a kept cell that no frame owns. -/
def copyFrames (env : Env) (fs : List SFrame) : M (List SFrame) := do
  -- The continuations of the clause marks, also inside those continuations.
  let mut nested : List (Nat × List SFrame) := []
  let mut work := clauseConts fs
  let mut fuel := 100000
  while fuel > 0 do
    fuel := fuel - 1
    match work with
    | [] => break
    | k :: rest =>
      work := rest
      if nested.any (·.1 == k) then continue
      let kfs := ((← get).conts[k]?.map (·.frames)).getD []
      work := work ++ clauseConts kfs
      nested := nested ++ [(k, kfs)]
  let lists := fs :: nested.map (·.2)
  let mut owned : List Addr := []
  for l in lists do
    for f in l do
      match f with
      | .code cf =>
        owned := owned ++ (← ownCells env cf (withKept := true)) ++ cf.owned
        for (_, arr) in cf.views do
          for c in arr.toList do
            if ← isCapture c then owned := owned ++ [c]
      | .handle _ cls _ =>
        for c in cls do
          for (_, b) in c.binds do
            let xs := match b with
              | .cell x => [x]
              | .view arr => arr.toList
            for x in xs do
              if ← isCapture x then owned := owned ++ [x]
      | _ => pure ()
  let mut extra : List Addr := []
  for c in owned do
    if let some (some v) := (← get).heap[c]? then extra ← ownedCells v extra
  owned := owned ++ extra.reverse
  -- Each nested continuation gets a record of its own, in the same state.
  let mut km : List (Nat × Nat) := []
  for (k, _) in nested do
    if let some r := (← get).conts[k]? then
      km := km ++ [(k, (← get).conts.size)]
      modify fun s => { s with conts := s.conts.push { r with frames := [] } }
  let mut m : List (Addr × Addr) := []
  for c in owned do
    if (m.lookup c).isSome then continue
    let n ← alloc .moved
    let st ← get
    set { st with kept := st.kept.set! n (st.kept.getD c false),
                  capture := st.capture.set! n (st.capture.getD c false) }
    m := m ++ [(c, n)]
  for (old, new) in m do
    match (← get).heap[old]? with
    | some (some v) => store ⟨new, []⟩ (← remapVal m km v)
    | _ => free new
  for (k, kfs) in nested do
    if let some n := km.lookup k then
      if let some r := (← get).conts[n]? then
        modify fun s => { s with conts := s.conts.set! n { r with frames := copyList m km kfs } }
  return copyList m km fs

/-- Resumes continuation `k` with a value (`resume`). -/
def resume (env : Env) (k : Nat) (v : Val) : M Unit := do
  let some r := (← get).conts[k]? | ub "no such continuation"
  match r.st with
  | .dropped => fault "a continuation was resumed after it was dropped"
  | .resumed => if !r.multi then fault "a `once` continuation was resumed twice"
  | .fresh => pure ()
  let frames ← if r.multi then do
      modify fun s => { s with conts := s.conts.set! k { r with st := .resumed } }
      copyFrames env r.frames
    else do
      modify fun s => { s with conts := s.conts.set! k { r with st := .resumed, frames := [] } }
      pure r.frames
  modify fun s => { s with frames := frames ++ s.frames }
  deliver env v

/-! ## Unwinding -/

/-- Runs `on abort` for one linear value (`run_on_abort`). Its result goes to the
unwinding, which drops it. -/
def runOnAbort (env : Env) (v : Val) : M Unit := do
  match v with
  | .strct a fs _ =>
    let name := (env.tys.adts[a]?.bind (·.on_abort))
    let f := name.bind fun n => env.prog.fns.toList.find? (fun d => d.name == n && d.body.isSome)
    match f.bind (·.body) with
    | some b => pushCode env (← mkFrame env b [.strct a fs none] [])
    | none => dropVal v
  | _ => dropVal v

/-- Unwinds one frame (`unwind_frame`). A code frame that waits at a terminator
with a cleanup block runs its cleanup chain. -/
def unwindFrame (env : Env) (fr : SFrame) : M Unit := do
  match fr with
  | .code f =>
    let bd ← body env f.body
    let pad := if f.chain then none else
      match bd.blocks[f.block]? with
      | some blk => if f.stmt ≥ blk.stmts.size then blk.term.kind.unwindSucc else none
      | none => none
    match pad with
    | some p =>
      push (.code { f with chain := true, block := p, stmt := 0, pending := none })
    | none =>
      let mut found : List Val := []
      for a in (← ownCells env f) ++ f.owned do
        if let some (some v) := (← get).heap[a]? then
          let (rest, fnd) ← extractLinear v
          dropVal rest
          found := found ++ fnd
        if !f.owned.contains a then free a
      addToUnwind [] (← abortFound env found)
  | .clause k =>
    let frames ← takeFrames k
    if ← dropNow k then addToUnwind frames []
    else
      endCont k
      dropFrames env frames
  | .handle .. => pure ()
  | .unwind fs ab after =>
    let live ← match after with
      | .deliver v => do
        let (rest, found) ← extractLinear v
        dropVal rest
        abortFound env found
      | .fail _ => pure []
    addToUnwind fs (ab ++ live)

/-- One step of the unwinding on top (`unwind_step`). -/
def unwindStep (env : Env) : M Unit := do
  match (← get).frames with
  | .unwind fs ab after :: rest =>
    match ab with
    | v :: more =>
      modify fun s => { s with frames := .unwind fs more after :: rest }
      runOnAbort env v
    | [] =>
      match fs with
      | f :: more =>
        modify fun s => { s with frames := .unwind more [] after :: rest }
        unwindFrame env f
      | [] =>
        modify fun s => { s with frames := rest }
        match after with
        | .deliver v => deliver env v
        | .fail m => throw (.fault m)
  | _ => ub "no unwinding on top"

/-! ## Terminators -/

def switchKey (v : Val) : M Nat := do
  match ← derefVal v with
  | .bool b => return if b then 1 else 0
  | .int i => return if i < 0 then 2 ^ 128 - 1 else i.toNat
  | _ => ub "a switch on a value that is not an integer"

def execTerm (env : Env) (bd : Body) (t : TermKind) : M Unit := do
  match t with
  | .Goto b => goto env b
  | .Switch on arms otherwise =>
    let k ← switchKey (← readOperand on)
    match arms.find? (fun (v, _) => v == k) with
    | some (_, b) => goto env b
    | none => goto env otherwise
  | .Return =>
    let f ← top
    let some (some a) := f.cells[bd.ret]? | ub "the result has no cell"
    let v ← load ⟨a, []⟩
    store ⟨a, []⟩ .moved
    endFrame env f
    let _ ← pop
    deliver env v
  | .Unreachable => fault "no `match` arm matches the value"
  | .Assert cond next _ =>
    match ← derefVal (← readOperand cond) with
    | .bool true => goto env next
    | .bool false => abortTask "the condition is false"
    | _ => ub "an assert of a value that is not a bool"
  | .IterNext iter dest next done =>
    let p ← evalPlace iter
    match ← load p with
    | .iter (.range a b) =>
      if a < b then
        store p (.iter (.range (a + 1) b))
        store (← evalPlace dest) (.int a)
        goto env next
      else goto env done
    | .iter (.elems buf i hi) =>
      if i < hi then
        store p (.iter (.elems buf (i + 1) hi))
        store (← evalPlace dest) (.ref ⟨buf, [i]⟩)
        goto env next
      else goto env done
    | _ => ub "a next of a value that is not an iterator"
  | .Call callee args dest _ next _ =>
    match callee with
    | .Fn f _ =>
      let vs ← args.toList.mapM readOperand
      callFn env f vs dest next
    | .Value o =>
      -- The callee is read before the arguments (`docs/ir.md` 5.21).
      let cv ← readOperand o
      let vs ← args.toList.mapM readOperand
      match ← derefVal cv with
      | .fnItem f => callFn env f vs dest next
      | .closure c cells owned h => callClosure env c cells owned h vs dest next
      | .kont k => await dest next; resume env k (vs.headD .unit)
      | .moved => ub "a call of a moved value"
      | _ => ub "a call of a value that is not a function"
  | .UnwindExit =>
    let f ← top
    let _ ← pop
    let mut found : List Val := []
    for a in (← ownCells env f) ++ f.owned do
      if let some (some v) := (← get).heap[a]? then
        let (rest, fnd) ← extractLinear v
        dropVal rest
        found := found ++ fnd
      if !f.owned.contains a then free a
    addToUnwind [] (← abortFound env found)
  | .Perform cap op args dest next _ =>
    let (eff, viaCap) ← match cap with
      | .Row e => pure (e, none)
      | .Local pl => do
        match ← derefVal (← load (← evalPlace pl)) with
        | .cap e id => pure (e, some id)
        | _ => ub "a perform through a value that is not a capability"
    let vs ← args.toList.mapM readOperand
    let f ← top
    if let some id := viaCap then
      let strict := env.prog.first_copy.all (f.body < ·)
      let onStack := (← get).frames.any fun x => match x with
        | .handle i _ _ => i == id
        | _ => false
      if strict && !isStd env eff && !onStack then
        let d := env.tys.effects[eff]?
        let en := (d.map (·.name)).getD ""
        let on := ((d.bind (·.ops[op]?)).map (·.name)).getD ""
        fault s!"a capability left its handler: the handler of `{en}.{on}` is not on this task"
    await dest (some next)
    perform env eff op vs f.henv
  | .Resume kont arg dest next _ =>
    let kv ← load (← evalPlace kont)
    let v ← readOperand arg
    match ← derefVal kv with
    | .kont k => await dest (some next); resume env k v
    | _ => ub "a resume of a value that is not a continuation"
  | .Handle h dest next _ =>
    let some hd := env.prog.handlers[h]? | ub s!"no handler h{h}"
    let f ← top
    let id := (← get).nextId
    modify fun s => { s with nextId := s.nextId + 1 }
    let mut clauses : List Clause := []
    for (op, b) in hd.clauses.toList do
      clauses := clauses ++ [{ op, body := b, binds := ← bindsFor env b }]
    let binds ← bindsFor env hd.handled
    await dest (some next)
    push (.handle id clauses f.henv)
    pushCode env (← mkFrame env hd.handled [] ((hd.effect, id) :: f.henv) (binds := binds)
      (capVal := some (.cap hd.effect id)))
  | .Scope .. | .ScopeWait .. | .Spawn .. | .Join .. | .Detach .. | .Fork .. =>
    unsupported "tasks (stage M2 part 3)"

/-! ## Steps and runs -/

/-- One step: the next statement or the terminator of the top frame, or a step
of the unwinding on top. -/
def step (env : Env) : M Unit := do
  modify fun s => { s with steps := s.steps + 1 }
  match (← get).frames with
  | .code f :: _ =>
    let bd ← body env f.body
    let some blk := bd.blocks[f.block]? | ub s!"no block bb{f.block}"
    if h : f.stmt < blk.stmts.size then
      setTop { f with stmt := f.stmt + 1 }
      execStmt env bd blk.stmts[f.stmt].kind
    else
      execTerm env bd blk.term.kind
  | .unwind .. :: _ => unwindStep env
  | _ :: _ => ub "a mark on top of the stack"
  | [] => pure ()

/-- Runs until no frame is left, or the fuel runs out. -/
def runFuel (env : Env) : Nat → M Unit
  | 0 => throw .fuel
  | n + 1 => do
    if (← get).frames.isEmpty then return
    step env
    runFuel env n

/-- The result of a run: the printed lines, and how the run ended. -/
structure Outcome where
  out : Array String
  stop : Option Stop

/-- Runs function `main` of the program. -/
def runMain (env : Env) (fuel : Nat := 50000000) : Outcome :=
  let start : State := { heap := #[], strong := #[], frames := [], out := #[], steps := 0 }
  let go : M Unit := do
    match env.prog.fns.toList.find? (fun d => d.name == "main" && d.body.isSome) with
    | some d => match d.body with
      | some b => do
        let bd ← body env b
        if !bd.params.isEmpty then unsupported "a `main` with parameters (the runtime gives them)"
        pushCode env (← mkFrame env b [] [])
      | none => unsupported "no main"
    | none => unsupported "no main"
    runFuel env fuel
  match (go.run).run start with
  | (.ok (), s) => { out := s.out, stop := none }
  | (.error e, s) => { out := s.out, stop := some e }

end Weft.Sem
