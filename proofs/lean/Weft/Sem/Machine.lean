/-
The Lean machine for the core IR (Track M, stage M2 part 1): the sequential
fragment. It runs function items, places, references, `Vec`, `Box` and `Rc`
buffers, aggregates, `match`, loops and iterators, `assert` and `print`.
Closures, effects and tasks come in the next parts: a program that reaches one of
them stops with `unsupported`, and the differential test counts it out.

The machine is a small-step machine: `step` runs one statement or one terminator
of the top frame. `run` repeats it with fuel.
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

/-- Where the result of a call goes in the caller. -/
structure Ret where
  dest : Place
  next : BlockId
  deriving Repr, Inhabited

/-- A frame: one run of one body. -/
structure Frame where
  body : BodyId
  block : BlockId
  /-- The index of the next statement; the size of the statements is the terminator. -/
  stmt : Nat
  /-- The cell of each local, if it has one. -/
  cells : Array (Option Addr)
  /-- Where the result goes, for a frame of a call. -/
  ret : Option Ret
  /-- The environment local of a closure body: `env.k` is capture cell `k`. -/
  envLocal : Option LocalId := none
  /-- The capture cells of a closure frame. -/
  caps : Array Addr := #[]
  /-- The environment local of each copy region, and the place of its closure
  value: `e.k` is capture cell `k` of that value. -/
  copyEnvs : List (LocalId × Place) := []
  deriving Repr, Inhabited

/-- The state of the machine. -/
structure State where
  heap : Array (Option Val)
  /-- The strong count of each `Rc` allocation. -/
  strong : Array Nat
  /-- The cells that a closure keeps (`CaptureMode::Kept`): the end of the
  variable does not end them, so the closure can read them later. -/
  kept : Array Bool := #[]
  frames : List Frame
  out : Array String
  steps : Nat
  deriving Inhabited

/-- The program and its types. -/
structure Env where
  prog : Program
  tys : Tys

abbrev M := ExceptT Stop (StateM State)

def fault {α} (m : String) : M α := throw (.fault m)
def ub {α} (m : String) : M α := throw (.ub m)
def unsupported {α} (m : String) : M α := throw (.unsupported m)

/-! ## The heap -/

def alloc (v : Val) : M Addr := do
  let s ← get
  set { s with heap := s.heap.push (some v), strong := s.strong.push 0, kept := s.kept.push false }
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
  | .tuple vs | .strct _ vs | .enm _ _ vs | .list vs => for x in vs do dropVal x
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
  | f :: _ => return f
  | [] => ub "no frame"

def setTop (f : Frame) : M Unit :=
  modify fun s => match s.frames with
    | _ :: fs => { s with frames := f :: fs }
    | [] => s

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
      | .closure _ cells _ => match cells[k]? with
        | some a => pure ((⟨a, []⟩ : Ptr), rest)
        | none => ub "a copy environment names no capture cell"
      | _ => ub "the value of a copy region is not a closure"
    | some _, _ => ub "the environment of a copy region is used as a whole"
    | none, proj =>
      if f.envLocal == some pl.local then
        match proj with
        | .Field k :: rest => match f.caps[k]? with
          | some a => pure (⟨a, []⟩, rest)
          | none => ub s!"the environment has no capture {k}"
        | _ => ub "the environment is used as a whole"
      else pure (⟨← cellOf pl.local, []⟩, proj)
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
  | .tuple xs, .tuple ys | .strct _ xs, .strct _ ys | .list xs, .list ys =>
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
  | .strct adt fs =>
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
  | .cap => return "<capability>"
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
    | .ByRef, o => cells := cells.push (← alloc (← readOperand o))
    | .Cap, o@(.Copy _) | .Kont, o@(.Copy _) => cells := cells.push (← alloc (← readOperand o))
    | _, _ => ub "a capability or a continuation capture is not a place"
  return .closure c cells.toList owned.toList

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
    | .Struct t => return .strct (← adtOf env t) vs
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
    | .closure c _ _ => return .bool (cs.contains c)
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
  | .Consume pl => let p ← evalPlace pl; store p .moved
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
  | .UnwindValue .. | .UnwindKont _ => unsupported "an unwind path (stage M2 part 2)"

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

/-- Starts a frame of body `b` with the arguments in its parameters. -/
def pushFrame (env : Env) (b : BodyId) (args : List Val) (ret : Option Ret)
    (caps : Array Addr := #[]) : M Unit := do
  let bd ← body env b
  let mut cells : Array (Option Addr) := Array.replicate bd.locals.size none
  let params := bd.params.toList.filter fun l =>
    match bd.locals[l]?.map (·.kind) with
    | some (LocalKind.Param _) => true
    | _ => false
  for (l, v) in params.zip args do
    if l < cells.size then cells := cells.set! l (some (← alloc v))
  if bd.ret < cells.size then cells := cells.set! bd.ret (some (← alloc .moved))
  for (_, l) in bd.caps do
    if l < cells.size then cells := cells.set! l (some (← alloc .cap))
  if bd.kont.isSome then unsupported "a clause frame (stage M2 part 2)"
  let isUpvar (l : LocalId) : Bool :=
    match bd.locals[l]?.map (·.kind) with
    | some (LocalKind.Upvar _) => true
    | _ => false
  if (List.range bd.locals.size).any isUpvar then
    unsupported "a frame with upvar locals (stage M2 part 2)"
  let envLocal := (List.range bd.locals.size).find? fun l =>
    bd.locals[l]?.map (·.kind) == some LocalKind.Env
  let copyEnvs := env.prog.regions.toList.filterMap fun r =>
    if r.body == b then r.env_local.map (·, r.value) else none
  modify fun s => { s with frames :=
    { body := b, block := bd.entry, stmt := 0, cells, ret, envLocal, caps, copyEnvs } :: s.frames }

def goto (b : BlockId) : M Unit := do
  let f ← top
  setTop { f with block := b, stmt := 0 }

/-- Calls function `f` with the arguments. -/
def callFn (env : Env) (f : FnId) (args : List Val) (dest : Place) (next : Option BlockId) :
    M Unit := do
  let some d := env.prog.fns[f]? | ub s!"no function f{f}"
  match d.body with
  | some b =>
    match next with
    | some n => pushFrame env b args (some ⟨dest, n⟩)
    | none => pushFrame env b args none
  | none =>
    if d.intrinsic.isSome then unsupported s!"the intrinsic `{d.name}` (stage M2 part 3)"
    let v ← native env d.name args
    store (← evalPlace dest) v
    match next with
    | some n => goto n
    | none => fault "a call that does not return returned"

/-- Calls a closure value (`call_value`). The frame takes the value of each
cell that the closure owns into a new cell (`take_captures`), so a second
call finds a moved value there. -/
def callClosure (env : Env) (c : ClosureId) (cells owned : List Addr) (args : List Val)
    (dest : Place) (next : Option BlockId) : M Unit := do
  let some d := env.prog.closures[c]? | ub s!"no closure c{c}"
  let mut caps : Array Addr := #[]
  for a in cells do
    if owned.contains a then
      let v ← load ⟨a, []⟩
      store ⟨a, []⟩ .moved
      caps := caps.push (← alloc v)
    else caps := caps.push a
  match next with
  | some n => pushFrame env d.body args (some ⟨dest, n⟩) caps
  | none => pushFrame env d.body args none caps

/-! ## Terminators -/

def switchKey (v : Val) : M Nat := do
  match ← derefVal v with
  | .bool b => return if b then 1 else 0
  | .int i => return if i < 0 then 2 ^ 128 - 1 else i.toNat
  | _ => ub "a switch on a value that is not an integer"

def execTerm (env : Env) (bd : Body) (t : TermKind) : M Unit := do
  match t with
  | .Goto b => goto b
  | .Switch on arms otherwise =>
    let k ← switchKey (← readOperand on)
    match arms.find? (fun (v, _) => v == k) with
    | some (_, b) => goto b
    | none => goto otherwise
  | .Return =>
    let f ← top
    let v ← match f.cells[bd.ret]? with
      | some (some a) => do let v ← load ⟨a, []⟩; free a; pure v
      | _ => ub "the result has no cell"
    for c in f.cells do
      if let some a := c then
        if (← get).heap[a]? matches some (some _) then
          if a != (f.cells[bd.ret]?.join.getD 0) && !(← isKept a) then free a
    modify fun s => { s with frames := s.frames.drop 1 }
    match f.ret with
    | some r =>
      let p ← evalPlace r.dest
      dropVal (← load p)
      store p v
      goto r.next
    | none =>
      if (← get).frames.isEmpty then
        modify fun s => { s with frames := [] }
      else fault "a call that does not return returned"
  | .Unreachable => fault "no `match` arm matches the value"
  | .Assert cond next _ =>
    match ← derefVal (← readOperand cond) with
    | .bool true => goto next
    | .bool false => fault "the condition is false"
    | _ => ub "an assert of a value that is not a bool"
  | .IterNext iter dest next done =>
    let p ← evalPlace iter
    match ← load p with
    | .iter (.range a b) =>
      if a < b then
        store p (.iter (.range (a + 1) b))
        store (← evalPlace dest) (.int a)
        goto next
      else goto done
    | .iter (.elems buf i hi) =>
      if i < hi then
        store p (.iter (.elems buf (i + 1) hi))
        store (← evalPlace dest) (.ref ⟨buf, [i]⟩)
        goto next
      else goto done
    | _ => ub "a next of a value that is not an iterator"
  | .Call callee args dest _ next _ =>
    let vs ← args.toList.mapM readOperand
    match callee with
    | .Fn f _ => callFn env f vs dest next
    | .Value o =>
      match ← derefVal (← readOperand o) with
      | .fnItem f => callFn env f vs dest next
      | .closure c cells owned => callClosure env c cells owned vs dest next
      | .moved => ub "a call of a moved value"
      | _ => ub "a call of a value that is not a function"
  | .UnwindExit => unsupported "an unwind path (stage M2 part 2)"
  | .Perform .. | .Resume .. | .Handle .. => unsupported "effects (stage M2 part 2)"
  | .Scope .. | .ScopeWait .. | .Spawn .. | .Join .. | .Detach .. | .Fork .. =>
    unsupported "tasks (stage M2 part 3)"

/-! ## Steps and runs -/

/-- One step: the next statement or the terminator of the top frame. -/
def step (env : Env) : M Unit := do
  let f ← top
  let bd ← body env f.body
  let some blk := bd.blocks[f.block]? | ub s!"no block bb{f.block}"
  modify fun s => { s with steps := s.steps + 1 }
  if h : f.stmt < blk.stmts.size then
    setTop { f with stmt := f.stmt + 1 }
    execStmt env bd blk.stmts[f.stmt].kind
  else
    execTerm env bd blk.term.kind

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
        pushFrame env b [] none
      | none => unsupported "no main"
    | none => unsupported "no main"
    runFuel env fuel
  match (go.run).run start with
  | (.ok (), s) => { out := s.out, stop := none }
  | (.error e, s) => { out := s.out, stop := some e }

end Weft.Sem
