/-
The Lean machine for the core IR (Track M, stage M2). It runs the whole core IR
that the interpreter runs: function items, closures, places, references, `Vec`,
`Box` and `Rc` buffers, aggregates, `match`, loops and iterators, `assert` and
`print`; effects (`handle`, `perform`, `resume`, `multi` continuations, the abort
of a continuation, cleanup chains, linear values and `on abort`); and tasks
(`scope`, `spawn`, `join`, `detach`, `fork`, cancellation, `with_timeout`,
`sim.run`, virtual time and the seeded scheduler of `machine/mod.rs`); `main(env)`
with the capabilities of the runtime, and user `extern fn` calls (the default
value of the result type; a `blocking` call waits one millisecond for the pool).
It does not do real I/O (`FsCap.read`, `NetCap.listen`, `http.serve`): such a
call stops with `unsupported`, and the differential test counts it out.

The stack holds code frames and marks, as `machine::Frame` does. A value that a
frame gets (a call result, a `resume` value) goes to the destination of the
terminator that the frame waits at (`Frame.pending`). A deadlock (each task waits
and no timer can wake one) is UB (ADR 0018, `ub_deadlock`).

The machine is a small-step machine: `step` runs one statement or one terminator
of the top frame, or one step of an unwinding or a `fork`. `runAll` is the
scheduler loop.
-/
import Weft.Sem.Value
import Weft.Sem.Fan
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
  /-- The upvar locals that have a cell of the site (a ghost field for the proofs: no
  step reads it). -/
  lent : List LocalId := []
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

/-- How a task ended (`TaskResult`). -/
inductive TaskRes where
  | ok (v : Val)
  | failed (msg : String)
  | cancelled
  deriving Repr, Inhabited

/-- What happens when an unwinding ends (`After`). -/
inductive After where
  /-- Give a value to the frame below. -/
  | deliver (v : Val)
  /-- End the task. -/
  | finish (r : TaskRes)
  /-- Perform `fail(msg)` with these handlers (a timeout, a failed child). -/
  | fail (msg : String) (henv : HEnv)
  deriving Repr, Inhabited

/-- One frame of the stack (`machine::Frame`). -/
inductive SFrame where
  | code (f : Frame)
  /-- A `handle` mark: the delimiter of a continuation. -/
  | handle (id : Nat) (clauses : List Clause) (outer : HEnv)
  /-- A running clause and its continuation. -/
  | clause (k : Nat)
  /-- An unwinding: the frames that remain (the innermost first), the linear
  values that wait for `on abort`, and what happens at the end. `prepass` says
  that the children of its scopes were cancelled; `children` must end first. -/
  | unwind (frames : List SFrame) (aborts : List Val) (after : After) (prepass : Bool)
      (children : List Nat)
  /-- A `scope`. -/
  | scope (s : Nat)
  /-- A `fork` that waits for its branches. -/
  | fork (s : Nat) (tasks : List Nat) (henv : HEnv)
  /-- A `with_timeout` block. -/
  | timeout (id : Nat) (henv : HEnv)
  /-- A `sim.run` body, and the simulated worker of the task before it. -/
  | sim (sim : Nat) (outer : Nat)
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
  /-- Ghost: the task that made the record (U5g.3). No rule of the machine reads it. -/
  owner : Nat := 0
  deriving Repr, Inhabited

/-- The state of a linear value (`LinState`). -/
inductive LinSt where
  | live | consumed | aborted
  deriving Repr, BEq, Inhabited

/-- The state of a task (`TState`). -/
inductive TState where
  | ready | running | blocked | done
  deriving Repr, BEq, Inhabited

/-- What a blocked task waits for (`Wait`). -/
inductive Wait where
  | sleep
  | join (t : Nat)
  | scope (s : Nat)
  | children (ts : List Nat)
  deriving Repr, BEq, Inhabited

/-- A task (`Task`). The frames of the running task are in `State.frames`. -/
structure Task where
  frames : List SFrame
  st : TState := .ready
  worker : Nat := 0
  simWorker : Nat := 0
  scope : Option Nat := none
  result : Option TaskRes := none
  /-- The linear state of the handle; its `on abort` cancels the task. -/
  handle : LinSt := .live
  cancel : Bool := false
  wake : Option Val := none
  wait : Option Wait := none
  waitSeq : Nat := 0
  suspended : Bool := true
  /-- The simulation of the spawn site. -/
  sim : Option Nat := none
  /-- A ghost field (stage SR): the shape of the result of the body that the task runs
  (`retShape`). Only the proofs read it. -/
  shape : Option Weft.Safety.VTy := none
  deriving Repr, Inhabited

/-- The scope of a `fork` of a parallel chain waits for the tasks of its items (ADR
0029): how their results join, and for a `reduce`, the next level of the tree (`TreeLevel`):
the closure, the chain and the buffer of the list of the values. -/
structure FanWait where
  join : FanJoin
  again : Option (Val × Fan × Addr) := none
  deriving Repr

/-- A scope (`ScopeRec`). -/
structure ScopeRec where
  owner : Nat
  children : List Nat := []
  failure : Option String := none
  propagated : Bool := false
  henv : HEnv
  /-- The chain that the `fork` of this scope runs, if any (ADR 0029). -/
  fan : Option FanWait := none
  deriving Repr, Inhabited

/-- A timer (`Timer`). -/
inductive Timer where
  | wake (task : Nat) (seq : Nat) (v : Val)
  | timeout (task : Nat) (id : Nat)
  deriving Repr, Inhabited

/-- A simulation (`SimState`). -/
structure SimSt where
  /-- The time of the machine when the simulation started. -/
  start : Nat
  /-- The time that `sim.clock.advance` added to the clock of the simulation. -/
  skew : Nat := 0
  sched : UInt64
  rand : UInt64
  queues : Array (List Nat)
  deriving Repr, Inhabited

/-- What a step did (`Flow`). -/
inductive Flow where
  | cont | yield | preempt | block | done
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
  /-- The next handler instance or timeout. -/
  nextId : Nat := 1
  out : Array String
  steps : Nat
  tasks : Array Task := #[]
  /-- The running task. Its frames are `frames`. -/
  cur : Nat := 0
  /-- The run queue of each worker. -/
  queues : Array (List Nat) := #[[]]
  scopes : Array ScopeRec := #[]
  /-- The timers, by time and number. -/
  timers : List ((Nat × Nat) × Timer) := []
  timerSeq : Nat := 0
  /-- The simulation whose clock each `with_timeout` block uses, by the id of the block:
  `none` is the clock of the run (`TimerRec::sim`). -/
  timeoutSims : List (Nat × Option Nat) := []
  /-- The `with_timeout` blocks whose deadline passed. -/
  expired : List Nat := []
  /-- The virtual time of the machine in milliseconds. -/
  now : Nat := 0
  /-- The time that `sim.clock.advance` outside a simulation added to the clock of the
  run. -/
  skew : Nat := 0
  sched : UInt64 := 0
  rand : UInt64 := 0
  sims : Array SimSt := #[]
  /-- The tasks whose handle a drop ended. -/
  droppedTasks : List Nat := []
  /-- What the last step did. -/
  flow : Flow := .cont
  quantumUsed : Nat := 0
  deriving Inhabited

/-- The program and its types. -/
structure Env where
  prog : Program
  tys : Tys
  /-- No root handlers (`--no-runtime`). -/
  noRuntime : Bool := false
  /-- The user `extern fn` items. -/
  externs : Array UserExtern := #[]
  /-- The seed of the scheduler (`--seed`). -/
  seed : UInt64 := 0
  /-- The number of workers (`--workers`). -/
  workers : Nat := 1
  /-- The steps before a back edge yields to the scheduler. -/
  quantum : Nat := 1000

abbrev M := ExceptT Stop (StateM State)

def fault {α} (m : String) : M α := throw (.fault m)

/-- The start of the message of a misuse of a linear value. -/
def linearTag : String := "linear: "

/-- A misuse of a linear value (`ub_linear`, stage M8): a consume of a value that is not
live, or an unwinding that meets a live linear value with no `on abort`. It is UB for
M-SAFE (no checked program comes here). The interpreter reports it as a fault; on a
program that the checker rejects, the differential runner takes UB as a match of any
end (the message starts with `linearTag`). -/
def linFault {α} (m : String) : M α := throw (.ub (linearTag ++ m))
def ub {α} (m : String) : M α := throw (.ub m)

/-- The bound on the depth of a recursion of the machine over values and frames
(a nested value, a chain of references, a stack of frames). Each recursive
function of the machine takes it as fuel, so that it is total and a proof can
unfold it (M5). A run that needs more stops with `fuel`. -/
def deepFuel : Nat := 100000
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
def dropVal.go (fuel : Nat) (v : Val) : M Unit :=
  match fuel with
  | 0 => throw .fuel
  | fuel + 1 => do
      match v with
      | .tuple vs | .strct _ vs _ | .enm _ _ vs | .list _ vs => for x in vs do dropVal.go fuel x
      | .vec a _ | .boxed a =>
        match (← get).heap[a]? with
        | some (some inner) => dropVal.go fuel inner; free a
        | _ => pure ()
      | .task t => modify fun s => { s with droppedTasks := t :: s.droppedTasks }
      | .rc a =>
        let n := (← get).strong.getD a 0
        modify fun s => { s with strong := s.strong.set! a (n - 1) }
        if n == 1 then
          match (← get).heap[a]? with
          | some (some inner) => dropVal.go fuel inner
          | _ => pure ()
      | _ => pure ()

@[inherit_doc dropVal.go]
def dropVal (v : Val) : M Unit := dropVal.go deepFuel v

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
def derefVal.go (fuel : Nat) (v : Val) : M Val :=
  match fuel with
  | 0 => throw .fuel
  | fuel + 1 => do
      match v with
      | .ref p => derefVal.go fuel (← load p)
      | .boxed a | .rc a => derefVal.go fuel (← load ⟨a, []⟩)
      | x => return x

@[inherit_doc derefVal.go]
def derefVal (v : Val) : M Val := derefVal.go deepFuel v

def intOf (v : Val) : M Int := do
  match ← derefVal v with
  | .int i => return i
  | _ => ub "an integer was expected"

/-- The run-time place of an IR place. -/
def evalPlace.go (fuel : Nat) (pl : Place) : M Ptr :=
  match fuel with
  | 0 => throw .fuel
  | fuel + 1 => do
      let f ← top
      let (start, rest) ← match f.copyEnvs.lookup pl.local, pl.proj.toList with
        | some v, .Field k :: rest =>
          match ← load (← evalPlace.go fuel v) with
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
          -- A slice is a reference to a part of a buffer: `*s` names the slice.
          | .slice .. => pure ()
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
          | .vec a _ =>
            if i < 0 then fault "a negative index"
            p := ⟨a, [i.toNat]⟩
          | .slice a lo _ =>
            if i < 0 then fault "a negative index"
            p := ⟨a, [lo + i.toNat]⟩
          | _ => ub "an index of a value that is not a Vec"
        | .Elems => pure ()
        | .Split .. => unsupported "a split place"
      return p

@[inherit_doc evalPlace.go]
def evalPlace (pl : Place) : M Ptr := evalPlace.go deepFuel pl

/-- The elements of a `Vec` or a slice place: its buffer and the range. -/
def elemsOf (v : Val) : M (Addr × Nat × Nat) := do
  match ← derefVal v with
  | .vec a _ => match ← load ⟨a, []⟩ with
    | .list _ vs => return (a, 0, vs.length)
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

/-- The integer `i` of type `t`, or a fault if it does not fit (`Op::CheckInt`). -/
def checkInt (t : Option IntTy) (i : Int) : M Val :=
  let r := (t.map intTyRange).getD (intTyRange .I64)
  if i < r.1 || i > r.2 then
    fault "integer overflow"
  else pure (.int i)

/-- Structural equality of two values (the interpreter compares through references). -/
def valEq.go (fuel : Nat) (a b : Val) : M Bool :=
  match fuel with
  | 0 => throw .fuel
  | fuel + 1 => do
      let a ← derefVal a
      let b ← derefVal b
      match a, b with
      | .unit, .unit => return true
      | .bool x, .bool y => return x == y
      | .int x, .int y => return x == y
      | .str x, .str y => return x == y
      | .dur x, .dur y => return x == y
      | .tuple xs, .tuple ys | .strct _ xs _, .strct _ ys _ | .list _ xs, .list _ ys =>
        if xs.length != ys.length then return false
        for (x, y) in xs.zip ys do
          unless ← valEq.go fuel x y do return false
        return true
      | .enm _ k xs, .enm _ l ys =>
        if k != l || xs.length != ys.length then return false
        for (x, y) in xs.zip ys do
          unless ← valEq.go fuel x y do return false
        return true
      | .vec p _, .vec q _ => valEq.go fuel (← load ⟨p, []⟩) (← load ⟨q, []⟩)
      | _, _ => unsupported "an equality of these values"

@[inherit_doc valEq.go]
def valEq (a b : Val) : M Bool := valEq.go deepFuel a b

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
    | .Le => return .bool (!(y < x))
    | .Ge => return .bool (!(x < y))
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

/-- The text of a value, as `print` shows it (`Display` of `value.rs`). -/
def showVal.go (fuel : Nat) (env : Env) (v : Val) (topLevel : Bool) (depth : Nat) : M String :=
  match fuel with
  | 0 => throw .fuel
  | fuel + 1 => do
      if depth > 24 then return "..."
      let list (vs : List Val) : M String := do
        let parts ← vs.mapM (fun x => showVal.go fuel env x false (depth + 1))
        return "[" ++ ", ".intercalate parts ++ "]"
      match v with
      | .unit => return "()"
      | .bool b => return toString b
      | .int i => return toString i
      | .str s => return if topLevel then s else debugStr s
      | .dur ms => return if ms % 1000 == 0 then s!"{ms / 1000}s" else s!"{ms}ms"
      | .tuple vs =>
        let parts ← vs.mapM (fun x => showVal.go fuel env x false (depth + 1))
        return "(" ++ ", ".intercalate parts ++ (if vs.length == 1 then "," else "") ++ ")"
      | .strct adt fs _ =>
        let some d := env.tys.adts[adt]? | ub "no such type"
        if fs.isEmpty then return d.name
        let names : List String := match d.kind with
          | .Struct fds => fds.toList.map (fun (x : FieldDecl) => x.name)
          | _ => []
        let mut parts := #[]
        for (f, i) in fs.zipIdx do
          let s ← showVal.go fuel env f false (depth + 1)
          parts := parts.push (match names[i]? with | some n => n ++ ": " ++ s | none => s)
        return d.name ++ " { " ++ ", ".intercalate parts.toList ++ " }"
      | .enm adt k fs =>
        let some d := env.tys.adts[adt]? | ub "no such type"
        let name := match d.kind with
          | .Enum vds => (vds[k]?.map (fun (x : VariantDecl) => x.name)).getD ""
          | _ => ""
        if fs.isEmpty then return name
        let parts ← fs.mapM (fun x => showVal.go fuel env x false (depth + 1))
        return name ++ "(" ++ ", ".intercalate parts ++ ")"
      | .list _ vs => list vs
      | .vec a _ => match (← get).heap[a]? with
        | some (some (.list _ vs)) => list vs
        | _ => ub "a read of a freed buffer (a dangling reference)"
      | .slice a lo hi => match (← get).heap[a]? with
        | some (some (.list _ vs)) => list ((vs.drop lo).take (hi - lo))
        | _ => ub "a read of a freed buffer (a dangling reference)"
      | .boxed a | .rc a => match (← get).heap[a]? with
        | some (some x) => showVal.go fuel env x topLevel (depth + 1)
        | _ => ub "a read of a freed cell (a dangling reference)"
      | .weak _ => return "Weak"
      | .ref p => showVal.go fuel env (← load p) topLevel (depth + 1)
      | .fnItem f => return s!"<fn {(env.prog.fns[f]?.map (·.name)).getD "?"}>"
      | .iter _ => return "<iterator>"
      | .cap .. => return "<capability>"
      | .resp _ _ b => return b
      | .rcap c => return match c with
        | .fs => "<FsCap>"
        | .net => "<NetCap>"
        | .stdout => "<Stdout>"
      | .kont _ => return "<continuation>"
      | .task t => return s!"<task {t}>"
      | .scope _ => return "<scope>"
      | .closure .. => return "<closure>"
      | .moved => ub "a read of a moved value"

@[inherit_doc showVal.go]
def showVal (env : Env) (v : Val) (topLevel : Bool) (depth : Nat) : M String := showVal.go deepFuel env v topLevel depth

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

mutual
/-- The ghost shape that a value shows, if it shows one (stage NB): a scalar, a tuple or
a struct with no linear id of such values, or a `Vec` with a tag. No step reads it. -/
def valTag : Val → Option Weft.Safety.VTy
  | .int _ => some .int
  | .bool _ => some .bool
  | .unit => some .unit
  | .str _ => some .str
  | .dur _ => some .dur
  | .tuple vs => (valTags vs).map .tuple
  | .strct a vs none => (valTags vs).map (.strct a)
  | .vec _ (some e) => some (.vec e)
  | _ => none
/-- The ghost shapes of the values `vs`, if each value shows one. -/
def valTags : List Val → Option (List Weft.Safety.VTy)
  | [] => some []
  | v :: vs =>
    match valTag v, valTags vs with
    | some k, some ks => some (k :: ks)
    | _, _ => none
end

/-- The ghost tag of a `Vec` literal with the elements `vs` (stages VL, NB): the shape that
the first element shows (`valTag`). A literal with no element has no tag. The tag is
ghost: no step reads it, except the proofs. -/
def litTag : List Val → Option Weft.Safety.VTy
  | v :: _ => valTag v
  | [] => none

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
    | .Array | .Vec =>
      let t := litTag vs
      return .vec (← alloc (.list t vs)) t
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
def extractLinear.go (fuel : Nat) (v : Val) : M (Val × List Val) :=
  match fuel with
  | 0 => throw .fuel
  | fuel + 1 => do
      let many (vs : List Val) : M (List Val × List Val) := do
        let mut out : Array Val := #[]
        let mut found : List Val := []
        for x in vs do
          let (r, f) ← extractLinear.go fuel x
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
      | .task t =>
        if ((← get).tasks[t]?.map (·.handle)) == some LinSt.live then return (.moved, [v])
        return (v, [])
      | .enm a k fs => let (fs', f) ← many fs; return (.enm a k fs', f)
      | .tuple vs => let (vs', f) ← many vs; return (.tuple vs', f)
      | .list t vs => let (vs', f) ← many vs; return (.list t vs', f)
      | .vec c _ | .boxed c =>
        match (← get).heap[c]? with
        | some (some inner) =>
          let (r, f) ← extractLinear.go fuel inner
          store ⟨c, []⟩ r
          return (v, f)
        | _ => return (v, [])
      | .closure _ _ owned _ =>
        let mut found : List Val := []
        for c in owned do
          match (← get).heap[c]? with
          | some (some inner) =>
            let (r, f) ← extractLinear.go fuel inner
            store ⟨c, []⟩ r
            found := found ++ f
          | _ => pure ()
        return (v, found)
      | _ => return (v, [])

@[inherit_doc extractLinear.go]
def extractLinear (v : Val) : M (Val × List Val) := extractLinear.go deepFuel v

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
      linFault s!"a linear value of type `{ty}` has no `on abort`, so the unwinder cannot finish it"
    | _ => return false
  | .task t =>
    -- The runtime cancels the task: that is the `on abort` of a handle.
    if ((← get).tasks[t]?.map (·.handle)) == some LinSt.live then
      modify fun s => { s with tasks := s.tasks.modify t fun x => { x with handle := .aborted } }
      return true
    return false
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
      | some (.aborted, _) => linFault "a linear value was consumed after `on abort` finished it"
      | some (.consumed, _) => linFault "a linear value was consumed twice"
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
    unless live.isEmpty do push (.unwind [] live (.deliver .unit) true [])
  | .UnwindKont l =>
    let some a := (← top).cells[l]?.join | return
    match (← get).heap[a]?.join with
    | some (.kont k) =>
      if ← dropNow k then
        let frames ← takeFrames k
        unless frames.isEmpty do push (.unwind frames [] (.deliver .unit) false [])
    | _ => pure ()

/-! ## Calls -/

/-- The receiver: references are followed, a handle stays (`recv_value`). -/
def derefRecv.go (fuel : Nat) (v : Val) : M Val :=
  match fuel with
  | 0 => throw .fuel
  | fuel + 1 => do
      match v with
      | .ref p => derefRecv.go fuel (← load p)
      | x => return x

@[inherit_doc derefRecv.go]
def derefRecv (v : Val) : M Val := derefRecv.go deepFuel v

/-- Writes a JSON string literal (`json_str`). -/
def jsonStr (s : String) : String := Id.run do
  let mut out := "\""
  for ch in s.toList do
    out := out ++ match ch with
      | '"' => "\\\""
      | '\\' => "\\\\"
      | '\n' => "\\n"
      | '\t' => "\\t"
      | '\r' => "\\r"
      | c => if c.toNat < 0x20 then
          let h := (Nat.toDigits 16 c.toNat)
          "\\u" ++ String.ofList (List.replicate (4 - h.length) '0' ++ h)
        else c.toString
  return out ++ "\""

/-- The JSON text of a value (`json`). A dangling reference and a value with no
JSON form give `null`. -/
def jsonVal.go (fuel : Nat) (env : Env) (v : Val) (depth : Nat) : M String :=
  match fuel with
  | 0 => throw .fuel
  | fuel + 1 => do
      if depth > 24 then return "null"
      let heapAt (p : Ptr) : M (Option Val) := do
        match (← get).heap[p.addr]? with
        | some (some x) => return x.get? p.path
        | _ => return none
      let mut v := v
      for _ in [0:24] do
        match v with
        | .ref p => match ← heapAt p with
          | some x => v := x
          | none => break
        | _ => break
      let list (vs : List Val) : M String := do
        let parts ← vs.mapM (fun x => jsonVal.go fuel env x (depth + 1))
        return "[" ++ ",".intercalate parts ++ "]"
      match v with
      | .bool b => return toString b
      | .int i => return toString i
      | .dur d => return toString d
      | .str s => return jsonStr s
      | .tuple vs => list vs
      | .strct a fs _ =>
        let names := match (env.tys.adts[a]?).map (·.kind) with
          | some (.Struct ds) => ds.toList.map (fun (d : FieldDecl) => d.name)
          | _ => []
        let mut parts : List String := []
        for (f, i) in fs.zipIdx do
          parts := parts ++ [jsonStr (names.getD i "") ++ ":" ++ (← jsonVal.go fuel env f (depth + 1))]
        return "{" ++ ",".intercalate parts ++ "}"
      | .enm a k fs =>
        let name := match (env.tys.adts[a]?).map (·.kind) with
          | some (.Enum vs) => (vs[k]?.map (fun (d : VariantDecl) => d.name)).getD ""
          | _ => ""
        match name, fs with
        | "None", [] => return "null"
        | "Some", [x] => jsonVal.go fuel env x (depth + 1)
        | n, [] => return jsonStr n
        | n, fs => return "{" ++ jsonStr n ++ ":" ++ (← list fs) ++ "}"
      | .boxed c | .rc c => match ← heapAt ⟨c, []⟩ with
        | some x => jsonVal.go fuel env x (depth + 1)
        | none => return "null"
      | .list _ vs => list vs
      | .vec c _ => match ← heapAt ⟨c, []⟩ with
        | some (.list _ vs) => list vs
        | _ => return "null"
      | .slice c lo hi => match ← heapAt ⟨c, []⟩ with
        | some (.list _ vs) =>
          let lo' := min lo vs.length
          list ((vs.drop lo').take ((max hi lo' |> min vs.length) - lo'))
        | _ => return "null"
      | _ => return "null"

@[inherit_doc jsonVal.go]
def jsonVal (env : Env) (v : Val) (depth : Nat) : M String := jsonVal.go deepFuel env v depth

/-- The ghost tag of a new `Vec` that goes to place `dest` of the top frame (stage E1). -/
def destTag (env : Env) (dest : Place) : M (Option Weft.Safety.VTy) := do
  let f ← top
  return if dest.proj.isEmpty then
    (env.prog.bodies[f.body]?).bind fun bd => Weft.Safety.tagOf env.tys bd dest.local
  else none

/-- A native function of the standard library (`machine/natives.rs`). The result goes to
place `dest`: only the ghost tag of a new `Vec` uses it. -/
def native (env : Env) (name : String) (args : List Val) (dest : Place) : M Val := do
  let arg (i : Nat) : Val := args.getD i .unit
  match name with
  | "Vec.new" => let t ← destTag env dest; return .vec (← alloc (.list t [])) t
  | "Vec.push" =>
    match ← derefVal (arg 0) with
    | .vec a _ => match ← load ⟨a, []⟩ with
      | .list t vs => store ⟨a, []⟩ (.list t (vs ++ [arg 1])); return .unit
      | _ => ub "a Vec buffer that is not a list"
    | _ => fault "cannot push to a slice"
  | "Vec.pop" =>
    let (a, _, _) ← elemsOf (arg 0)
    match ← load ⟨a, []⟩ with
    | .list t vs => match vs.getLast? with
      | some x => store ⟨a, []⟩ (.list t vs.dropLast); mkOption env (some x)
      | none => mkOption env none
    | _ => ub "a Vec buffer that is not a list"
  | "Vec.clear" =>
    let (a, _, _) ← elemsOf (arg 0)
    match ← load ⟨a, []⟩ with
    | .list t vs => store ⟨a, []⟩ (.list t []); for x in vs do dropVal x
    | _ => ub "a Vec buffer that is not a list"
    return .unit
  | "Vec.len" | "Slice.len" => let (_, lo, hi) ← elemsOf (arg 0); return .int (hi - lo)
  | "Vec.get" | "Slice.get" =>
    let i ← intOf (arg 1)
    let (a, lo, hi) ← elemsOf (arg 0)
    if i < 0 || lo + i.toNat ≥ hi then fault s!"index {i} is out of bounds"
    return .ref ⟨a, [lo + i.toNat]⟩
  | "Vec.split_at" | "Vec.split_mut" | "Slice.split_at" | "Slice.split_mut" =>
    let m ← intOf (arg 1)
    let (a, lo, hi) ← elemsOf (arg 0)
    if m < 0 || lo + m.toNat > hi then fault "the split point is out of bounds"
    return .tuple [.slice a lo (lo + m.toNat), .slice a (lo + m.toNat) hi]
  | "Vec.append" =>
    let (a, _, _) ← elemsOf (arg 0)
    let (b, _, _) ← elemsOf (arg 1)
    match ← load ⟨b, []⟩ with
    | .list tb ys =>
      store ⟨b, []⟩ (.list tb [])
      match ← load ⟨a, []⟩ with
      | .list t xs => store ⟨a, []⟩ (.list t (xs ++ ys)); return .unit
      | _ => ub "a Vec buffer that is not a list"
    | _ => ub "a Vec buffer that is not a list"
  -- The slice of all elements: a chain starts one task for each item of it (`Fork` with
  -- a `Fan`, ADR 0029).
  | "Vec.par_iter" | "Slice.par_iter" =>
    let (a, lo, hi) ← elemsOf (arg 0)
    return .slice a lo hi
  | "Vec.par_chunks" | "Slice.par_chunks" =>
    if (← intOf (arg 1)) < 1 then fault "a chunk needs at least 1 element"
    let (a, lo, hi) ← elemsOf (arg 0)
    return .slice a lo hi
  | "Vec.par_range" =>
    let (a, _, _) ← elemsOf (arg 0)
    match ← load ⟨a, []⟩ with
    | .list _ [x, y] =>
      let lo ← intOf x
      let hi ← intOf y
      let ns := (List.range (hi - lo).toNat).map fun (k : Nat) => Val.int (lo + Int.ofNat k)
      return .vec (← alloc (.list none ns)) none
    | .list _ _ => fault "internal: a range has two ends"
    | _ => ub "a Vec buffer that is not a list"
  | "Vec.par_any" =>
    let (a, _, _) ← elemsOf (arg 0)
    match ← load ⟨a, []⟩ with
    | .list t (x :: xs) => store ⟨a, []⟩ (.list t xs); return x
    | .list _ [] => fault "internal: a `reduce` has no value"
    | _ => ub "a Vec buffer that is not a list"
  | "Vec.par_item" | "Slice.par_item" =>
    let (a, lo, hi) ← elemsOf (arg 0)
    if lo ≥ hi then fault "internal: a task of a chain has no item"
    return .ref ⟨a, [lo]⟩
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
  | "Response.json" =>
    let body ← jsonVal env (arg 0) 0
    dropVal (arg 0)
    return .resp 200 "application/json" body
  | "Response.text" =>
    return .resp 200 "text/plain" (← showVal env (arg 0) true 0)
  | "Stdout.write" =>
    let line ← showVal env (arg 1) true 0
    modify fun s => { s with out := s.out.push line }
    return .unit
  | "Stdout.write_all" =>
    let (a, lo, hi) ← elemsOf (arg 1)
    match ← load ⟨a, []⟩ with
    | .list _ vs =>
      for x in (vs.drop lo).take (hi - lo) do
        let line ← showVal env x true 0
        modify fun s => { s with out := s.out.push line }
    | _ => ub "a Vec buffer that is not a list"
    dropVal (arg 1)
    return .unit
  | n => unsupported s!"the native function `{n}`"

/-! ## Frames -/

/-- Block `b` of frame `f`, entered. At the entry of a copy region the code runs
with the handlers of the closure value of the region (`PushHenv`). -/
def enterAt (env : Env) (f : Frame) (b : BlockId) : M Frame := do
  let f := { f with block := b, stmt := 0 }
  let region := env.prog.regions.toList.find? fun r => r.body == f.body && r.blocks.contains b
  match region with
  | some r =>
    if r.entry == b then
      let some a := f.cells[r.value.local]?.join
        | ub "the closure value of a copy region has no cell"
      let cv : Option Val := (← get).heap[a]?.join
      let h : HEnv := match cv with
        | some (Val.closure _ _ _ h) => h
        | _ => f.henv
      return { f with henv := h, saved := f.henv :: f.saved }
    return f
  | none => return f

/-- Enters block `b` of the top frame. -/
def enterBlock (env : Env) (b : BlockId) : M Unit := do
  setTop (← enterAt env (← top) b)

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
  -- A back edge yields when the quantum of the task is used (`BackEdge`).
  if b ≤ f.block && !f.chain && (← get).quantumUsed ≥ env.quantum then
    modify fun s => { s with flow := .preempt }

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

/-- Removes the timer of timeout `id` (`remove_timeout`). -/
def removeTimeout (id : Nat) : M Unit :=
  modify fun s => { s with
    timers := s.timers.filter fun (_, tm) => match tm with
      | .timeout _ x => x != id
      | _ => true
    expired := s.expired.filter (· != id) }

/-- Drops the frames of a continuation that will not run (`drop_frames`). -/
def dropFrames.go (fuel : Nat) (env : Env) (fs : List SFrame) : M Unit :=
  match fuel with
  | 0 => throw .fuel
  | fuel + 1 => do
      for f in fs do
        match f with
        | .code cf => endFrame env cf
        | .clause k =>
          let inner ← takeFrames k
          endCont k
          dropFrames.go fuel env inner
        | .unwind inner .. => dropFrames.go fuel env inner
        | .timeout id _ => removeTimeout id
        | _ => pure ()

@[inherit_doc dropFrames.go]
def dropFrames (env : Env) (fs : List SFrame) : M Unit := dropFrames.go deepFuel env fs

/-- The upvar locals of body `bd` that the binds give a cell of the site. -/
def lentOf (bd : Body) (binds : List (LocalId × Bind)) : List LocalId :=
  (List.range bd.locals.size).filter fun l =>
    (bd.locals[l]?.map (·.kind)) matches some (LocalKind.Upvar _) &&
      (binds.lookup l) matches some (.cell _)

/-- Makes a frame of body `b` (`code_frame`). The arguments go to the parameters.
`envCaps` are the capture cells of a closure; `binds` name the cells of the site
for the upvar locals; `capVal` is the capability of a handled body, and `kontVal`
the continuation of a clause. -/
def mkFrame (env : Env) (b : BodyId) (args : List Val) (henv : HEnv)
    (envCaps : Array Addr := #[]) (binds : List (LocalId × Bind) := [])
    (capVal : Option Val := none) (kontVal : Option Val := none) (owned : List Addr := [])
    (scopeVal : Option Val := none) : M Frame := do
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
    | some LocalKind.ScopeCap =>
      match scopeVal with
      | some sv => cells := cells.set! l (some (← alloc sv))
      | none => ub "a scope body gets no scope capability"
    | some (LocalKind.Upvar _) =>
      match binds.lookup l with
      | some (.cell a) => cells := cells.set! l (some a)
      | some (.view arr) => views := (l, arr) :: views
      | none => ub s!"the upvar local _{l} has no cell of the site"
    | _ => pure ()
  let copyEnvs := env.prog.regions.toList.filterMap fun r =>
    if r.body == b then r.env_local.map (·, r.value) else none
  let lent := lentOf bd binds
  return { body := b, block := bd.entry, stmt := 0, cells, views, copyEnvs, henv, owned, lent }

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
  | .unwind fs ab after pre kids :: rest =>
    modify fun s => { s with frames := .unwind (frames ++ fs) (ab ++ aborts) after pre kids :: rest }
  | _ => ub "no unwinding on top"

/-- Aborts the whole current task (`abort_task`): each frame unwinds, then the task
ends with `r`. -/
def abortTask (r : TaskRes) : M Unit :=
  modify fun s => { s with frames := [.unwind s.frames [] (.finish r) false []] }

/-! ## Tasks -/

/-- The `SplitMix64` generator (`rng.rs`): the next state and value. -/
def splitmix (st : UInt64) : UInt64 × UInt64 :=
  let st := st + 0x9E3779B97F4A7C15
  let z := (st ^^^ (st >>> 30)) * 0xBF58476D1CE4E5B9
  let z := (z ^^^ (z >>> 27)) * 0x94D049BB133111EB
  (st, z ^^^ (z >>> 31))

/-- A value in `0..n` (`Rng::below`); 0 with no step when `n` is 0. -/
def below (st : UInt64) (n : Nat) : UInt64 × Nat :=
  if n == 0 then (st, 0) else
    let (st', z) := splitmix st
    (st', z.toNat % n)

def isUnwind : SFrame → Bool
  | .unwind .. => true
  | _ => false

/-- The frames of task `t`, the top first. -/
def framesOf (t : Nat) : M (List SFrame) := do
  let s ← get
  if t == s.cur then return s.frames
  return ((s.tasks[t]?).map (·.frames)).getD []

def taskOf (t : Nat) : M Task := do
  match (← get).tasks[t]? with
  | some x => return x
  | none => ub s!"no task {t}"

def setTask (t : Nat) (f : Task → Task) : M Unit :=
  modify fun s => { s with tasks := s.tasks.modify t f }

def isDone (t : Nat) : M Bool := return ((← get).tasks[t]?.map (·.st == .done)).getD true

/-- The simulation of the nearest `Sim` frame. -/
def simIn.go : Nat → List SFrame → Option Nat
  | 0, _ => none
  | _ + 1, [] => none
  | _ + 1, .sim s _ :: _ => some s
  | fuel + 1, .unwind fs .. :: rest => (simIn.go fuel fs).orElse fun _ => simIn.go fuel rest
  | fuel + 1, _ :: rest => simIn.go fuel rest

@[inherit_doc simIn.go]
def simIn (fs : List SFrame) : Option Nat := simIn.go deepFuel fs

/-- The simulation that task `t` runs in (`sim_of`). -/
def simOf (t : Nat) : M (Option Nat) := do
  match simIn (← framesOf t) with
  | some s => return some s
  | none => return ((← get).tasks[t]?).bind (·.sim)

/-- The simulation that the running task is in. -/
def curSim (s : State) : Option Nat :=
  (simIn s.frames).orElse fun _ => (s.tasks[s.cur]?).bind (·.sim)

/-- Puts ready task `t` in the run queue of its worker (`enqueue`). -/
def enqueue (t : Nat) : M Unit := do
  let task ← taskOf t
  match ← simOf t with
  | some si =>
    let some sm := (← get).sims[si]? | ub "no such simulation"
    let n := max sm.queues.size 1
    let w := task.simWorker % n
    let q := sm.queues.getD w []
    modify fun s => { s with sims := s.sims.set! si { sm with queues := sm.queues.set! w (q ++ [t]) } }
    setTask t fun x => { x with simWorker := w }
  | none =>
    let qs := (← get).queues
    let n := max qs.size 1
    let w := task.worker % n
    modify fun s => { s with queues := s.queues.set! w (qs.getD w [] ++ [t]) }
    setTask t fun x => { x with worker := w }

/-- Makes a ready task of a blocked one (`wake`). -/
def wake (t : Nat) (v : Option Val) : M Unit := do
  let task ← taskOf t
  if task.st != .blocked then return
  setTask t fun x => { x with
    st := .ready, wait := none, waitSeq := x.waitSeq + 1, wake := v.orElse fun _ => x.wake }
  enqueue t

/-- Blocks the current task (`block`). -/
def block (w : Wait) : M Unit := do
  let c := (← get).cur
  setTask c fun x => { x with st := .blocked, wait := some w, suspended := true }
  modify fun s => { s with flow := .block }

/-- An unwinding runs on the stack of task `t` (`defers`). -/
def defers (t : Nat) : M Bool := return (← framesOf t).any isUnwind

/-- The frames of task `t` above its innermost unwinding (`live_base`). -/
def liveFrames (t : Nat) : M (List SFrame) := return (← framesOf t).takeWhile (!isUnwind ·)

/-- Asks task `t` to stop at its next suspension point (`cancel`). -/
def cancel (t : Nat) : M Unit := do
  let task ← taskOf t
  if task.st == .done || task.cancel then return
  setTask t fun x => { x with cancel := true }
  if task.st == .blocked && !(← defers t) then wake t none

/-- The tasks of each scope in a list of frames (`children_in`). -/
def childrenIn.go (fuel : Nat) (fs : List SFrame) : M (List Nat) :=
  match fuel with
  | 0 => throw .fuel
  | fuel + 1 => do
      let mut out : List Nat := []
      for f in fs do
        match f with
        | .scope sid | .fork sid _ _ =>
          out := out ++ (((← get).scopes[sid]?).map (·.children)).getD []
        | .clause k =>
          let inner : List SFrame := (((← get).conts[k]?).map (·.frames)).getD []
          out := out ++ (← childrenIn.go fuel inner)
        | .unwind inner .. => out := out ++ (← childrenIn.go fuel inner)
        | _ => pure ()
      return out

@[inherit_doc childrenIn.go]
def childrenIn (fs : List SFrame) : M (List Nat) := childrenIn.go deepFuel fs

/-- Wakes each task whose wait holds now (`wake_waiters`). -/
def wakeWaiters : M Unit := do
  let ts := (← get).tasks
  let mut ready : List Nat := []
  for i in List.range ts.size do
    let some t := ts[i]? | continue
    if t.st != .blocked then continue
    let ok ← match t.wait with
      | some (.join j) => isDone j
      | some (.scope sid) => do
        match (← get).scopes[sid]? with
        | some sc => sc.children.allM isDone
        | none => pure true
      | some (.children cs) => cs.allM isDone
      | _ => pure false
    if ok then ready := ready ++ [i]
  for t in ready do wake t none

/-- A child of a scope failed: cancel its siblings and tell the owner (`child_failed`). -/
def childFailed (sid child : Nat) (msg : String) : M Unit := do
  let some sc := (← get).scopes[sid]? | return
  if sc.failure.isNone then
    modify fun s => { s with scopes := s.scopes.set! sid { sc with failure := some msg } }
  for c in sc.children do
    if c != child then cancel c
  let owner ← taskOf sc.owner
  let waitsHere := match owner.wait with
    | some (.scope x) => x == sid
    | some (.join j) => sc.children.contains j
    | some (.children _) => true
    | _ => false
  if owner.st == .done || waitsHere then return
  let live ← liveFrames sc.owner
  let hasFrame := live.any fun f => match f with
    | .scope x | .fork x _ _ => x == sid
    | _ => false
  let propagated := (((← get).scopes[sid]?).map (·.propagated)).getD false
  if owner.st == .blocked && !propagated && hasFrame then wake sc.owner none

/-- Records the end of task `t` (`finish_task`). -/
def finishTask (t : Nat) (r : TaskRes) : M Unit := do
  let task ← taskOf t
  setTask t fun x => { x with st := .done, result := some r, frames := [] }
  if t == (← get).cur then modify fun s => { s with frames := [] }
  match task.scope, r with
  | some sid, .failed m => childFailed sid t m
  | _, _ => pure ()
  wakeWaiters

/-! ## Timers -/

def addTimer (at_ : Nat) (tm : Timer) : M Unit := do
  let n := (← get).timerSeq + 1
  let key := (at_, n)
  let ts := (← get).timers
  let before := ts.filter fun (k, _) => k.1 < at_ || (k.1 == at_ && k.2 < n)
  let after := ts.filter fun (k, _) => !(k.1 < at_ || (k.1 == at_ && k.2 < n))
  modify fun s => { s with timerSeq := n, timers := before ++ [(key, tm)] ++ after }

/-- Fires each timer that is due (`advance_to_next_timer`). -/
def fireTimers : M Unit := do
  for _ in [0:(← get).timers.length + 1] do
    match (← get).timers with
    | [] => return
    | ((at_, _), tm) :: rest =>
      if at_ > (← get).now then return
      modify fun s => { s with timers := rest }
      match tm with
      | .wake task seq v =>
        let ok := ((← get).tasks[task]?).any fun x => x.st == .blocked && x.waitSeq == seq
        if ok then wake task (some v)
      | .timeout task id =>
        if ← isDone task then continue
        modify fun s => { s with expired := s.expired ++ [id] }
        let live ← liveFrames task
        let has := live.any fun f => match f with
          | .timeout x _ => x == id
          | _ => false
        if has && (← taskOf task).st == .blocked then wake task none

/-- Moves the virtual clock to the next timer (`advance_to_next_timer`). -/
def advanceToNextTimer : M Bool := do
  match (← get).timers with
  | [] => return false
  | ((at_, _), _) :: _ =>
    if at_ > (← get).now then modify fun s => { s with now := at_ }
    fireTimers
    return true

/-- The simulation whose clock timer `tm` uses. A task that sleeps keeps its frames, so
its simulation is the one that it had when it went to sleep. -/
def timerSim : Timer → M (Option Nat)
  | .wake t _ _ => simOf t
  | .timeout _ id => return ((← get).timeoutSims.lookup id).getD none

/-- `sim.clock.advance`: moves only the clock of simulation `sim`, or of the run
(`advance_clock`). The time of the machine stays, so each timer of this clock comes `ms`
closer, and the timers of the other clocks do not change. -/
def advanceClock (sim : Option Nat) (ms : Nat) : M Unit := do
  match sim with
  | some si => modify fun s => { s with sims := s.sims.modify si fun sm =>
      { sm with skew := sm.skew + ms } }
  | none => modify fun s => { s with skew := s.skew + ms }
  let now := (← get).now
  let mut due := []
  let mut kept := []
  let mut later := []
  for ((at_, n), tm) in (← get).timers do
    if (← timerSim tm) != sim then kept := kept ++ [((at_, n), tm)]
    else if at_ ≤ now + ms then due := due ++ [((at_, n), tm)]
    else later := later ++ [((at_ - ms, n), tm)]
  -- The timers that are due fire first: each of them comes before the others.
  modify fun s => { s with timers := due.map fun ((_, n), tm) => ((0, n), tm) }
  fireTimers
  let rest := (kept ++ later).mergeSort fun a b => a.1.1 < b.1.1 || (a.1.1 == b.1.1 && a.1.2 ≤ b.1.2)
  modify fun s => { s with timers := rest }

/-! ## Interrupts -/

/-- Splits the frames at the topmost frame that `p` takes: the frames up to it,
and the rest. -/
def splitAt (p : SFrame → Bool) (fs : List SFrame) : Option (List SFrame × List SFrame) :=
  match fs.findIdx? p with
  | some i => some (fs.take (i + 1), fs.drop (i + 1))
  | none => none

/-- The outermost live frame that `p` takes: the frames above it, the frame, and the
frames below it. A live frame is a frame above each unwinding. -/
def outerMark (p : SFrame → Bool) : List SFrame → Option (List SFrame × SFrame × List SFrame)
  | [] => none
  | x :: xs =>
    if isUnwind x then none
    else match outerMark p xs with
      | some (a, m, b) => some (x :: a, m, b)
      | none => if p x then some ([], x, xs) else none

/-- The state after the timeout `id` of a mark with the handlers `h`: the frames `pre`
above the mark and the mark unwind on the frames `rest`. -/
def lateState (s : State) (pre : List SFrame) (id : Nat) (h : HEnv) (rest : List SFrame) : State :=
  { s with expired := s.expired.filter (· != id), frames := .unwind (pre ++ [.timeout id h]) [] (.fail "timeout" h) false [] :: rest }

/-- The outermost live `with_timeout` block whose deadline passed times out
(`late_timeout`): its frames and the frames above it unwind, then `fail("timeout")`
runs with the handlers of the block (`timeout_unwind`). -/
def lateTimeout : M Bool := do
  let st ← get
  if st.expired.isEmpty then return false
  let isExp (f : SFrame) : Bool := match f with
    | .timeout x _ => st.expired.contains x
    | _ => false
  match outerMark isExp st.frames with
  | some (pre, .timeout id h, rest) =>
    modify fun s => lateState s pre id h rest
    return true
  | _ => return false

/-- A child of scope `sid` failed: the frames of the scope unwind, then `fail(msg)`
runs with the handlers of the scope (`scope_fail_unwind`). -/
def scopeFailUnwind (sid : Nat) : M Bool := do
  let isIt (f : SFrame) : Bool := match f with
    | .scope x | .fork x _ _ => x == sid
    | _ => false
  let some (taken, rest) := splitAt isIt (← get).frames | return false
  let some sc := (← get).scopes[sid]? | return false
  let some msg := sc.failure | return false
  modify fun s => { s with
    scopes := s.scopes.set! sid { sc with propagated := true }
    frames := .unwind taken [] (.fail msg sc.henv) false [] :: rest }
  return true

/-- Handles a cancel, a deadline or a failed child at a suspension point
(`check_interrupt`). True if it started an unwinding. -/
def checkInterrupt : M Bool := do
  let c := (← get).cur
  if (← taskOf c).cancel && !(← defers c) then
    abortTask .cancelled
    return true
  if ← lateTimeout then return true
  let live ← liveFrames c
  let scs := (← get).scopes
  let sid? := live.reverse.findSome? fun f => match f with
    | .scope x | .fork x _ _ =>
      match scs[x]? with
      | some sc => if !sc.propagated && sc.failure.isSome && sc.owner == c then some x else none
      | none => none
    | _ => none
  match sid? with
  | some sid => scopeFailUnwind sid
  | none => return false

/-- Ends the current task with a value (`end_task`). If the unwinder finished
its handle, the task finishes the live linear parts of the value first. -/
def endTask (env : Env) (v : Val) : M Unit := do
  let c := (← get).cur
  if (← taskOf c).handle != .aborted then
    finishTask c (.ok v)
    modify fun s => { s with flow := .done }
    return
  let (rest, found) ← extractLinear v
  let live ← abortFound env found
  if live.isEmpty then
    finishTask c (.ok rest)
    modify fun s => { s with flow := .done }
  else push (.unwind [] live (.finish (.ok rest)) true [])

/-- Gives a value to the frame on top (`deliver`). Marks pass it down. A clause that
ends with no `resume` aborts its continuation. -/
def deliver.go (fuel : Nat) (env : Env) (v : Val) : M Unit :=
  match fuel with
  | 0 => throw .fuel
  | fuel + 1 => do
      match (← get).frames with
      | [] => endTask env v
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
      | .handle .. :: _ | .scope _ :: _ => let _ ← pop; deliver.go fuel env v
      | .timeout id _ :: _ => let _ ← pop; removeTimeout id; deliver.go fuel env v
      | .sim _ outer :: _ =>
        let _ ← pop
        let c := (← get).cur
        setTask c fun x => { x with simWorker := outer }
        deliver.go fuel env v
      | .fork .. :: _ => ub "a value reached a fork mark"
      | .clause k :: _ =>
        let _ ← pop
        let frames ← takeFrames k
        if ← dropNow k then push (.unwind frames [] (.deliver v) false [])
        else
          endCont k
          dropFrames env frames
          deliver.go fuel env v

@[inherit_doc deliver.go]
def deliver (env : Env) (v : Val) : M Unit := deliver.go deepFuel env v

/-! ## Calls -/

/-- The handlers of the innermost code frame (`top_henv`). -/
def topHenv : M HEnv := do
  let f? := (← get).frames.findSome? fun f => match f with
    | .code cf => some cf.henv
    | _ => none
  return f?.getD []

/-- The first frame of a run of a closure value or a function item
(`call_value`, `task_frame`). The frame takes the value of each cell that a
closure owns into a new cell (`take_captures`), so a second run finds a moved
value there. -/
def valueFrame (env : Env) (fv : Val) (args : List Val) : M Frame := do
  match ← derefVal fv with
  | .closure c cells owned h =>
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
    let f ← mkFrame env d.body args h (envCaps := caps) (owned := mine)
    enterAt env f f.block
  | .fnItem fi =>
    let some d := env.prog.fns[fi]? | ub s!"no function f{fi}"
    let some b := d.body | unsupported "a native function as a task or a block"
    let f ← mkFrame env b args (← topHenv)
    enterAt env f f.block
  | .moved => ub "a call of a moved value"
  | _ => ub "a call of a value that is not a function"

/-! ## Effects -/

def isStd (env : Env) (e : EffectId) : Bool :=
  match env.tys.effects[e]? with
  | some d => !d.identity.contains '.'
  | none => false

/-- The frame is the `handle` mark with id `h`. -/
def isMark (h : Nat) : SFrame → Bool
  | .handle id _ _ => id == h
  | _ => false

/-- The mark and the clause for an operation in the frames `frames`, from the handlers
`henv` (`find_handler`): the index of the mark on the stack, the clause, and the
handlers outside the mark. -/
def findH (frames : List SFrame) (eff : EffectId) (op : OpIdx) :
    HEnv → Option (Nat × Clause × HEnv)
  | [] => none
  | (e, h) :: hs =>
    if e != eff then findH frames eff op hs else
    match frames.findIdx? (isMark h) with
    | none => findH frames eff op hs
    | some idx => match frames[idx]? with
      | some (.handle _ cls outer) => match cls.find? (·.op == op) with
        | some cl => some (idx, cl, outer)
        | none => findH frames eff op hs
      | _ => findH frames eff op hs

/-- The mark and the clause for an operation (`find_handler`), from the frames of the
state. -/
def findHandler (eff : EffectId) (op : OpIdx) (henv : HEnv) :
    M (Option (Nat × Clause × HEnv)) := do
  return findH (← get).frames eff op henv

/-- A `Duration` argument (`dur_arg`). -/
def durArg (v : Val) : M Nat := do
  match ← derefVal v with
  | .dur d => return d
  | .int i => return i.toNat
  | _ => fault "a `Duration` is needed here"

/-- Suspends the current task for `ms` milliseconds of virtual time (`sleep_for`). -/
def sleepFor (ms : Nat) : M Unit := do
  if ← checkInterrupt then return
  let c := (← get).cur
  let seq := (← taskOf c).waitSeq
  addTimer ((← get).now + ms) (.wake c seq .unit)
  block .sleep

/-- Yields at a suspension point; the task stays ready (`yield_now`). -/
def yieldNow : M Unit := do
  if ← checkInterrupt then return
  let c := (← get).cur
  setTask c fun x => { x with suspended := true, wake := some .unit }
  modify fun s => { s with flow := .yield }

/-- An operation that no handler takes (`root_op`): the root handlers. -/
def rootOp (env : Env) (eff : EffectId) (op : OpIdx) (args : List Val) : M Unit := do
  let some d := env.tys.effects[eff]? | ub "no such effect"
  let opName := (d.ops[op]?.map (·.name)).getD ""
  if !isStd env eff then fault s!"no handler for `{d.name}.{opName}` on this task"
  let c := (← get).cur
  let child := (← taskOf c).scope.isSome
  let sim ← simOf c
  if env.noRuntime && sim.isNone && !(d.name == "Fail" && child) then
    fault s!"no runtime: nothing handles `{d.name}.{opName}`"
  match d.name, opName with
  | "Log", _ => deliver env .unit
  | "Fail", _ =>
    let msg ← match args with
      | a :: _ => showVal env a true 0
      | [] => pure ""
    abortTask (.failed msg)
  | "Clock", "now" =>
    let sims := (← get).sims
    let s ← get
    let t := match sim.bind fun si => sims[si]? with
      | some sm => s.now - sm.start + sm.skew
      | none => s.now + s.skew
    deliver env (.dur t)
  | "Clock", "sleep" =>
    let ms ← match args with
      | a :: _ => durArg a
      | [] => pure 0
    sleepFor ms
  | "Rand", _ =>
    let r ← match sim with
      | some si => do
        let some sm := (← get).sims[si]? | ub "no such simulation"
        let (st, z) := splitmix sm.rand
        modify fun s => { s with sims := s.sims.set! si { sm with rand := st } }
        pure z
      | none => do
        let (st, z) := splitmix (← get).rand
        modify fun s => { s with rand := st }
        pure z
    deliver env (.int r.toNat)
  | _, _ => yieldNow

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
      conts := s.conts.push { multi, st := .fresh, frames := frames.take (idx + 1), owner := s.cur }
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
def ownedCells.go (fuel : Nat) (v : Val) (acc : List Addr) : M (List Addr) :=
  match fuel with
  | 0 => throw .fuel
  | fuel + 1 => do
      match v with
      | .tuple vs | .list _ vs | .strct _ vs _ | .enm _ _ vs =>
        let mut acc := acc
        for x in vs do acc ← ownedCells.go fuel x acc
        return acc
      | .vec c _ | .boxed c =>
        if acc.contains c then return acc
        match (← get).heap[c]? with
        | some (some inner) => ownedCells.go fuel inner (c :: acc)
        | _ => return acc
      | .closure _ cells _ _ =>
        let mut acc := acc
        for c in cells do
          if (← isCapture c) && !acc.contains c then acc := c :: acc
        return acc
      | _ => return acc

@[inherit_doc ownedCells.go]
def ownedCells (v : Val) (acc : List Addr) : M (List Addr) := ownedCells.go deepFuel v acc

/-- A value with each address of `m` and each continuation of `km` replaced by
its copy (`Heap::remap`, `remap_conts`). A copied `Rc` handle counts. -/
def remapVal.go (fuel : Nat) (m : List (Addr × Addr)) (km : List (Nat × Nat)) (v : Val) : M Val :=
  match fuel with
  | 0 => throw .fuel
  | fuel + 1 => do
      let a (x : Addr) : Addr := (m.lookup x).getD x
      match v with
      | .tuple vs => return .tuple (← vs.mapM (remapVal.go fuel m km))
      | .list t vs => return .list t (← vs.mapM (remapVal.go fuel m km))
      | .strct ad fs l => return .strct ad (← fs.mapM (remapVal.go fuel m km)) l
      | .enm ad k fs => return .enm ad k (← fs.mapM (remapVal.go fuel m km))
      | .vec c t => return .vec (a c) t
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

@[inherit_doc remapVal.go]
def remapVal (m : List (Addr × Addr)) (km : List (Nat × Nat)) (v : Val) : M Val := remapVal.go deepFuel m km v

/-- Gives the copy of a `with_timeout` block the timeout `new` with the deadline
of timeout `old` (`copy_timeout`). Each copy times out on its own. -/
def copyTimeout (old new : Nat) : M Unit := do
  let deadline := (← get).timers.findSome? fun (k, tm) => match tm with
    | .timeout task x => if x == old then some (k.1, task) else none
    | _ => none
  if let some (at_, task) := deadline then addTimer at_ (.timeout task new)
  modify fun s => { s with timeoutSims := (new, (s.timeoutSims.lookup old).getD none) :: s.timeoutSims }
  if (← get).expired.contains old then
    modify fun s => { s with expired := s.expired ++ [new] }

/-- Copies a list of frames with the cell map and the continuation map. -/
def copyList (m : List (Addr × Addr)) (km : List (Nat × Nat)) (fs : List SFrame) :
    M (List SFrame) := do
  let a (x : Addr) : Addr := (m.lookup x).getD x
  fs.mapM fun f => match f with
    | .timeout id h => do
      let new := (← get).nextId
      modify fun s => { s with nextId := s.nextId + 1 }
      copyTimeout id new
      return .timeout new h
    | f => return match f with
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
  for _ in [0:100000] do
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
        let copy ← copyList m km kfs
        modify fun s => { s with conts := s.conts.set! n { r with frames := copy } }
  copyList m km fs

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
  -- A resume is no check: a deadline that passed while a block was in the continuation
  -- holds at the next check of the task (ADR 0010).
  deliver env v

/-- Performs `fail(msg)` with the handlers `henv` (`fail`). -/
def failWith (env : Env) (msg : String) (henv : HEnv) : M Unit := do
  let e? := (List.range env.tys.effects.size).find? fun e =>
    (env.tys.effects[e]?.map (·.identity)) == some "Fail"
  match e? with
  | none => abortTask (.failed msg)
  | some e =>
    let op := ((env.tys.effects[e]?.bind fun d => d.ops.toList.findIdx? (·.name == "fail"))).getD 0
    perform env e op [.str msg] henv

/-! ## Tasks: spawn, join, fork -/

/-- Makes a scope whose owner is the current task (`new_scope`). -/
def newScope (henv : HEnv) : M Nat := do
  let st ← get
  set { st with scopes := st.scopes.push { owner := st.cur, henv } }
  return st.scopes.size

/-- Spawns a closure or a function item as a child of scope `sid` (`spawn_task`).
The task starts on the worker of its parent, in the simulation of the spawn site. -/
def spawnTask (env : Env) (sid : Nat) (fv : Val) : M Nat := do
  let fr ← valueFrame env fv []
  let parent := (← get).cur
  let sim ← simOf parent
  let pt ← taskOf parent
  let t := (← get).tasks.size
  modify fun s => { s with tasks := s.tasks.push {
    frames := [.code fr], worker := pt.worker, simWorker := pt.simWorker, scope := some sid, sim,
    shape := (env.prog.bodies[fr.body]?).bind (Weft.Safety.retShape env.tys) } }
  enqueue t
  modify fun s => { s with scopes := s.scopes.modify sid fun sc => { sc with children := sc.children ++ [t] } }
  return t

/-- The live linear parts of the results of the tasks that are done and that no
`join` can take (`done_results`), each marked as finished by the unwinder. -/
def doneResults (env : Env) (ts : List Nat) : M (List Val) := do
  let mut found : List Val := []
  for t in ts do
    let task ← taskOf t
    let held := task.handle == .live && !(← get).droppedTasks.contains t
    match task.result with
    | some (.ok v) =>
      if held then continue
      setTask t fun x => { x with result := none }
      let (rest, f) ← extractLinear v
      dropVal rest
      found := found ++ f
    | _ => pure ()
  abortFound env found

/-- A `fork` with a failed branch: the unwinder finishes the results of the other
branches, then `fail(msg)` runs (`fail_after_results`). -/
def failAfterResults (env : Env) (ts : List Nat) (msg : String) (henv : HEnv) : M Unit := do
  push (.unwind [] [] (.fail msg henv) true [])
  addToUnwind [] (← doneResults env ts)

/-- `isCopyV.go fuel v`: a copy of `v` is a value of its own (`is_copy`). -/
def isCopyV.go : Nat → Val → Bool
  | 0, _ => false
  | n + 1, v => match v with
    | .tuple vs => vs.all (isCopyV.go n)
    | .strct _ fs lin => lin.isNone && fs.all (isCopyV.go n)
    | .enm _ _ fs => fs.all (isCopyV.go n)
    | .list .. | .vec .. | .boxed _ | .rc _ | .weak _ | .task _ | .iter _ => false
    | _ => true

@[inherit_doc isCopyV.go]
def isCopyV (v : Val) : Bool := isCopyV.go deepFuel v

/-- The cell of capture `i` of a closure value. -/
def captureAt (cells : List Addr) (i : Nat) : M Addr :=
  match cells[i]? with
  | some a => return a
  | none => fault "internal: a chain has no such capture"

/-- A copy of closure `v` with its own copy of the plain data that the closure owns
(`copy_closure`). -/
def copyClosure (v : Val) : M Val := do
  let .closure c cells owned h := v | fault "internal: a chain has no closure"
  let mut cells := cells
  let mut mine : List Addr := []
  for o in owned do
    let x ← load ⟨o, []⟩
    if !isCopyV x then
      mine := mine ++ [o]
      continue
    let a ← alloc x
    cells := cells.map fun c => if c == o then a else c
    mine := mine ++ [a]
  return .closure c cells mine h

/-- Closure `v` with capture `i` set to `x`, by value or by reference as before
(`set_capture`). -/
def setCapture (v : Val) (i : Nat) (x : Val) : M Val := do
  let .closure c cells owned h := v | fault "internal: a chain has no closure"
  let old ← captureAt cells i
  let byRef := match ← load ⟨old, []⟩ with
    | .ref _ => true
    | _ => false
  let mut cell ← alloc x
  modify fun s => { s with capture := s.capture.set! cell true }
  if byRef then
    let r ← alloc (.ref ⟨cell, []⟩)
    modify fun s => { s with capture := s.capture.set! r true }
    cell := r
  return .closure c (cells.set i cell) (owned.filter (· != old)) h

/-- One closure for each item of a parallel chain: a copy of `v` whose captures hold
the slices and the number of the item (`fan_items`). There are `itemCount` items, and item
`i` gets the slice `itemRange` of each source (`Fan.lean`). -/
def fanItems (v : Val) (fan : Fan) : M (List Val) := do
  let .closure _ cells _ _ := v | fault "internal: a chain has no closure"
  let mut parts : List (Nat × Addr × Nat × Nat × Nat) := []
  let mut count : Option Nat := none
  for p in fan.parts.toList do
    let size ← match p.size with
      | none => pure 1
      | some i => do
        let n ← intOf (← load ⟨← captureAt cells i, []⟩)
        pure (max 1 n.toNat)
    let (buf, lo, hi) ← elemsOf (← load ⟨← captureAt cells p.part, []⟩)
    let n := itemCount lo hi size
    if let some m := count then
      if m != n then fault s!"`zip` of {m} and {n} items"
    count := some n
    parts := parts ++ [(p.part, buf, lo, hi, size)]
  let mut out : List Val := []
  for i in List.range (count.getD 0) do
    let mut item ← copyClosure v
    for (part, buf, lo, hi, size) in parts do
      let r := itemRange lo hi size i
      item ← setCapture item part (.slice buf r.1 r.2)
    if let some k := fan.index then item ← setCapture item k (.int i)
    out := out ++ [item]
  return out

/-- Starts a task for each closure of `fs` in a new scope, and pushes the mark that
waits for them (`start_fork`). -/
def startFork (env : Env) (fs : List Val) (fw : Option FanWait) : M Unit := do
  let henv := (← top).henv
  let sid ← newScope henv
  modify fun s => { s with scopes := s.scopes.modify sid fun sc => { sc with fan := fw } }
  let mut ts : List Nat := []
  for fv in fs do
    let t ← spawnTask env sid fv
    setTask t fun x => { x with handle := .consumed }
    ts := ts ++ [t]
  push (.fork sid ts henv)

/-- The value of the `fork` of a chain: an empty list and the list `vs`. The items stand
for the second branch. -/
def pairOfLists (vs : List Val) : M Val := do
  let a ← alloc (.list none [])
  let b ← alloc (.list none vs)
  return .tuple [.vec a none, .vec b none]

/-- The buffer of the list of a `reduce`: capture `part` of the first part of the chain. -/
def treeList (v : Val) (fan : Fan) : M Addr := do
  let .closure _ cells _ _ := v | fault "internal: a chain has no closure"
  let some p := fan.parts[0]? | fault "internal: a `reduce` has no list"
  let (a, _, _) ← elemsOf (← load ⟨← captureAt cells p.part, []⟩)
  return a

/-- One level of the tree of a `reduce` (`tree_level`): a task for each pair of
neighbours of the list. A last value with no neighbour stays in the list. With at most one
value, the tree is done. -/
def treeLevel (env : Env) (v : Val) (fan : Fan) : M Unit := do
  let some p := fan.parts[0]? | fault "internal: a `reduce` has no list"
  let list ← treeList v fan
  let .list t vals ← load ⟨list, []⟩ | fault "internal: a chain has no list"
  store ⟨list, []⟩ (.list t [])
  if vals.length ≤ 1 then
    deliver env (← pairOfLists vals)
    return
  let mut fs : List Val := []
  let mut rest := vals
  for _ in vals do
    match rest with
    | a :: b :: more =>
      let pair ← alloc (.list none [a, b])
      let f ← copyClosure v
      fs := fs ++ [← setCapture f p.part (.vec pair none)]
      rest := more
    | [a] =>
      store ⟨list, []⟩ (.list t [a])
      rest := []
    | [] => pure ()
  startFork env fs (some { join := .Tree, again := some (v, fan, list) })

/-- A step of a `fork` mark on top (`fork_step`). -/
def forkStep (env : Env) : M Unit := do
  let some (.fork sid ts henv) := (← get).frames.head? | ub "no fork on top"
  unless ← ts.allM isDone do
    if ← checkInterrupt then return
    block (.scope sid)
    return
  let _ ← pop
  let some sc := (← get).scopes[sid]? | ub "no such scope"
  match sc.failure with
  | some msg =>
    if !sc.propagated then
      modify fun s => { s with scopes := s.scopes.set! sid { sc with propagated := true } }
      failAfterResults env ts msg henv
      return
  | none => pure ()
  let mut vals : List Val := []
  for t in ts do
    match (← taskOf t).result with
    | some (.ok v) =>
      setTask t fun x => { x with result := none }
      vals := vals ++ [v]
    | _ => vals := vals ++ [.unit]
  match sc.fan with
  | some { join := .Unit, .. } => deliver env (.tuple [.unit, .unit])
  | some { again, .. } =>
    let mut all : List Val := []
    for v in vals do
      let (a, _, _) ← elemsOf v
      match ← load ⟨a, []⟩ with
      | .list t xs => store ⟨a, []⟩ (.list t []); all := all ++ xs
      | _ => ub "a Vec buffer that is not a list"
    match again with
    | some (c, fan, list) =>
      -- The value with no neighbour is the last one.
      match ← load ⟨list, []⟩ with
      | .list t xs => store ⟨list, []⟩ (.list t (all ++ xs))
      | _ => fault "internal: a chain has no list"
      treeLevel env c fan
    | none => deliver env (← pairOfLists all)
  -- A `fork` gives a tuple of the branch values.
  | none => deliver env (.tuple vals)

/-- `join` on a task that is done (`join`). -/
def joinDone (env : Env) (t : Nat) (henv : HEnv) : M Unit := do
  let task ← taskOf t
  if task.handle != .live then fault "a task handle was used twice"
  setTask t fun x => { x with handle := .consumed }
  match task.result with
  | some (.ok v) =>
    setTask t fun x => { x with result := none }
    deliver env v
  | some (.failed msg) =>
    setTask t fun x => { x with result := none }
    if let some sid := task.scope then
      modify fun s => { s with scopes := s.scopes.modify sid fun sc => { sc with propagated := true } }
    failWith env msg henv
  | some .cancelled =>
    setTask t fun x => { x with result := none }
    let msg ← match task.scope with
      | some sid => do
        let some sc := (← get).scopes[sid]? | pure "task was cancelled"
        modify fun s => { s with scopes := s.scopes.set! sid { sc with propagated := true } }
        pure (sc.failure.getD "task was cancelled")
      | none => pure "task was cancelled"
    failWith env msg henv
  | none => fault "the task result was already taken"

/-- The default value of a type, for a user `extern fn` (`default_of`). -/
def defaultOf.go (fuel : Nat) (env : Env) (t : TyId) : Val :=
  match fuel with
  | 0 => .unit
  | fuel + 1 =>
      match env.tys.tys[t]? with
      | some (.Int _) => .int 0
      | some .Bool => .bool false
      | some (.Tuple ts) => .tuple (ts.toList.map (defaultOf.go fuel env))
      | some (.Adt a _) => match (env.tys.adts[a]?).bind (·.lang) with
        | some .String => .str ""
        | some .Duration => .dur 0
        | _ => .unit
      | _ => .unit

@[inherit_doc defaultOf.go]
def defaultOf (env : Env) (t : TyId) : Val := defaultOf.go deepFuel env t

/-- A call of a user `extern fn` that blocks (`blocking_call`): the task waits
for the blocking pool. The pool gives the result one millisecond later. -/
def blockingCall (v : Val) : M Unit := do
  if ← checkInterrupt then return
  let c := (← get).cur
  let seq := (← taskOf c).waitSeq
  addTimer ((← get).now + 1) (.wake c seq v)
  block .sleep

/-- Calls function `f` with the arguments (`call_fn`). A function with no body is
a native function or an intrinsic of the runtime. -/
def callFn (env : Env) (f : FnId) (args : List Val) (dest : Place) (next : Option BlockId) :
    M Unit := do
  let some d := env.prog.fns[f]? | ub s!"no function f{f}"
  match d.body with
  | some b =>
    await dest next
    pushCode env (← mkFrame env b args (← top).henv)
  | none =>
    let henv := (← top).henv
    -- An intrinsic is known by its meaning, not by its path.
    let key := match d.intrinsic with
      | some .SimRun => "sim.run"
      | some .WithTimeout => "with_timeout"
      | none => d.name
    match key, args with
    | "with_timeout", [dv, body] =>
      let ms ← durArg dv
      let id := (← get).nextId
      modify fun s => { s with nextId := s.nextId + 1
                               timeoutSims := (s.nextId, curSim s) :: s.timeoutSims }
      addTimer ((← get).now + ms) (.timeout (← get).cur id)
      await dest next
      push (.timeout id henv)
      let fr ← valueFrame env body []
      push (.code fr)
    | "sim.run", [seedV, workersV, body] =>
      let seed ← intOf seedV
      let w ← intOf workersV
      let workers := (if w < 1 then 1 else if w > 1024 then 1024 else w.toNat)
      let sd : UInt64 := if seed < 0 then 0 else seed.toNat.toUInt64
      let si := (← get).sims.size
      modify fun s => { s with sims := s.sims.push {
        start := s.now, sched := sd, rand := sd ^^^ 0x5EED_F00D_7A4D_C0DE,
        queues := Array.replicate workers [] } }
      let c := (← get).cur
      let outer := (← taskOf c).simWorker
      setTask c fun x => { x with simWorker := 0 }
      await dest next
      push (.sim si outer)
      let fr ← valueFrame env body []
      push (.code fr)
    | "sleep", [dv] =>
      await dest next
      let clock? := (List.range env.tys.effects.size).find? fun e =>
        (env.tys.effects[e]?.map (·.identity)) == some "Clock"
      match clock? with
      | some e =>
        let op := ((env.tys.effects[e]?.bind fun d => d.ops.toList.findIdx? (·.name == "sleep"))).getD 0
        perform env e op [dv] henv
      | none => sleepFor (← durArg dv)
    -- The IR names a native function by the last part of its path: `advance` is
    -- `sim.clock.advance`, `partition` and `heal` are functions of `sim.net`.
    | "advance", [dv] =>
      if env.externs.any (·.f == f) then unsupported s!"a user function `{d.name}`"
      let ms ← durArg dv
      advanceClock (curSim (← get)) ms
      await dest next
      deliver env .unit
    | "partition", _ | "heal", _ =>
      if env.externs.any (·.f == f) then unsupported s!"a user function `{d.name}`"
      for a in args do dropVal a
      await dest next
      deliver env .unit
    | _, _ =>
      if d.intrinsic.isSome then unsupported s!"the intrinsic `{d.name}`"
      if let some ux := env.externs.find? (·.f == f) then
        for a in args do dropVal a
        await dest next
        if ux.blocking then blockingCall (defaultOf env d.ret)
        else deliver env (defaultOf env d.ret)
        return
      let v ← native env d.name args dest
      await dest next
      deliver env v

/-- Calls a closure value (`call_value`). -/
def callClosure (env : Env) (fv : Val) (args : List Val) (dest : Place) (next : Option BlockId) :
    M Unit := do
  let fr ← valueFrame env fv args
  await dest next
  push (.code fr)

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
  | .task t =>
    -- A cancel does not finish the result of a task that is done: the
    -- unwinder finishes its linear parts now.
    if ← isDone t then addToUnwind [] (← doneResults env [t]) else cancel t
  | _ => dropVal v

/-- The tasks of a list that are not done. -/
def notDone (ts : List Nat) : M (List Nat) := do
  let s ← get
  return ts.filter fun t => !((s.tasks[t]?.map (·.st == .done)).getD true)

/-- The task cancels the tasks `kids`, and waits until they are done. -/
def waitChildren (kids : List Nat) : M Unit := do
  for t in kids do cancel t
  block (.children kids)

/-- The unwinding on top looks at the scopes in its frames again before its next step (the
interpreter keeps the list of the children to wait for, see `unwindStep`). -/
def restartUnwind : M Unit := do
  match (← get).frames with
  | .unwind fs ab after _ _ :: rest =>
    modify fun s => { s with frames := .unwind fs ab after false [] :: rest }
  | _ => ub "no unwinding on top"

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
  | .unwind fs ab after _ _ =>
    let live ← match after with
      | .deliver v | .finish (.ok v) => do
        let (rest, found) ← extractLinear v
        dropVal rest
        abortFound env found
      | _ => pure []
    addToUnwind fs (ab ++ live)
  | .scope sid | .fork sid _ _ =>
    let all := (((← get).scopes[sid]?).map (·.children)).getD []
    let kids ← notDone all
    if !kids.isEmpty then
      addToUnwind [fr] []
      restartUnwind
      waitChildren kids
    else addToUnwind [] (← doneResults env all)
  | .timeout id _ => removeTimeout id
  | .sim _ outer =>
    let c := (← get).cur
    setTask c fun x => { x with simWorker := outer }

/-- One step of the unwinding on top (`unwind_step`). First it cancels the
children of the scopes in its frames, and waits for them. The interpreter keeps the list of
these children in the unwinding. The machine does not: the unwinding stays as it is while
the task waits, and then the task looks at the scopes again. It finds the same children,
because only the owner of a scope adds a child to it, and a second cancel does nothing.
Thus the list `children` of an unwinding is always empty here. -/
def unwindStep (env : Env) : M Unit := do
  let .unwind fs ab after pre _ :: rest := (← get).frames | ub "no unwinding on top"
  if !pre then
    let kids ← notDone (← childrenIn fs)
    if !kids.isEmpty then
      waitChildren kids
      return
  match ab with
  | v :: more =>
    modify fun s => { s with frames := .unwind fs more after true [] :: rest }
    runOnAbort env v
  | [] =>
    match fs with
    | f :: more =>
      modify fun s => { s with frames := .unwind more [] after true [] :: rest }
      unwindFrame env f
    | [] =>
      modify fun s => { s with frames := rest }
      match after with
      | .deliver v => deliver env v
      | .finish r =>
        finishTask (← get).cur r
        modify fun s => { s with flow := .done }
        return
      | .fail m h => failWith env m h
      -- The unwinding deferred the interrupts of the task (ADR 0010).
      if (← get).flow != .done then
        let _ ← checkInterrupt

/-! ## Terminators -/

def switchKey (v : Val) : M Nat := do
  match ← derefVal v with
  | .bool b => return if b then 1 else 0
  | .int i => return if i < 0 then 2 ^ 128 - 1 else i.toNat
  | _ => ub "a switch on a value that is not an integer"

/-- A scalar value: a loop over elements copies it. -/
def Val.isScalar : Val → Bool
  | .int _ | .bool _ | .unit | .str _ | .dur _ => true
  | _ => false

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
    | .bool false => abortTask (.failed "the condition is false")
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
      -- The length is read at each step. A scalar element is a copy; another element is a
      -- reference into the buffer (`docs/ir.md` 5.14).
      match ← load ⟨buf, []⟩ with
      | .list _ vs =>
        match if i < hi then vs[i]? else none with
        | some x =>
          store p (.iter (.elems buf (i + 1) hi))
          store (← evalPlace dest) (if x.isScalar then x else .ref ⟨buf, [i]⟩)
          goto env next
        | none => goto env done
      | _ => ub "a Vec buffer that is not a list"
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
      | v@(.closure ..) => callClosure env v vs dest next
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
  | .Scope sc dest next _ =>
    let some sd := env.prog.scopes[sc]? | ub s!"no scope s{sc}"
    let henv := (← top).henv
    let sid ← newScope henv
    let binds ← bindsFor env sd.body
    await dest (some next)
    push (.scope sid)
    pushCode env (← mkFrame env sd.body [] henv (binds := binds) (scopeVal := some (.scope sid)))
  | .ScopeWait pl _ next _ =>
    let .scope sid ← derefVal (← load (← evalPlace pl)) | ub "a scope wait on a value that is not a scope"
    let kids := (((← get).scopes[sid]?).map (·.children)).getD []
    unless ← kids.allM isDone do
      -- The terminator runs again when the task wakes.
      if ← checkInterrupt then return
      block (.scope sid)
      return
    let some sc := (← get).scopes[sid]? | ub "no such scope"
    match sc.failure with
    | some msg =>
      if !sc.propagated then
        modify fun s => { s with scopes := s.scopes.set! sid { sc with propagated := true } }
        failWith env msg sc.henv
        return
    | none => pure ()
    goto env next
  | .Spawn _ scopeOp task dest next =>
    let sv ← match scopeOp with
      | .Copy p | .Move p => load (← evalPlace p)
      | _ => ub "the scope of a spawn is a constant"
    let .scope sid ← derefVal sv | ub "a spawn on a value that is not a scope"
    let fv ← readOperand task
    let t ← spawnTask env sid fv
    match dest with
    | some d =>
      let p ← evalPlace d
      dropVal (← load p)
      store p (.task t)
    | none => dropVal (.task t)
    goto env next
  | .Join task dest next _ =>
    let pl ← match task with
      | .Copy p | .Move p => pure p
      | _ => ub "the task of a join is a constant"
    let p ← evalPlace pl
    let .task t ← derefVal (← load p) | ub "a join of a value that is not a task"
    unless ← isDone t do
      -- The terminator runs again when the task wakes.
      if ← checkInterrupt then return
      block (.join t)
      return
    if task matches .Move _ then store p .moved
    await dest (some next)
    joinDone env t (← top).henv
  | .Detach task next =>
    let v ← readOperand task
    match ← derefVal v with
    | .task t =>
      if (← taskOf t).handle != .live then fault "a task handle was used twice"
      setTask t fun x => { x with handle := .consumed }
    | _ => pure ()
    goto env next
  | .Fork sites branches dest next _ =>
    let fs ← branches.toList.mapM readOperand
    let fan := (sites.back?.bind fun i => env.prog.spawns[i]?).bind (·.fan)
    if let some fan := fan then
      -- The items of a chain are tasks of the last branch (ADR 0029).
      let some c := fs.getLast? | fault "internal: a chain has no closure"
      await dest (some next)
      if fan.join == .Tree then
        treeLevel env c fan
      else
        startFork env (← fanItems c fan) (some { join := fan.join })
      return
    let henv := (← top).henv
    let sid ← newScope henv
    let mut ts : List Nat := []
    for fv in fs do
      let t ← spawnTask env sid fv
      setTask t fun x => { x with handle := .consumed }
      ts := ts ++ [t]
    await dest (some next)
    push (.fork sid ts henv)

/-! ## Steps and runs -/

/-- One step of the current task: the next statement or the terminator of the top
frame, a step of the unwinding on top, or of the `fork` on top. -/
def step (env : Env) : M Unit := do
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
  | .fork .. :: _ => forkStep env
  | _ :: _ => ub "a mark on top of the stack"
  | [] => modify fun s => { s with flow := .done }

/-- Makes task `t` the running task: its frames go to `State.frames`. -/
def switchTo (t : Nat) : M Unit := do
  let s ← get
  if t == s.cur then return
  let tasks := s.tasks.modify s.cur fun x => { x with frames := s.frames }
  let fs : List SFrame := ((tasks[t]?).map (·.frames)).getD []
  set { s with tasks, cur := t, frames := fs }

/-- Starts a quantum of task `t`: it runs, and a suspended task gets the value
that woke it. -/
def startQuantum (env : Env) (t : Nat) : M Unit := do
  switchTo t
  modify fun s => { s with quantumUsed := 0, flow := .cont }
  setTask t fun x => { x with st := .running }
  let task ← taskOf t
  if task.suspended then
    -- The wake value goes away also when an interrupt starts an unwinding.
    setTask t fun x => { x with suspended := false, wake := none }
    if !(← checkInterrupt) then
      if let some v := task.wake then
        deliver env v

/-- One round of a quantum of task `t`: a step, or the end of the quantum (`true`).
A task that yields or is preempted goes back to its run queue. -/
def quantumRound (env : Env) (t : Nat) (fuel : Nat) : M Bool := do
  match (← get).flow with
  | .cont => pure ()
  | .yield | .preempt =>
    if (← taskOf t).st == .running then
      setTask t fun x => { x with st := .ready }
      enqueue t
    return true
  | .block | .done => return true
  if (← get).steps ≥ fuel then throw .fuel
  modify fun s => { s with steps := s.steps + 1, quantumUsed := s.quantumUsed + 1, flow := .cont }
  step env
  return false

/-- The rounds of a quantum. Each round that does not end the quantum adds a step,
so round `fuel` stops with `fuel` at the latest: the bound does not change the run. -/
def quantumLoop (env : Env) (t : Nat) (fuel : Nat) : M Unit := do
  for _ in [0:fuel + 1] do
    if ← quantumRound env t fuel then return
  throw .fuel

/-- Runs task `t` until it yields, waits or ends (`run_quantum`). -/
def runQuantum (env : Env) (t : Nat) (fuel : Nat) : M Unit := do
  startQuantum env t
  quantumLoop env t fuel

/-- The ready tasks, each with the worker that has it: each entry of each queue. The
scheduler can pick each of them (ADR 0010). The interpreter keeps them in one list, in
the order in which they became ready. This machine has no steal, so the tasks that a
differential test runs stay in the queue of the first worker, and the order is the same. -/
def candidates (qs : Array (List Nat)) : List (Nat × Nat) :=
  (List.range qs.size).flatMap fun w => (qs.getD w []).map (w, ·)

/-- Takes task `t` out of a queue. -/
def dequeue (t : Nat) (q : List Nat) : List Nat := q.erase t

/-- Picks a simulation (or none), a worker and a task (`pick`). -/
def pick : M (Option (Option Nat × Nat × Nat)) := do
  let st ← get
  let cands := candidates st.queues
  let sims := (List.range st.sims.size).filter fun si =>
    !(candidates ((st.sims[si]?.map (·.queues)).getD #[])).isEmpty
  let total := cands.length + sims.length
  if total == 0 then return none
  let (r, i) := below st.sched total
  modify fun s => { s with sched := r }
  match cands[i]? with
  | some (w, t) => return some (none, w, t)
  | none =>
    let some si := sims[i - cands.length]? | ub "no such simulation"
    let some sm := (← get).sims[si]? | ub "no such simulation"
    let inner := candidates sm.queues
    let (r2, j) := below sm.sched inner.length
    modify fun s => { s with sims := s.sims.set! si { sm with sched := r2 } }
    let some (w, t) := inner[j]? | ub "no candidate"
    return some (some si, w, t)

/-- The most rounds of the scheduler in a run. A round runs a quantum or fires a
timer. The interpreter has no such bound; a run that needs more rounds stops with
`fuel`. The differential test shows that no run of the corpus comes near it. -/
def schedRounds (fuel : Nat) : Nat := 4 * fuel + deepFuel

/-- One round of the scheduler: the end of the run (`true`), a quantum of a task
that it picks, or the next timer. A state where each task waits and no timer can wake
one is a deadlock: UB (ADR 0018, `ub_deadlock`). -/
def schedRound (env : Env) (fuel : Nat) : M Bool := do
  if ← isDone 0 then return true
  match ← pick with
  | none =>
    if ← advanceToNextTimer then return false
    ub "deadlock: every task waits and no timer can wake one"
  | some (sim, w, t) =>
    match sim with
    | some si =>
      modify fun s => { s with sims := s.sims.modify si fun sm =>
        { sm with queues := sm.queues.modify w (dequeue t) } }
    | none => modify fun s => { s with queues := s.queues.modify w (dequeue t) }
    runQuantum env t fuel
    return false

/-- Runs tasks until the root task ends (`run_until_done`). -/
def runAll (env : Env) (fuel : Nat) : M Unit := do
  for _ in [0:schedRounds fuel] do
    if ← schedRound env fuel then return
  throw .fuel

/-- The result of a run: the printed lines, and how the run ended. -/
structure Outcome where
  out : Array String
  stop : Option Stop

/-- The state at the start of a run: no frame, one task, an empty queue for each
worker. -/
def startState (env : Env) : State := {
  heap := #[], strong := #[], frames := [], out := #[], steps := 0
  tasks := #[{ frames := [] }]
  queues := Array.replicate (max env.workers 1) []
  sched := env.seed, rand := env.seed ^^^ 0x5EED_F00D_7A4D_C0DE }

/-- The program of a run: the frame of `main` as task 0, the scheduler, and the
result of task 0. -/
def mainProg (env : Env) (fuel : Nat) : M Unit := do
  match env.prog.fns.toList.find? (fun d => d.name == "main" && d.body.isSome) with
  | some d => match d.body with
    | some b => do
      let args ← match d.params.toList with
        | [] => pure []
        | [t] => do
          -- The `Env` value (`env_value`): a capability for each field that
          -- the runtime knows.
          let a ← adtOf env t
          let fields := match (env.tys.adts[a]?).map (·.kind) with
            | some (.Struct fs) => fs.toList.map fun fd => match fd.name with
              | "fs" => Val.rcap .fs
              | "net" => Val.rcap .net
              | "stdout" => Val.rcap .stdout
              | _ => Val.unit
            | _ => []
          pure [Val.strct a fields none]
        | _ => unsupported "a `main` with more than one parameter"
      pushCode env (← mkFrame env b args [])
    | none => unsupported "no main"
  | none => unsupported "no main"
  enqueue 0
  runAll env fuel
  match (← taskOf 0).result with
  | some (.ok _) | none => pure ()
  | some (.failed m) => fault m
  | some .cancelled => fault "the task was cancelled"

/-- Runs function `main` of the program as the root task. -/
def runMain (env : Env) (fuel : Nat := 50000000) : Outcome :=
  match ((mainProg env fuel).run).run (startState env) with
  | (.ok (), s) => { out := s.out, stop := none }
  | (.error e, s) => { out := s.out, stop := some e }

end Weft.Sem
