/-
Run-time values of the Lean machine (Track M, stage M2).

The machine copies the run-time model of `crates/weft-interp` (`value.rs`, `heap.rs`)
where the difference can be seen: what `print` shows, and where a run stops. Each
cell of a local and each buffer of a `Vec`, a `Box` or an `Rc` is an allocation of
the heap. An address is never used two times, so a freed allocation stays freed:
a read of it is a dangling read.
-/
import Weft.Sem.Shape

namespace Weft.Sem

open Weft.IR

/-- An address of the heap. -/
abbrev Addr := Nat

/-- The lexical handlers (`HEnv`): for each handled effect, the handler instance,
the innermost first. -/
abbrev HEnv := List (EffectId × Nat)

/-- A place at run time: an allocation and a path of steps into its value. -/
structure Ptr where
  addr : Addr
  path : List Nat
  deriving Repr, BEq, DecidableEq, Inhabited

/-- The state of an iterator (`IterState`). -/
inductive IterSt where
  | range (next stop : Int)
  | elems (buf : Addr) (next stop : Nat)
  deriving Repr, BEq, Inhabited

/-- A capability that the runtime gives to `main(env)` (`Cap::Fs`, `Cap::Net`,
`Cap::Stdout`). -/
inductive RtCap where
  | fs | net | stdout
  deriving Repr, BEq, Inhabited

/-- A run-time value. -/
inductive Val where
  | unit
  | bool (b : Bool)
  | int (i : Int)
  | str (s : String)
  | dur (ms : Nat)
  | tuple (vs : List Val)
  /-- A struct value. A value of a linear type has a record (`lin`) that says
  if it is live, consumed or finished by `on abort`. A copy keeps the record. -/
  | strct (adt : AdtId) (fields : List Val) (lin : Option Nat)
  | enm (adt : AdtId) (variant : Nat) (fields : List Val)
  /-- The elements of a `Vec` buffer (only in a heap allocation). `tag` is a ghost (stage
  E1): the shape of the elements, if the machine knows it. No step reads it. -/
  | list (tag : Option Weft.Safety.VTy) (vs : List Val)
  /-- A `Vec`: the address of its buffer, and the ghost tag of the buffer. -/
  | vec (buf : Addr) (tag : Option Weft.Safety.VTy)
  | slice (buf : Addr) (lo hi : Nat)
  | boxed (a : Addr)
  | rc (a : Addr)
  | weak (a : Addr)
  | ref (p : Ptr)
  | fnItem (f : FnId)
  | iter (s : IterSt)
  /-- The capability of handler instance `id` of an effect. -/
  | cap (eff : EffectId) (id : Nat)
  /-- A capability of the runtime (a field of the `Env` value of `main`). -/
  | rcap (c : RtCap)
  /-- An HTTP response (`Response.json`, `Response.text`). -/
  | resp (status : Nat) (contentType body : String)
  /-- A continuation: the index of its record. -/
  | kont (k : Nat)
  /-- The handle of task `t`. -/
  | task (t : Nat)
  /-- The capability of scope `s`. -/
  | scope (s : Nat)
  /-- A closure value (`ClosureVal`): closure `c`, one cell for each capture, and
  the cells that the closure moved a capture into. A call takes the value of each
  of those cells (`take_captures`). -/
  | closure (c : ClosureId) (cells : List Addr) (owned : List Addr) (henv : HEnv)
  /-- A cell with no value: after `Live`, after a move, or a field that a
  literal does not give. -/
  | moved
  deriving Repr, BEq, Inhabited

namespace Val

/-- Part `i` of a value with parts (a tuple, a struct, an enum payload, a list). -/
def part? : Val → Nat → Option Val
  | .tuple vs, i | .strct _ vs _, i | .enm _ _ vs, i | .list _ vs, i => vs[i]?
  | _, _ => none

/-- Replaces part `i`. -/
def setPart? (v : Val) (i : Nat) (x : Val) : Option Val :=
  match v with
  | .tuple vs => if i < vs.length then some (.tuple (vs.set i x)) else none
  | .strct a vs l => if i < vs.length then some (.strct a (vs.set i x) l) else none
  | .enm a k vs => if i < vs.length then some (.enm a k (vs.set i x)) else none
  | .list t vs => if i < vs.length then some (.list t (vs.set i x)) else none
  | _ => none

/-- The value at a path. -/
def get? : Val → List Nat → Option Val
  | v, [] => some v
  | v, i :: is => do let x ← v.part? i; x.get? is

/-- Replaces the value at a path. -/
def set? : Val → List Nat → Val → Option Val
  | _, [], x => some x
  | v, i :: is, x => do
    let p ← v.part? i
    let p' ← p.set? is x
    v.setPart? i p'

end Val

end Weft.Sem
