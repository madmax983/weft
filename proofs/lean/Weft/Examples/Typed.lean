/-
Vacuity guards of the value typing (Track M, stage M4). `typedBroken_iff` says that
the check and the judgement `BodyTyped` agree. These runs show that the check
accepts the bodies of a small well typed program, and that it rejects each mutant of
it (an assigned local with another type).

The JSON form is the output of `weft ir --json` on this program:

```
struct P { x: i64, b: bool }
enum E { A(i64), B }
fn f(a: i64) -> i64 { let p = P { x: a, b: true }; let t = (p.x, p.b); let e = E.A(t.0); t.0 + 1 }
fn main() { let y = f(2); }
```
-/
import Weft.IR.Json
import Weft.IR.Typed

namespace Weft.Examples

open Weft.IR

private def smallJson : String := r#"{"version":4,"no_runtime":false,"user_externs":[],"tys":{"tys":["Unit",{"Param":0},{"Param":1},{"Adt":[10,[]]},{"Adt":[11,[]]},{"Adt":[13,[]]},{"Int":"I64"},"Bool",{"Adt":[5,[]]},{"Int":"U64"},{"Adt":[4,[]]},{"Adt":[17,[]]},{"Tuple":[6,7]},{"Adt":[18,[]]}],"adts":[{"name":"Vec","generics":1,"kind":{"Extern":{"elem_unstable":true,"deref":null}},"lang":"Vec","linear":false,"on_abort":null,"has_on_abort":false,"immovable":false,"copy":false,"nonportable":false,"props":[{"always":false,"params":[0]},{"always":false,"params":[0]},{"always":false,"params":[0]},{"always":false,"params":[0]},{"always":false,"params":[0]},{"always":true,"params":[]},{"always":false,"params":[0]},{"always":false,"params":[0]}]},{"name":"Box","generics":1,"kind":{"Extern":{"elem_unstable":null,"deref":"Unstable"}},"lang":"Box","linear":false,"on_abort":null,"has_on_abort":false,"immovable":false,"copy":false,"nonportable":false,"props":[{"always":false,"params":[0]},{"always":false,"params":[0]},{"always":false,"params":[]},{"always":false,"params":[0]},{"always":false,"params":[0]},{"always":true,"params":[]},{"always":false,"params":[0]},{"always":false,"params":[0]}]},{"name":"Rc","generics":1,"kind":{"Extern":{"elem_unstable":null,"deref":"Group"}},"lang":"Rc","linear":false,"on_abort":null,"has_on_abort":false,"immovable":false,"copy":false,"nonportable":true,"props":[{"always":false,"params":[0]},{"always":true,"params":[0]},{"always":false,"params":[]},{"always":false,"params":[0]},{"always":false,"params":[0]},{"always":true,"params":[]},{"always":false,"params":[0]},{"always":false,"params":[]}]},{"name":"Weak","generics":1,"kind":{"Extern":{"elem_unstable":null,"deref":null}},"lang":"Weak","linear":false,"on_abort":null,"has_on_abort":false,"immovable":false,"copy":false,"nonportable":true,"props":[{"always":false,"params":[0]},{"always":true,"params":[0]},{"always":false,"params":[]},{"always":false,"params":[0]},{"always":false,"params":[0]},{"always":true,"params":[]},{"always":false,"params":[0]},{"always":false,"params":[]}]},{"name":"String","generics":0,"kind":{"Extern":{"elem_unstable":null,"deref":null}},"lang":"String","linear":false,"on_abort":null,"has_on_abort":false,"immovable":false,"copy":true,"nonportable":false,"props":[{"always":false,"params":[]},{"always":false,"params":[]},{"always":false,"params":[]},{"always":false,"params":[]},{"always":false,"params":[]},{"always":false,"params":[]},{"always":false,"params":[]},{"always":false,"params":[]}]},{"name":"Duration","generics":0,"kind":{"Extern":{"elem_unstable":null,"deref":null}},"lang":"Duration","linear":false,"on_abort":null,"has_on_abort":false,"immovable":false,"copy":true,"nonportable":false,"props":[{"always":false,"params":[]},{"always":false,"params":[]},{"always":false,"params":[]},{"always":false,"params":[]},{"always":false,"params":[]},{"always":false,"params":[]},{"always":false,"params":[]},{"always":false,"params":[]}]},{"name":"Task","generics":1,"kind":{"Extern":{"elem_unstable":null,"deref":null}},"lang":"Task","linear":true,"on_abort":null,"has_on_abort":true,"immovable":false,"copy":false,"nonportable":false,"props":[{"always":true,"params":[0]},{"always":false,"params":[0]},{"always":false,"params":[]},{"always":false,"params":[0]},{"always":false,"params":[0]},{"always":true,"params":[]},{"always":false,"params":[0]},{"always":true,"params":[0]}]},{"name":"Scope","generics":0,"kind":{"Extern":{"elem_unstable":null,"deref":null}},"lang":"Scope","linear":false,"on_abort":null,"has_on_abort":false,"immovable":false,"copy":false,"nonportable":true,"props":[{"always":false,"params":[]},{"always":true,"params":[]},{"always":false,"params":[]},{"always":false,"params":[]},{"always":false,"params":[]},{"always":true,"params":[]},{"always":false,"params":[]},{"always":true,"params":[]}]},{"name":"Option","generics":1,"kind":{"Enum":[{"name":"Some","fields":[1]},{"name":"None","fields":[]}]},"lang":null,"linear":false,"on_abort":null,"has_on_abort":false,"immovable":false,"copy":false,"nonportable":false,"props":[{"always":false,"params":[0]},{"always":false,"params":[0]},{"always":false,"params":[0]},{"always":false,"params":[0]},{"always":false,"params":[0]},{"always":false,"params":[0]},{"always":false,"params":[0]},{"always":false,"params":[0]}]},{"name":"Result","generics":2,"kind":{"Enum":[{"name":"Ok","fields":[1]},{"name":"Err","fields":[2]}]},"lang":null,"linear":false,"on_abort":null,"has_on_abort":false,"immovable":false,"copy":false,"nonportable":false,"props":[{"always":false,"params":[0,1]},{"always":false,"params":[0,1]},{"always":false,"params":[0,1]},{"always":false,"params":[0,1]},{"always":false,"params":[0,1]},{"always":false,"params":[0,1]},{"always":false,"params":[0,1]},{"always":false,"params":[0,1]}]},{"name":"FsCap","generics":0,"kind":{"Extern":{"elem_unstable":null,"deref":null}},"lang":null,"linear":false,"on_abort":null,"has_on_abort":false,"immovable":false,"copy":false,"nonportable":false,"props":[{"always":false,"params":[]},{"always":false,"params":[]},{"always":false,"params":[]},{"always":false,"params":[]},{"always":false,"params":[]},{"always":false,"params":[]},{"always":false,"params":[]},{"always":false,"params":[]}]},{"name":"NetCap","generics":0,"kind":{"Extern":{"elem_unstable":null,"deref":null}},"lang":null,"linear":false,"on_abort":null,"has_on_abort":false,"immovable":false,"copy":false,"nonportable":false,"props":[{"always":false,"params":[]},{"always":false,"params":[]},{"always":false,"params":[]},{"always":false,"params":[]},{"always":false,"params":[]},{"always":false,"params":[]},{"always":false,"params":[]},{"always":false,"params":[]}]},{"name":"Listener","generics":0,"kind":{"Extern":{"elem_unstable":null,"deref":null}},"lang":null,"linear":false,"on_abort":null,"has_on_abort":false,"immovable":false,"copy":false,"nonportable":false,"props":[{"always":false,"params":[]},{"always":false,"params":[]},{"always":false,"params":[]},{"always":false,"params":[]},{"always":false,"params":[]},{"always":false,"params":[]},{"always":false,"params":[]},{"always":false,"params":[]}]},{"name":"Stdout","generics":0,"kind":{"Extern":{"elem_unstable":null,"deref":null}},"lang":null,"linear":false,"on_abort":null,"has_on_abort":false,"immovable":false,"copy":false,"nonportable":false,"props":[{"always":false,"params":[]},{"always":false,"params":[]},{"always":false,"params":[]},{"always":false,"params":[]},{"always":false,"params":[]},{"always":false,"params":[]},{"always":false,"params":[]},{"always":false,"params":[]}]},{"name":"Request","generics":0,"kind":{"Extern":{"elem_unstable":null,"deref":null}},"lang":null,"linear":false,"on_abort":null,"has_on_abort":false,"immovable":false,"copy":false,"nonportable":false,"props":[{"always":false,"params":[]},{"always":false,"params":[]},{"always":false,"params":[]},{"always":false,"params":[]},{"always":false,"params":[]},{"always":false,"params":[]},{"always":false,"params":[]},{"always":false,"params":[]}]},{"name":"Response","generics":0,"kind":{"Extern":{"elem_unstable":null,"deref":null}},"lang":null,"linear":false,"on_abort":null,"has_on_abort":false,"immovable":false,"copy":false,"nonportable":false,"props":[{"always":false,"params":[]},{"always":false,"params":[]},{"always":false,"params":[]},{"always":false,"params":[]},{"always":false,"params":[]},{"always":false,"params":[]},{"always":false,"params":[]},{"always":false,"params":[]}]},{"name":"Env","generics":0,"kind":{"Struct":[{"name":"fs","ty":3,"place":false},{"name":"net","ty":4,"place":false},{"name":"stdout","ty":5,"place":false}]},"lang":null,"linear":false,"on_abort":null,"has_on_abort":false,"immovable":false,"copy":false,"nonportable":false,"props":[{"always":false,"params":[]},{"always":false,"params":[]},{"always":false,"params":[]},{"always":false,"params":[]},{"always":false,"params":[]},{"always":false,"params":[]},{"always":false,"params":[]},{"always":false,"params":[]}]},{"name":"P","generics":0,"kind":{"Struct":[{"name":"x","ty":6,"place":false},{"name":"b","ty":7,"place":false}]},"lang":null,"linear":false,"on_abort":null,"has_on_abort":false,"immovable":false,"copy":false,"nonportable":false,"props":[{"always":false,"params":[]},{"always":false,"params":[]},{"always":false,"params":[]},{"always":false,"params":[]},{"always":false,"params":[]},{"always":false,"params":[]},{"always":false,"params":[]},{"always":false,"params":[]}]},{"name":"E","generics":0,"kind":{"Enum":[{"name":"A","fields":[6]},{"name":"B","fields":[]}]},"lang":null,"linear":false,"on_abort":null,"has_on_abort":false,"immovable":false,"copy":false,"nonportable":false,"props":[{"always":false,"params":[]},{"always":false,"params":[]},{"always":false,"params":[]},{"always":false,"params":[]},{"always":false,"params":[]},{"always":false,"params":[]},{"always":false,"params":[]},{"always":false,"params":[]}]},{"name":"*","generics":1,"kind":{"Extern":{"elem_unstable":null,"deref":null}},"lang":"Ptr","linear":false,"on_abort":null,"has_on_abort":false,"immovable":false,"copy":true,"nonportable":true,"props":[{"always":false,"params":[0]},{"always":true,"params":[0]},{"always":false,"params":[]},{"always":false,"params":[0]},{"always":false,"params":[0]},{"always":false,"params":[]},{"always":false,"params":[0]},{"always":false,"params":[0]}]}],"effects":[{"name":"Async","identity":"Async","ops":[{"name":"suspend","params":[],"ret":0,"multi":false}]},{"name":"Net","identity":"Net","ops":[{"name":"net_poll","params":[],"ret":0,"multi":false}]},{"name":"Fs","identity":"Fs","ops":[{"name":"fs_poll","params":[],"ret":0,"multi":false}]},{"name":"Clock","identity":"Clock","ops":[{"name":"now","params":[],"ret":8,"multi":false},{"name":"sleep","params":[8],"ret":0,"multi":false}]},{"name":"Rand","identity":"Rand","ops":[{"name":"random","params":[],"ret":9,"multi":false}]},{"name":"Log","identity":"Log","ops":[{"name":"info","params":[10],"ret":0,"multi":false},{"name":"warn","params":[10],"ret":0,"multi":false}]},{"name":"Blocking","identity":"Blocking","ops":[{"name":"block","params":[],"ret":0,"multi":false}]},{"name":"Fail","identity":"Fail","ops":[{"name":"fail","params":[10],"ret":0,"multi":false}]},{"name":"Par","identity":"Par","ops":[{"name":"par_poll","params":[],"ret":0,"multi":false}]}],"envs":[]},"program":{"bodies":[{"kind":{"Fn":0},"parent":null,"locals":[{"ty":6,"kind":"Return","name":null,"props":{"copy":true,"linear":false,"on_abort":true,"once":false,"immovable":false,"nonportable":false,"uniq":false,"callable":false,"generic":false,"holds_refs":false},"in_place":false},{"ty":6,"kind":{"Param":0},"name":"a","props":{"copy":true,"linear":false,"on_abort":true,"once":false,"immovable":false,"nonportable":false,"uniq":false,"callable":false,"generic":false,"holds_refs":false},"in_place":false},{"ty":11,"kind":"User","name":"p","props":{"copy":true,"linear":false,"on_abort":true,"once":false,"immovable":false,"nonportable":false,"uniq":false,"callable":false,"generic":false,"holds_refs":false},"in_place":false},{"ty":12,"kind":"User","name":"t","props":{"copy":true,"linear":false,"on_abort":true,"once":false,"immovable":false,"nonportable":false,"uniq":false,"callable":false,"generic":false,"holds_refs":false},"in_place":false},{"ty":13,"kind":"User","name":"e","props":{"copy":true,"linear":false,"on_abort":true,"once":false,"immovable":false,"nonportable":false,"uniq":false,"callable":false,"generic":false,"holds_refs":false},"in_place":false}],"ret":0,"params":[1],"caps":[],"kont":null,"blocks":[{"stmts":[{"kind":{"Live":2}},{"kind":{"Assign":[{"local":2,"proj":[]},{"Aggregate":[{"Struct":11},[{"Copy":{"local":1,"proj":[]}},{"Const":{"Bool":true}}]]}]}},{"kind":{"Live":3}},{"kind":{"Assign":[{"local":3,"proj":[]},{"Aggregate":["Tuple",[{"Copy":{"local":2,"proj":[{"Field":0}]}},{"Copy":{"local":2,"proj":[{"Field":1}]}}]]}]}},{"kind":{"Live":4}},{"kind":{"Assign":[{"local":4,"proj":[]},{"Aggregate":[{"Variant":[13,0]},[{"Copy":{"local":3,"proj":[{"Field":0}]}}]]}]}},{"kind":{"Assign":[{"local":0,"proj":[]},{"Binary":["Add","I64",{"Copy":{"local":3,"proj":[{"Field":0}]}},{"Const":{"Int":[1,"I64"]}}]}]}},{"kind":{"Dead":4}},{"kind":{"Dead":3}},{"kind":{"Dead":2}},{"kind":{"Dead":1}}],"term":{"kind":"Return"},"cleanup":false},{"stmts":[],"term":{"kind":"UnwindExit"},"cleanup":true}],"entry":0,"unwind_exit":1,"cap_env":0},{"kind":{"Fn":1},"parent":null,"locals":[{"ty":0,"kind":"Return","name":null,"props":{"copy":true,"linear":false,"on_abort":true,"once":false,"immovable":false,"nonportable":false,"uniq":false,"callable":false,"generic":false,"holds_refs":false},"in_place":false},{"ty":6,"kind":"User","name":"y","props":{"copy":true,"linear":false,"on_abort":true,"once":false,"immovable":false,"nonportable":false,"uniq":false,"callable":false,"generic":false,"holds_refs":false},"in_place":false}],"ret":0,"params":[],"caps":[],"kont":null,"blocks":[{"stmts":[{"kind":{"Live":1}}],"term":{"kind":{"Call":{"callee":{"Fn":[0,[]]},"args":[{"Const":{"Int":[2,"I64"]}}],"dest":{"local":1,"proj":[]},"caps":{"Lexical":0},"next":1,"unwind":2}}},"cleanup":false},{"stmts":[{"kind":{"Assign":[{"local":0,"proj":[]},{"Use":{"Const":"Unit"}}]}},{"kind":{"Dead":1}}],"term":{"kind":"Return"},"cleanup":false},{"stmts":[{"kind":{"Dead":1}}],"term":{"kind":{"Goto":3}},"cleanup":true},{"stmts":[{"kind":{"Dead":0}}],"term":{"kind":{"Goto":4}},"cleanup":true},{"stmts":[],"term":{"kind":"UnwindExit"},"cleanup":true}],"entry":0,"unwind_exit":4,"cap_env":0}],"fns":[{"name":"f","body":0,"params":[6],"ret":6,"generics":0,"stated_row":null,"intrinsic":null},{"name":"main","body":1,"params":[],"ret":0,"generics":0,"stated_row":null,"intrinsic":null}],"closures":[],"handlers":[],"scopes":[],"spawns":[],"cap_envs":[{"parent":null,"adds":[]}],"tests":[],"regions":[],"dispatches":[],"resume_runs":[],"resume_handles":[],"unrun":[],"copied_calls":[],"first_copy":null}}"#

private def smallDoc : Option Doc :=
  match Json.parseDoc smallJson with
  | .ok d => some d
  | .error _ => none

/-- The bodies of the program that the check accepts and rejects, and the mutants
that it keeps. -/
private def smallRun : Option (Nat × Nat × Nat × Nat) := do
  let d ← smallDoc
  let bodies := d.program.bodies.toList
  let bad := bodies.filter fun bd => (typedBroken d.tys d.program bd).isSome
  let muts := bodies.flatMap fun bd => typedMutants d.tys d.program bd
  let kept := muts.filter fun (_, m) => (typedBroken d.tys d.program m).isNone
  return (bodies.length, bad.length, muts.length, kept.length)

-- The program reads, and it has bodies.
#guard smallDoc.isSome
#guard (smallRun.map (·.1)).getD 0 ≥ 2
-- The check accepts each body.
#guard (smallRun.map (·.2.1)) == some 0
-- There are mutants (struct, tuple, variant and use assignments), and the check
-- rejects each one.
#guard (smallRun.map (·.2.2.1)).getD 0 ≥ 4
#guard (smallRun.map (·.2.2.2)) == some 0

/-- The negation `x = -y` with `x` and `y` of the type of local `l` of body `f`, in a
copy of `f` with one more local (5) of type `bool`. -/
private def negOk (l : LocalId) : Option Bool := do
  let d ← smallDoc
  let bd ← d.program.bodies[0]?
  let a ← bd.locals[1]?
  let bd := { bd with locals := bd.locals.push { a with ty := 7 } }
  return assignOk d.tys bd ⟨l, #[]⟩ (.Unary .Neg none (.Copy ⟨l, #[]⟩))

-- A negation of an integer is typed; a negation of a bool is not (the machine has UB
-- there).
#guard negOk 1 == some true
#guard negOk 5 == some false

/-- An assignment in body `f` with a type table where the bool type (index 7) is
replaced by the unit type: the table holds no bool type. -/
private def noBool (rv : Rvalue) : Option Bool := do
  let d ← smallDoc
  let bd ← d.program.bodies[0]?
  let tys := { d.tys with tys := d.tys.tys.set! 7 .Unit }
  return assignOk tys bd ⟨1, #[]⟩ rv

-- With no bool type in the table, `!x` and a comparison are not typed (the machine
-- has UB on `!1`); an addition of integers is typed.
#guard noBool (.Unary .Not none (.Const (.Int 1 .I64))) == some false
#guard noBool (.Binary .Lt none (.Copy ⟨1, #[]⟩) (.Const (.Int 1 .I64))) == some false
#guard noBool (.Binary .Add (some .I64) (.Copy ⟨1, #[]⟩) (.Const (.Int 1 .I64))) == some true

/-- An assignment `dest = rv` in a copy of body `f` where local 5 has type `&i64`
(a new entry 14 of the table). -/
private def withRef (dest : LocalId) (rv : Rvalue) : Option Bool := do
  let d ← smallDoc
  let bd ← d.program.bodies[0]?
  let a ← bd.locals[1]?
  let tys := { d.tys with tys := d.tys.tys.push (.Ref 6) }
  let bd := { bd with locals := bd.locals.push { a with ty := 14 } }
  return assignOk tys bd ⟨dest, #[]⟩ rv

-- The machine adds the integers below two references: `p + p` gives an `i64`, not a
-- `&i64` (a copy of `*r` after `r = p + p` has UB).
#guard withRef 5 (.Binary .Add (some .I64) (.Copy ⟨5, #[]⟩) (.Copy ⟨5, #[]⟩)) == some false
#guard withRef 1 (.Binary .Add (some .I64) (.Copy ⟨5, #[]⟩) (.Copy ⟨5, #[]⟩)) == some true
#guard withRef 1 (.Binary .Add (some .I64) (.Copy ⟨5, #[]⟩) (.Const (.Int 1 .I64))) == some true

/-- An assignment `dest = x + x` in a copy of body `f` where local 5 has the type of
`n` nested references to `i64` (entries 14.. of the table) and local 6 has type `&i64`
(entry 14). -/
private def deepRef (n : Nat) (dest : LocalId) : Option Bool := do
  let d ← smallDoc
  let bd ← d.program.bodies[0]?
  let a ← bd.locals[1]?
  let base := d.tys.tys.size
  let refs := (List.range n).map fun k => Ty.Ref (if k == 0 then 6 else base + k - 1)
  let tys := { d.tys with tys := d.tys.tys ++ refs.toArray }
  let deep := { a with ty := base + n - 1 }
  let one := { a with ty := base }
  let bd := { bd with locals := (bd.locals.push deep).push one }
  return assignOk tys bd ⟨dest, #[]⟩
    (.Binary .Add (some .I64) (.Copy ⟨5, #[]⟩) (.Copy ⟨5, #[]⟩))

-- The check strips 16 layers. With 16 layers the sum is an `i64`; with 17 the type of
-- the value is not known, so the sum is not typed (not even into a `&i64`: the
-- machine gives an integer there).
#guard deepRef 16 1 == some true
#guard deepRef 16 6 == some false
#guard deepRef 17 1 == some false
#guard deepRef 17 6 == some false

/-- Checks on body `f` of the program. -/
private def onF (k : Tys → Body → Bool) : Option Bool := do
  let d ← smallDoc
  let bd ← d.program.bodies[0]?
  return k d.tys bd

-- A copy of `a.0` with `a: i64` does not fit (V8): the operand breaks the rule.
#guard onF (fun tys bd => operandOk tys bd (.Copy ⟨1, #[.Field 0]⟩)) == some false
#guard onF (fun tys bd => operandOk tys bd (.Copy ⟨2, #[.Field 0]⟩)) == some true
-- A struct literal gives each field an operand: `P {}` is not typed.
#guard onF (fun tys bd => assignOk tys bd ⟨2, #[]⟩ (.Aggregate (.Struct 11) #[])) == some false
-- A reference to `*a` with `a: i64` does not fit (V8): the rvalue is not typed.
#guard onF (fun tys bd => assignOk tys bd ⟨1, #[]⟩ (.Ref ⟨1, #[.Deref .Ref]⟩)) == some false
-- A constant whose type is not in the table is not checked as a type: it breaks V9.
#guard onF (fun tys bd => operandOk tys bd (.Const (.Int 1 .U8))) == some false
#guard onF (fun tys bd => operandOk tys bd (.Const (.Int 1 .I64))) == some true
-- A struct or variant literal of a type that is not an ADT (`i64`) is not typed.
#guard onF (fun tys bd => assignOk tys bd ⟨1, #[]⟩ (.Aggregate (.Struct 6) #[])) == some false
#guard onF (fun tys bd => assignOk tys bd ⟨1, #[]⟩ (.Aggregate (.Variant 6 0) #[])) == some false

/-- A call of `f(1)` with the result to `dest`, in body `f`. -/
private def callTo (dest : Place) : Option Bool := do
  let d ← smallDoc
  let bd ← d.program.bodies[0]?
  return callOk d.tys d.program bd (.Fn 0 #[]) #[.Const (.Int 1 .I64)] dest

-- The destination of a call fits its projections (V8).
#guard callTo ⟨1, #[]⟩ == some true
#guard callTo ⟨1, #[.Field 0]⟩ == some false

end Weft.Examples
