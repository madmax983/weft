/-
Vacuity guards of `FactsOf` (Track M, stage M4 part 2). `missing_eq_nil_iff` says that
`missing` decides `FactsOf`. These runs show that the facts of a small program meet
the requirements, that the templates give requirements, and that the check finds
the loss of a fact (`drop_found`).

The text is the output of `weft facts --frame` on this program:

```
struct P { x: i64, b: bool }
enum E { A(i64), B }
fn f(a: i64) -> i64 { let p = P { x: a, b: true }; let t = (p.x, p.b); let e = E.A(t.0); t.0 + 1 }
fn main() { let y = f(2); }
```
-/
import Weft.IR.Json
import Weft.Facts.FactsOf

namespace Weft.Examples

open Weft.IR Weft.Facts

private def frameIr : String := r#"{"version":4,"no_runtime":false,"user_externs":[],"tys":{"tys":["Unit",{"Param":0},{"Param":1},{"Adt":[10,[]]},{"Adt":[11,[]]},{"Adt":[13,[]]},{"Int":"I64"},"Bool",{"Adt":[5,[]]},{"Int":"U64"},{"Adt":[4,[]]},{"Adt":[17,[]]},{"Tuple":[6,7]},{"Adt":[18,[]]}],"adts":[{"name":"Vec","generics":1,"kind":{"Extern":{"elem_unstable":true,"deref":null}},"lang":"Vec","linear":false,"on_abort":null,"has_on_abort":false,"immovable":false,"copy":false,"nonportable":false,"props":[{"always":false,"params":[0]},{"always":false,"params":[0]},{"always":false,"params":[0]},{"always":false,"params":[0]},{"always":false,"params":[0]},{"always":true,"params":[]},{"always":false,"params":[0]},{"always":false,"params":[0]}]},{"name":"Box","generics":1,"kind":{"Extern":{"elem_unstable":null,"deref":"Unstable"}},"lang":"Box","linear":false,"on_abort":null,"has_on_abort":false,"immovable":false,"copy":false,"nonportable":false,"props":[{"always":false,"params":[0]},{"always":false,"params":[0]},{"always":false,"params":[]},{"always":false,"params":[0]},{"always":false,"params":[0]},{"always":true,"params":[]},{"always":false,"params":[0]},{"always":false,"params":[0]}]},{"name":"Rc","generics":1,"kind":{"Extern":{"elem_unstable":null,"deref":"Group"}},"lang":"Rc","linear":false,"on_abort":null,"has_on_abort":false,"immovable":false,"copy":false,"nonportable":true,"props":[{"always":false,"params":[0]},{"always":true,"params":[0]},{"always":false,"params":[]},{"always":false,"params":[0]},{"always":false,"params":[0]},{"always":true,"params":[]},{"always":false,"params":[0]},{"always":false,"params":[]}]},{"name":"Weak","generics":1,"kind":{"Extern":{"elem_unstable":null,"deref":null}},"lang":"Weak","linear":false,"on_abort":null,"has_on_abort":false,"immovable":false,"copy":false,"nonportable":true,"props":[{"always":false,"params":[0]},{"always":true,"params":[0]},{"always":false,"params":[]},{"always":false,"params":[0]},{"always":false,"params":[0]},{"always":true,"params":[]},{"always":false,"params":[0]},{"always":false,"params":[]}]},{"name":"String","generics":0,"kind":{"Extern":{"elem_unstable":null,"deref":null}},"lang":"String","linear":false,"on_abort":null,"has_on_abort":false,"immovable":false,"copy":true,"nonportable":false,"props":[{"always":false,"params":[]},{"always":false,"params":[]},{"always":false,"params":[]},{"always":false,"params":[]},{"always":false,"params":[]},{"always":false,"params":[]},{"always":false,"params":[]},{"always":false,"params":[]}]},{"name":"Duration","generics":0,"kind":{"Extern":{"elem_unstable":null,"deref":null}},"lang":"Duration","linear":false,"on_abort":null,"has_on_abort":false,"immovable":false,"copy":true,"nonportable":false,"props":[{"always":false,"params":[]},{"always":false,"params":[]},{"always":false,"params":[]},{"always":false,"params":[]},{"always":false,"params":[]},{"always":false,"params":[]},{"always":false,"params":[]},{"always":false,"params":[]}]},{"name":"Task","generics":1,"kind":{"Extern":{"elem_unstable":null,"deref":null}},"lang":"Task","linear":true,"on_abort":null,"has_on_abort":true,"immovable":false,"copy":false,"nonportable":false,"props":[{"always":true,"params":[0]},{"always":false,"params":[0]},{"always":false,"params":[]},{"always":false,"params":[0]},{"always":false,"params":[0]},{"always":true,"params":[]},{"always":false,"params":[0]},{"always":true,"params":[0]}]},{"name":"Scope","generics":0,"kind":{"Extern":{"elem_unstable":null,"deref":null}},"lang":"Scope","linear":false,"on_abort":null,"has_on_abort":false,"immovable":false,"copy":false,"nonportable":true,"props":[{"always":false,"params":[]},{"always":true,"params":[]},{"always":false,"params":[]},{"always":false,"params":[]},{"always":false,"params":[]},{"always":true,"params":[]},{"always":false,"params":[]},{"always":true,"params":[]}]},{"name":"Option","generics":1,"kind":{"Enum":[{"name":"Some","fields":[1]},{"name":"None","fields":[]}]},"lang":null,"linear":false,"on_abort":null,"has_on_abort":false,"immovable":false,"copy":false,"nonportable":false,"props":[{"always":false,"params":[0]},{"always":false,"params":[0]},{"always":false,"params":[0]},{"always":false,"params":[0]},{"always":false,"params":[0]},{"always":false,"params":[0]},{"always":false,"params":[0]},{"always":false,"params":[0]}]},{"name":"Result","generics":2,"kind":{"Enum":[{"name":"Ok","fields":[1]},{"name":"Err","fields":[2]}]},"lang":null,"linear":false,"on_abort":null,"has_on_abort":false,"immovable":false,"copy":false,"nonportable":false,"props":[{"always":false,"params":[0,1]},{"always":false,"params":[0,1]},{"always":false,"params":[0,1]},{"always":false,"params":[0,1]},{"always":false,"params":[0,1]},{"always":false,"params":[0,1]},{"always":false,"params":[0,1]},{"always":false,"params":[0,1]}]},{"name":"FsCap","generics":0,"kind":{"Extern":{"elem_unstable":null,"deref":null}},"lang":null,"linear":false,"on_abort":null,"has_on_abort":false,"immovable":false,"copy":false,"nonportable":false,"props":[{"always":false,"params":[]},{"always":false,"params":[]},{"always":false,"params":[]},{"always":false,"params":[]},{"always":false,"params":[]},{"always":false,"params":[]},{"always":false,"params":[]},{"always":false,"params":[]}]},{"name":"NetCap","generics":0,"kind":{"Extern":{"elem_unstable":null,"deref":null}},"lang":null,"linear":false,"on_abort":null,"has_on_abort":false,"immovable":false,"copy":false,"nonportable":false,"props":[{"always":false,"params":[]},{"always":false,"params":[]},{"always":false,"params":[]},{"always":false,"params":[]},{"always":false,"params":[]},{"always":false,"params":[]},{"always":false,"params":[]},{"always":false,"params":[]}]},{"name":"Listener","generics":0,"kind":{"Extern":{"elem_unstable":null,"deref":null}},"lang":null,"linear":false,"on_abort":null,"has_on_abort":false,"immovable":false,"copy":false,"nonportable":false,"props":[{"always":false,"params":[]},{"always":false,"params":[]},{"always":false,"params":[]},{"always":false,"params":[]},{"always":false,"params":[]},{"always":false,"params":[]},{"always":false,"params":[]},{"always":false,"params":[]}]},{"name":"Stdout","generics":0,"kind":{"Extern":{"elem_unstable":null,"deref":null}},"lang":null,"linear":false,"on_abort":null,"has_on_abort":false,"immovable":false,"copy":false,"nonportable":false,"props":[{"always":false,"params":[]},{"always":false,"params":[]},{"always":false,"params":[]},{"always":false,"params":[]},{"always":false,"params":[]},{"always":false,"params":[]},{"always":false,"params":[]},{"always":false,"params":[]}]},{"name":"Request","generics":0,"kind":{"Extern":{"elem_unstable":null,"deref":null}},"lang":null,"linear":false,"on_abort":null,"has_on_abort":false,"immovable":false,"copy":false,"nonportable":false,"props":[{"always":false,"params":[]},{"always":false,"params":[]},{"always":false,"params":[]},{"always":false,"params":[]},{"always":false,"params":[]},{"always":false,"params":[]},{"always":false,"params":[]},{"always":false,"params":[]}]},{"name":"Response","generics":0,"kind":{"Extern":{"elem_unstable":null,"deref":null}},"lang":null,"linear":false,"on_abort":null,"has_on_abort":false,"immovable":false,"copy":false,"nonportable":false,"props":[{"always":false,"params":[]},{"always":false,"params":[]},{"always":false,"params":[]},{"always":false,"params":[]},{"always":false,"params":[]},{"always":false,"params":[]},{"always":false,"params":[]},{"always":false,"params":[]}]},{"name":"Env","generics":0,"kind":{"Struct":[{"name":"fs","ty":3,"place":false},{"name":"net","ty":4,"place":false},{"name":"stdout","ty":5,"place":false}]},"lang":null,"linear":false,"on_abort":null,"has_on_abort":false,"immovable":false,"copy":false,"nonportable":false,"props":[{"always":false,"params":[]},{"always":false,"params":[]},{"always":false,"params":[]},{"always":false,"params":[]},{"always":false,"params":[]},{"always":false,"params":[]},{"always":false,"params":[]},{"always":false,"params":[]}]},{"name":"P","generics":0,"kind":{"Struct":[{"name":"x","ty":6,"place":false},{"name":"b","ty":7,"place":false}]},"lang":null,"linear":false,"on_abort":null,"has_on_abort":false,"immovable":false,"copy":false,"nonportable":false,"props":[{"always":false,"params":[]},{"always":false,"params":[]},{"always":false,"params":[]},{"always":false,"params":[]},{"always":false,"params":[]},{"always":false,"params":[]},{"always":false,"params":[]},{"always":false,"params":[]}]},{"name":"E","generics":0,"kind":{"Enum":[{"name":"A","fields":[6]},{"name":"B","fields":[]}]},"lang":null,"linear":false,"on_abort":null,"has_on_abort":false,"immovable":false,"copy":false,"nonportable":false,"props":[{"always":false,"params":[]},{"always":false,"params":[]},{"always":false,"params":[]},{"always":false,"params":[]},{"always":false,"params":[]},{"always":false,"params":[]},{"always":false,"params":[]},{"always":false,"params":[]}]},{"name":"*","generics":1,"kind":{"Extern":{"elem_unstable":null,"deref":null}},"lang":"Ptr","linear":false,"on_abort":null,"has_on_abort":false,"immovable":false,"copy":true,"nonportable":true,"props":[{"always":false,"params":[0]},{"always":true,"params":[0]},{"always":false,"params":[]},{"always":false,"params":[0]},{"always":false,"params":[0]},{"always":false,"params":[]},{"always":false,"params":[0]},{"always":false,"params":[0]}]}],"effects":[{"name":"Async","identity":"Async","ops":[{"name":"suspend","params":[],"ret":0,"multi":false}]},{"name":"Net","identity":"Net","ops":[{"name":"net_poll","params":[],"ret":0,"multi":false}]},{"name":"Fs","identity":"Fs","ops":[{"name":"fs_poll","params":[],"ret":0,"multi":false}]},{"name":"Clock","identity":"Clock","ops":[{"name":"now","params":[],"ret":8,"multi":false},{"name":"sleep","params":[8],"ret":0,"multi":false}]},{"name":"Rand","identity":"Rand","ops":[{"name":"random","params":[],"ret":9,"multi":false}]},{"name":"Log","identity":"Log","ops":[{"name":"info","params":[10],"ret":0,"multi":false},{"name":"warn","params":[10],"ret":0,"multi":false}]},{"name":"Blocking","identity":"Blocking","ops":[{"name":"block","params":[],"ret":0,"multi":false}]},{"name":"Fail","identity":"Fail","ops":[{"name":"fail","params":[10],"ret":0,"multi":false}]},{"name":"Par","identity":"Par","ops":[{"name":"par_poll","params":[],"ret":0,"multi":false}]}],"envs":[]},"program":{"bodies":[{"kind":{"Fn":0},"parent":null,"locals":[{"ty":6,"kind":"Return","name":null,"props":{"copy":true,"linear":false,"on_abort":true,"once":false,"immovable":false,"nonportable":false,"uniq":false,"callable":false,"generic":false,"holds_refs":false},"in_place":false},{"ty":6,"kind":{"Param":0},"name":"a","props":{"copy":true,"linear":false,"on_abort":true,"once":false,"immovable":false,"nonportable":false,"uniq":false,"callable":false,"generic":false,"holds_refs":false},"in_place":false},{"ty":11,"kind":"User","name":"p","props":{"copy":true,"linear":false,"on_abort":true,"once":false,"immovable":false,"nonportable":false,"uniq":false,"callable":false,"generic":false,"holds_refs":false},"in_place":false},{"ty":12,"kind":"User","name":"t","props":{"copy":true,"linear":false,"on_abort":true,"once":false,"immovable":false,"nonportable":false,"uniq":false,"callable":false,"generic":false,"holds_refs":false},"in_place":false},{"ty":13,"kind":"User","name":"e","props":{"copy":true,"linear":false,"on_abort":true,"once":false,"immovable":false,"nonportable":false,"uniq":false,"callable":false,"generic":false,"holds_refs":false},"in_place":false}],"ret":0,"params":[1],"caps":[],"kont":null,"blocks":[{"stmts":[{"kind":{"Live":2}},{"kind":{"Assign":[{"local":2,"proj":[]},{"Aggregate":[{"Struct":11},[{"Copy":{"local":1,"proj":[]}},{"Const":{"Bool":true}}]]}]}},{"kind":{"Live":3}},{"kind":{"Assign":[{"local":3,"proj":[]},{"Aggregate":["Tuple",[{"Copy":{"local":2,"proj":[{"Field":0}]}},{"Copy":{"local":2,"proj":[{"Field":1}]}}]]}]}},{"kind":{"Live":4}},{"kind":{"Assign":[{"local":4,"proj":[]},{"Aggregate":[{"Variant":[13,0]},[{"Copy":{"local":3,"proj":[{"Field":0}]}}]]}]}},{"kind":{"Assign":[{"local":0,"proj":[]},{"Binary":["Add","I64",{"Copy":{"local":3,"proj":[{"Field":0}]}},{"Const":{"Int":[1,"I64"]}}]}]}},{"kind":{"Dead":4}},{"kind":{"Dead":3}},{"kind":{"Dead":2}},{"kind":{"Dead":1}}],"term":{"kind":"Return"},"cleanup":false},{"stmts":[],"term":{"kind":"UnwindExit"},"cleanup":true}],"entry":0,"unwind_exit":1,"cap_env":0},{"kind":{"Fn":1},"parent":null,"locals":[{"ty":0,"kind":"Return","name":null,"props":{"copy":true,"linear":false,"on_abort":true,"once":false,"immovable":false,"nonportable":false,"uniq":false,"callable":false,"generic":false,"holds_refs":false},"in_place":false},{"ty":6,"kind":"User","name":"y","props":{"copy":true,"linear":false,"on_abort":true,"once":false,"immovable":false,"nonportable":false,"uniq":false,"callable":false,"generic":false,"holds_refs":false},"in_place":false}],"ret":0,"params":[],"caps":[],"kont":null,"blocks":[{"stmts":[{"kind":{"Live":1}}],"term":{"kind":{"Call":{"callee":{"Fn":[0,[]]},"args":[{"Const":{"Int":[2,"I64"]}}],"dest":{"local":1,"proj":[]},"caps":{"Lexical":0},"next":1,"unwind":2}}},"cleanup":false},{"stmts":[{"kind":{"Assign":[{"local":0,"proj":[]},{"Use":{"Const":"Unit"}}]}},{"kind":{"Dead":1}}],"term":{"kind":"Return"},"cleanup":false},{"stmts":[{"kind":{"Dead":1}}],"term":{"kind":{"Goto":3}},"cleanup":true},{"stmts":[{"kind":{"Dead":0}}],"term":{"kind":{"Goto":4}},"cleanup":true},{"stmts":[],"term":{"kind":"UnwindExit"},"cleanup":true}],"entry":0,"unwind_exit":4,"cap_env":0}],"fns":[{"name":"f","body":0,"params":[6],"ret":6,"generics":0,"stated_row":null,"intrinsic":null},{"name":"main","body":1,"params":[],"ret":0,"generics":0,"stated_row":null,"intrinsic":null}],"closures":[],"handlers":[],"scopes":[],"spawns":[],"cap_envs":[{"parent":null,"adds":[]}],"tests":[],"regions":[],"dispatches":[],"resume_runs":[],"resume_handles":[],"unrun":[],"copied_calls":[],"first_copy":null}}"#

private def frameFacts : String := r#"// entry b0
// facts of `f`
place(p0).
place(p1).
place(p2).
parent(p2, p1).
place(p3).
parent(p3, p1).
place(p4).
place(p5).
parent(p5, p4).
step_alias(p2, p2).
step_within(p2, p2).
step_alias(p3, p3).
step_within(p3, p3).
step_alias(p5, p5).
step_within(p5, p5).
cfg_edge(n0, n1).
cfg_edge(n1, n2).
cfg_edge(n2, n3).
cfg_edge(n3, n4).
cfg_edge(n4, n5).
cfg_edge(n5, n6).
cfg_edge(n6, n7).
cfg_edge(n7, n8).
cfg_edge(n8, n9).
cfg_edge(n9, n10).
cfg_edge(n10, n11).
cfg_edge(n11, n12).
reads_at(n2, p0).
reads_at(n4, p2).
reads_at(n4, p3).
reads_at(n6, p5).
reads_at(n7, p5).
rebound_at(v0, n7).
rebound_at(v1, n0).
rebound_at(v2, n2).
rebound_at(v3, n4).
rebound_at(v4, n6).
uses(v0, n12).
uses(v1, n2).
uses(v2, n4).
uses(v3, n6).
uses(v3, n7).
scope_end(v1, n11).
scope_end(v2, n10).
scope_end(v3, n9).
scope_end(v4, n8).
empty_at(v0, n7).
empty_at(v1, n0).
empty_at(v2, n2).
empty_at(v3, n4).
empty_at(v4, n6).
owner(p0, v1).
owner(p1, v2).
owner(p4, v3).
frame_node(n1, 0, 0, 0, "main", 0).
frame_node(n2, 0, 0, 1, "main", 0).
frame_node(n3, 0, 0, 2, "main", 0).
frame_node(n4, 0, 0, 3, "main", 0).
frame_node(n5, 0, 0, 4, "main", 0).
frame_node(n6, 0, 0, 5, "main", 0).
frame_node(n7, 0, 0, 6, "main", 0).
frame_node(n8, 0, 0, 7, "main", 0).
frame_node(n9, 0, 0, 8, "main", 0).
frame_node(n10, 0, 0, 9, "main", 0).
frame_node(n11, 0, 0, 10, "main", 0).
frame_node(n12, 0, 0, 4294967295, "main", 0).
frame_owner(v0, 0, 0).
frame_owner(v1, 0, 1).
frame_owner(v2, 0, 2).
frame_owner(v3, 0, 3).
frame_owner(v4, 0, 4).
frame_root(p0, 0, 1).
frame_root(p1, 0, 2).
frame_root(p4, 0, 3).
frame_reached(0, 0).
// entry b1
// facts of `main`
cfg_edge(n0, n1).
cfg_edge(n1, n2).
cfg_edge(n2, n3).
cfg_edge(n3, n4).
cfg_edge(n4, n5).
cfg_edge(n5, n6).
cfg_edge(n6, n7).
rebound_at(v0, n5).
rebound_at(v1, n3).
uses(v0, n7).
scope_end(v1, n6).
empty_at(v0, n5).
empty_at(v1, n3).
started().
frame_node(n1, 1, 0, 0, "main", 0).
frame_node(n2, 1, 0, 4294967295, "main", 0).
frame_node(n3, 1, 0, 4294967295, "ret", 0).
frame_node(n4, 1, 0, 4294967295, "frame end", 0).
frame_node(n5, 1, 1, 0, "main", 0).
frame_node(n6, 1, 1, 1, "main", 0).
frame_node(n7, 1, 1, 4294967295, "main", 0).
frame_owner(v0, 1, 0).
frame_owner(v1, 1, 1).
frame_reached(1, 0).
frame_reached(1, 1).
frame_reached(1, 2).
frame_reached(1, 3).
frame_reached(1, 4).
"#

/-- The components: the frame and the facts of each. -/
private def comps : List (Frame × List Fact) :=
  match Weft.Spec.readBlocks frameFacts with
  | .ok bs => bs.toList.map fun b => readFrame b.facts
  | .error _ => []

private def doc : Option Doc :=
  match Json.parseDoc frameIr with
  | .ok d => some d
  | .error _ => none

/-- The number of requirements and of missing ones, over the components. -/
private def counts : Option (Nat × Nat) := do
  let d ← doc
  let rs := comps.map fun (fr, fs) =>
    ((required d.tys d.program fr).length, (missing d.tys d.program fr fs.contains).length)
  return (rs.foldl (· + ·.1) 0, rs.foldl (· + ·.2) 0)

/-- The missing requirements after the loss of fact `f` of the first component. -/
private def lossOf (f : Fact) : Option Nat := do
  let d ← doc
  let (fr, fs) ← comps.head?
  return (missing d.tys d.program fr (fs.filter (· != f)).contains).length

private def v (s : String) : Weft.Spec.Value := .sym s

-- Two components (`f` and `main`), with the frame read.
#guard comps.length == 2
#guard comps.all fun (fr, _) => !fr.nodes.isEmpty && !fr.reached.isEmpty
-- The facts meet each of the 29 requirements.
#guard counts == some (29, 0)
-- The loss of the use of `a` (v1) at the aggregate, of the read of its place (p0),
-- and of the edge after it, is found.
#guard lossOf ("uses", [v "v1", v "n2"]) == some 1
#guard lossOf ("reads_at", [v "n2", v "p0"]) == some 1
#guard lossOf ("cfg_edge", [v "n2", v "n3"]) == some 1
-- The loss of a fact of no template is not.
#guard lossOf ("empty_at", [v "v1", v "n0"]) == some 0

/-! `let (f, n) = t`: two copies of parts of `t` (local 4). -/

private def part (i : Nat) : Place := { «local» := 4, proj := #[.Field i] }

private def binds : List Stmt :=
  [{ kind := .Live 6 }, { kind := .Assign { «local» := 6, proj := #[] } (.Use (.Copy (part 0))) },
   { kind := .Live 7 }, { kind := .Assign { «local» := 7, proj := #[] } (.Use (.Copy (part 1))) }]

/-- The facts meet the use of variable 4 at node 19, after the copy at node 17. -/
private def useMet (facts : List Fact) : Bool :=
  (useReqs [4] [19] [17]).all fun r => r.any facts.contains

-- The copy alone is no move. It is a move only with its `moved_at` (a `once` closure).
#guard laterBind binds 3 (part 1) == false
#guard copyBinds binds 3 (part 1) == [1]
-- A second copy of the same part always needs its use.
#guard copyBinds binds 3 (part 0) == []
#guard useMet [("uses", [v "v4", v "n19"])]
#guard useMet [("moved_at", [v "v4", v "n17"])]
#guard !useMet []
#guard !useMet [("uses", [v "v4", v "n17"])]
#guard !useMet [("moved_at", [v "v5", v "n17"])]

end Weft.Examples
