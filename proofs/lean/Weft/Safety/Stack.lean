/-
The stack of frames (Track M, stage M5): the top frame steps in a body of the
fragment, and each frame below it waits at a call of the fragment for its result.
The cells of two frames are not the same. A step keeps this invariant
(`stack_step`): a step in the top frame, a call (a new frame on top), and a `Return`
to a waiting frame.
-/
import Weft.Safety.EntryMove
import Weft.Safety.Push
import Weft.Safety.ItemCall
import Weft.Safety.Append
import Weft.Safety.Clause
import Weft.Safety.KontRule
import Weft.Safety.Scope
import Weft.Safety.Unwind
import Weft.Safety.DropTempl
import Weft.Safety.CopyInv

namespace Weft.Safety

open Weft.Sem Weft.IR

/-- No cell that the upper frame `x` owns is a cell of the lower frame `y`. The upper frame
can have cells of the lower frame: the cells of its upvar locals (`Frame.lent`). -/
def Disj (x y : SFrame) : Prop :=
  ∀ (l₁ l₂ : LocalId) (a : Addr), x.ownCell l₁ = some a → y.cellOf l₂ = some a → False

/-- Two stack frames have no cell in common (the frames of two tasks). -/
def DisjR (x y : SFrame) : Prop :=
  ∀ (l₁ l₂ : LocalId) (a : Addr), x.cellOf l₁ = some a → y.cellOf l₂ = some a → False

theorem DisjR.disj {x y : SFrame} (h : DisjR x y) : Disj x y :=
  fun l₁ l₂ a h₁ h₂ => h l₁ l₂ a (ownCell_cellOf h₁) h₂


/-- Pairwise disjoint frames stay pairwise disjoint when the first two frames move after
the frames `L`, if each frame of `L` has no own cell in common with them (stage N). -/
theorem pairwise_disj_move {a a' b : SFrame} {L M : List SFrame}
    (hd : List.Pairwise Disj (a :: b :: (L ++ M))) (ha : ∀ w, Disj a w → Disj a' w)
    (hxa : ∀ x ∈ L, Disj x a') (hxb : ∀ x ∈ L, Disj x b) :
    List.Pairwise Disj (L ++ a' :: b :: M) := by
  obtain ⟨hda, hd1⟩ := List.pairwise_cons.mp hd
  obtain ⟨hdb, hLM⟩ := List.pairwise_cons.mp hd1
  obtain ⟨hL, hM, hX⟩ := List.pairwise_append.mp hLM
  refine List.pairwise_append.mpr ⟨hL, ?_, fun x hx y hy => ?_⟩
  · refine List.pairwise_cons.mpr ⟨fun w hw => ?_, List.pairwise_cons.mpr
      ⟨fun w hw => hdb w (List.mem_append_right _ hw), hM⟩⟩
    rcases List.mem_cons.mp hw with rfl | hw
    · exact ha _ (hda _ List.mem_cons_self)
    · exact ha w (hda w (List.mem_cons_of_mem _ (List.mem_append_right _ hw)))
  · rcases List.mem_cons.mp hy with rfl | hy
    · exact hxa x hx
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hxb x hx
    · exact hX x hx y hy

/-- A call of the native function `Vec.new` whose result goes to a whole `Vec` local
(M6 part 4). -/
def NewCall (env : Env) (tys : Tys) (bd : Body) (fn : FnId) (args : Array Operand)
    (dest : Place) (n : Option BlockId) : Prop :=
  ∃ d nn e, n = some nn ∧ dest.proj = #[] ∧ args = #[] ∧ env.prog.fns[fn]? = some d ∧
    d.body = none ∧ d.intrinsic = none ∧ env.externs.find? (·.f == fn) = none ∧
    d.name = "Vec.new" ∧ vecOf tys bd dest.local = some e

/-- A call of the native function `Vec.push` on a receiver (M6 part 4). -/
def PushCall (env : Env) (tys : Tys) (bd : Body) (i : Cells) (fn : FnId) (args : Array Operand)
    (dest : Place) (n : Option BlockId) : Prop :=
  ∃ d nn, n = some nn ∧ dest.proj = #[] ∧ env.prog.fns[fn]? = some d ∧
    d.body = none ∧ d.intrinsic = none ∧ env.externs.find? (·.f == fn) = none ∧
    d.name = "Vec.push" ∧ PushOk tys bd i args dest.local

/-- A call of the native function `Vec.len` on a receiver (M6 part 4). -/
def LenCall (env : Env) (tys : Tys) (bd : Body) (i : Cells) (fn : FnId) (args : Array Operand)
    (dest : Place) (n : Option BlockId) : Prop :=
  ∃ d nn, n = some nn ∧ dest.proj = #[] ∧ env.prog.fns[fn]? = some d ∧
    d.body = none ∧ d.intrinsic = none ∧ env.externs.find? (·.f == fn) = none ∧
    d.name = "Vec.len" ∧ LenOk tys bd i args dest.local

/-- A call of the native function `Vec.clear` on a receiver (stage E3). -/
def ClearCall (env : Env) (tys : Tys) (bd : Body) (i : Cells) (fn : FnId) (args : Array Operand)
    (dest : Place) (n : Option BlockId) : Prop :=
  ∃ d nn, n = some nn ∧ dest.proj = #[] ∧ env.prog.fns[fn]? = some d ∧
    d.body = none ∧ d.intrinsic = none ∧ env.externs.find? (·.f == fn) = none ∧
    d.name = "Vec.clear" ∧ ClearOk tys bd i args dest.local

/-- A call of the native function `Vec.par_any` on a receiver (stage PA): a `reduce` of a
parallel chain takes its first value. -/
def AnyCall (env : Env) (tys : Tys) (bd : Body) (i : Cells) (fn : FnId) (args : Array Operand)
    (dest : Place) (n : Option BlockId) : Prop :=
  ∃ d nn, n = some nn ∧ dest.proj = #[] ∧ env.prog.fns[fn]? = some d ∧
    d.body = none ∧ d.intrinsic = none ∧ env.externs.find? (·.f == fn) = none ∧
    d.name = "Vec.par_any" ∧ AnyOk tys bd i args dest.local

/-- A call of the native function `Slice.par_item` on a slice reference local (stage C2):
the item of a task of a parallel chain goes to an item reference local. -/
def ItemCall (env : Env) (tys : Tys) (bd : Body) (i : Cells) (fn : FnId) (args : Array Operand)
    (dest : Place) (n : Option BlockId) : Prop :=
  ∃ d nn, n = some nn ∧ dest.proj = #[] ∧ env.prog.fns[fn]? = some d ∧
    d.body = none ∧ d.intrinsic = none ∧ env.externs.find? (·.f == fn) = none ∧
    d.name = "Slice.par_item" ∧ ItemOk tys bd i args dest.local

/-- A call of the native function `Vec.append` on a receiver and a moved `Vec` (stage AP). -/
def AppendCall (env : Env) (tys : Tys) (bd : Body) (i : Cells) (fn : FnId) (args : Array Operand)
    (dest : Place) (n : Option BlockId) : Prop :=
  ∃ d nn, n = some nn ∧ dest.proj = #[] ∧ env.prog.fns[fn]? = some d ∧
    d.body = none ∧ d.intrinsic = none ∧ env.externs.find? (·.f == fn) = none ∧
    d.name = "Vec.append" ∧ AppendOk tys bd i args dest.local

/-- The program declares `Clock` as a standard effect with an operation `sleep`, that no
handler of the program takes, or it does not declare `Clock` (M10 part 1). -/
def SleepEnv (env : Env) : Prop :=
  ∀ e, (List.range env.tys.effects.size).find? (fun e =>
      (env.tys.effects[e]?.map (·.identity)) == some "Clock") = some e →
    ∃ d j, env.tys.effects[e]? = some d ∧ isStd env e = true ∧ d.name = "Clock" ∧
      d.ops.toList.findIdx? (·.name == "sleep") = some j ∧
      ∀ (hid : HandlerId) (hd : HandlerDecl), env.prog.handlers[hid]? = some hd → hd.effect ≠ e

/-- A call of the native function `sleep` (M10 part 1): one argument of kind `Duration`
or `Int`, and a whole local of kind unit as the destination. -/
def SleepCall (env : Env) (tys : Tys) (bd : Body) (i : Cells) (fn : FnId) (args : Array Operand)
    (dest : Place) (n : Option BlockId) : Prop :=
  ∃ d nn k, n = some nn ∧ dest.proj = #[] ∧ env.prog.fns[fn]? = some d ∧
    d.body = none ∧ d.intrinsic = none ∧ d.name = "sleep" ∧ args.size = 1 ∧
    opsKindM tys bd i args.toList = some [k] ∧ (k = .dur ∨ k = .int) ∧
    kindOf tys bd dest.local = some .unit ∧ SleepEnv env

/-- A call of a native function of the fragment, in init state `i`. -/
def NativeCall (env : Env) (tys : Tys) (bd : Body) (i : Cells) (fn : FnId) (args : Array Operand)
    (dest : Place) (n : Option BlockId) : Prop :=
  NewCall env tys bd fn args dest n ∨ PushCall env tys bd i fn args dest n ∨
    LenCall env tys bd i fn args dest n ∨ SleepCall env tys bd i fn args dest n ∨
    ClearCall env tys bd i fn args dest n ∨ AnyCall env tys bd i fn args dest n ∨
    ItemCall env tys bd i fn args dest n ∨ AppendCall env tys bd i fn args dest n

/-- A native function has no body. -/
theorem NativeCall.noBody {env : Env} {tys : Tys} {bd : Body} {i : Cells} {fn : FnId}
    {args : Array Operand} {dest : Place} {n : Option BlockId}
    (h : NativeCall env tys bd i fn args dest n) :
    ∃ d, env.prog.fns[fn]? = some d ∧ d.body = none := by
  rcases h with ⟨d, -, -, -, -, -, hd, hb, -⟩ | ⟨d, -, -, -, hd, hb, -⟩ | ⟨d, -, -, -, hd, hb, -⟩ |
    ⟨d, -, -, -, -, hd, hb, -⟩ | ⟨d, -, -, -, hd, hb, -⟩ | ⟨d, -, -, -, hd, hb, -⟩ |
    ⟨d, -, -, -, hd, hb, -⟩ | ⟨d, -, -, -, hd, hb, -⟩
  all_goals exact ⟨d, hd, hb⟩

/-- A native function of the fragment is no intrinsic (U5a). -/
theorem NativeCall.noIntr {env : Env} {tys : Tys} {bd : Body} {i : Cells} {fn : FnId}
    {args : Array Operand} {dest : Place} {n : Option BlockId}
    (h : NativeCall env tys bd i fn args dest n) :
    ∃ d, env.prog.fns[fn]? = some d ∧ d.intrinsic = none := by
  rcases h with ⟨d, -, -, -, -, -, hd, -, hi, -⟩ | ⟨d, -, -, -, hd, -, hi, -⟩ |
    ⟨d, -, -, -, hd, -, hi, -⟩ | ⟨d, -, -, -, -, hd, -, hi, -⟩ | ⟨d, -, -, -, hd, -, hi, -⟩ |
    ⟨d, -, -, -, hd, -, hi, -⟩ | ⟨d, -, -, -, hd, -, hi, -⟩ | ⟨d, -, -, -, hd, -, hi, -⟩
  all_goals exact ⟨d, hd, hi⟩

/-- The result of body `cb` can go to local `l` of body `bd`: both have one kind, or
both are `Vec`s of one element shape (M6 part 4), or both have one linear shape (M8),
or both are task handles (step T), or both have one owning shape that is not linear
(stage O3). -/
def RetOk (tys : Tys) (cb bd : Body) (l : LocalId) : Prop :=
  (∃ k, kindOf tys cb cb.ret = some k ∧ kindOf tys bd l = some k) ∨
    (∃ e, vecOf tys cb cb.ret = some e ∧ vecOf tys bd l = some e) ∨
    (∃ k, linOf tys cb cb.ret = some k ∧ linOf tys bd l = some k) ∨
    (tskOf tys cb cb.ret = true ∧ tskOf tys bd l = true ∧ tskShape tys cb cb.ret = tskShape tys bd l) ∨
    (∃ k, ownOf tys cb cb.ret = some k ∧ ownOf tys bd l = some k ∧ k.notLin = true)

/-- The body that a source of function values calls: the body of an item, or the body of
a closure (M7 part 1). -/
def SrcBody (env : Env) : FnSrc → BodyId → Prop
  | .item fn, b => ∃ d, env.prog.fns[fn]? = some d ∧ d.body = some b
  | .clo c, b => ∃ d, env.prog.closures[c]? = some d ∧ d.body = b

/-- The environment of the body `cb` that a source of function values calls: a closure
calls its own closure body, and an item calls a body with no environment field (M7
part 2). -/
def CalleeEnv (tys : Tys) (src : FnSrc) (cb : Body) : Prop :=
  (∀ c, src = .clo c → cb.kind = .Closure c) ∧ (∀ fn, src = .item fn → envSizeB tys cb = 0) ∧
    -- A called closure owns no cell (M7 part 5: a call of a closure with a `Vec` field
    -- is not in the fragment yet).
    ∀ c, src = .clo c → vecEnv tys c = false

/-- Block `b` of body `bd` ends with a `resume` of a whole local, and the argument of the
`resume` has the shape `vk` (M9 step B.2, U5g.7). -/
def ResumeIn (tys : Tys) (bd : Body) (ia : CellAnn) (vk : VTy) (b : BlockId) : Prop :=
  ∃ (blk : Block) (i0 : Cells) (kl : LocalId) (arg : Operand) (l : LocalId) (n : BlockId)
    (u : Option BlockId), bd.blocks[b]? = some blk ∧ ia[b]? = some (some i0) ∧
    blk.term.kind = .Resume ⟨kl, #[]⟩ arg ⟨l, #[]⟩ n u ∧
    opKindM tys bd (i0.run (stmtsInit blk blk.stmts.size)) arg = some vk

/-- The entry block of body `bd` ends with a `resume` of a whole local, and the
argument of the `resume` has the shape `vk` (M9 step B.2). -/
def ResumeAt (tys : Tys) (bd : Body) (ia : CellAnn) (vk : VTy) : Prop :=
  ResumeIn tys bd ia vk bd.entry

/-- No block of body `bd` ends with a `Scope` terminator (M10 part 2). -/
def NoScopeTerm (bd : Body) : Prop :=
  ∀ (b : BlockId) (blk : Block) (sc : ScopeId) (d : Place) (n : BlockId) (u : Option BlockId),
    bd.blocks[b]? = some blk → blk.term.kind ≠ .Scope sc d n u

/-- No block of body `bd` ends with a `Spawn` terminator (stage U1): a task that spawns
needs a scope, and the unwinder of the first cut does not wait for the children of a
scope. No block ends with a `Fork` terminator (stage FK): a `fork` spawns tasks too. -/
def NoSpawnTerm (bd : Body) : Prop :=
  (∀ (b : BlockId) (blk : Block) (st : SpawnId) (sc t : Operand) (d : Option Place) (n : BlockId),
    bd.blocks[b]? = some blk → blk.term.kind ≠ .Spawn st sc t d n) ∧
  ∀ (b : BlockId) (blk : Block) (sites : Array SpawnId) (brs : Array Operand) (d : Place)
    (n : BlockId) (u : Option BlockId), bd.blocks[b]? = some blk → blk.term.kind ≠ .Fork sites brs d n u

/-- The function is the intrinsic `sim.run` (stage S): a function with no body that the
machine runs by its meaning. -/
def IsSimFn (d : FnDecl) : Prop :=
  d.body = none ∧ d.intrinsic = some .SimRun

/-- Local `l` of body `bd` is linear, of a type with an `on abort` function that the
unwinder can run, and with flat fields (U5f.4d). Its cell holds a linear value that the
unwinder aborts (`LinV`), a consumed one that it drops (`DeadV`), or no linear value. -/
def LinAbL (env : Env) (tys : Tys) (bd : Body) (l : LocalId) : Prop :=
  ∃ a ks, ownOf tys bd l = some (.lin a ks) ∧ tskOf tys bd l = false ∧ (VTy.strct a ks).flat ∧
    OnAbGood env a ks

/-- A body whose frames an unwinding drops (M9 step D part 3): its cleanup blocks are
light, and the cell value of each of its locals has no linear id outside its buffers
(`unwL`, stage U1), or the local is linear with an `on abort` function (`LinAbL`, U5f.4d),
or it is a task handle local (stage X3: the unwinder cancels the task).
It can make a scope and spawn a task (stage X5): the unwinder cancels the children of a
scope and waits for them. The rule for a program with a scope is `InnerOk`. -/
def Abortable (env : Env) (tys : Tys) (bd : Body) : Prop :=
  LightBody bd ∧ ∀ l, unwL tys bd l = true ∨
    upvarL bd l = false ∧ (LinAbL env tys bd l ∨ tskOf tys bd l = true)

/-- Body `b` is the body of a clause of handler `hd` (M9). -/
def ClauseOf (hd : HandlerDecl) (b : BodyId) : Prop := ∃ op, (op, b) ∈ hd.clauses.toList

/-- A terminator of the kind `k` in body `gb` (text `bd`) makes a frame of body `b` above the
frame of `gb` (stage X): a call of an item or of a function value, a native call that gets
the function value, a `handle`, a `resume` or a `Scope`. -/
def TermEdge (env : Env) (tys : Tys) (bd : Body) (gb : BodyId) (k : TermKind) (b : BodyId) :
    Prop :=
  (∃ fn ty args dest caps n u d, k = .Call (.Fn fn ty) args dest caps n u ∧
    env.prog.fns[fn]? = some d ∧ (d.body = some b ∨ (d.body = none ∧
      ∃ x src, .Move ⟨x, #[]⟩ ∈ args.toList ∧ src ∈ srcsOf tys bd x ∧ SrcBody env src b))) ∨
  (∃ x args dest caps n u src, k = .Call (.Value (.Copy ⟨x, #[]⟩)) args dest caps n u ∧
    src ∈ srcsOf tys bd x ∧ SrcBody env src b) ∨
  (∃ h hd dest n u, k = .Handle h dest n u ∧ env.prog.handlers[h]? = some hd ∧
    (hd.handled = b ∨ ClauseOf hd b)) ∨
  (∃ (kont : Place) (arg : Operand) (dest : Place) (n : BlockId) (u : Option BlockId)
      (h : HandlerId) (hd : HandlerDecl), k = .Resume kont arg dest n u ∧ env.prog.handlers[h]? = some hd ∧
    (hd.handled = b ∨ ClauseOf hd b) ∧ ClauseOf hd gb) ∨
  ∃ sc sd dest n u, k = .Scope sc dest n u ∧ env.prog.scopes[sc]? = some sd ∧ sd.body = b

/-- A terminator of the kind `k` in a body with text `bd` runs body `b` above a mark that an
interrupt can end, or in a new task (stage X): the body of a `Scope`, the body that a
`with_timeout` gets, or the body that a `spawn` or a branch of a `fork` (stage FK) starts. -/
def RootTerm (env : Env) (tys : Tys) (bd : Body) (k : TermKind) (b : BodyId) : Prop :=
  (∃ sc sd dest n u, k = .Scope sc dest n u ∧ env.prog.scopes[sc]? = some sd ∧ sd.body = b) ∨
  (∃ fn ty args dest caps n u d x src, k = .Call (.Fn fn ty) args dest caps n u ∧
    env.prog.fns[fn]? = some d ∧ d.body = none ∧ d.intrinsic = some .WithTimeout ∧
    .Move ⟨x, #[]⟩ ∈ args.toList ∧ src ∈ srcsOf tys bd x ∧ SrcBody env src b) ∨
  (∃ site y x dest n src, k = .Spawn site (.Copy ⟨y, #[]⟩) (.Move ⟨x, #[]⟩) dest n ∧
    src ∈ srcsOf tys bd x ∧ SrcBody env src b) ∨
  ∃ sites branches dest n u x src, k = .Fork sites branches dest n u ∧
    .Move ⟨x, #[]⟩ ∈ branches.toList ∧ src ∈ srcsOf tys bd x ∧ SrcBody env src b

/-- The bodies whose frames can have an interrupt from below (stage X): the bodies of
`RootTerm` and each body whose frame a frame of such a body can wait for (`TermEdge`). -/
inductive Inner (env : Env) (tys : Tys) (B : BodyId → Prop) : BodyId → Prop
  | root {b b' : BodyId} {bd : Body} {j : BlockId} {blk : Block} : B b →
      env.prog.bodies[b]? = some bd → bd.blocks[j]? = some blk →
      RootTerm env tys bd blk.term.kind b' → Inner env tys B b'
  | step {b b' : BodyId} {bd : Body} {j : BlockId} {blk : Block} : Inner env tys B b →
      env.prog.bodies[b]? = some bd → bd.blocks[j]? = some blk →
      TermEdge env tys bd b blk.term.kind b' → Inner env tys B b'

/-- The effect that `failWith` finds: the first effect whose identity is `Fail`. -/
def failEff (env : Env) : Option EffectId :=
  (List.range env.tys.effects.size).find? fun e =>
    (env.tys.effects[e]?.map (·.identity)) == some "Fail"

/-- No body of `B` ends a block with a `Scope` or a `Spawn` terminator (stage X). -/
def NoScopes (env : Env) (B : BodyId → Prop) : Prop :=
  ∀ b bd, B b → env.prog.bodies[b]? = some bd → NoScopeTerm bd ∧ NoSpawnTerm bd

/-- Frame `g` is at a block that ends with a `Scope` terminator (M10 part 2). -/
def AtScope (env : Env) (g : Frame) : Prop :=
  ∃ bd blk sc d n u, env.prog.bodies[g.body]? = some bd ∧ bd.blocks[g.block]? = some blk ∧
    blk.term.kind = .Scope sc d n u

/-- Frame `g` is at a block that ends with a `Fork` terminator (stage FK). -/
def AtForkT (env : Env) (g : Frame) : Prop :=
  ∃ bd blk sites branches d n u, env.prog.bodies[g.body]? = some bd ∧
    bd.blocks[g.block]? = some blk ∧ blk.term.kind = .Fork sites branches d n u

/-- The function `fn` is the intrinsic `with_timeout` (M10, U5): a function with no body
that the machine runs by its meaning. -/
def IsTimeoutFn (d : FnDecl) : Prop :=
  d.body = none ∧ d.intrinsic = some .WithTimeout

/-- The program has no `with_timeout` function, so no timeout mark is ever made
(stage N). -/
def NoTmFn (env : Env) : Prop :=
  ∀ (fn : FnId) (d : FnDecl), env.prog.fns[fn]? = some d → ¬ IsTimeoutFn d

/-- Frame `g` is at a block that ends with a call of `with_timeout` (M10, U5). -/
def AtTimeout (env : Env) (g : Frame) : Prop :=
  ∃ bd blk fn ty d args dest caps n u, env.prog.bodies[g.body]? = some bd ∧
    bd.blocks[g.block]? = some blk ∧ blk.term.kind = .Call (.Fn fn ty) args dest caps n u ∧
    env.prog.fns[fn]? = some d ∧ IsTimeoutFn d

/-- Frame `g` is at a block that ends with a call of `sim.run` (stage S). -/
def AtSim (env : Env) (g : Frame) : Prop :=
  ∃ bd blk fn ty d args dest caps n u, env.prog.bodies[g.body]? = some bd ∧
    bd.blocks[g.block]? = some blk ∧ blk.term.kind = .Call (.Fn fn ty) args dest caps n u ∧
    env.prog.fns[fn]? = some d ∧ IsSimFn d

/-- A block `b` of body `bd` that ends with a `perform` that the root handler takes, and
whose next block comes after `b` (U5g): the step does not end the quantum. -/
def RootFwd (env : Env) (bd : Body) (b : BlockId) (k : TermKind) : Prop :=
  RootT env bd k ∧ ∀ cap op args dest n u, k = .Perform cap op args dest n u → b < n

/-- No body of the program has a `Spawn` terminator (U5g.7 part 2): a run of the program
has one task. -/
def NoSpawnE (env : Env) : Prop :=
  ∀ (b : BodyId) (bd : Body), env.prog.bodies[b]? = some bd → NoSpawnTerm bd

/-- No body of the program has a `Spawn` or a `Scope` terminator (stage X5): the frames of a
fresh continuation in an unwinding hold no scope mark. -/
def NoKidsE (env : Env) : Prop :=
  NoSpawnE env ∧ ∀ (b : BodyId) (bd : Body), env.prog.bodies[b]? = some bd →
    NoScopeTerm bd ∧ ∀ l, upvarL bd l = false

/-- No body of the program has an upvar local (stage UL). A clause that sleeps needs it:
the frames that an interrupt of the sleep unwinds have no lent cell (P6 part 2). -/
def NoUpE (env : Env) : Prop :=
  ∀ (b : BodyId) (bd : Body), env.prog.bodies[b]? = some bd → ∀ l, upvarL bd l = false

/-- `NoKidsE` has the part `NoUpE`. -/
theorem NoKidsE.up {env : Env} (h : NoKidsE env) : NoUpE env := fun b bd hb => (h.2 b bd hb).2

theorem NoKidsE.noScopes {env : Env} {B : BodyId → Prop} (h : NoKidsE env) : NoScopes env B :=
  fun b bd _ hb => ⟨(h.2 b bd hb).1, h.1 b bd hb⟩

/-- No body of a program of `NoKidsE` has an upvar local (stage UL). -/
theorem NoKidsE.noUp {env : Env} (h : NoKidsE env) {b : BodyId} {bd : Body}
    (hb : env.prog.bodies[b]? = some bd) (l : LocalId) : upvarL bd l = false :=
  (h.2 b bd hb).2 l

/-- A frame of an unwinding in a program of `NoUpE` has no lent local (stage UL). -/
theorem FrameU.lent_nil {env : Env} {s : State} {f : Frame} (h : FrameU env s f)
    (hk : NoUpE env) : f.lent = [] := by
  obtain ⟨bd, hb, -⟩ := h.body
  cases e : f.lent with
  | nil => rfl
  | cons l ls =>
    have := h.lent bd hb l (by rw [e]; exact List.mem_cons_self ..)
    rw [hk _ _ hb l] at this; cases this

/-- The second form of a call of `sleep` in a clause (U5g.7 part 3): the call ends the
entry block `b` (block 0), whose statements are `Live` statements of locals that are not
the continuation local, its arguments are constants, and its pad starts with
`UnwindKont` of the continuation local. A timeout that fires while the clause sleeps runs
the pad, and the pad drops the fresh continuation. -/
def SleepPad (bd : Body) (b : BlockId) (blk : Block) (args : Array Operand) : Prop :=
  b = bd.entry ∧ bd.entry = 0 ∧
    (∀ (j : Nat) (hj : j < blk.stmts.size), ∃ l, blk.stmts[j].kind = .Live l ∧
      ∀ t, bd.kont ≠ some (l, t)) ∧
    (∀ o ∈ args.toList, ∃ c, o = .Const c) ∧
    ∃ (p : BlockId) (pblk : Block) (st : Stmt) (kl : LocalId) (t : Bool),
      blk.term.kind.unwindSucc = some p ∧ bd.blocks[p]? = some pblk ∧ pblk.stmts[0]? = some st ∧
      st.kind = .UnwindKont kl ∧ bd.kont = some (kl, t)

/-- Block `b` of clause body `bd` calls `sleep` and goes on at a block `nn` after it in
`P` (U5g.7 part 2). The block has no pad and each local of the body is a local that the
unwinder drops (`unwL`): a timeout that fires while the clause sleeps drops the clause
frame (`DropG`). Or the block has the pad of `SleepPad` (part 3). The program can spawn,
make scopes and have upvar locals (P6). -/
def SleepPre (env : Env) (tys : Tys) (bd : Body) (ia : CellAnn) (P : BlockId → Prop)
    (b : BlockId) (blk : Block) : Prop :=
  ∃ fn ty args dest caps nn u i0, blk.term.kind = .Call (.Fn fn ty) args dest caps (some nn) u ∧
    ((blk.term.kind.unwindSucc = none ∧ ∀ l, unwL tys bd l = true) ∨ SleepPad bd b blk args) ∧
    ia[b]? = some (some i0) ∧
    SleepCall env tys bd (i0.run (stmtsInit blk blk.stmts.size)) fn args dest (some nn) ∧
    b < nn ∧ P nn

theorem SleepPre.sleepT {env : Env} {tys : Tys} {bd : Body} {ia : CellAnn} {P : BlockId → Prop}
    {b : BlockId} {blk : Block} (h : SleepPre env tys bd ia P b blk) : SleepT env blk.term.kind := by
  obtain ⟨fn, ty, args, dest, caps, nn, u, i0, hk, -, -, ⟨d, _, _, _, -, hd, hdb, hi, hnm, -⟩, -⟩ := h
  exact ⟨fn, ty, args, dest, caps, some nn, u, d, hk, hd, hdb, hi, hnm⟩

/-- The program has a `multi` operation (stage MM). -/
def HasMulti (env : Env) : Prop :=
  ∃ (e : EffectId) (d : EffectDecl) (op : OpIdx) (od : OpDecl), env.tys.effects[e]? = some d ∧
    d.ops[op]? = some od ∧ od.multi = true

/-- The argument of each `resume` of body `b` has the kind `vk` (stage MM). -/
def ResumeAll (env : Env) (tys : Tys) (ia : CellAnn) (b : BodyId) (vk : VTy) : Prop :=
  ∀ (cbb : Body) (kb : BlockId) (blk : Block) (i0 : Cells) (kont : Place) (arg : Operand)
    (dest : Place) (n : BlockId) (u : Option BlockId), env.prog.bodies[b]? = some cbb →
    cbb.blocks[kb]? = some blk → ia[kb]? = some (some i0) →
    blk.term.kind = .Resume kont arg dest n u →
    opKindM tys cbb (i0.run (stmtsInit blk blk.stmts.size)) arg = some vk

/-- Body `b` is the clause body of operation `op` of a handler of effect `e` (stage MM). -/
def MultiClause (env : Env) (e : EffectId) (op : OpIdx) (b : BodyId) : Prop :=
  ∃ (hid : HandlerId) (hd : HandlerDecl), env.prog.handlers[hid]? = some hd ∧ hd.effect = e ∧
    (op, b) ∈ hd.clauses.toList

/-- The static facts of a `perform` of the `multi` operation `op` of effect `e` (stage MM,
MM-f): the frames that a handler of `e` takes are flat. Each handler with a clause body
of `op` of a handler of `e` (`MultiClause`) has a handled body of a flat set `S`, and its
clause bodies have no upvar local, so its mark has no binds. Each `resume` of a clause
body of `op` gives a value of the kind `vk` of the result of the `perform`. -/
def MultiOk (env : Env) (tys : Tys) (ann : BodyId → CellAnn × CellAnn) (e : EffectId)
    (op : OpIdx) (vk : VTy) : Prop :=
  ∃ S, FlatClosed env tys ann S ∧
    (∀ (hid : HandlerId) (hd : HandlerDecl), env.prog.handlers[hid]? = some hd →
      (∃ p ∈ hd.clauses.toList, p.1 = op ∧ MultiClause env e op p.2) → hd.handled ∈ S ∧
      ∀ p ∈ hd.clauses.toList, ∀ cbb, env.prog.bodies[p.2]? = some cbb → ∀ l, upOf cbb l = none) ∧
    ∀ b, MultiClause env e op b → ResumeAll env tys (ann b).2 b vk


/-- A block of a clause body before its `resume`, in a program with a `multi` operation
(stage MM): its statements are `Live` or `Dead` of locals that are not the continuation
local (`RegionStmt`), and it ends with the `resume` or with a call with constant arguments
whose result local is not the continuation local. So the cell of the continuation local
keeps its value until the `resume` (`KontCell`). -/
def KStrict (tys : Tys) (bd : Body) (blk : Block) : Prop :=
  (∀ (j : Nat) (hj : j < blk.stmts.size), RegionStmt tys bd blk.stmts[j].kind) ∧
    ((∃ ko arg dest n u, blk.term.kind = .Resume ko arg dest n u) ∨
      ∃ cal args dest caps n u, blk.term.kind = .Call cal args dest caps n u ∧
        (∀ o ∈ args.toList, ∃ c, o = .Const c) ∧ ∀ t, bd.kont ≠ some (dest.local, t))

/-- Body `bd` calls no `sleep` (stage N). -/
def NoSleepT (env : Env) (bd : Body) : Prop :=
  ∀ (b : BlockId) (blk : Block), bd.blocks[b]? = some blk → ¬ SleepT env blk.term.kind

/-- A terminator of the pre region of a `NestBody` body that is not a `resume`: a `Goto`,
a `Return`, or a `perform` of an effect that is not a standard effect. The arguments of
the `perform` do not move the continuation local, and its result does not go to the
continuation local (stage N). -/
def NestTerm (env : Env) (bd : Body) : TermKind → Prop
  | .Goto _ => True
  | .Return => True
  | .Perform cap _ args dest _ _ => ∃ e, capE env.tys bd cap = some e ∧ isStd env e = false ∧
    (∀ o ∈ args.toList, ∀ p, o = .Move p → ∀ kl t, bd.kont = some (kl, t) → p.local ≠ kl) ∧
    ∀ kl t, bd.kont = some (kl, t) → dest.local ≠ kl
  | _ => False

/-- A clause body that runs while a fresh record is nested (stage N): it has a `resume`
that is not in a cleanup block, and calls no `sleep`. Its pre region (`preRegion`) holds
its entry block, has only `RegionStmt` statements, and holds the next blocks of each of
its blocks that does not end with a `resume`. So the frame keeps its continuation local
until the `resume`. -/
def NestBody (env : Env) (tys : Tys) (bd : Body) : Prop :=
  (∃ (b : BlockId) (blk : Block) (ko : Place) (arg : Operand) (dest : Place) (n : BlockId)
      (u : Option BlockId), bd.blocks[b]? = some blk ∧ blk.cleanup = false ∧
    blk.term.kind = .Resume ko arg dest n u) ∧
  NoSleepT env bd ∧ bd.entry ∈ preRegion bd ∧
  ∀ (b : BlockId) (blk : Block), b ∈ preRegion bd → bd.blocks[b]? = some blk →
    (∀ (j : Nat) (hj : j < blk.stmts.size), RegionStmt tys bd blk.stmts[j].kind) ∧
    ((∀ ko arg dest n u, blk.term.kind ≠ .Resume ko arg dest n u) →
      (∀ m ∈ blk.term.kind.normalSuccs, m ∈ preRegion bd) ∧ NestTerm env bd blk.term.kind)

/-- The clause bodies of operation `op` of effect `e` can run while a fresh continuation
is in the frames of another one (stage N). The effect is not a standard effect and the
operation is not `multi`. Each clause body of `op` of a handler of `e` has a `resume`
that is not in a cleanup block (so it is not `RetT`), calls no `sleep`, and has only
`RegionStmt` statements in its resume region (so it keeps its continuation local). -/
def NestOp (env : Env) (tys : Tys) (e : EffectId) (op : OpIdx) : Prop :=
  isStd env e = false ∧
    (∃ d od, env.tys.effects[e]? = some d ∧ d.ops[op]? = some od ∧ od.multi = false) ∧
    ∀ (hid : HandlerId) (hd : HandlerDecl), env.prog.handlers[hid]? = some hd → hd.effect = e →
      ∀ p ∈ hd.clauses.toList, p.1 = op → ∃ cbb, env.prog.bodies[p.2]? = some cbb ∧
        NestBody env tys cbb

/-- Block `b` of a clause body `bd` ends with a `perform` of an operation of `NestOp`,
and goes on at a block `n` after it in `P` (stage N). The `perform` makes a fresh
continuation whose frames hold the clause frame and its fresh clause mark. The program
has no `multi` operation. -/
def NestFwd (env : Env) (tys : Tys) (bd : Body) (P : BlockId → Prop) (b : BlockId)
    (k : TermKind) : Prop :=
  ∃ cap op args dest n u, k = .Perform cap op args dest n u ∧ b < n ∧ P n ∧
    (∀ e, capE env.tys bd cap = some e → NestOp env tys e op) ∧ ¬ HasMulti env ∧ NoTmFn env

/-- A plain body (U5g.2): each terminator of a block that is not a cleanup block is a
`Goto` or a `Switch` to blocks after it, a `Return` or an `Unreachable`. A frame of a plain
body makes no frame and no record, and its jumps do not end the quantum. -/
def PlainB (env : Env) (b : BodyId) : Prop :=
  ∀ bd, env.prog.bodies[b]? = some bd → ∀ (j : Nat) (blk : Block), bd.blocks[j]? = some blk →
    blk.cleanup = false →
    (∃ n, blk.term.kind = .Goto n ∧ j < n) ∨
      (∃ o arms d, blk.term.kind = .Switch o arms d ∧ j < d ∧ ∀ q ∈ arms.toList, j < q.2) ∨
      blk.term.kind = .Return ∨ blk.term.kind = .Unreachable

/-- A call of a plain body (`PlainB`) before the `resume` of a clause body (U5g.2): the next
block comes after the block and is in `P`, the destination is no task handle, and the
program has no `multi` operation. -/
def CallFwd (env : Env) (tys : Tys) (bd : Body) (P : BlockId → Prop) (b : BlockId)
    (k : TermKind) : Prop :=
  ∃ fn ty args dest caps n u d cbi, k = .Call (.Fn fn ty) args dest caps (some n) u ∧
    env.prog.fns[fn]? = some d ∧ d.body = some cbi ∧ PlainB env cbi ∧ b < n ∧ P n ∧
    tskOf tys bd dest.local = false ∧ ¬ HasMulti env

/-- A call of an item with a body, with a next block (U5g.2). -/
def UserCallT (env : Env) (k : TermKind) : Prop :=
  ∃ fn ty args dest caps n u d cbi, k = .Call (.Fn fn ty) args dest caps (some n) u ∧
    env.prog.fns[fn]? = some d ∧ d.body = some cbi

theorem CallFwd.user {env : Env} {tys : Tys} {bd : Body} {P : BlockId → Prop} {b : BlockId}
    {k : TermKind} (h : CallFwd env tys bd P b k) : UserCallT env k := by
  obtain ⟨fn, ty, args, dest, caps, n, u, d, cbi, hk, hd, hdb, -⟩ := h
  exact ⟨fn, ty, args, dest, caps, n, u, d, cbi, hk, hd, hdb⟩

/-- The blocks `P` of a clause body `bd` before its `resume` (U5g.7): a block of `P` ends
with a `resume` of an argument of the shape `vk` (`ResumeIn`), or it is not a cleanup
block and it ends with a `Goto`, a `Switch` or a root `perform` (`RootFwd`) whose next
blocks come after it and are in `P`, with a call of `sleep` (`SleepPre`), with a
`perform` that an outer user handler takes (`NestFwd`, stage N), or with a call of a
plain body (`CallFwd`, U5g.2). A step on a
forward edge does not end the quantum, so the continuation stays fresh in the running
task. A `sleep` blocks the task with its continuation fresh. In a program with a `multi`
operation, each block of `P` is `KStrict` (stage MM). -/
def PreRes (env : Env) (tys : Tys) (bd : Body) (ia : CellAnn) (vk : VTy) (P : BlockId → Prop) :
    Prop :=
  (∀ b blk, P b → bd.blocks[b]? = some blk →
    ResumeIn tys bd ia vk b ∨
    (blk.cleanup = false ∧
      ((∃ n, blk.term.kind = .Goto n ∧ b < n ∧ P n) ∨
       (∃ on arms o, blk.term.kind = .Switch on arms o ∧ b < o ∧ P o ∧
          ∀ q ∈ arms.toList, b < q.2 ∧ P q.2) ∨
       (RootFwd env bd b blk.term.kind ∧
          ∀ cap op args dest n u, blk.term.kind = .Perform cap op args dest n u → P n) ∨
       SleepPre env tys bd ia P b blk ∨ NestFwd env tys bd P b blk.term.kind ∨
       CallFwd env tys bd P b blk.term.kind))) ∧
    (HasMulti env → ∀ b blk, P b → bd.blocks[b]? = some blk → KStrict tys bd blk)

/-- A clause body `bd` resumes its continuation after some blocks with forward edges
(U5g.7): its entry block is in a set `P` of `PreRes`. -/
def ResumeR (env : Env) (tys : Tys) (bd : Body) (ia : CellAnn) (vk : VTy) : Prop :=
  ∃ P : BlockId → Prop, P bd.entry ∧ PreRes env tys bd ia vk P

/-- A clause body that resumes at the end of its entry block resumes after some blocks
(`ResumeR`), if its entry block is `KStrict` in a program with a `multi` operation. -/
theorem ResumeAt.r {env : Env} {tys : Tys} {bd : Body} {ia : CellAnn} {vk : VTy}
    (h : ResumeAt tys bd ia vk)
    (hS : HasMulti env → ∀ blk, bd.blocks[bd.entry]? = some blk → KStrict tys bd blk) :
    ResumeR env tys bd ia vk :=
  ⟨(· = bd.entry), rfl, fun b _ hb _ => by subst hb; exact .inl h,
    fun hm b blk hb hblk => by subst hb; exact hS hm blk hblk⟩

/-- Each block of body `bd` that is not a cleanup block ends with `Return` or with a
`perform` that the root handler takes (`RootFwd`, U5g). An entry block with no statement
has no unwind successor: a frame at its start unwinds with no pad (`DropG`). -/
def RetT (env : Env) (bd : Body) : Prop :=
  (∀ b blk, bd.blocks[b]? = some blk → blk.cleanup = false →
    blk.term.kind = .Return ∨ RootFwd env bd b blk.term.kind) ∧
  ∀ blk, bd.blocks[bd.entry]? = some blk → blk.stmts.size = 0 → blk.term.kind.unwindSucc = none

/-- `RetT` with calls of `sleep` (U5g.3 part B1): each block of body `bd` that is not a
cleanup block ends with `Return`, with a `perform` that the root handler takes, or, in a
program with no `multi` operation, with a call of `sleep` whose next block comes after the
block (`SleepPre`). The entry condition is the condition of `RetT`. -/
def RetTS (env : Env) (tys : Tys) (bd : Body) (ia : CellAnn) : Prop :=
  (∀ b blk, bd.blocks[b]? = some blk → blk.cleanup = false →
    blk.term.kind = .Return ∨ RootFwd env bd b blk.term.kind ∨
      (¬ HasMulti env ∧ SleepPre env tys bd ia (fun _ => True) b blk)) ∧
  ∀ blk, bd.blocks[bd.entry]? = some blk → blk.stmts.size = 0 → blk.term.kind.unwindSucc = none

theorem RetT.toS {env : Env} {tys : Tys} {bd : Body} {ia : CellAnn} (h : RetT env bd) :
    RetTS env tys bd ia :=
  ⟨fun b blk hb hc => (h.1 b blk hb hc).imp_right .inl, h.2⟩

/-- In a program with a `multi` operation, `RetTS` is `RetT`. -/
theorem RetTS.retT {env : Env} {tys : Tys} {bd : Body} {ia : CellAnn} (h : RetTS env tys bd ia)
    (hm : HasMulti env) : RetT env bd :=
  ⟨fun b blk hb hc => (h.1 b blk hb hc).imp_right fun e => e.resolve_right fun e' => e'.1 hm,
    h.2⟩

/-- A block of `RetTS` that is not a call of `sleep` is a block of `RetT`. -/
theorem RetTS.not_sleep {env : Env} {tys : Tys} {bd : Body} {ia : CellAnn}
    (h : RetTS env tys bd ia) {b : BlockId} {blk : Block} (hb : bd.blocks[b]? = some blk)
    (hc : blk.cleanup = false) (hns : ¬ SleepT env blk.term.kind) :
    blk.term.kind = .Return ∨ RootFwd env bd b blk.term.kind :=
  (h.1 b blk hb hc).imp_right fun e => e.resolve_right fun e' => hns e'.2.sleepT

/-- A block of `RetTS` that ends with no call is a block of `RetT`. -/
theorem RetTS.not_call {env : Env} {tys : Tys} {bd : Body} {ia : CellAnn}
    (h : RetTS env tys bd ia) {b : BlockId} {blk : Block} (hb : bd.blocks[b]? = some blk)
    (hc : blk.cleanup = false)
    (hnc : ∀ cal args dest caps n u, blk.term.kind ≠ .Call cal args dest caps n u) :
    blk.term.kind = .Return ∨ RootFwd env bd b blk.term.kind :=
  h.not_sleep hb hc fun ⟨_, _, _, _, _, _, _, _, hk, _⟩ => hnc _ _ _ _ _ _ hk

/-- The operation `fail` of effect `e`, as `failWith` finds it. -/
def failOp (env : Env) (e : EffectId) : OpIdx :=
  ((env.tys.effects[e]?.bind fun d => d.ops.toList.findIdx? (·.name == "fail"))).getD 0

/-- The effect that `failWith` finds is the standard `Fail`, and each handler of it in the
program can take the `fail` of a timeout or of a failed scope: the operation `fail` is not
`multi`, and each clause of it is a clause body of `B` with one parameter of a text that
returns with its continuation fresh (`RetT`, stage X4). -/
def FailH (env : Env) (tys : Tys) (B : BodyId → Prop) : Prop :=
  (∀ e, failEff env = some e → ∃ d, env.tys.effects[e]? = some d ∧ isStd env e = true ∧
    d.name = "Fail") ∧
  ∀ e, failEff env = some e → ∀ (hid : HandlerId) (hd : HandlerDecl),
    env.prog.handlers[hid]? = some hd → hd.effect = e → ∃ d od, env.tys.effects[e]? = some d ∧
    d.ops[failOp env e]? = some od ∧ od.multi = false ∧
    ∀ p ∈ hd.clauses.toList, p.1 = failOp env e →
      ∃ cbb kl, B p.2 ∧ ClauseOk env tys p.2 cbb kl ∧
        (parsOf cbb).map (kindOf tys cbb) = [some VTy.str] ∧ (∀ l, upOf cbb l = none) ∧
        RetT env cbb ∧ plainL tys cbb cbb.ret = true

/-- The rule of stage X for the programs with a scope: no clause body of a handler of
`Fail` is of `Inner`. Then such a clause runs only where no mark below it can end and
where the task is not a child, so no interrupt can come while its continuation is
fresh. The handlers of `Fail` can take the `fail` of a failed scope (`FailH`, stage X4). -/
def InnerOk (env : Env) (tys : Tys) (B : BodyId → Prop) : Prop :=
  NoScopes env B ∨ ((∀ (hid : HandlerId) (hd : HandlerDecl) (e : EffectId) (b : BodyId),
    env.prog.handlers[hid]? = some hd → failEff env = some e → hd.effect = e → ClauseOf hd b →
    ¬ Inner env tys B b) ∧ FailH env tys B)

/-- Each body of `B` is `Abortable` (M10 part 3), and the program has the rule `InnerOk`
(stage X). A `Fail` that no handler takes needs it (`FailOk`). -/
def AllAbort (env : Env) (tys : Tys) (B : BodyId → Prop) : Prop :=
  (∀ b bd, B b → env.prog.bodies[b]? = some bd → Abortable env tys bd) ∧ InnerOk env tys B

/-- A scope is of the invariant (M10 part 3): each child is a task with a larger id than
the owner of the scope, and only a program with a `spawn` whose bodies can abort has a scope
with a failure (stage X4). -/
def ScopeOk (env : Env) (tys : Tys) (B : BodyId → Prop) (sc : Weft.Sem.ScopeRec) : Prop :=
  (sc.failure ≠ none → AllAbort env tys B ∧ ¬ NoScopes env B ∧ ¬ NoSpawnE env) ∧
    ∀ c ∈ sc.children, sc.owner < c

/-- Each scope is of the invariant (`ScopeOk`). -/
def ScopesOk (env : Env) (tys : Tys) (B : BodyId → Prop) (s : State) : Prop :=
  ∀ (x : Nat) (sc : Weft.Sem.ScopeRec), s.scopes[x]? = some sc → ScopeOk env tys B sc

theorem ScopesOk.congr {env : Env} {tys : Tys} {B : BodyId → Prop} {s s' : State}
    (h : ScopesOk env tys B s) (hsc : s'.scopes = s.scopes) : ScopesOk env tys B s' :=
  fun x sc e => h x sc (hsc ▸ e)

/-- New clean scopes, and the marks of the propagated scopes, keep `ScopesOk`. -/
theorem ScopesUp.ok {env : Env} {tys : Tys} {B : BodyId → Prop} {s s' : State}
    (h : ScopesUp s.cur s.scopes s'.scopes) (hso : ScopesOk env tys B s) : ScopesOk env tys B s' := by
  intro x sc e
  rcases h.2 x sc e with ⟨sc0, p, e0, rfl, -⟩ | ⟨-, ⟨hf, hc⟩, -⟩
  · exact hso x sc0 e0
  · exact ⟨fun h => absurd hf h, fun c hm => by rw [hc] at hm; cases hm⟩

/-- Each block of body `bd` ends with `Return` or a `perform` of the root handler, each
body of `B` is `Abortable`, and the return local of `bd` is plain (M9 step D part 4, U5g):
a clause body of this form returns while its continuation is fresh, so the parked frames
of the continuation unwind. -/
def RetAbort (env : Env) (tys : Tys) (B : BodyId → Prop) (ia : CellAnn) (bd : Body) : Prop :=
  RetTS env tys bd ia ∧ AllAbort env tys B ∧
    plainL tys bd bd.ret = true

/-- A clause of `RetAbort` with no annotation of init cells has no call of `sleep`, so it is
a clause of `RetAbort` for each annotation (U5g.3 part B1). -/
theorem RetAbort.anyIa {env : Env} {tys : Tys} {B : BodyId → Prop} {bd : Body}
    (h : RetAbort env tys B #[] bd) (ia : CellAnn) : RetAbort env tys B ia bd := by
  refine ⟨⟨fun b blk hb hc => ?_, h.1.2⟩, h.2⟩
  rcases h.1.1 b blk hb hc with e | e | ⟨-, ⟨_, _, _, _, _, _, _, _, -, -, e, -⟩⟩
  · exact .inl e
  · exact .inr (.inl e)
  · simp at e

/-- A `perform` of the standard effect `Fail` (M9 step D part 3): no handler of the
program takes the effect, so the root handler aborts the task. The text of the argument
reads only data, and each body of `B` is `Abortable`, so the unwinding of the task has
the invariant `UnwInvA`. -/
def FailOk (env : Env) (tys : Tys) (B : BodyId → Prop) (e : EffectId) (d : EffectDecl)
    (ks : List VTy) : Prop :=
  isStd env e = true ∧ d.name = "Fail" ∧
    (∀ (hid : HandlerId) (hd : HandlerDecl), env.prog.handlers[hid]? = some hd → hd.effect ≠ e) ∧
    adtsInL tys ks = true ∧ AllAbort env tys B

/-- A `perform` of the standard effect `Fail` in a program with handlers of `Fail`
(stage U3): a handler that the search finds takes it as an operation of a user effect, and
with no handler on the stack the root handler aborts the task, as for `FailOk`. -/
def FailRoot (env : Env) (tys : Tys) (B : BodyId → Prop) (e : EffectId) (d : EffectDecl)
    (ks : List VTy) : Prop :=
  isStd env e = true ∧ d.name = "Fail" ∧ adtsInL tys ks = true ∧ AllAbort env tys B

/-- The handlers of `Fail` can take the `fail` of a timeout (U5e): the operation `fail`
is not `multi`, and each clause of it in a handler of the program is a clause body of `B`
with one parameter of a text that can not `resume` (`RetAbort`), and it has no upvar local
(a first cut of step H2: the timeout proofs of such a clause need a frame with new cells
only). -/
def TmH (env : Env) (tys : Tys) (B : BodyId → Prop) : Prop :=
  ∀ e, failEff env = some e → ∀ (hid : HandlerId) (hd : HandlerDecl),
    env.prog.handlers[hid]? = some hd → hd.effect = e → ∃ d od, env.tys.effects[e]? = some d ∧
    d.ops[failOp env e]? = some od ∧ od.multi = false ∧
    ∀ p ∈ hd.clauses.toList, p.1 = failOp env e →
      ∃ cbb kl, B p.2 ∧ ClauseOk env tys p.2 cbb kl ∧
        (parsOf cbb).map (kindOf tys cbb) = [some VTy.str] ∧ (∀ l, upOf cbb l = none) ∧
        RetAbort env tys B #[] cbb

/-- A `with_timeout` of the fragment (U5): each body of `B` can abort, the `fail` of a
timeout is the `fail` of the standard `Fail`, and a handler of the program can take it
only as `TmH` allows (U5e). -/
def TmOk (env : Env) (tys : Tys) (B : BodyId → Prop) : Prop :=
  AllAbort env tys B ∧ (∀ e, failEff env = some e → ∃ d, env.tys.effects[e]? = some d ∧
    isStd env e = true ∧ d.name = "Fail") ∧ TmH env tys B

theorem TmOk.tmH {env : Env} {tys : Tys} {B : BodyId → Prop} (h : TmOk env tys B) :
    TmH env tys B := h.2.2

/-- In a program with a scope whose bodies can abort, the handlers of `Fail` can take the
`fail` of a failed scope (stage X4). -/
theorem AllAbort.tmOk {env : Env} {tys : Tys} {B : BodyId → Prop} (h : AllAbort env tys B)
    (hn : ¬ NoScopes env B) : TmOk env tys B := by
  obtain ⟨-, hs, hh⟩ := h.2.resolve_left hn
  refine ⟨h, hs, fun e he hid hd hhd hde => ?_⟩
  obtain ⟨d, od, h1, h2, h3, h4⟩ := hh e he hid hd hhd hde
  refine ⟨d, od, h1, h2, h3, fun p hp hpe => ?_⟩
  obtain ⟨cbb, kl, h5, h6, h7, hup, h8, h9⟩ := h4 p hp hpe
  exact ⟨cbb, kl, h5, h6, h7, hup, h8.toS, h, h9⟩

/-- Frame `g` is at a block that ends with a call of `with_timeout` or with a `Scope`
terminator (stage X4): the end of an unwinding of the frames above it can run `fail` with
the handlers of `g`. -/
def AtMark (env : Env) (g : Frame) : Prop := AtTimeout env g ∨ AtScope env g ∨ AtForkT env g

/-- A call of `with_timeout` (U5d) in init state `i`: the deadline is a `Duration` or an
integer, the body is a closure local with no parameter that it moves, and each closure
that the local can hold has a body of `B` whose result fits the destination. A timeout
fails with the standard `Fail`, so each body must be able to abort (`TmOk`). -/
def TimeoutCall (env : Env) (tys : Tys) (B : BodyId → Prop) (bd : Body) (i : Cells) (fn : FnId)
    (args : Array Operand) (dest : Place) (n : Option BlockId) : Prop :=
  ∃ d dv x l nn k, args = #[dv, .Move ⟨x, #[]⟩] ∧ dest = ⟨l, #[]⟩ ∧ n = some nn ∧
    env.prog.fns[fn]? = some d ∧ d.body = none ∧ d.intrinsic = some .WithTimeout ∧
    opKindM tys bd i dv = some k ∧ (k = .dur ∨ k = .int) ∧
    (i.run dv.initOps).has x = true ∧ x ∉ fnProt tys bd (i.run dv.initOps) x ∧
    fnOf tys bd x = true ∧ freeOf (targets tys bd) (i.run dv.initOps) x = true ∧
    upvarL bd x = false ∧ (∀ z ∈ (targets tys bd).getD x [], (i.run dv.initOps).has z = true) ∧
    (∀ y : LocalId, keptL bd y = true → (vrefOf tys bd y).isSome = true →
      y < (i.run dv.initOps).size → ∀ z ∈ (targets tys bd).getD y [], (i.run dv.initOps).has z = true) ∧
    noVecSrcs tys ((fnSrcs tys bd).getD x []) = true ∧
    (∀ src ∈ (fnSrcs tys bd).getD x [], ∃ c cd cb, src = .clo c ∧
      env.prog.closures[c]? = some cd ∧ B cd.body ∧ EntryOk env cd.body cb ∧ parsOf cb = [] ∧
      RetOk tys cb bd l ∧ cb.kind = .Closure c) ∧
    TmOk env tys B

/-- A call of `sim.run` (stage S) in init state `i`: the seed and the number of workers
are integers, the body is a closure local with no parameter that it moves, and each
closure that the local can hold has a body of `B` whose result fits the destination. -/
def SimCall (env : Env) (tys : Tys) (B : BodyId → Prop) (bd : Body) (i : Cells) (fn : FnId)
    (args : Array Operand) (dest : Place) (n : Option BlockId) : Prop :=
  ∃ d sv wv x l nn, args = #[sv, wv, .Move ⟨x, #[]⟩] ∧ dest = ⟨l, #[]⟩ ∧ n = some nn ∧
    env.prog.fns[fn]? = some d ∧ d.body = none ∧ d.intrinsic = some .SimRun ∧
    opKindM tys bd i sv = some .int ∧ opKindM tys bd (i.run sv.initOps) wv = some .int ∧
    ((i.run sv.initOps).run wv.initOps).has x = true ∧
    x ∉ fnProt tys bd ((i.run sv.initOps).run wv.initOps) x ∧
    fnOf tys bd x = true ∧ freeOf (targets tys bd) ((i.run sv.initOps).run wv.initOps) x = true ∧
    upvarL bd x = false ∧
    (∀ z ∈ (targets tys bd).getD x [], ((i.run sv.initOps).run wv.initOps).has z = true) ∧
    (∀ y : LocalId, keptL bd y = true → (vrefOf tys bd y).isSome = true →
      y < ((i.run sv.initOps).run wv.initOps).size → ∀ z ∈ (targets tys bd).getD y [],
        ((i.run sv.initOps).run wv.initOps).has z = true) ∧
    noVecSrcs tys ((fnSrcs tys bd).getD x []) = true ∧
    (∀ src ∈ (fnSrcs tys bd).getD x [], ∃ c cd cb, src = .clo c ∧
      env.prog.closures[c]? = some cd ∧ B cd.body ∧ EntryOk env cd.body cb ∧ parsOf cb = [] ∧
      RetOk tys cb bd l ∧ cb.kind = .Closure c)

/-- A call of the native function `sim.clock.advance` (stage V): one constant argument of
kind `Duration`, and a whole local as the destination. The call moves the clock of the
simulation, so it can wake other tasks: the scheduler runs this step (`Advance.lean`),
not `stack_step`. -/
def AdvanceCall (env : Env) (fn : FnId) (args : Array Operand) (dest : Place)
    (n : Option BlockId) : Prop :=
  ∃ d nn ms, n = some nn ∧ dest.proj = #[] ∧ env.prog.fns[fn]? = some d ∧
    d.body = none ∧ d.intrinsic = none ∧ env.externs.find? (·.f == fn) = none ∧
    d.name = "advance" ∧ args = #[.Const (.Duration ms)]

/-- The value that a root handler gives back for an operation of `Log` or of `Clock.now`
(M9): a unit or a `Duration`. -/
def RootKind (d : EffectDecl) (op : OpIdx) (k : VTy) : Prop :=
  (d.name = "Log" ∧ k = .unit) ∨ (d.name = "Clock" ∧ (d.ops[op]?.map (·.name)) = some "now" ∧ k = .dur)

/-- A `perform` that the root handler takes (M9): an operation of the standard effect
`Log`, or `Clock.now`, that no handler of the program takes. The result goes to a whole
local of the kind of the value of the root handler. -/
def RootOk (env : Env) (tys : Tys) (bd : Body) (e : EffectId) (d : EffectDecl) (op : OpIdx)
    (dest : Place) : Prop :=
  isStd env e = true ∧
    (∀ (hid : HandlerId) (hd : HandlerDecl), env.prog.handlers[hid]? = some hd → hd.effect ≠ e) ∧
    ∃ l k, dest = ⟨l, #[]⟩ ∧ kindOf tys bd l = some k ∧ RootKind d op k

/-- `k` is the shape of the result of a task handle local of a body of `B`. -/
def HShape (env : Env) (tys : Tys) (B : BodyId → Prop) (k : VTy) : Prop :=
  ∃ (b : BodyId) (bd : Body) (l : LocalId), B b ∧ env.prog.bodies[b]? = some bd ∧
    tskShape tys bd l = some k

/-- The result local of body `cb` is a data local (step 3f), so the unwinder of the parent
finds no linear value in the result (stage X). Each task has the shape of its result in
its record (stage SR, `Task.shape`), so a handle of a local of shape `tsk k` takes a result
of shape `k`; the first cut asked one shape for all task handles of `B`. -/
def RetAll (_env : Env) (tys : Tys) (_B : BodyId → Prop) (cb : Body) : Prop :=
  ∃ k, kindOf tys cb cb.ret = some k

/-- The program of the fragment: the bodies `B`, each with a cell annotation and an
init annotation (`ann`). Each body of `B` is of the fragment, and each call in it
calls a body of `B` with arguments of the kinds of the parameters. -/
structure ProgFrag (env : Env) (tys : Tys) (B : BodyId → Prop)
    (ann : BodyId → CellAnn × CellAnn) : Prop where
  body : ∀ b, B b → ∃ bd, env.prog.bodies[b]? = some bd ∧ Frag tys bd (ann b).1 (ann b).2 ∧
    NoRegion env b
  call : ∀ b bd, B b → env.prog.bodies[b]? = some bd →
    ∀ (k : BlockId) (blk : Block) (c0 i0 : Cells), bd.blocks[k]? = some blk →
    (ann b).1[k]? = some (some c0) → (ann b).2[k]? = some (some i0) →
    ∀ fn ty args dest caps n u, blk.term.kind = .Call (.Fn fn ty) args dest caps n u →
    (∃ d cb_id cb nn, n = some nn ∧ dest.proj = #[] ∧ env.prog.fns[fn]? = some d ∧
      d.body = some cb_id ∧ B cb_id ∧ EntryOk env cb_id cb ∧
      (ArgsTyped tys bd cb [] (i0.run (stmtsInit blk blk.stmts.size)) args.toList
        (parsOf cb) ∨ (k = bd.entry ∧
          EntryArgs tys bd cb (i0.run (stmtsInit blk blk.stmts.size)) args.toList (parsOf cb))) ∧
      RetOk tys cb bd dest.local ∧ envSizeB tys cb = 0) ∨
    NativeCall env tys bd (i0.run (stmtsInit blk blk.stmts.size)) fn args dest n ∨
    TimeoutCall env tys B bd (i0.run (stmtsInit blk blk.stmts.size)) fn args dest n ∨
    SimCall env tys B bd (i0.run (stmtsInit blk blk.stmts.size)) fn args dest n ∨
    (AdvanceCall env fn args dest n ∧ kindOf tys bd dest.local = some .unit)
  /-- The entry block of a body with a `Vec` field has no statement and calls an item
  with a body (M7 part 5): the call moves the `Vec` out of the environment. -/
  vecEntry : ∀ b bd, B b → env.prog.bodies[b]? = some bd → ∀ (j : Nat) (e : VTy),
    envFieldB tys bd j = some (.vec e) →
    ∃ blk, bd.blocks[bd.entry]? = some blk ∧ blk.stmts.size = 0 ∧
      ∃ fn ty args dest caps n u d cb, blk.term.kind = .Call (.Fn fn ty) args dest caps n u ∧
        env.prog.fns[fn]? = some d ∧ d.body = some cb
  /-- Each call of the value of a function local calls items of bodies of `B`, with
  arguments of the kinds of their parameters (M7 part 1). -/
  callv : ∀ b bd, B b → env.prog.bodies[b]? = some bd →
    ∀ (k : BlockId) (blk : Block) (c0 i0 : Cells), bd.blocks[k]? = some blk →
    (ann b).1[k]? = some (some c0) → (ann b).2[k]? = some (some i0) →
    ∀ x args dest caps n u, blk.term.kind = .Call (.Value (.Copy ⟨x, #[]⟩)) args dest caps n u →
    ∃ nn, n = some nn ∧ dest.proj = #[] ∧ fnOf tys bd x = true ∧
      (i0.run (stmtsInit blk blk.stmts.size)).has x = true ∧
      (∀ y ∈ args.toList.flatMap Operand.moved, keptL bd y = false) ∧
      (∀ src ∈ srcsOf tys bd x, ∃ cb_id cb, SrcBody env src cb_id ∧ B cb_id ∧ EntryOk env cb_id cb ∧
        ArgsTyped tys bd cb [] (i0.run (stmtsInit blk blk.stmts.size)) args.toList
          (parsOf cb) ∧ RetOk tys cb bd dest.local ∧ CalleeEnv tys src cb) ∧
      -- Each target of a kept receiver has a value after the arguments (M7 part 3).
      (∀ y, keptL bd y = true → (vrefOf tys bd y).isSome = true →
        y < (i0.run (stmtsInit blk blk.stmts.size)).size → ∀ t ∈ (targets tys bd).getD y [],
        ((i0.run (stmtsInit blk blk.stmts.size)).run (args.toList.flatMap Operand.initOps)).has t = true) ∧
      -- Each target of the callee local has a value after the arguments (the targets of
      -- its `ByRef` capture cells, M7 part 3).
      ∀ t ∈ (targets tys bd).getD x [],
        ((i0.run (stmtsInit blk blk.stmts.size)).run (args.toList.flatMap Operand.initOps)).has t = true
  /-- Each `handle` of a body of `B` (M9) has a handler whose handled body is a body of
  `B` of `HandledOk`, whose result fits the destination, whose upvar locals have good
  sources at the `handle` (`UpSite`), and so have the upvar locals of its clause bodies. -/
  handle : ∀ b bd, B b → env.prog.bodies[b]? = some bd →
    ∀ (k : BlockId) (blk : Block) (c0 i0 : Cells), bd.blocks[k]? = some blk →
    (ann b).1[k]? = some (some c0) → (ann b).2[k]? = some (some i0) →
    ∀ h dest n u, blk.term.kind = .Handle h dest n u →
    ∃ hd cb capL, env.prog.handlers[h]? = some hd ∧ dest.proj = #[] ∧ B hd.handled ∧
      HandledOk env tys hd cb capL ∧ RetOk tys cb bd dest.local ∧
      UpSite tys bd cb (i0.run (stmtsInit blk blk.stmts.size)) ∧
      (∀ p ∈ hd.clauses.toList, ∃ cbb, env.prog.bodies[p.2]? = some cbb ∧
        UpSite tys bd cbb (i0.run (stmtsInit blk blk.stmts.size))) ∧
      -- Each `resume` of a clause body gives its result to a whole local that fits the
      -- result of the handled body (M9 step B.2).
      (∀ p ∈ hd.clauses.toList, ∀ cbb, env.prog.bodies[p.2]? = some cbb →
        ∀ (k : BlockId) (blk : Block), cbb.blocks[k]? = some blk →
        ∀ kont arg dest n u, blk.term.kind = .Resume kont arg dest n u →
        dest.proj = #[] ∧ RetOk tys cb cbb dest.local ∧
        ∀ q ∈ hd.clauses.toList, ∀ cq, env.prog.bodies[q.2]? = some cq →
          RetOk tys cq cbb dest.local) ∧
      -- The result of each clause body fits the destination of the `handle`.
      ∀ q ∈ hd.clauses.toList, ∀ cq, env.prog.bodies[q.2]? = some cq →
        RetOk tys cq bd dest.local
  /-- Each `perform` of a body of `B` (M9 step B.2) is through an effect row or a whole
  capability local with a value, and its arguments have shapes. It is a `perform` of a
  `once` operation of an effect that is not a standard effect or of `Fail` (`FailRoot`,
  stage U3), a `perform` of `Fail` in a program with no handler of `Fail` (`FailOk`, M9
  step D part 3), or a `perform` that the root handler takes (`RootOk`).
  For an effect that is not a standard effect, the result goes to a whole local of a
  shape `vk`. A standard effect can have handlers too, if the root handler gives a value
  of the shape `vk` (`RootKind`) when no handler on the stack takes the operation. A
  `perform` of a `multi` operation of an effect that is not a standard effect has
  `MultiOk` (stage MM). Each clause of a handler of the effect for the operation has a body of `B`
  of `ClauseOk` with parameters of the shapes of the arguments, whose entry block ends
  with a `resume` of an argument of the shape `vk` (`ResumeAt`), or after some blocks with
  forward edges (`ResumeR`). -/
  perform : ∀ b bd, B b → env.prog.bodies[b]? = some bd →
    ∀ (k : BlockId) (blk : Block) (c0 i0 : Cells), bd.blocks[k]? = some blk →
    (ann b).1[k]? = some (some c0) → (ann b).2[k]? = some (some i0) →
    ∀ cap op args dest n u, blk.term.kind = .Perform cap op args dest n u →
    ∃ e ks d, CapAt tys bd (i0.run (stmtsInit blk blk.stmts.size)) cap e ∧
      opsKindM tys bd ((i0.run (stmtsInit blk blk.stmts.size)).run (capOps cap)) args.toList =
        some ks ∧ env.tys.effects[e]? = some d ∧
      ((∃ l vk od, dest = ⟨l, #[]⟩ ∧ kindOf tys bd l = some vk ∧ d.ops[op]? = some od ∧
        ((od.multi = false ∧
          (isStd env e = false ∨ FailRoot env tys B e d ks ∨
            (isStd env e = true ∧ RootKind d op vk))) ∨
          (od.multi = true ∧ isStd env e = false ∧ MultiOk env tys ann e op vk)) ∧
        ∀ (hid : HandlerId) (hd : HandlerDecl), env.prog.handlers[hid]? = some hd →
          hd.effect = e → ∀ p ∈ hd.clauses.toList, p.1 = op →
          ∃ cbb kl, B p.2 ∧ ClauseOk env tys p.2 cbb kl ∧
            (parsOf cbb).map (kindOf tys cbb) = ks.map some ∧
            (ResumeR env tys cbb (ann p.2).2 vk ∨ RetAbort env tys B (ann p.2).2 cbb)) ∨
        FailOk env tys B e d ks ∨ RootOk env tys bd e d op dest)
  /-- Each `Scope` of a body of `B` (M10 part 3) has a scope body of `B` of `ScopeBodyOk`,
  whose result fits the destination. -/
  scope : ∀ b bd, B b → env.prog.bodies[b]? = some bd →
    ∀ (k : BlockId) (blk : Block) (c0 i0 : Cells), bd.blocks[k]? = some blk →
    (ann b).1[k]? = some (some c0) → (ann b).2[k]? = some (some i0) →
    ∀ sc dest n u, blk.term.kind = .Scope sc dest n u →
    ∃ sd cb scL, env.prog.scopes[sc]? = some sd ∧ dest.proj = #[] ∧ B sd.body ∧
      ScopeBodyOk env tys sd cb scL ∧ RetOk tys cb bd dest.local ∧
      UpSite tys bd cb (i0.run (stmtsInit blk blk.stmts.size))
  /-- Each `spawn` of a body of `B` (M10 part 3) moves a function local whose sources are
  closures with no parameter, whose bodies are of `B`. Each capture of the closure is a
  copy of a capability (stage SK). No reference holds the function local. -/
  spawn : ∀ b bd, B b → env.prog.bodies[b]? = some bd →
    ∀ (k : BlockId) (blk : Block) (c0 i0 : Cells), bd.blocks[k]? = some blk →
    (ann b).1[k]? = some (some c0) → (ann b).2[k]? = some (some i0) →
    ∀ site y x dest n, blk.term.kind = .Spawn site (.Copy ⟨y, #[]⟩) (.Move ⟨x, #[]⟩) dest n →
    (∀ src ∈ srcsOf tys bd x, ∃ c cb_id cb, src = .clo c ∧ SrcBody env src cb_id ∧ B cb_id ∧
      EntryOk env cb_id cb ∧ parsOf cb = [] ∧ cb.kind = .Closure c ∧ capEnv tys c = true ∧
      vecEnv tys c = false ∧ RetAll env tys B cb ∧
      ∀ l, dest = some ⟨l, #[]⟩ → tskShape tys bd l = kindOf tys cb cb.ret) ∧
    freeOf (targets tys bd) (i0.run (stmtsInit blk blk.stmts.size)) x = true ∧ upvarL bd x = false
  /-- Each `Fork` of a body of `B` (stage FK) has no fan. Its destination is a whole local of
  a tuple shape with one part for each branch. Each branch moves a function local whose
  sources are closures as for a `spawn`, and the result of the closure body has the shape
  of its part of the tuple. -/
  fork : ∀ b bd, B b → env.prog.bodies[b]? = some bd →
    ∀ (k : BlockId) (blk : Block) (c0 i0 : Cells), bd.blocks[k]? = some blk →
    (ann b).1[k]? = some (some c0) → (ann b).2[k]? = some (some i0) →
    ∀ sites branches dest n u, blk.term.kind = .Fork sites branches dest n u →
    (sites.back?.bind fun i => env.prog.spawns[i]?).bind (·.fan) = none ∧
    ∃ ks : List VTy, kindOf tys bd dest.local = some (.tuple ks) ∧ ks.length = branches.size ∧
      (∀ k ∈ ks, k = .unit) ∧
      ∀ (j : Nat) (o : Operand), branches.toList[j]? = some o → ∃ x, o = .Move ⟨x, #[]⟩ ∧
        (∀ src ∈ srcsOf tys bd x, ∃ c cb_id cb, src = .clo c ∧ SrcBody env src cb_id ∧ B cb_id ∧
          EntryOk env cb_id cb ∧ parsOf cb = [] ∧ cb.kind = .Closure c ∧ capEnv tys c = true ∧
          vecEnv tys c = false ∧ RetAll env tys B cb ∧ ks[j]? = kindOf tys cb cb.ret) ∧
        freeOf (targets tys bd) (i0.run (stmtsInit blk blk.stmts.size)) x = true ∧
        upvarL bd x = false
  /-- The annotations of a body of `B` give no cell and no value to an environment local
  (M7 part 1). -/
  envFree : ∀ b bd, B b → env.prog.bodies[b]? = some bd → ∀ (k : BlockId) (t : Cells),
    ((ann b).1[k]? = some (some t) ∨ (ann b).2[k]? = some (some t)) →
    ∀ l, t.has l = true → isEnvL bd l = false
  /-- Each closure aggregate of a body of `B` has a declaration with one capture for
  each operand (M7 part 1). -/
  clo : ∀ b bd, B b → env.prog.bodies[b]? = some bd → ∀ (k : BlockId) (blk : Block),
    bd.blocks[k]? = some blk → ∀ (j : Nat) (hj : j < blk.stmts.size),
    StmtClo env tys blk.stmts[j].kind
  /-- The body of each `on abort` function that the unwinder can run is a body of `B`
  (U5f.4c). -/
  onAb : ∀ a ks ob, OnAbGood env a ks → onAbFnOf env a = some ob → B ob
  /-- The shapes `tys` are the types of the program (U5f.4c: the frame of an `on abort`
  function on an unwinding needs it). -/
  tyEq : env.tys = tys
  /-- Each body of `B` keeps the rule for its continuation local (MM-d1). -/
  kontR : ∀ b bd, B b → env.prog.bodies[b]? = some bd → KontRule tys bd
  /-- A program with an `assert` in a body of `B` has bodies that can abort (stage A): a
  false condition aborts the task, as a `fail` that goes to the root. -/
  assert : ∀ b bd, B b → env.prog.bodies[b]? = some bd →
    ∀ (k : BlockId) (blk : Block) (c0 i0 : Cells), bd.blocks[k]? = some blk →
    (ann b).1[k]? = some (some c0) → (ann b).2[k]? = some (some i0) →
    ∀ o n u, blk.term.kind = .Assert o n u → AllAbort env tys B

/-- The rule for the continuation local of a body of `B`, with the types of the
program. -/
theorem ProgFrag.kontRule {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} (hP : ProgFrag env tys B ann) {b : BodyId} {bd : Body}
    (hB : B b) (hb : env.prog.bodies[b]? = some bd) : KontRule env.tys bd :=
  hP.tyEq ▸ hP.kontR b bd hB hb

/-- The callee of a call of the fragment: an item, or a copy of a whole local (that holds
a function value, M7 part 1). An item with no body is an intrinsic (`with_timeout`): a
frame does not wait at a call of a native function such as `sleep` (U5f.6a). -/
def CalleeOf (env : Env) (callee : Callee) : Prop :=
  (∃ fn ty, callee = .Fn fn ty ∧ ∀ d, env.prog.fns[fn]? = some d → d.body = none →
    d.intrinsic ≠ none) ∨ ∃ x, callee = .Value (.Copy ⟨x, #[]⟩)

/-- The frame above a call of a function with a body is a frame of that body (stage MM). -/
def CallBody (env : Env) (callee : Callee) (b : BodyId) : Prop :=
  ∀ fn ty d bb, callee = .Fn fn ty → env.prog.fns[fn]? = some d → d.body = some bb → b = bb

/-- Body `b` is the body of a clause of a handler of the program (stage MM). -/
def ClauseBody (env : Env) (b : BodyId) : Prop :=
  ∃ (hid : HandlerId) (hd : HandlerDecl), env.prog.handlers[hid]? = some hd ∧ ClauseOf hd b

/-- The terminator `k` of a frame that waits for the result of body `b` in local `l`,
then goes on at block `n`: a call of the fragment with the arguments `args`, or a
`handle` whose handled body is `b` (M9, with no arguments). -/
def WTerm (env : Env) (b gb : BodyId) (k : TermKind) (args : Array Operand) (l : LocalId)
    (n : BlockId) : Prop :=
  (∃ callee caps u, k = .Call callee args ⟨l, #[]⟩ caps (some n) u ∧ CalleeOf env callee ∧
    CallBody env callee b) ∨
  (∃ h hd u, k = .Handle h ⟨l, #[]⟩ n u ∧ env.prog.handlers[h]? = some hd ∧
    (hd.handled = b ∨ ClauseOf hd b) ∧ args = #[]) ∨
  (∃ (kl : LocalId) (arg : Operand) (u : Option BlockId) (h : HandlerId) (hd : HandlerDecl),
    k = .Resume ⟨kl, #[]⟩ arg ⟨l, #[]⟩ n u ∧ args = #[arg] ∧
    env.prog.handlers[h]? = some hd ∧ (hd.handled = b ∨ ClauseOf hd b) ∧ ClauseOf hd gb) ∨
  (∃ sc sd u, k = .Scope sc ⟨l, #[]⟩ n u ∧ env.prog.scopes[sc]? = some sd ∧ sd.body = b ∧
    args = #[])

/-- A terminator that makes a frame wait is not flat (stage EL). -/
theorem wterm_flat {env : Env} {b gb : BodyId} {k : TermKind} {args : Array Operand}
    {l : LocalId} {n : BlockId} (h : WTerm env b gb k args l n) : flatTerm k = false := by
  rcases h with ⟨_, _, _, rfl, -⟩ | ⟨_, _, _, rfl, -⟩ | ⟨_, _, _, _, _, rfl, -⟩ | ⟨_, _, _, rfl, -⟩ <;> rfl

/-- The views of frame `f` of body `bd` with the frames `fs` below it (M7 part 2): the
values of the view cells (`ViewVals`), and each view cell is a cell of a frame of `fs`,
not a cell of `f`. -/
structure ViewsOk (tys : Tys) (bd : Body) (s : State) (f : Frame) (fs : List SFrame) : Prop where
  vals : ViewVals tys bd s f
  cells : ∀ l caps, f.views.lookup l = some caps → ∀ (j : Nat) (hj : j < caps.size),
    (∃ e, envFieldB tys bd j = some (.vec e)) ∨
    ((∀ x : LocalId, f.cells[x]? ≠ some (some caps[j])) ∧
      ((∃ w ∈ fs, ∃ y : LocalId, w.cellOf y = some caps[j]) ∨
        s.capture.getD caps[j] false = true))
  /-- The target of a reference field is a cell of a frame of `fs`, not a cell of `f`
  (M7 part 3). -/
  refs : ∀ l caps, f.views.lookup l = some caps → ∀ (j : Nat) (hj : j < caps.size)
    (e : EnvF) (b : Addr) (ps : List Nat), envFieldB tys bd j = some e → e.isRef = true →
    s.heap[caps[j]]? = some (some (.ref ⟨b, ps⟩)) →
    (∀ x : LocalId, f.cells[x]? ≠ some (some b)) ∧ ∃ w ∈ fs, ∃ y : LocalId, w.cellOf y = some b

/-- `ViewsOk` gives the flat fields of the environment for the arguments of a call
(M7 part 7), with a set `O` that has no cell with a flat value. -/
theorem ViewsOk.envArg {tys : Tys} {bd : Body} {s : State} {f : Frame} {fs : List SFrame}
    {O : Addr → Prop} (h : ViewsOk tys bd s f fs)
    (hO : ∀ (a : Addr) (v : Val), s.heap[a]? = some (some v) → Flat v → ¬ O a) :
    EnvArgVals tys bd s f O := by
  intro l hl
  obtain ⟨caps, hc⟩ := Option.ne_none_iff_exists'.mp (h.vals.has l hl)
  obtain ⟨hsz, hv⟩ := h.vals.vals l caps hc
  refine ⟨caps, hc, hsz, fun j hj k hk => ?_⟩
  have hf := envFieldB_of_kindB hk
  obtain ⟨e, he, hfv⟩ := hv j hj
  rw [hf] at he; cases he
  obtain ⟨w, hw, hwk⟩ := hfv
  refine ⟨⟨w, hw, hwk⟩, ?_, hO _ w hw (flat_of_valOk hwk (envKindB_flat hk))⟩
  rcases h.cells l caps hc j hj with ⟨e, he⟩ | ⟨hnc, -⟩
  · rw [hf] at he; cases he
  · exact fun y _ => hnc y

/-- The views keep `ViewsOk` in a new state and a new frame with the same views, new
cells that are cells of `f` or new addresses, and the same values in the cells of the
frames below (or values of the same shape). -/
theorem views_keep {tys : Tys} {bd : Body} {s s' : State} {f g : Frame} {fs : List SFrame}
    (h : ViewsOk tys bd s f fs) (hv : g.views = f.views)
    (hn : ∀ (l : LocalId) (a : Addr), g.cells[l]? = some (some a) →
      (∃ l' : LocalId, f.cells[l']? = some (some a)) ∨ s.heap.size ≤ a)
    (hk : ∀ w ∈ fs, ∀ (y : LocalId) (a : Addr), w.cellOf y = some a → Keeps s s' a)
    (hkc : ∀ a : Addr, s.capture.getD a false = true →
      Keeps s s' a ∧ s'.capture.getD a false = true)
    (hot : SrefEnv tys bd → OthersHoldB s s' := by others_sameB) :
    ViewsOk tys bd s' g fs := by
  have hcj : ∀ l caps, f.views.lookup l = some caps → ∀ (j : Nat) (hj : j < caps.size)
      (e : EnvF), envFieldB tys bd j = some e → e.isVec = false →
      Keeps s s' caps[j] := fun l caps hl j hj e he hnv => by
    rcases h.cells l caps hl j hj with ⟨e', he'⟩ | ⟨-, ⟨w, hw, y, hy⟩ | hc⟩
    · rw [he] at he'; cases he'; cases hnv
    · exact hk w hw y _ hy
    · exact (hkc _ hc).1
  refine ⟨⟨fun l hl => hv ▸ h.vals.has l hl, fun l caps hl => h.vals.keys l caps (hv ▸ hl),
    fun l caps hl => ?_⟩, fun l caps hl j hj => ?_,
    fun l caps hl j hj k b ps hek hrf hb => ?_⟩
  · rw [hv] at hl
    obtain ⟨hsz, hj⟩ := h.vals.vals l caps hl
    refine ⟨hsz, fun j hjl => ?_⟩
    obtain ⟨e, he, hfv⟩ := hj j hjl
    refine ⟨e, he, ?_⟩
    cases e with
    | val k =>
      obtain ⟨v, hv', hvk⟩ := hfv
      exact keeps_valOk (hcj l caps hl j hjl _ he rfl) hv' hvk
    | ref k =>
      have hkj := hcj l caps hl j hjl _ he rfl
      obtain ⟨b, ps, w', hv', hw', k0, hk0, hpk, hu⟩ := hfv
      obtain ⟨-, wb, hwb, yb, hyb⟩ := h.refs l caps hl j hjl (.ref k) b ps he rfl hv'
      obtain ⟨w'', hw'', hk0'⟩ := keeps_valOk (hk wb hwb yb _ hyb) hw' hk0
      exact ⟨b, ps, w'', by rw [keeps_ref hkj hv']; exact hv', hw'', k0, hk0', hpk, hu⟩
    | vref k =>
      have hkj := hcj l caps hl j hjl _ he rfl
      obtain ⟨b, ps, hv', hb'⟩ := hfv
      obtain ⟨-, wb, hwb, yb, hyb⟩ := h.refs l caps hl j hjl (.vref k) b ps he rfl hv'
      exact ⟨b, ps, by rw [keeps_ref hkj hv']; exact hv',
        keeps_vecIn (hk wb hwb yb _ hyb) hb'⟩
    | vec k => trivial
    | sref k =>
      have hkj := hcj l caps hl j hjl _ he rfl
      obtain ⟨c, b, hv', hsc⟩ := hfv
      obtain ⟨hfh', hk'⟩ := hot ⟨j, k, he⟩ b hsc.forkHeld
      exact ⟨c, b, by rw [keeps_ref hkj hv']; exact hv',
        sliceC_heap hsc (hkc c hsc.1) (hk' hsc.lt).2 fun _ => hfh'⟩
  · rw [hv] at hl
    obtain ⟨-, hjv⟩ := h.vals.vals l caps hl
    obtain ⟨e, he, hfv⟩ := hjv j hj
    cases hnv : e.isVec with
    | true =>
      cases e with
      | vec k => exact .inl ⟨k, he⟩
      | _ => cases hnv
    | false =>
    rcases h.cells l caps hl j hj with hve | ⟨hnf, hfs⟩
    · exact .inl hve
    refine .inr ⟨fun x hx => ?_, hfs.imp id fun hc => (hkc _ hc).2⟩
    rcases hn x _ hx with ⟨l', hl'⟩ | hge
    · exact hnf l' hl'
    · obtain ⟨v, hv'⟩ := hfv.has hnv
      exact absurd (lt_of_getElem? hv') (Nat.not_lt.mpr hge)
  · rw [hv] at hl
    have hkj := hcj l caps hl j hj k hek (by cases k <;> simp_all [EnvF.isRef, EnvF.isVec])
    obtain ⟨-, hjv⟩ := h.vals.vals l caps hl
    obtain ⟨e', he', hfv⟩ := hjv j hj
    rw [hek] at he'; cases he'
    obtain ⟨b', ps', w', hv', hw'⟩ := hfv.refVal hrf
    have hb' : s.heap[caps[j]]? = some (some (.ref ⟨b, ps⟩)) := by
      rw [← keeps_ref hkj hv']; exact hb
    rw [hb'] at hv'; cases hv'
    obtain ⟨hnf, hfs⟩ := h.refs l caps hl j hj k b ps hek hrf hb'
    refine ⟨fun x hx => ?_, hfs⟩
    rcases hn x b hx with ⟨l', hl'⟩ | hge
    · exact hnf l' hl'
    · exact absurd (lt_of_getElem? hw') (Nat.not_lt.mpr hge)

/-- A frame of a body with a continuation local is right above a mark `.clause` (stage
MM, step 4): only the entry of a clause makes a frame of such a body. -/
def KontTop (env : Env) (f : Frame) (ws : List SFrame) : Prop :=
  ∀ bd, env.prog.bodies[f.body]? = some bd → bd.kont.isSome = true →
    ∃ k rest, ws = .clause k :: rest

theorem KontTop.body {env : Env} {f g : Frame} {ws : List SFrame} (h : KontTop env f ws)
    (e : g.body = f.body) : KontTop env g ws := fun bd hb => h bd (e ▸ hb)

theorem KontTop.head {env : Env} {f : Frame} {ws ws' : List SFrame} (h : KontTop env f ws)
    (hhd : ws'.head? = ws.head?) : KontTop env f ws' := by
  intro bd hb hs
  obtain ⟨k, rest, rfl⟩ := h bd hb hs
  cases ws' with
  | nil => cases hhd
  | cons w rest' =>
    simp only [List.head?_cons, Option.some.injEq] at hhd
    exact ⟨k, rest', by rw [hhd]⟩

/-- A frame right above a mark `.clause` has `KontTop`. -/
theorem kontTop_clause {env : Env} {f : Frame} {ws rest : List SFrame} {k : Nat}
    (h : ws = .clause k :: rest) : KontTop env f ws := fun _ _ _ => ⟨k, rest, h⟩

/-- A frame of a body with no continuation local has `KontTop`. -/
theorem kontTop_of_none {env : Env} {f : Frame} {ws : List SFrame}
    (h : ∀ bd, env.prog.bodies[f.body]? = some bd → bd.kont = none) : KontTop env f ws :=
  fun bd hb hs => by rw [h bd hb] at hs; cases hs

/-- A frame `f` of a body with a continuation local is right above a mark `.clause k`
(`KontTop`), and it holds `k` in its continuation cell while it is in its resume region,
after a first `resume` (MM-d1). -/
def TopKont (env : Env) (s : State) (f : Frame) (ws : List SFrame) : Prop :=
  KontTop env f ws ∧ ∀ k rest, ws = .clause k :: rest → KontIf env s f k

/-- `TopKont` holds when no mark `.clause` is right below the frame of a body with no
continuation local. -/
theorem topKont_of_ne {env : Env} {s : State} {f : Frame} {ws : List SFrame}
    (h : ∀ k rest, ws ≠ .clause k :: rest)
    (hn : ∀ bd, env.prog.bodies[f.body]? = some bd → bd.kont = none) : TopKont env s f ws :=
  ⟨kontTop_of_none hn, fun k rest e => absurd e (h k rest)⟩

/-- `TopKont` holds when the frame is not in its resume region. -/
theorem topKont_of_out {env : Env} {s : State} {f : Frame} {ws : List SFrame}
    (hkt : KontTop env f ws)
    (h : ∀ bd, env.prog.bodies[f.body]? = some bd → f.block ∉ resumeRegion bd) :
    TopKont env s f ws :=
  ⟨hkt, fun _ _ _ bd hbd _ hr => absurd hr (h bd hbd)⟩

/-- The block where a frame that waits goes on: the block of its pending result, or its
own block. -/
def pendNext (g : Frame) : BlockId :=
  match g.pending with
  | some ⟨_, some n⟩ => n
  | _ => g.block

/-- A frame that waits, at the block where it goes on (MM-d1). -/
def waitTop (g : Frame) : Frame := { g with block := pendNext g }

/-- A frame with a `TopKont` at a block whose terminator is not a jump or a `resume` is
not in its resume region. -/
theorem notRegion_of_term {env : Env} {s : State} {f : Frame} {ws : List SFrame} {bd : Body}
    {blk : Block} (htk : TopKont env s f ws) (hb : env.prog.bodies[f.body]? = some bd)
    (hblk : bd.blocks[f.block]? = some blk) (ht : ¬ RegionTerm blk.term.kind) :
    KontRule env.tys bd → (∃ k rest, ws = .clause k :: rest) → f.block ∉ resumeRegion bd :=
  fun hK ⟨k, rest, hws⟩ hr => ht (hK.inR _ blk hr (htk.2 k rest hws bd hb hK hr).1 hblk).2.1

/-- A step of the top frame out of its resume region stays out of it, so `TopKont`
holds after it. -/
theorem topKont_moved {env : Env} {s : State} {f g : Frame} {ws : List SFrame} {bd : Body}
    (hkt : KontTop env f ws)
    (hb : env.prog.bodies[f.body]? = some bd) (hgb : g.body = f.body) (hm : Moved bd f g)
    (hout : KontRule env.tys bd → (∃ k rest, ws = .clause k :: rest) → f.block ∉ resumeRegion bd) :
    TopKont env s g ws := by
  refine ⟨hkt.body hgb, ?_⟩
  intro k rest hws bd' hbd' hK hr
  rw [hgb, hb] at hbd'; cases hbd'
  refine absurd ?_ (hout hK ⟨k, rest, hws⟩)
  rcases hm.2.2.2.1 with ⟨e, -⟩ | ⟨blk, hblk, hs, -⟩
  · exact e ▸ hr
  · exact hK.closed _ blk _ hblk hs hr

/-- `TopKont` holds in a new state where the cells of the frame keep their values. -/
theorem topKont_keep {env : Env} {s s' : State} {g : Frame} {fs : List SFrame}
    (h : TopKont env s g fs)
    (hk : ∀ (l : LocalId) (a : Addr), g.cells[l]? = some (some a) → Keeps s s' a) :
    TopKont env s' g fs := by
  refine ⟨h.1, ?_⟩
  intro k rest hfs bd hbd hK hr
  obtain ⟨hf, kl, t, a, h1, h2, h3⟩ := h.2 k rest hfs bd hbd hK hr
  exact ⟨hf, kl, t, a, h1, h2, keeps_kont (hk kl a h2) h3⟩

/-- `TopKont` holds with other frames below that start with the same frame. -/
theorem topKont_head {env : Env} {s : State} {g : Frame} {fs fs' : List SFrame}
    (h : TopKont env s g fs) (hhd : fs'.head? = fs.head?) : TopKont env s g fs' := by
  refine ⟨h.1.head hhd, ?_⟩
  intro k rest hfs
  cases fs with
  | nil => rw [hfs] at hhd; cases hhd
  | cons w fs0 =>
    rw [hfs] at hhd
    simp only [List.head?_cons, Option.some.injEq] at hhd
    exact h.2 k fs0 (by rw [← hhd])

/-- A frame at a successor of a block whose terminator is not a jump or a `resume` has
`TopKont` when the frame at the block has it: neither is in the resume region. -/
theorem topKont_term {env : Env} {s s' : State} {f g : Frame} {ws : List SFrame} {bd : Body}
    {blk : Block} {n : BlockId} (htk : TopKont env s f ws)
    (hb : env.prog.bodies[f.body]? = some bd) (hblk : bd.blocks[f.block]? = some blk)
    (ht : ¬ RegionTerm blk.term.kind) (hn : n ∈ blk.term.kind.succs) (hgb : g.body = f.body)
    (hgn : g.block = n) : TopKont env s' g ws := by
  refine ⟨htk.1.body hgb, ?_⟩
  intro k rest hws bd' hbd' hK hr
  rw [hgb, hb] at hbd'; cases hbd'
  exact absurd (hK.closed _ blk _ hblk hn (hgn ▸ hr))
    (notRegion_of_term htk hb hblk ht hK ⟨k, rest, hws⟩)

/-- A frame that goes on to a successor of its block keeps `TopKont`, when its cells keep
their values. -/
theorem topKont_next {env : Env} {s s' : State} {g g' : Frame} {fs : List SFrame} {bd : Body}
    {blk : Block} {n : BlockId} (h : TopKont env s g fs)
    (hb : env.prog.bodies[g.body]? = some bd) (hblk : bd.blocks[g.block]? = some blk)
    (hn : n ∈ blk.term.kind.succs) (hgb : g'.body = g.body) (hgn : g'.block = n)
    (hgc : g'.cells = g.cells)
    (hk : ∀ (l : LocalId) (a : Addr), g.cells[l]? = some (some a) → Keeps s s' a) :
    TopKont env s' g' fs := by
  refine ⟨h.1.body hgb, ?_⟩
  intro k rest hfs bd' hbd' hK hr
  rw [hgb, hb] at hbd'; cases hbd'
  have hr0 : g.block ∈ resumeRegion bd :=
    hK.closed _ blk _ hblk hn (hgn ▸ hr)
  obtain ⟨hf, kl, t, a, h1, h2, h3⟩ := h.2 k rest hfs bd hb hK hr0
  exact ⟨hgn ▸ hK.fwd _ blk _ hblk hn hf, kl, t, a, h1, hgc ▸ h2, keeps_kont (hk kl a h2) h3⟩

/-- The local that a terminator of `WTerm` writes. -/
theorem wterm_waitDest {env : Env} {b gb : BodyId} {k : TermKind} {args : Array Operand}
    {l : LocalId} {n : BlockId} (hw : WTerm env b gb k args l n) : waitDest k = some l := by
  rcases hw with ⟨callee, caps, u, he, -⟩ | ⟨hh, hd, u, he, -⟩ |
      ⟨kl', arg, u, hh, hd, he, -⟩ | ⟨sc, sd, u, he, -⟩ <;> rw [he] <;> rfl

/-- The local that a frame waits for is the destination of its terminator. -/
theorem wterm_termDest {env : Env} {b gb : BodyId} {k : TermKind} {args : Array Operand}
    {l : LocalId} {n : BlockId} (hw : WTerm env b gb k args l n) : termDest k = some l := by
  have h := wterm_waitDest hw
  revert h; cases k <;> simp [waitDest, termDest]

/-- A terminator that waits does not write the continuation local (`KontRule.dest`). -/
theorem region_wterm_dest {env : Env} {b gb : BodyId} {bd : Body} {kb : BlockId} {blk : Block}
    {args : Array Operand} {l kl : LocalId} {n : BlockId} {t : Bool} (hK : KontRule env.tys bd)
    (hblk : bd.blocks[kb]? = some blk) (hw : WTerm env b gb blk.term.kind args l n)
    (hkl : bd.kont = some (kl, t)) : l ≠ kl :=
  hK.dest kb blk hblk l kl t (wterm_waitDest hw) hkl

/-- A `resume` reads the continuation local of its body and does not move it
(`KontRule.kont`). -/
theorem kont_of_resume {env : Env} {bd : Body} {kb : BlockId} {blk : Block}
    {kl : LocalId} {arg : Operand} {dest : Place} {n : BlockId} {u : Option BlockId}
    (hK : KontRule env.tys bd) (hblk : bd.blocks[kb]? = some blk)
    (hk : blk.term.kind = .Resume ⟨kl, #[]⟩ arg dest n u) :
    ∃ t, bd.kont = some (kl, t) ∧ ∀ p, arg = .Move p → p.local ≠ kl := by
  obtain ⟨kl0, t, h0, hkk, -, hm⟩ := hK.kont kb blk hblk _ _ _ _ _ hk
  cases hkk
  exact ⟨t, h0, hm⟩

/-- Frame `g` (with the frames `fs` below it) waits at a call of the fragment for
the result of body `b`. -/
structure Waits (env : Env) (tys : Tys) (B : BodyId → Prop) (ann : BodyId → CellAnn × CellAnn)
    (s : State) (g : Frame) (fs : List SFrame) (b : BodyId) : Prop where
  /-- The views of the frame (M7 part 2). -/
  views : ∀ bd, env.prog.bodies[g.body]? = some bd → ViewsOk tys bd s g fs
  inB : B g.body
  /-- The frame owns no closure cell (M9 step D: the unwinder drops such cells). -/
  owned : g.owned = []
  /-- A clause frame right above its mark `.clause k` holds `k` in its continuation cell
  while it is in its resume region (MM-d1). -/
  kont : TopKont env s (waitTop g) fs
  /-- The terminator of the block makes the frame of `b` (stage X). -/
  edge : ∀ bd blk, env.prog.bodies[g.body]? = some bd → bd.blocks[g.block]? = some blk →
    TermEdge env tys bd g.body blk.term.kind b
  /-- No element reference that is no item reference has a value at the terminator
  (stages EL and C2, `BlockFrag`). -/
  eref : ∀ bd blk c0 i0, env.prog.bodies[g.body]? = some bd → bd.blocks[g.block]? = some blk →
    (ann g.body).1[g.block]? = some (some c0) → (ann g.body).2[g.block]? = some (some i0) →
    erefFreeL tys bd (i0.run (stmtsInit blk blk.stmts.size)) = true
  pos : ∃ (bd : Body) (blk : Block) (c0 i0 : Cells) (args : Array Operand) (l : LocalId)
      (n : BlockId) (cb : Body),
    env.prog.bodies[g.body]? = some bd ∧ bd.blocks[g.block]? = some blk ∧
    (ann g.body).1[g.block]? = some (some c0) ∧ (ann g.body).2[g.block]? = some (some i0) ∧
    blk.cleanup = false ∧ g.stmt = blk.stmts.size ∧ WTerm env b g.body blk.term.kind args l n ∧
    g.pending = some ⟨⟨l, #[]⟩, some n⟩ ∧ g.chain = false ∧ env.prog.bodies[b]? = some cb ∧
    RetOk tys cb bd l ∧
    FrameInv tys bd { s with frames := .code g :: fs } g
      (c0.run (stmtsOps bd blk blk.stmts.size))
      ((i0.run (stmtsInit blk blk.stmts.size)).run (args.toList.flatMap Operand.initOps))

/-- The moves and copies of the arguments of a call keep `erefFree`. -/
theorem erefFree_args {tys : Tys} {bd : Body} {u : Cells} (h : erefFree tys bd u = true)
    (os : List Operand) : erefFree tys bd (u.run (os.flatMap Operand.initOps)) = true :=
  erefFree_mono h fun x hx => has_of_initOps os u x hx

/-- A run of reads and ends of values gives a value to no local. -/
theorem has_of_useKill : ∀ (ops : List CellOp), (∀ op ∈ ops, (∃ l, op = .use l) ∨ ∃ l, op = .kill l) →
    ∀ (u : Cells) (x : LocalId), (u.run ops).has x = true → u.has x = true
  | [], _, _, _, h => h
  | op :: ops, hops, u, x, h => by
    have ih := has_of_useKill ops (fun o ho => hops o (List.mem_cons_of_mem _ ho)) (u.run [op]) x h
    rcases hops op (List.mem_cons_self ..) with ⟨l, rfl⟩ | ⟨l, rfl⟩
    · rw [run_usesOnly u [.use l] (fun o ho => ⟨l, by simpa using ho⟩)] at ih; exact ih
    · exact has_kill_of ih

theorem opInit_useKill (o : Operand) :
    ∀ op ∈ o.initOps, (∃ l, op = .use l) ∨ ∃ l, op = .kill l := by
  intro op h
  cases o with
  | Copy p => exact .inl (usesOnly_readOps p op h)
  | Move p =>
    rcases List.mem_append.mp h with h | h
    · exact .inl (usesOnly_readOps p op h)
    · simp only [List.mem_singleton] at h; exact .inr ⟨_, h⟩
  | Const _ => cases h

theorem opsInit_useKill (os : List Operand) :
    ∀ op ∈ os.flatMap Operand.initOps, (∃ l, op = .use l) ∨ ∃ l, op = .kill l := by
  intro op h
  obtain ⟨o, -, ho⟩ := List.mem_flatMap.mp h
  exact opInit_useKill o op ho

/-- The ops of a terminator read values or end them. -/
theorem termInit_useKill (ret : LocalId) (k : TermKind) :
    ∀ op ∈ k.initOps ret, (∃ l, op = .use l) ∨ ∃ l, op = .kill l := by
  have hr : ∀ (p : Place), ∀ op ∈ p.readOps, (∃ l, op = .use l) ∨ ∃ l, op = .kill l :=
    fun p op h => .inl (usesOnly_readOps p op h)
  have hap : ∀ {a b : List CellOp}, (∀ op ∈ a, (∃ l, op = .use l) ∨ ∃ l, op = .kill l) →
      (∀ op ∈ b, (∃ l, op = .use l) ∨ ∃ l, op = .kill l) →
      ∀ op ∈ a ++ b, (∃ l, op = .use l) ∨ ∃ l, op = .kill l := fun ha hb op h =>
    (List.mem_append.mp h).elim (ha op) (hb op)
  cases k with
  | Switch on _ _ => exact opInit_useKill on
  | Return => intro op h; simp only [TermKind.initOps, List.mem_singleton] at h; exact .inl ⟨_, h⟩
  | Call callee args _ _ _ _ =>
    refine hap ?_ (opsInit_useKill args.toList)
    cases callee with
    | Value o => exact opInit_useKill o
    | Fn _ _ => intro _ h; cases h
  | Perform cap _ args _ _ _ =>
    refine hap ?_ (opsInit_useKill args.toList)
    cases cap with
    | Local p => exact hr p
    | Row _ => intro _ h; cases h
  | Resume kont arg _ _ _ => exact hap (hr kont) (opInit_useKill arg)
  | ScopeWait scope _ _ _ => exact hr scope
  | Spawn _ scope task _ _ => exact hap (opInit_useKill scope) (opInit_useKill task)
  | Join task _ _ _ => exact opInit_useKill task
  | Detach task _ => exact opInit_useKill task
  | Fork _ branches _ _ _ => exact opsInit_useKill branches.toList
  | Assert cond _ _ => exact opInit_useKill cond
  | IterNext iter _ _ _ => exact hr iter
  | Goto _ => intro _ h; cases h
  | UnwindExit => intro _ h; cases h
  | Unreachable => intro _ h; cases h
  | Handle _ _ _ _ => intro _ h; cases h
  | Scope _ _ _ _ => intro _ h; cases h

/-- The ops of a terminator keep `erefFree`. -/
theorem erefFree_term {tys : Tys} {bd : Body} {u : Cells} (h : erefFree tys bd u = true)
    (ret : LocalId) (k : TermKind) : erefFree tys bd (u.run (k.initOps ret)) = true :=
  erefFree_mono h fun x hx => has_of_useKill _ (termInit_useKill ret k) u x hx

/-- Handler `hid` is the handler of a `handle` of a body of `B` (M9): `ProgFrag.handle`
gives its facts. -/
def HandleSite (env : Env) (B : BodyId → Prop) (ann : BodyId → CellAnn × CellAnn)
    (hid : HandlerId) : Prop :=
  ∃ (b : BodyId) (bd : Body) (k : BlockId) (blk : Block) (c0 i0 : Cells) (dest : Place)
    (n : BlockId) (u : Option BlockId), B b ∧ env.prog.bodies[b]? = some bd ∧
    bd.blocks[k]? = some blk ∧ (ann b).1[k]? = some (some c0) ∧ (ann b).2[k]? = some (some i0) ∧
    blk.term.kind = .Handle hid dest n u

/-- A `handle` mark with id `i`, the clauses `c` and the outer handlers `o`, below a frame
with the handlers `h` and above a frame with the handlers `gh` (M9): the mark is of a
handler of a `handle` of the fragment, the frame above it has the handlers of the mark
and the outer handlers, the outer handlers are the handlers of the frame below, and the
ids of the outer handlers are below `i`, which is below the next id. So the ids of the
handlers of a frame are all different, and a mark with one of them is the mark of that
id (`findHandler`). The frame above the mark is of the handled body `b` of the handler.
The frame below the mark waits for the handled body and for each clause body (`W`, M9
step B.2). The clauses have the binds of a frame of the frames `bl` below the mark
(`ClausesOk`). -/
def MarkOk (env : Env) (tys : Tys) (B : BodyId → Prop) (ann : BodyId → CellAnn × CellAnn) (s : State)
    (h : HEnv) (i : Nat) (c : List Clause) (o gh : HEnv) (b : BodyId) (W : BodyId → Prop)
    (bl : List SFrame) : Prop :=
  ∃ (hid : HandlerId) (hd : HandlerDecl), env.prog.handlers[hid]? = some hd ∧
    HandleSite env B ann hid ∧ ClausesOk env tys s hd c bl ∧ h = (hd.effect, i) :: o ∧ o = gh ∧
    i < s.nextId ∧ (∀ p ∈ o, p.2 < i) ∧ hd.handled = b ∧
    ∀ b', (b' = b ∨ ClauseOf hd b') → W b'

/-- The frame `f0` waits at a `perform` whose result goes to a whole local of the kind
`vk` (stage MM). -/
def ParkedKind (env : Env) (tys : Tys) (f0 : Frame) (vk : VTy) : Prop :=
  ∃ (bd0 : Body) (blk0 : Block) (cap : CapOperand) (op : OpIdx) (args : Array Operand)
    (l0 : LocalId) (n0 : BlockId) (u0 : Option BlockId), env.prog.bodies[f0.body]? = some bd0 ∧
    bd0.blocks[f0.block]? = some blk0 ∧ blk0.term.kind = .Perform cap op args ⟨l0, #[]⟩ n0 u0 ∧
    kindOf tys bd0 l0 = some vk

/-- The facts of the template of the record of a clause frame of body `b` with the outer
handlers `h` (stage MM): the frames of a `perform`, a `handle` mark with the outer
handlers `h` and a clause of body `b`, and each `resume` of `b` gives a value of the kind
of the result of the `perform`. -/
def TemplFor (env : Env) (tys : Tys) (ann : BodyId → CellAnn × CellAnn) (h : HEnv)
    (b : BodyId) (fs : List SFrame) : Prop :=
  ∃ f0 Q i c, fs = .code f0 :: (Q ++ [.handle i c h]) ∧ (∃ cl ∈ c, cl.body = b) ∧
    ∃ vk, ParkedKind env tys f0 vk ∧ ResumeAll env tys (ann b).2 b vk

/-- The lent cells of the template of the record `k` (stage MM-g): each cell of a foreign
local of a code frame of the template has the facts of `LentCell`, and it is a cell of a
frame of `ws` (the frames below the clause mark). A copy of the template shares these
cells, and gets their facts from here. -/
def LentV (env : Env) (tys : Tys) (s : State) (k : Nat) (ws : List SFrame) : Prop :=
  ∀ r, s.conts[k]? = some r → ∀ cf, SFrame.code cf ∈ templR r → ∀ bd,
    env.prog.bodies[cf.body]? = some bd → ∀ (l : LocalId) (a : Addr), bd.foreign l = true →
    cf.cells[l]? = some (some a) → LentCell tys bd s l a ∧ ∃ w ∈ ws, ∃ l', w.cellOf l' = some a

/-- A record with no frames has no lent cells: `LentV` holds. -/
theorem lentV_nil {env : Env} {tys : Tys} {s : State} {k : Nat} {r : ContRec} {ws : List SFrame}
    (hk : s.conts[k]? = some r) (hf : r.frames = []) : LentV env tys s k ws := by
  intro r' hr' cf hcf
  rw [hk] at hr'; cases hr'
  unfold templR at hcf
  split at hcf <;> simp [hf] at hcf

/-- `LentV` with more frames below the clause mark. -/
theorem LentV.mono {env : Env} {tys : Tys} {s : State} {k : Nat} {ws ws' : List SFrame}
    (h : LentV env tys s k ws) (hsub : ∀ w ∈ ws, w ∈ ws') : LentV env tys s k ws' := by
  intro r hr cf hcf bd hbd l a hf ha
  obtain ⟨hlc, w, hw, l', hl'⟩ := h r hr cf hcf bd hbd l a hf ha
  exact ⟨hlc, w, hsub w hw, l', hl'⟩

/-- `LentV` of a record that is not fresh (`ClauseDone`) in a new state where the record
keeps its template or has none (`ClauseDone` holds for each frame predicate), and the
cells of the frames `ws` keep their values or shapes. -/
theorem LentV.keepC {env : Env} {tys : Tys} {s s' : State} {k : Nat} {ws : List SFrame}
    {P : List SFrame → Prop} (h : LentV env tys s k ws) (hcd : ClauseDone s k P)
    (hcs : ∀ j (P' : List SFrame → Prop), ClauseDone s j P' → ClauseDone s' j P')
    (hh : ∀ w ∈ ws, ∀ (l : LocalId) (a : Addr), w.cellOf l = some a →
      Keeps s s' a ∧ s'.kept.getD a false = s.kept.getD a false) : LentV env tys s' k ws := by
  intro r' hr' cf hcf bd hbd l a hf ha
  obtain ⟨r, hr, hst, -⟩ := hcd
  obtain ⟨r2, hr2, hst2, hto⟩ := hcs k (fun fs => fs = r.frames) ⟨r, hr, hst, .inr rfl⟩
  rw [hr'] at hr2; cases hr2
  have e2 : templR r' = r'.frames := by unfold templR; split <;> simp_all
  have e1 : templR r = r.frames := by unfold templR; split <;> simp_all
  rw [e2] at hcf
  rcases hto with e | e
  · rw [e] at hcf; cases hcf
  rw [e, ← e1] at hcf
  obtain ⟨hlc, w, hw, l', hl'⟩ := h r hr cf hcf bd hbd l a hf ha
  exact ⟨hlc.keep (hh w hw l' a hl').1 (hh w hw l' a hl').2, w, hw, l', hl'⟩

/-- The body of the bottom frame of a list of frames, if it is a code frame. -/
def lastBody (fs : List SFrame) : Option BodyId :=
  match fs.getLast? with
  | some (.code g) => some g.body
  | _ => none

theorem lastBody_app {A fs : List SFrame} (h : fs ≠ []) : lastBody (A ++ fs) = lastBody fs := by
  unfold lastBody
  rw [List.getLast?_append]
  cases e : fs.getLast? with
  | none => simp [List.getLast?_eq_none_iff] at e; exact absurd e h
  | some x => rfl

theorem lastBody_suffix (A : List SFrame) (g : Frame) (fs : List SFrame) :
    lastBody (A ++ (.code g :: fs)) = lastBody (.code g :: fs) := by
  unfold lastBody
  rw [List.getLast?_append]
  cases h : (SFrame.code g :: fs).getLast? with
  | none => simp at h
  | some x => rfl

/-- The body of the bottom frame of the record of the running task (M10 part 3, step 3f).
The record keeps the frames of the last switch from the task (or of its spawn), and the
bottom frame of a stack does not change while the task runs. -/
def RootOf (s : State) : Option BodyId :=
  ((s.tasks[s.cur]?).map fun t => t.frames).bind lastBody

/-- The bottom frame of the stack is of body `b`: if the record of the running task ends
with a code frame, that frame is of body `b` (M10 part 3, step 3f). -/
def RootFits (s : State) (b : BodyId) : Prop :=
  ∀ x : BodyId, RootOf s = some x → x = b

theorem RootFits.of_eq {s s' : State} {b : BodyId} (h : RootFits s b)
    (e : RootOf s' = RootOf s) : RootFits s' b :=
  fun x hx => h x (e ▸ hx)

theorem rootOf_of_view {s s' : State} (h : schedView s' = schedView s) : RootOf s' = RootOf s := by
  simp only [schedView, Prod.mk.injEq] at h
  unfold RootOf; rw [h.1, h.2.1]

theorem Calm.rootOf {s s' : State} (h : Calm s s') : RootOf s' = RootOf s := rootOf_of_view h.1
theorem CalmP.rootOf {s s' : State} (h : CalmP s s') : RootOf s' = RootOf s := rootOf_of_view h.1
theorem Still.rootOf {s s' : State} (h : Still s s') : RootOf s' = RootOf s := rootOf_of_view h.1
theorem StillD.rootOf {s s' : State} (h : StillD s s') : RootOf s' = RootOf s := by
  obtain ⟨ids, xs, ⟨hv, -⟩, ht, -⟩ := h
  simp only [schedView, Prod.mk.injEq] at hv
  unfold RootOf; rw [show s'.cur = s.cur from hv.2.1, ht.cur]

theorem sims_of_view {s s' : State} (h : schedView s' = schedView s) : s'.sims = s.sims := by
  simp only [schedView, Prod.mk.injEq] at h
  exact h.2.2.2.1

theorem Calm.simsLe {s s' : State} (h : Calm s s') : s.sims.size ≤ s'.sims.size :=
  Nat.le_of_eq (by rw [sims_of_view h.1])
theorem CalmP.simsLe {s s' : State} (h : CalmP s s') : s.sims.size ≤ s'.sims.size :=
  Nat.le_of_eq (by rw [sims_of_view h.1])
theorem Still.simsLe {s s' : State} (h : Still s s') : s.sims.size ≤ s'.sims.size :=
  Nat.le_of_eq (by rw [sims_of_view h.1])
theorem StillD.simsLe {s s' : State} (h : StillD s s') : s.sims.size ≤ s'.sims.size := by
  obtain ⟨ids, xs, ⟨hv, -⟩, -⟩ := h
  exact Nat.le_of_eq (by rw [sims_of_view hv]; rfl)

/-- The simulations do not get fewer (stage S): the default proof of `chain_keep`. -/
syntax "sims_le" : tactic
macro_rules
  | `(tactic| sims_le) => `(tactic| first
    | exact Nat.le_refl _
    | assumption
    | (apply Nat.le_of_eq; simp (config := { zetaDelta := true }) [allocState, freeState, storeCell]; done)
    | (apply Nat.le_of_eq; simp_all; done))
macro_rules
  | `(tactic| sims_le) => `(tactic|
    (apply Nat.le_of_eq; congr 1; first | assumption | (apply Eq.symm; assumption)))
macro_rules
  | `(tactic| sims_le) => `(tactic| exact Calm.simsLe ‹_›)
macro_rules
  | `(tactic| sims_le) => `(tactic| exact CalmP.simsLe ‹_›)
macro_rules
  | `(tactic| sims_le) => `(tactic| exact Still.simsLe ‹_›)
macro_rules
  | `(tactic| sims_le) => `(tactic| exact StillD.simsLe ‹_›)
macro_rules
  | `(tactic| sims_le) => `(tactic|
    exact Nat.le_of_eq (congrArg Array.size (Steady.view ‹_›).2.2.2.1).symm)

/-- The default proof of `MarksLe`: the scopes are kept, and the simulations do not get
fewer. -/
syntax "marks_le" : tactic
macro_rules
  | `(tactic| marks_le) => `(tactic| first
    | exact MarksLe.of_eq rfl rfl rfl rfl
    | assumption
    | (apply MarksLe.of; · scopes_le; · sims_le))

theorem tmDelM_rootOf (ms : List SFrame) (s : State) : RootOf (tmDelM ms s) = RootOf s := by
  unfold tmDelM
  split <;> rfl


/-- The bottom frame of the stack of the running task is of a body `b` with a data result
and that a `spawn` starts (`Inner`), and the record of the task has the shape of that
result (stage SR); or the task is not a child (it is in no scope). Step 3f. -/
def ChildRet (env : Env) (tys : Tys) (B : BodyId → Prop) (s : State) (b : BodyId) : Prop :=
  (∃ x : Weft.Sem.Task, s.tasks[s.cur]? = some x ∧ x.scope = none) ∨
    ∃ cb, env.prog.bodies[b]? = some cb ∧ RetAll env tys B cb ∧ Inner env tys B b ∧
      ShapeT s s.cur (kindOf tys cb cb.ret)

theorem ChildRet.keep {env : Env} {tys : Tys} {B : BodyId → Prop} {s s' : State} {b : BodyId}
    (h : ChildRet env tys B s b) (hk : ScopesKeep s s') : ChildRet env tys B s' b := by
  rcases h with ⟨x, hx, hs⟩ | ⟨cb, hcb, hra, hin, hsh⟩
  · obtain ⟨x', hx', hs', -⟩ := hk.2.2.2 s.cur x hx
    exact .inl ⟨x', by rw [hk.2.1]; exact hx', hs'.trans hs⟩
  · exact .inr ⟨cb, hcb, hra, hin, by rw [hk.2.1]; exact hsh.keep hk⟩

/-- The body of the bottom frame of a chain below a frame of body `b`. -/
def botBody : BodyId → List SFrame → BodyId
  | b, [] => b
  | _, .code g :: fs => botBody g.body fs
  | _, .handle _ _ _ :: .code g :: fs => botBody g.body fs
  | _, .clause _ :: .code g :: fs => botBody g.body fs
  | _, .scope _ :: .code g :: fs => botBody g.body fs
  | _, .timeout _ _ :: .code g :: fs => botBody g.body fs
  | _, .sim _ _ :: .code g :: fs => botBody g.body fs
  | _, .unwind _ _ _ _ _ :: .code g :: fs => botBody g.body fs
  | _, .unwind _ _ _ _ _ :: rest => (lastBody rest).getD 0
  | b, _ => b

/-- The bottom body below an unwinding does not depend on the body above it (U5f.4). -/
theorem botBody_unwind (b b' : BodyId) (W : List SFrame) (ab : List Val) (af : After) (p : Bool)
    (k : List Nat) (rest : List SFrame) :
    botBody b (.unwind W ab af p k :: rest) = botBody b' (.unwind W ab af p k :: rest) := by
  cases rest with
  | nil => rfl
  | cons x r => cases x <;> rfl

/-- The bottom frame of the frames `rest` below an unwinding is a code frame of the body
that `botBody` finds, or `rest` does not end with a code frame (U5f.2b). -/
def BotFits (rest : List SFrame) : Prop :=
  ∀ b, lastBody rest = some (botBody b rest) ∨ lastBody rest = none

/-- Each lent local of a code frame of the list holds a cell of a frame below it in the
list (`Frame.lent`, `LentOk`). -/
def LentIn : List SFrame → Prop
  | [] => True
  | x :: xs => ((∀ g, x = .code g → ∀ l ∈ g.lent, ∃ a, g.cells[l]? = some (some a) ∧
      ∃ w ∈ xs, ∃ l', w.cellOf l' = some a) ∧
    -- A cell of an unwinding that it does not own is a cell of a frame below (stage UL).
    (∀ W ab af p k, x = .unwind W ab af p k → ∀ l a, x.cellOf l = some a →
      (∃ l', x.ownCell l' = some a) ∨ ∃ w ∈ xs, ∃ l', w.cellOf l' = some a)) ∧ LentIn xs

/-- The facts of the frames of an unwinding that hold while its task does not run
(U5b.2a): `FramesU` without `own`, `nf` and `ot`, which the scheduler gives back
(`OwnInvF`, `NoFresh`, `Sep`). -/
structure FramesUS (env : Env) (s : State) (W : List SFrame) : Prop where
  disj : List.Pairwise Disj W
  each : ∀ w ∈ W, (∃ f, w = .code f ∧ FrameU env s f) ∨ MarkU s w
  lentIn : LentIn W

/-- The kinds of an unwinding whose frames below are light (U5f.2b): the abort of the
task (`UnwF`) or a timeout that no handler takes (`UnwT`). -/
def UnwKindL (env : Env) (tys : Tys) (B : BodyId → Prop) (after : After)
    (rest : List SFrame) : Prop :=
  (∃ r, after = .finish r ∧ rest = [] ∧ AllAbort env tys B ∧ EndR r) ∨
  ∃ m h, after = .fail m h ∧ TmOk env tys B ∧
    (∀ e, failEff env = some e → findH rest e (failOp env e) h = none) ∧ rest ≠ []

/-- The tasks `ts` of a `fork` of scope `sid`: task number `k` has the scope `sid` and the
result shape `ks[k]`, which is the unit shape (stage FK). -/
def ForkTasks (s : State) (sid : Nat) (ts : List Nat) (ks : List VTy) : Prop :=
  ts.length = ks.length ∧ (∀ k ∈ ks, k = .unit) ∧ ∀ (k t : Nat), ts[k]? = some t →
    ∃ x : Weft.Sem.Task, s.tasks[t]? = some x ∧ x.scope = some sid ∧ x.shape = ks[k]?

/-- Frame `g` (with the frames `fs` below it) waits at a `Fork` of the fragment for the
results of the tasks `ts` of scope `sid` (stage FK): as `Waits`, with the `Fork` terminator
in place of a call, and a destination local of a tuple shape `ks` with the result shapes of
the tasks. -/
structure ForkWaits (env : Env) (tys : Tys) (B : BodyId → Prop) (ann : BodyId → CellAnn × CellAnn)
    (s : State) (g : Frame) (fs : List SFrame) (sid : Nat) (ts : List Nat) : Prop where
  views : ∀ bd, env.prog.bodies[g.body]? = some bd → ViewsOk tys bd s g fs
  inB : B g.body
  owned : g.owned = []
  kont : TopKont env s (waitTop g) fs
  /-- No element reference has a value at the `Fork` (stage C2, as `Waits.eref`). -/
  eref : ∀ bd blk c0 i0, env.prog.bodies[g.body]? = some bd → bd.blocks[g.block]? = some blk →
    (ann g.body).1[g.block]? = some (some c0) → (ann g.body).2[g.block]? = some (some i0) →
    erefFree tys bd (i0.run (stmtsInit blk blk.stmts.size)) = true
  pos : ∃ (bd : Body) (blk : Block) (c0 i0 : Cells) (sites : Array SpawnId)
      (branches : Array Operand) (l : LocalId) (n : BlockId) (u : Option BlockId) (ks : List VTy),
    env.prog.bodies[g.body]? = some bd ∧ bd.blocks[g.block]? = some blk ∧
    (ann g.body).1[g.block]? = some (some c0) ∧ (ann g.body).2[g.block]? = some (some i0) ∧
    blk.cleanup = false ∧ g.stmt = blk.stmts.size ∧
    blk.term.kind = .Fork sites branches ⟨l, #[]⟩ n u ∧
    g.pending = some ⟨⟨l, #[]⟩, some n⟩ ∧ g.chain = false ∧
    kindOf tys bd l = some (.tuple ks) ∧ ForkTasks s sid ts ks ∧
    FrameInv tys bd { s with frames := .code g :: fs } g
      (c0.run (stmtsOps bd blk blk.stmts.size))
      ((i0.run (stmtsInit blk blk.stmts.size)).run (branches.toList.flatMap Operand.initOps))

/-- A frame that waits for a frame of body `b` above it (`Waits`), or at a `Fork` for the
tasks of a scope (stage FK). -/
def WaitsK (env : Env) (tys : Tys) (B : BodyId → Prop) (ann : BodyId → CellAnn × CellAnn)
    (s : State) (g : Frame) (fs : List SFrame) (b : BodyId) : Prop :=
  Waits env tys B ann s g fs b ∨ ∃ sid ts, ForkWaits env tys B ann s g fs sid ts

/-- The kinds of an unwinding on a frame `g` that waits (U5f.2b): the return of a clause
(`UnwD`) or a timeout that a handler takes (`UnwTH`). -/
def UnwKindH (env : Env) (tys : Tys) (B : BodyId → Prop) (ann : BodyId → CellAnn × CellAnn)
    (s : State) (after : After) (g : Frame) (fs : List SFrame) : Prop :=
  ∃ b, WaitsK env tys B ann s g fs b ∧ env.tys = tys ∧
    ((AllAbort env tys B ∧ Waits env tys B ann s g fs b ∧ ∃ v bd l n k, after = .deliver v ∧ (∀ p ∈ g.henv, p.2 < s.nextId) ∧
        env.prog.bodies[g.body]? = some bd ∧ g.pending = some ⟨⟨l, #[]⟩, some n⟩ ∧
        kindOf tys bd l = some k ∧ ValOk k v) ∨
      ((∃ m, after = .fail m g.henv) ∧ AtMark env g ∧ TmOk env tys B))

/-- The field `edge` of `Waits`, from the text of the block. -/
theorem edge_of {env : Env} {tys : Tys} {g : Frame} {b : BodyId} {bd : Body} {blk : Block}
    (hb : env.prog.bodies[g.body]? = some bd) (hblk : bd.blocks[g.block]? = some blk)
    (h : TermEdge env tys bd g.body blk.term.kind b) :
    ∀ bd blk, env.prog.bodies[g.body]? = some bd → bd.blocks[g.block]? = some blk →
      TermEdge env tys bd g.body blk.term.kind b := by
  intro bd' blk' hb' hblk'
  rw [hb] at hb'; cases hb'
  rw [hblk] at hblk'; cases hblk'
  exact h

/-- A frame that waits is not in chain mode. -/
theorem Waits.chain {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} {g : Frame} {fs : List SFrame} {b : BodyId}
    (h : Waits env tys B ann s g fs b) : g.chain = false := by
  obtain ⟨_, _, _, _, _, _, _, _, -, -, -, -, -, -, -, -, hch, -⟩ := h.pos
  exact hch

/-- A frame of a body of `LeafB` does not wait. -/
theorem Waits.not_leaf {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} {g : Frame} {fs : List SFrame} {b : BodyId}
    (h : Waits env tys B ann s g fs b) (hl : LeafB env g.body) : False := by
  obtain ⟨bd, blk, -, -, args, l, n, -, hb, hblk, -, -, -, -, hw, -⟩ := h.pos
  have ht := (hl bd hb).2 g.block blk hblk
  rcases ht with ht | ⟨_, _, _, _, _, _, _, _, ht, -⟩ | ⟨fn, _, _, _, _, _, _, d, ht, hd, hdb, hin, -⟩
  · rcases hw with ⟨_, _, _, e, -⟩ | ⟨_, _, _, e, -⟩ | ⟨_, _, _, _, _, e, -⟩ | ⟨_, _, _, e, -⟩ <;>
      rw [e] at ht <;>
      rcases ht with h | h | h | ⟨_, h⟩ | ⟨_, _, _, h⟩ <;> cases h
  · rcases hw with ⟨_, _, _, e, -⟩ | ⟨_, _, _, e, -⟩ | ⟨_, _, _, _, _, e, -⟩ | ⟨_, _, _, e, -⟩ <;>
      rw [e] at ht <;> cases ht
  · rcases hw with ⟨_, _, _, e, hcal⟩ | ⟨_, _, _, e, -⟩ | ⟨_, _, _, _, _, e, -⟩ | ⟨_, _, _, e, -⟩ <;>
      rw [e] at ht <;> try cases ht
    rcases hcal with ⟨fn', ty', e1, hnat⟩ | ⟨x, e1⟩ <;> cases e1
    exact hnat d hd hdb hin

/-- The base of the code stack of an `on abort` function (U5f.2b): the unwinding
`.unwind W ab after pre kids` on the frames `rest`. The code stack starts with no handler
marks, the unwinding has no more values to abort and no child tasks, the body is of the
fragment, the frames of the unwinding and below keep their light facts (`FramesUS`), and
the frames below have their lent cells below them. -/
def OnAbBase (env : Env) (B : BodyId → Prop) (s : State) (b : BodyId) (h : HEnv)
    (W : List SFrame) (ab : List Val) (pre : Bool) (kids : List Nat) (rest : List SFrame) :
    Prop :=
  h = [] ∧ AbVs env s ab ∧ pre = true ∧ kids = [] ∧ B b ∧ FramesUS env s (W ++ unwList rest) ∧
    LentIn rest ∧ BotFits rest ∧ LeafB env b

/-- The scope `sid` is a scope of the running task (stage X), with the handlers `h`. -/
def ScopeCur (s : State) (sid : Nat) (h : HEnv) : Prop :=
  ∃ sc : Weft.Sem.ScopeRec, s.scopes[sid]? = some sc ∧ sc.owner = s.cur ∧ sc.henv = h

theorem ScopeCur.keep {s s' : State} {sid : Nat} {he : HEnv} (h : ScopeCur s sid he)
    (hk : ScopesKeep s s') : ScopeCur s' sid he := by
  obtain ⟨sc, h1, h2, h2'⟩ := h
  obtain ⟨sc', h3, h4, h4'⟩ := hk.2.2.1 sid sc h1
  exact ⟨sc', h3, h4.trans (h2.trans hk.2.1.symm), h4'.trans h2'⟩

/-- Each frame of `ws` waits for the result of the frame above it; the top one waits
for body `b` and has the handlers `h`. The base of the chain is the bottom frame of the
stack (`RootFits`, M10 part 3). A `handle` mark is on a frame that waits (M9). A
code frame has the handlers of the frame above it, and a mark adds one handler
(`MarkOk`). -/
def Chain (env : Env) (tys : Tys) (B : BodyId → Prop) (ann : BodyId → CellAnn × CellAnn)
    (s : State) : BodyId → HEnv → List SFrame → Prop
  | b, _, [] => RootFits s b ∧ ChildRet env tys B s b
  | b, h, .code g :: fs =>
    Waits env tys B ann s g fs b ∧ h = g.henv ∧ Chain env tys B ann s g.body g.henv fs
  | b, h, .handle i c o :: .code g :: fs =>
    MarkOk env tys B ann s h i c o g.henv b (Waits env tys B ann s g fs) (.code g :: fs) ∧
      Chain env tys B ann s g.body g.henv fs
  | b, h, .clause k :: .code g :: fs =>
    Waits env tys B ann s g fs b ∧ ClauseDone s k (TemplFor env tys ann h b) ∧ h = g.henv ∧
      Chain env tys B ann s g.body g.henv fs ∧ ClauseBody env b ∧
      LentV env tys s k (.code g :: fs)
  | b, h, .scope sid :: .code g :: fs =>
    Waits env tys B ann s g fs b ∧ (AtScope env g ∧ ScopeCur s sid g.henv) ∧ h = g.henv ∧
      Chain env tys B ann s g.body g.henv fs
  | b, h, .timeout _ th :: .code g :: fs =>
    Waits env tys B ann s g fs b ∧ (AtTimeout env g ∧ TmOk env tys B) ∧ h = g.henv ∧
      th = g.henv ∧ Chain env tys B ann s g.body g.henv fs
  | b, h, .sim si o :: .code g :: fs =>
    Waits env tys B ann s g fs b ∧ AtSim env g ∧ h = g.henv ∧ o = 0 ∧ si < s.sims.size ∧
      Chain env tys B ann s g.body g.henv fs
  | b, h, .unwind W ab after pre kids :: .code g :: fs =>
    OnAbBase env B s b h W ab pre kids (.code g :: fs) ∧
      ((NoU fs ∧ (UnwKindL env tys B after (.code g :: fs) ∨
        (UnwKindH env tys B ann s after g fs ∧ Chain env tys B ann s g.body g.henv fs))) ∨
      (after = .deliver .unit ∧ ChainAt env g ∧
        (∃ fs0 af0 rest0, fs = .unwind fs0 [] af0 true [] :: rest0) ∧
        Chain env tys B ann s b [] fs))
  | b, h, .unwind W ab after pre kids :: rest =>
    OnAbBase env B s b h W ab pre kids rest ∧ NoU rest ∧ UnwKindL env tys B after rest
  | _, _, _ => False

/-- Each cell of a frame of the list is a cell that a frame of the list owns. -/
def OwnedIn (L : List SFrame) : Prop :=
  ∀ x ∈ L, ∀ (l : LocalId) (a : Addr), x.cellOf l = some a → ∃ y ∈ L, ∃ l', y.ownCell l' = some a

theorem LentIn.suffix : (ys : List SFrame) → {xs : List SFrame} → LentIn (ys ++ xs) → LentIn xs
  | [], _, h => h
  | _ :: ys, _, h => LentIn.suffix ys h.2

/-- The top frame changes with the same lent locals and the same cells of them. -/
theorem lentIn_top {g g' : Frame} {xs : List SFrame} (h : LentIn (.code g :: xs))
    (hle : g'.lent = g.lent) (hlc : ∀ l ∈ g.lent, g'.cells[l]? = g.cells[l]?) :
    LentIn (.code g' :: xs) := by
  refine ⟨⟨fun g0 e l hl => ?_, fun _ _ _ _ _ e => by cases e⟩, h.2⟩
  cases e
  rw [hle] at hl
  rw [hlc l hl]
  exact h.1.1 g rfl l hl

theorem ownedIn_of_lentIn : ∀ L : List SFrame, LentIn L → OwnedIn L
  | [], _ => fun x hx => by cases hx
  | x :: xs, ⟨hx, hxs⟩ => by
    have ih := ownedIn_of_lentIn xs hxs
    intro y hy l a ha
    rcases List.mem_cons.mp hy with rfl | hy
    · cases y with
      | code g =>
        by_cases hl : l ∈ g.lent
        · obtain ⟨a', ha', w, hw, l', hw'⟩ := hx.1 g rfl l hl
          have e : a' = a := by
            rw [cellOf_code] at ha; rw [ha] at ha'; cases ha'; rfl
          subst e
          obtain ⟨z, hz, l'', hz'⟩ := ih w hw l' a' hw'
          exact ⟨z, List.mem_cons_of_mem _ hz, l'', hz'⟩
        · exact ⟨.code g, List.mem_cons_self .., l,
            ownCell_of_cellOf ha (fun f e => by cases e; exact hl) ⟨g, rfl⟩⟩
      | unwind W ab af p k =>
        rcases hx.2 W ab af p k rfl l a ha with ⟨l', hl'⟩ | ⟨w, hw, l', hw'⟩
        · exact ⟨_, List.mem_cons_self .., l', hl'⟩
        · obtain ⟨z, hz, l'', hz'⟩ := ih w hw l' a hw'
          exact ⟨z, List.mem_cons_of_mem _ hz, l'', hz'⟩
      | _ => cases ha
    · obtain ⟨z, hz, l', hz'⟩ := ih y hy l a ha
      exact ⟨z, List.mem_cons_of_mem _ hz, l', hz'⟩

/-- A cell of a code frame of `W` on the frames `Y` (stage UL): an own cell of a code frame
of `W`, or a cell of a frame of `Y`. The frames of `W` are code frames or have no cell. -/
theorem lentIn_cell : ∀ (W : List SFrame) {Y : List SFrame},
    (∀ w ∈ W, (∃ f, w = .code f) ∨ ∀ l, w.cellOf l = none) → LentIn (W ++ Y) →
    ∀ (g : Frame), SFrame.code g ∈ W → ∀ (l : LocalId) (a : Addr), g.cells[l]?.join = some a →
      (∃ g', SFrame.code g' ∈ W ∧ ∃ l', (SFrame.code g').ownCell l' = some a) ∨
        ∃ y ∈ Y, ∃ l', y.cellOf l' = some a
  | [], _, _, _, _, hg, _, _, _ => by cases hg
  | x :: W, Y, hcm, ⟨hx, hW⟩, g, hg, l, a, ha => by
    have ih := lentIn_cell W (fun w hw => hcm w (List.mem_cons_of_mem _ hw)) hW
    have lift : ((∃ g', SFrame.code g' ∈ W ∧ ∃ l', (SFrame.code g').ownCell l' = some a) ∨
        ∃ y ∈ Y, ∃ l', y.cellOf l' = some a) →
        (∃ g', SFrame.code g' ∈ x :: W ∧ ∃ l', (SFrame.code g').ownCell l' = some a) ∨
        ∃ y ∈ Y, ∃ l', y.cellOf l' = some a :=
      Or.imp (fun ⟨g', h1, h2⟩ => ⟨g', List.mem_cons_of_mem _ h1, h2⟩) id
    rcases List.mem_cons.mp hg with e | hg
    · subst e
      by_cases hl : l ∈ g.lent
      · obtain ⟨a', ha', w, hw, l', hw'⟩ := hx.1 g rfl l hl
        have e : a' = a := by rw [ha'] at ha; cases ha; rfl
        subst e
        rcases List.mem_append.mp hw with hw | hw
        · rcases hcm w (List.mem_cons_of_mem _ hw) with ⟨f, rfl⟩ | hn
          · exact lift (ih f hw l' a' hw')
          · rw [hn l'] at hw'; cases hw'
        · exact .inr ⟨w, hw, l', hw'⟩
      · exact .inl ⟨g, List.mem_cons_self .., l, ownCell_code hl (by
          cases e : g.cells[l]? with
          | none => rw [e] at ha; cases ha
          | some o => rw [e] at ha; cases o with
            | none => cases ha
            | some b => cases ha; rfl)⟩
    · exact lift (ih g hg l a ha)

/-- An unwinding of frames `W` on the frames `Y` keeps `LentIn` (stage UL): a cell of it
that it does not own is a cell of a frame of `Y`. -/
theorem lentIn_unwind {W Y : List SFrame}
    (hcm : ∀ w ∈ W, (∃ f, w = .code f) ∨ ∀ l, w.cellOf l = none) (h : LentIn (W ++ Y))
    (ab : List Val) (af : After) (p : Bool) (k : List Nat) (l : LocalId) (a : Addr)
    (ha : (SFrame.unwind W ab af p k).cellOf l = some a) :
    (∃ l', (SFrame.unwind W ab af p k).ownCell l' = some a) ∨
      ∃ y ∈ Y, ∃ l', y.cellOf l' = some a := by
  obtain ⟨w, hw, l', hl'⟩ := cellOf_unwind_mem ha
  rcases hcm w hw with ⟨f, rfl⟩ | hn
  · rcases lentIn_cell W hcm h f hw l' a hl' with ⟨g', hg', l'', h''⟩ | h
    · exact .inl (ownCell_unwind_of_mem hg' h'')
    · exact .inr h
  · rw [hn l'] at hl'; cases hl'

/-- The lent locals of a frame with the invariant in a state whose stack is the frame on
the frames `fs` hold cells of `fs`. -/
theorem lentIn_head {tys : Tys} {bd : Body} {s : State} {g : Frame} {fs : List SFrame}
    {c i : Cells} (h : FrameInv tys bd s g c i) (hfr : s.frames = .code g :: fs) :
    ∀ l ∈ g.lent, ∃ a, g.cells[l]? = some (some a) ∧ ∃ w ∈ fs, ∃ l', w.cellOf l' = some a := by
  intro l hl
  obtain ⟨-, a, ha, w, hw, l', hw'⟩ := h.lent l hl
  rw [hfr] at hw
  exact ⟨a, ha, w, hw, l', hw'⟩

theorem waits_lentIn {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} {g : Frame} {fs : List SFrame} {b : BodyId}
    (h : Waits env tys B ann s g fs b) :
    ∀ l ∈ g.lent, ∃ a, g.cells[l]? = some (some a) ∧ ∃ w ∈ fs, ∃ l', w.cellOf l' = some a := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hinv⟩ := h.pos
  exact lentIn_head hinv rfl

theorem lentIn_code {g : Frame} {fs : List SFrame}
    (hg : ∀ l ∈ g.lent, ∃ a, g.cells[l]? = some (some a) ∧ ∃ w ∈ fs, ∃ l', w.cellOf l' = some a)
    (h : LentIn fs) : LentIn (.code g :: fs) :=
  ⟨⟨fun g' e => by cases e; exact hg, fun _ _ _ _ _ e => by cases e⟩, h⟩

theorem lentIn_mark {x : SFrame} {xs : List SFrame} (hx : ∀ g, x ≠ .code g)
    (hu : ∀ W ab af p k, x ≠ .unwind W ab af p k) (h : LentIn xs) : LentIn (x :: xs) :=
  ⟨⟨fun g e => (hx g e).elim, fun W ab af p k e => (hu W ab af p k e).elim⟩, h⟩

/-- A code frame of `unwList L` has its cells in a frame of `L`. -/
theorem cellOf_unwList {L : List SFrame} {f : Frame} (hw : SFrame.code f ∈ unwList L) {l : LocalId}
    {a : Addr} (ha : (SFrame.code f).cellOf l = some a) : ∃ w' ∈ L, ∃ l', w'.cellOf l' = some a := by
  obtain ⟨x, hx, hm⟩ := List.mem_flatMap.mp hw
  cases x with
  | unwind fs ab af p k =>
    obtain ⟨l', hl'⟩ := cellOf_unwind_of_mem (ab := ab) (af := af) (p := p) (k := k) hm ha
    exact ⟨_, hx, l', hl'⟩
  | _ =>
    simp only [stripW, List.mem_singleton] at hm
    first | (cases hm; exact ⟨_, hx, l, ha⟩) | cases hm

/-- A mark of an unwinding has no cell. -/
theorem MarkU.cellOf_none {s : State} {w : SFrame} (h : MarkU s w) (l : LocalId) :
    w.cellOf l = none := by
  rcases h with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl, -⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl, -⟩ | ⟨_, _, rfl, -⟩ |
    ⟨_, _, _, _, rfl, -⟩ <;> rfl

/-- An unwinding on the frames `rest` with `FramesUS` (stage UL): a cell of it that it does
not own is a cell of a frame of `rest`. -/
theorem unwind_lentIn {env : Env} {s : State} {W rest : List SFrame} {ab : List Val}
    {af : After} {p : Bool} {k : List Nat} (hUS : FramesUS env s (W ++ unwList rest)) :
    ∀ l a, (SFrame.unwind W ab af p k).cellOf l = some a →
      (∃ l', (SFrame.unwind W ab af p k).ownCell l' = some a) ∨
        ∃ w ∈ rest, ∃ l', w.cellOf l' = some a := by
  intro l a ha
  have hcm : ∀ w ∈ W, (∃ f, w = .code f) ∨ ∀ l, w.cellOf l = none := fun w hw =>
    (hUS.each w (List.mem_append_left _ hw)).imp (fun ⟨f, e, _⟩ => ⟨f, e⟩) fun h => h.cellOf_none
  rcases lentIn_unwind hcm hUS.lentIn ab af p k l a ha with h | ⟨y, hy, l', hl'⟩
  · exact .inl h
  · right
    rcases hUS.each y (List.mem_append_right _ hy) with ⟨f, rfl, -⟩ | hm
    · exact cellOf_unwList hy hl'
    · rw [hm.cellOf_none l'] at hl'; cases hl'

/-- A code frame `g` on an inner unwinding of frames `fs` on the frames `Y` (stage UL): a
lent cell of `g` is a cell of the unwinding or of a frame of `Y`. -/
theorem code_unw_lentIn {env : Env} {s : State} {g : Frame} {fs Y : List SFrame}
    (hUS : FramesUS env s (.code g :: (fs ++ unwList Y))) (ab : List Val) (af : After)
    (p : Bool) (k : List Nat) :
    ∀ l ∈ g.lent, ∃ a, g.cells[l]? = some (some a) ∧
      ∃ w ∈ SFrame.unwind fs ab af p k :: Y, ∃ l', w.cellOf l' = some a := by
  intro l hl
  obtain ⟨a, ha, w, hw, l', hw'⟩ := hUS.lentIn.1.1 g rfl l hl
  refine ⟨a, ha, ?_⟩
  rcases hUS.each w (List.mem_cons_of_mem _ hw) with ⟨f, rfl, -⟩ | hm
  · rcases List.mem_append.mp hw with hw | hw
    · obtain ⟨l2, h2⟩ := cellOf_unwind_of_mem (ab := ab) (af := af) (p := p) (k := k) hw hw'
      exact ⟨_, List.mem_cons_self .., l2, h2⟩
    · obtain ⟨w', hw2, l2, h2⟩ := cellOf_unwList hw hw'
      exact ⟨w', List.mem_cons_of_mem _ hw2, l2, h2⟩
  · rw [hm.cellOf_none l'] at hw'; cases hw'

/-- The frames of a chain have their lent cells in the frames below them. -/
theorem chain_lentIn {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} :
    ∀ (n : Nat) (ws : List SFrame) (b : BodyId) (h : HEnv), ws.length ≤ n →
      Chain env tys B ann s b h ws → LentIn ws := by
  intro n
  induction n with
  | zero =>
    intro ws b h hn _
    rw [List.length_eq_zero_iff.mp (Nat.le_zero.mp hn)]; trivial
  | succ n ih =>
    intro ws b h hn hc
    unfold Chain at hc
    split at hc
    · trivial
    · rename_i g fs
      obtain ⟨hw, -, hc'⟩ := hc
      exact ⟨⟨fun g' e => by cases e; exact waits_lentIn hw, fun _ _ _ _ _ e => by cases e⟩,
        ih fs _ _ (by simp at hn; omega) hc'⟩
    · rename_i i c o g fs
      obtain ⟨⟨hid, hd, -, -, -, -, -, -, -, -, hW⟩, hc'⟩ := hc
      exact lentIn_mark (fun _ e => by cases e) (fun _ _ _ _ _ e => by cases e)
        (lentIn_code (waits_lentIn (hW b (.inl rfl))) (ih fs _ _ (by simp at hn; omega) hc'))
    · rename_i k g fs
      obtain ⟨hw, -, -, hc', -⟩ := hc
      exact lentIn_mark (fun _ e => by cases e) (fun _ _ _ _ _ e => by cases e)
        (lentIn_code (waits_lentIn hw) (ih fs _ _ (by simp at hn; omega) hc'))
    · rename_i k g fs
      obtain ⟨hw, -, -, hc'⟩ := hc
      exact lentIn_mark (fun _ e => by cases e) (fun _ _ _ _ _ e => by cases e)
        (lentIn_code (waits_lentIn hw) (ih fs _ _ (by simp at hn; omega) hc'))
    · rename_i k th g fs
      obtain ⟨hw, -, -, -, hc'⟩ := hc
      exact lentIn_mark (fun _ e => by cases e) (fun _ _ _ _ _ e => by cases e)
        (lentIn_code (waits_lentIn hw) (ih fs _ _ (by simp at hn; omega) hc'))
    · rename_i si o g fs
      obtain ⟨hw, -, -, -, -, hc'⟩ := hc
      exact lentIn_mark (fun _ e => by cases e) (fun _ _ _ _ _ e => by cases e)
        (lentIn_code (waits_lentIn hw) (ih fs _ _ (by simp at hn; omega) hc'))
    · unfold OnAbBase at hc
      obtain ⟨⟨-, -, -, -, -, hUS, hl, -, -⟩, -⟩ := hc
      exact ⟨⟨fun _ e => (by cases e), fun _ _ _ _ _ e => by cases e; exact unwind_lentIn hUS⟩, hl⟩
    · unfold OnAbBase at hc
      obtain ⟨⟨-, -, -, -, -, hUS, hl, -, -⟩, -⟩ := hc
      exact ⟨⟨fun _ e => (by cases e), fun _ _ _ _ _ e => by cases e; exact unwind_lentIn hUS⟩, hl⟩
    · exact hc.elim

/-- The stack of `StackInv0` (top frame `f` at a body of the fragment, a chain below it)
has its lent cells in the frames below them, so each of its cells is owned in it. -/
theorem stack_ownedIn {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} {f : Frame} {ws : List SFrame} {bd : Body}
    {c i : Cells} (hfr : s.frames = .code f :: ws) (hinv : FrameInv tys bd s f c i)
    {b : BodyId} {h : HEnv} (hc : Chain env tys B ann s b h ws) :
    OwnedIn (.code f :: ws) :=
  ownedIn_of_lentIn _ (lentIn_code (lentIn_head hinv hfr)
    (chain_lentIn _ ws b h (Nat.le_refl _) hc))

/-- `pairwise_swap` with frames `T` below both lists: a cell of `A` that is an own cell
of a frame of `T` is not an own cell of `C` either. -/
theorem pairwise_swap3 {A C T : List SFrame} (h : List.Pairwise Disj (A ++ (C ++ T)))
    (hA : OwnedIn (A ++ T)) : List.Pairwise Disj (C ++ (A ++ T)) := by
  obtain ⟨hpA, hpCT, hACT⟩ := List.pairwise_append.mp h
  obtain ⟨hpC, hpT, hCT⟩ := List.pairwise_append.mp hpCT
  have hAT : List.Pairwise Disj (A ++ T) := List.pairwise_append.mpr
    ⟨hpA, hpT, fun a ha t ht => hACT a ha t (List.mem_append_right _ ht)⟩
  refine List.pairwise_append.mpr ⟨hpC, hAT, fun c hc x hx l₁ l₂ a h₁ h₂ => ?_⟩
  obtain ⟨y, hy, l', hy'⟩ := hA x hx l₂ a h₂
  rcases List.mem_append.mp hy with hy | hy
  · exact hACT y hy c (List.mem_append_left _ hc) l' l₁ a hy' (ownCell_cellOf h₁)
  · exact hCT c hc y hy l₁ l' a h₁ (ownCell_cellOf hy')

/-- Frames that keep their order under `Disj` can swap two parts of the list when each
cell of the first part is a cell that the first part owns. -/
theorem pairwise_swap {A C : List SFrame} (h : List.Pairwise Disj (A ++ C)) (hA : OwnedIn A) :
    List.Pairwise Disj (C ++ A) := by
  obtain ⟨hpA, hpC, hAC⟩ := List.pairwise_append.mp h
  refine List.pairwise_append.mpr ⟨hpC, hpA, fun c hc x hx l₁ l₂ a h₁ h₂ => ?_⟩
  obtain ⟨y, hy, l', hy'⟩ := hA x hx l₂ a h₂
  exact hAC y hy c hc l' l₁ a hy' (ownCell_cellOf h₁)

/-- The top frame of the stack is not at the entry block of a body with a `Vec` field
in its environment: the strong form of `PreMove`, which needs no look at the heap. No index
is checked right before its next statement (stage E1). -/
def PreMoveS (env : Env) (tys : Tys) (s : State) : Prop :=
  ∀ f ws bd, s.frames = .code f :: ws → env.prog.bodies[f.body]? = some bd →
    (f.block ≠ bd.entry ∨ ∀ (j : Nat) (e : VTy), envFieldB tys bd j ≠ some (.vec e)) ∧
      NoGuard bd f

/-- The top frame `g` of `s` is not at the entry block of its body `bd`, or `bd` has no
`Vec` field: `PreMoveS`. -/
theorem preMoveS_top {env : Env} {tys : Tys} {s : State} {g : Frame} {xs : List SFrame}
    {bd : Body} (hfr : s.frames = .code g :: xs) (hb : env.prog.bodies[g.body]? = some bd)
    (h : g.block ≠ bd.entry ∨ ∀ (j : Nat) (e : VTy), envFieldB tys bd j ≠ some (.vec e))
    (hg : NoGuard bd g := by exact noGuard_zero rfl) : PreMoveS env tys s := by
  intro f ws bd' hf hb'
  rw [hfr] at hf
  cases hf
  rw [hb] at hb'; cases hb'
  exact ⟨h, hg⟩

/-- A step that keeps the flow, or ends with the strong `PreMove` (M10 part 2): a task
that a step preempts is not at the entry block of a body with a `Vec` field. -/
def FlowPM (env : Env) (tys : Tys) (s s' : State) : Prop :=
  s'.flow = s.flow ∨ PreMoveS env tys s'

/-- The top frame `f` is not at the entry block of its body, or each `Vec` field of its
view is a loose cell (M7 part 5). -/
def PreMove (tys : Tys) (bd : Body) (s : State) (f : Frame) : Prop :=
  f.block ≠ bd.entry ∨ EntryLoose tys bd s f

/-- The stack invariant: the top frame is at a body of the fragment, the frames below
it wait, and no two frames have a cell in common. -/
def StackInv0 (env : Env) (tys : Tys) (B : BodyId → Prop) (ann : BodyId → CellAnn × CellAnn)
    (s : State) : Prop :=
  ∃ f ws bd, s.frames = .code f :: ws ∧ B f.body ∧ env.prog.bodies[f.body]? = some bd ∧
    At env tys bd (ann f.body).1 (ann f.body).2 s f ∧ f.chain = false ∧
    Chain env tys B ann s f.body f.henv ws ∧ List.Pairwise Disj s.frames ∧
    ViewsOk tys bd s f ws ∧ PreMove tys bd s f ∧ (∀ p ∈ f.henv, p.2 < s.nextId) ∧
    f.owned = [] ∧ TopKont env s f ws

/-- No continuation of the running task is fresh, and no continuation holds frames (M9):
each continuation of a `once` operation was resumed or dropped. A fresh record of another
task (a task that sleeps in a clause, U5g.3) is not settled. -/
def NoFresh (s : State) : Prop :=
  ∀ (k : Nat) (r : ContRec), s.conts[k]? = some r → (r.st ≠ .fresh ∨ r.owner = s.cur) →
    Settled r

/-- With no fresh record, the fresh-mark case of `Parked.kont` can not occur (stage N). -/
theorem NoFresh.topKont {env : Env} {s : State} {f : Frame} {ws : List SFrame}
    (hnf : NoFresh s) (h : TopKont env s f ws ∨ ∃ j rest, ws = .clause j :: rest ∧ FreshK s j) :
    TopKont env s f ws :=
  h.resolve_right fun ⟨j, _, _, r, hr, hst, ho⟩ => (hnf j r hr (.inr ho)).1 hst

theorem NoFresh.keep {s s' : State} (h : NoFresh s) (hc : ContsSame s s') : NoFresh s' := by
  intro k r' hk ho'
  have hlt : k < s.conts.size := by rw [← hc.size]; exact lt_of_getElem? hk
  obtain ⟨r'', hr'', hs⟩ := hc.2.1 k s.conts[k] (Array.getElem?_eq_getElem hlt)
  rw [hk] at hr''; cases hr''
  exact Settled.keep (h k _ (Array.getElem?_eq_getElem hlt) (hs.rel_back ho' hc.2.2.2)) hs

theorem NoFresh.keepD {s s' : State} (h : NoFresh s) (hc : ContsSameD s s') : NoFresh s' := by
  intro k r' hk ho'
  have hlt : k < s.conts.size := by rw [← hc.size]; exact lt_of_getElem? hk
  obtain ⟨r'', hr'', hs⟩ := hc.2.1 k s.conts[k] (Array.getElem?_eq_getElem hlt)
  rw [hk] at hr''; cases hr''
  rcases hs with hs | hd
  · exact Settled.keep (h k _ (Array.getElem?_eq_getElem hlt) (hs.rel_back ho' hc.2.2.2)) hs
  · exact settled_dropped hd.2.1 hd.2.2.2

/-- Each frame of a template of `s'` is a frame of a template of `s` or has only cells of
a frame of a fresh continuation of `s` (stage MM): a step makes a template only of the
frames of a continuation (their own parts, `stripF`). -/
def TemplFrom (s s' : State) : Prop :=
  ∀ w ∈ templFrames s', w ∈ templFrames s ∨
    ∃ w0 ∈ contFrames s, ∀ (l : LocalId) (a : Addr), w.cellOf l = some a → w0.cellOf l = some a

theorem TemplFrom.of_eq {s s' : State} (h : templFrames s' = templFrames s) : TemplFrom s s' :=
  fun _ hw => .inl (h ▸ hw)

/-- The flat facts of the frames `fs` of the templates (stage MM, MM-e2): the frames
have the shape that a copy (`run_copyFrames_flat`) and a drop (`run_dropFrames_flat`)
take, the cells that a copy copies are all different, and each cell that a drop can
free holds a value with no address. -/
def TemplRec (env : Env) (s : State) (fs : List SFrame) : Prop :=
  CopyShape env fs ∧ (ownedOf env s fs).Nodup ∧
    ∀ a ∈ dropCells env fs, ∀ v, s.heap[a]? = some (some v) → RefOrFree v

/-- The facts of the templates that the end of a clause needs (stage MM): the flat facts
(`TemplRec`), the frames of the templates have no cell in common, and they have no cell
in common with the frames of the other tasks. -/
def TemplFacts (env : Env) (s : State) : Prop :=
  TemplRec env s (templRs s) ∧ (templFrames s).Pairwise DisjR ∧
    ∀ w ∈ templFrames s, ∀ w' ∈ otherTaskFrames s, DisjR w w'

/-- No frames are good frames of templates. -/
theorem templRec_nil (env : Env) (s : State) : TemplRec env s [] :=
  ⟨(fun _ h => by cases h), List.nodup_nil, (fun _ h => by cases h)⟩

theorem TemplFacts.of_nil {env : Env} {s : State} (h : templFrames s = []) : TemplFacts env s := by
  unfold TemplFacts; rw [h, templRs_nil h]
  exact ⟨templRec_nil env s, List.Pairwise.nil, fun _ hw => by cases hw⟩

/-- The facts of the templates of the `multi` continuations that a drop of a template
needs (stage MM): `TemplFacts`. -/
def TemplDrop (env : Env) (s : State) : Prop := TemplFacts env s

theorem TemplDrop.of_nil {env : Env} {s : State} (h : templFrames s = []) : TemplDrop env s :=
  TemplFacts.of_nil h

/-- The `flatMap` of a list of records with one record changed: the frames before it, the
frames of the record, and the frames after it. -/
theorem flatMap_split (F : ContRec → List SFrame) (c : Array ContRec) (k : Nat) (hk : k < c.size)
    (r' : ContRec) :
    ∃ A C : List SFrame, c.toList.flatMap F = A ++ F c[k] ++ C ∧
      (c.set! k r').toList.flatMap F = A ++ F r' ++ C := by
  refine ⟨(c.toList.take k).flatMap F, (c.toList.drop (k+1)).flatMap F, ?_, ?_⟩
  · conv => lhs; rw [← List.take_append_drop k c.toList]
    rw [List.drop_eq_getElem_cons (by simpa using hk)]
    simp
  · rw [Array.set!_eq_setIfInBounds, Array.toList_setIfInBounds, List.set_eq_take_append_cons_drop]
    simp [hk]

/-- The templates of a state with one record changed: the frames before it, its template,
and the frames after it. -/
theorem templFrames_split (c : Array ContRec) (k : Nat) (hk : k < c.size) (r' : ContRec) :
    ∃ A C : List SFrame, c.toList.flatMap templFr = A ++ templFr c[k] ++ C ∧
      (c.set! k r').toList.flatMap templFr = A ++ templFr r' ++ C := by
  refine ⟨(c.toList.take k).flatMap templFr, (c.toList.drop (k+1)).flatMap templFr, ?_, ?_⟩
  · conv => lhs; rw [← List.take_append_drop k c.toList]
    rw [List.drop_eq_getElem_cons (by simpa using hk)]
    simp
  · rw [Array.set!_eq_setIfInBounds, Array.toList_setIfInBounds, List.set_eq_take_append_cons_drop]
    simp [hk]

/-- After the drop of the template of record `k`, a cell of that template is no cell of
the frames of the other tasks or of the other templates. -/
theorem dropT_notLeft {env : Env} {s : State} {k : Nat} {r r' : ContRec} (hF : TemplFacts env s)
    (hk : s.conts[k]? = some r) (hst : r.st ≠ .fresh) (hr' : templFr r' = [])
    {w0 : SFrame} (hw0 : w0 ∈ r.frames) {l0 : LocalId} {x : Addr} (hx : w0.ownCell l0 = some x)
    (hst' : r'.st ≠ .fresh := by simp) :
    ∀ w ∈ taskFrames { s with conts := s.conts.set! k r' }, ∀ l : LocalId, w.cellOf l ≠ some x := by
  have hlt : k < s.conts.size := lt_of_getElem? hk
  have hrk : s.conts[k] = r := by
    rw [Array.getElem?_eq_getElem hlt] at hk; cases hk; rfl
  obtain ⟨A, C, e1, e2⟩ := templFrames_split s.conts k hlt r'
  rw [hrk] at e1
  rw [templFr_of_ne hst] at e1; rw [hr', List.append_nil] at e2
  have h1 : templFrames s = A ++ r.frames.map stripF ++ C := e1
  have h2 : templFrames { s with conts := s.conts.set! k r' } = A ++ C := e2
  have hw0' : stripF w0 ∈ r.frames.map stripF := List.mem_map_of_mem hw0
  have hx' : (stripF w0).cellOf l0 = some x := by rw [cellOf_stripF]; exact hx
  intro w hw l hl
  unfold taskFrames at hw
  rw [otherTF_conts_set hk (freshFrO_of_not hst hst')] at hw
  rcases List.mem_append.mp hw with hw | hw
  · exact hF.2.2 _ (by rw [h1]; simp [hw0']) w hw l0 l x hx' hl
  · rw [h2] at hw
    have hp := hF.2.1
    rw [h1, List.pairwise_append, List.pairwise_append] at hp
    rcases List.mem_append.mp hw with hw | hw
    · exact hp.1.2.2 w hw _ hw0' l l0 x hl hx'
    · exact hp.2.2 _ (List.mem_append_right _ hw0') w hw l0 l x hx' hl


/-- The record of a template that the end of a clause drops (stage MM). -/
abbrev dropRec (r : ContRec) : ContRec := { r with frames := [], st := .dropped }

/-- The state after the end of the record `k`, before its template drops. -/
abbrev endRecS (s : State) (k : Nat) (r : ContRec) : State :=
  { s with conts := s.conts.set! k (dropRec r) }

theorem templFr_dropRec (r : ContRec) : templFr (dropRec r) = [] := by
  unfold templFr; rfl

theorem templR_dropRec (r : ContRec) : templR (dropRec r) = [] := by
  unfold templR; rfl

/-- The end of a record that is not fresh keeps the records up to `ContsSameD`. -/
theorem contsSameD_endRec {s : State} {k : Nat} {r : ContRec} (hk : s.conts[k]? = some r)
    (hst : r.st ≠ .fresh) : ContsSameD s (endRecS s k r) := by
  refine ⟨by simp, fun j r0 hj => ?_, otherTF_conts_set hk (freshFrO_of_not hst (by simp)), rfl⟩
  simp only [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
  split
  · rename_i e; subst e
    rw [hk] at hj; cases hj
    simp only [lt_of_getElem? hk, ↓reduceIte]
    exact ⟨_, rfl, .inr ⟨hst, rfl, rfl, rfl⟩⟩
  · exact ⟨r0, hj, .inl (contSame_refl r0)⟩

/-- A frame of the template of a record that is not fresh is a frame of a template. -/
theorem mem_templFrames_of {s : State} {k : Nat} {r : ContRec} (hk : s.conts[k]? = some r)
    (hst : r.st ≠ .fresh) {w : SFrame} (hw : w ∈ r.frames) : stripF w ∈ templFrames s := by
  have hmem : r ∈ s.conts.toList := by
    obtain ⟨hlt, e⟩ := Array.getElem?_eq_some_iff.mp hk
    rw [← e]; exact Array.getElem_mem_toList hlt
  unfold templFrames
  refine List.mem_flatMap.mpr ⟨r, hmem, ?_⟩
  rw [templFr_of_ne hst]
  exact List.mem_map_of_mem hw


/-- The frames `fs` are flat (stage MM): code frames of the bodies of a flat set `S`, with
no views and no owned cells, and `handle` marks whose clauses bind nothing. -/
def FlatTempl (env : Env) (tys : Tys) (ann : BodyId → CellAnn × CellAnn) (fs : List SFrame) :
    Prop :=
  ∃ S, FlatClosed env tys ann S ∧ ∀ w ∈ fs,
    (∃ cf, w = .code cf ∧ cf.body ∈ S ∧ cf.views = [] ∧ cf.owned = []) ∨
    (∃ i c o, w = .handle i c o ∧ ∀ cl ∈ c, cl.binds = [])

/-- The facts of the frame `g` of a template that waits at a `perform` (stage MM,
MM-e4b): the facts of `Parked` that do not read the frames below it, with `FrameF` for
the frame invariant. -/
structure ParkedF (env : Env) (tys : Tys) (B : BodyId → Prop) (ann : BodyId → CellAnn × CellAnn)
    (s : State) (g : Frame) (vk : VTy) : Prop where
  inB : B g.body
  owned : g.owned = []
  /-- No element reference has a value at the terminator (stage EL, `BlockFrag`). -/
  eref : ∀ bd blk c0 i0, env.prog.bodies[g.body]? = some bd → bd.blocks[g.block]? = some blk →
    (ann g.body).1[g.block]? = some (some c0) → (ann g.body).2[g.block]? = some (some i0) →
    erefFree tys bd (i0.run (stmtsInit blk blk.stmts.size)) = true
  pos : ∃ (bd : Body) (blk : Block) (c0 i0 : Cells) (cap : CapOperand) (op : OpIdx)
      (args : Array Operand) (l : LocalId) (n : BlockId) (u : Option BlockId),
    env.prog.bodies[g.body]? = some bd ∧ bd.blocks[g.block]? = some blk ∧
    (ann g.body).1[g.block]? = some (some c0) ∧ (ann g.body).2[g.block]? = some (some i0) ∧
    blk.cleanup = false ∧ g.stmt = blk.stmts.size ∧
    blk.term.kind = .Perform cap op args ⟨l, #[]⟩ n u ∧
    g.pending = some ⟨⟨l, #[]⟩, some n⟩ ∧ g.chain = false ∧ kindOf tys bd l = some vk ∧
    FrameF tys bd s g
      (c0.run (stmtsOps bd blk blk.stmts.size))
      ((i0.run (stmtsInit blk blk.stmts.size)).run (blk.term.kind.initOps bd.ret))

/-- The facts of the frame `g` of a template that waits for body `b` (stage MM, MM-e4b):
the facts of `Waits` that do not read the frames below it, with `FrameF`. -/
structure WaitsF (env : Env) (tys : Tys) (B : BodyId → Prop) (ann : BodyId → CellAnn × CellAnn)
    (s : State) (g : Frame) (b : BodyId) : Prop where
  inB : B g.body
  owned : g.owned = []
  /-- The terminator of the block makes the frame of `b` (stage X). -/
  edge : ∀ bd blk, env.prog.bodies[g.body]? = some bd → bd.blocks[g.block]? = some blk →
    TermEdge env tys bd g.body blk.term.kind b
  /-- No element reference that is no item reference has a value at the terminator
  (stages EL and C2, `BlockFrag`). -/
  eref : ∀ bd blk c0 i0, env.prog.bodies[g.body]? = some bd → bd.blocks[g.block]? = some blk →
    (ann g.body).1[g.block]? = some (some c0) → (ann g.body).2[g.block]? = some (some i0) →
    erefFreeL tys bd (i0.run (stmtsInit blk blk.stmts.size)) = true
  pos : ∃ (bd : Body) (blk : Block) (c0 i0 : Cells) (args : Array Operand) (l : LocalId)
      (n : BlockId) (cb : Body),
    env.prog.bodies[g.body]? = some bd ∧ bd.blocks[g.block]? = some blk ∧
    (ann g.body).1[g.block]? = some (some c0) ∧ (ann g.body).2[g.block]? = some (some i0) ∧
    blk.cleanup = false ∧ g.stmt = blk.stmts.size ∧ WTerm env b g.body blk.term.kind args l n ∧
    g.pending = some ⟨⟨l, #[]⟩, some n⟩ ∧ g.chain = false ∧ env.prog.bodies[b]? = some cb ∧
    RetOk tys cb bd l ∧
    FrameF tys bd s g
      (c0.run (stmtsOps bd blk blk.stmts.size))
      ((i0.run (stmtsInit blk blk.stmts.size)).run (args.toList.flatMap Operand.initOps))

/-- The chain of the frames `Q` of a template down to its `handle` mark `.handle i c o`
(stage MM, MM-e4b): code frames that wait (`WaitsF`), then the facts of `MarkOk` that do
not read the frame below the mark. -/
def ChainT (env : Env) (tys : Tys) (B : BodyId → Prop) (ann : BodyId → CellAnn × CellAnn)
    (s : State) (i : Nat) (c : List Clause) (o : HEnv) : BodyId → HEnv → List SFrame → Prop
  | b, h, [] => (∀ cl ∈ c, cl.binds = []) ∧ ∃ bl, MarkOk env tys B ann s h i c o o b (fun _ => True) bl
  | b, h, .code g :: Q => WaitsF env tys B ann s g b ∧ h = g.henv ∧ ChainT env tys B ann s i c o g.body g.henv Q
  | _, _, _ => False

/-- The facts of a template `fs` (stage MM, MM-e4b): the frame `f0` that waits at the
`perform`, then the frames `Q` and the `handle` mark. The frames are flat. A `resume`
of the record copies them, and the copies get the frame invariant (`FrameF.copy`). -/
def TParked (env : Env) (tys : Tys) (B : BodyId → Prop) (ann : BodyId → CellAnn × CellAnn)
    (s : State) (fs : List SFrame) : Prop :=
  ∃ (f0 : Frame) (Q : List SFrame) (i : Nat) (c : List Clause) (o : HEnv) (vk : VTy),
    fs = .code f0 :: (Q ++ [.handle i c o]) ∧ FlatTempl env tys ann fs ∧
    ParkedF env tys B ann s f0 vk ∧ (∀ p ∈ f0.henv, p.2 < s.nextId) ∧
    ChainT env tys B ann s i c o f0.body f0.henv Q

/-- Each template of `s` has the facts of `TParked` (stage MM, MM-e4b). -/
def TemplsP (env : Env) (tys : Tys) (B : BodyId → Prop) (ann : BodyId → CellAnn × CellAnn)
    (s : State) : Prop :=
  ∀ (k : Nat) (r : ContRec), s.conts[k]? = some r → templR r ≠ [] →
    TParked env tys B ann s (templR r)

/-- `ParkedF` in a new state where the cells of the frame keep their values or shapes. -/
theorem ParkedF.keep {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s s' : State} {g : Frame} {vk : VTy}
    (h : ParkedF env tys B ann s g vk)
    (hh : ∀ (l : LocalId) (a : Addr), (SFrame.code g).ownCell l = some a →
      Keeps s s' a ∧ s'.kept.getD a false = s.kept.getD a false) :
    ParkedF env tys B ann s' g vk := by
  obtain ⟨hB, hwo, her, bd, blk, c0, i0, cap, op, args, l, n, u, h1, h2, h3, h4, h0, h5, h6,
    h7, h8, h11, hinv⟩ := h
  exact ⟨hB, hwo, her, bd, blk, c0, i0, cap, op, args, l, n, u, h1, h2, h3, h4, h0, h5, h6,
    h7, h8, h11, hinv.keep fun l a hf ha => hh l a (ownCell_code (hinv.notLent hf) ha)⟩

/-- `WaitsF` in a new state where the cells of the frame keep their values or shapes. -/
theorem WaitsF.keep {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s s' : State} {g : Frame} {b : BodyId}
    (h : WaitsF env tys B ann s g b)
    (hh : ∀ (l : LocalId) (a : Addr), (SFrame.code g).ownCell l = some a →
      Keeps s s' a ∧ s'.kept.getD a false = s.kept.getD a false) :
    WaitsF env tys B ann s' g b := by
  obtain ⟨hB, hwo, hed, her, bd, blk, c0, i0, args, l, n, cb, h1, h2, h3, h4, h0, h5, h6,
    h7, h8, h11, h12, hinv⟩ := h
  exact ⟨hB, hwo, hed, her, bd, blk, c0, i0, args, l, n, cb, h1, h2, h3, h4, h0, h5, h6,
    h7, h8, h11, h12, hinv.keep fun l a hf ha => hh l a (ownCell_code (hinv.notLent hf) ha)⟩

/-- A body whose site binds are empty has no upvar local (stage MM). -/
theorem noUp_of_binds {cb : Body} {f : Frame} (h : siteBinds cb f = []) (l : LocalId) :
    upOf cb l = none := by
  have e := siteBinds_lookup cb f l
  rw [h] at e
  by_cases hl : l < cb.locals.size
  · simp only [hl, ↓reduceIte] at e
    cases e' : upOf cb l with
    | none => rfl
    | some x => rw [e'] at e; simp at e
  · simp [upOf, Array.getElem?_eq_none (Nat.not_lt.mp hl)]

/-- A body with no upvar local has no site binds at any frame (stage MM). -/
theorem siteBinds_noUp {cb : Body} {f : Frame} (h : ∀ l, upOf cb l = none) :
    siteBinds cb f = [] := by
  simp [siteBinds, sitePairs_eq, pairsA, h]

/-- The clauses of a mark with no binds are good in each state, with any frames below
(stage MM): their bodies have no upvar local. -/
theorem clausesOk_flat {env : Env} {tys : Tys} {s s' : State} {hd : HandlerDecl}
    {c : List Clause} {bl bl' : List SFrame} {w : SFrame} (h : ClausesOk env tys s hd c bl)
    (hf : ∀ cl ∈ c, cl.binds = []) (hw : w ∈ bl') : ClausesOk env tys s' hd c bl' := by
  obtain ⟨g0, hc, -, -⟩ := h
  have hnu : ∀ p ∈ hd.clauses.toList, ∀ cbb, env.prog.bodies[p.2]? = some cbb →
      ∀ l, upOf cbb l = none := by
    intro p hp cbb hb l
    have hm : ({ op := p.1, body := p.2, binds := bodyBinds env p.2 g0 } : Clause) ∈ c := by
      rw [hc, siteClauses, foldl_snoc_map]; simp only [List.nil_append, List.mem_map]
      exact ⟨p, hp, rfl⟩
    have e := hf _ hm
    simp only [bodyBinds, hb] at e
    exact noUp_of_binds e l
  let g1 : Frame := { g0 with cells := #[], views := [] }
  refine ⟨g1, ?_, fun p hp cbb hb => ?_, w, hw, fun x a hx => by simp [g1] at hx⟩
  · rw [hc]; unfold siteClauses; rw [foldl_snoc_map, foldl_snoc_map]
    refine List.map_congr_left fun p hp => ?_
    simp only [bodyBinds]
    cases hb : env.prog.bodies[p.2]? with
    | none => rfl
    | some cbb =>
      simp only [siteBinds_noUp (hnu p hp cbb hb)]
  · have hn := hnu p hp cbb hb
    exact { site := fun l x hl => by rw [hn l] at hl; cases hl
            src := fun l₁ _ x h1 _ => by rw [hn l₁] at h1; cases h1
            val := fun l x a hl _ => by rw [hn l] at hl; cases hl
            distinct := fun x₁ _ a h1 _ => by simp [g1] at h1 }

/-- `MarkOk` of a mark with no binds in a new state with more ids, with any frames below
(stage MM). -/
theorem MarkOk.flat {env : Env} {tys : Tys} {B : BodyId → Prop} {ann : BodyId → CellAnn × CellAnn}
    {s s' : State} {h : HEnv} {i : Nat} {c : List Clause} {o gh : HEnv} {b : BodyId}
    {W : BodyId → Prop} {bl bl' : List SFrame} {w : SFrame}
    (hm : MarkOk env tys B ann s h i c o gh b W bl) (hf : ∀ cl ∈ c, cl.binds = [])
    (hn : s.nextId ≤ s'.nextId) (hw : w ∈ bl') : MarkOk env tys B ann s' h i c o gh b W bl' := by
  obtain ⟨hid, hd, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hm
  exact ⟨hid, hd, h1, h2, clausesOk_flat h3 hf hw, h4, h5, Nat.lt_of_lt_of_le h6 hn, h7, h8, h9⟩

/-- The frames below a mark of `MarkOk` are not empty. -/
theorem MarkOk.below {env : Env} {tys : Tys} {B : BodyId → Prop} {ann : BodyId → CellAnn × CellAnn}
    {s : State} {h : HEnv} {i : Nat} {c : List Clause} {o gh : HEnv} {b : BodyId}
    {W : BodyId → Prop} {bl : List SFrame} (hm : MarkOk env tys B ann s h i c o gh b W bl) :
    ∃ w, w ∈ bl := by
  obtain ⟨_, _, _, _, ⟨_, _, _, w, hw, _⟩, _⟩ := hm
  exact ⟨w, hw⟩

/-- `ChainT` in a new state where the cells of the frames keep their values or shapes. -/
theorem ChainT.keep {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s s' : State} {i : Nat} {c : List Clause} {o : HEnv}
    (hn : s.nextId ≤ s'.nextId) :
    ∀ (Q : List SFrame) (b : BodyId) (h : HEnv), ChainT env tys B ann s i c o b h Q →
      (∀ w ∈ Q, ∀ (l : LocalId) (a : Addr), w.ownCell l = some a →
        Keeps s s' a ∧ s'.kept.getD a false = s.kept.getD a false) →
      ChainT env tys B ann s' i c o b h Q
  | [], _, _, ⟨hf, bl, hc⟩, _ => ⟨hf, bl, (let ⟨_, hw⟩ := hc.below; hc.flat hf hn hw)⟩
  | .code _ :: Q, _, _, ⟨hw, he, hc⟩, hh =>
    ⟨hw.keep (hh _ (List.mem_cons_self ..)), he,
      ChainT.keep hn Q _ _ hc fun w hw => hh w (List.mem_cons_of_mem _ hw)⟩
  | .handle .. :: _, _, _, hc, _ => hc.elim
  | .clause .. :: _, _, _, hc, _ => hc.elim
  | .scope .. :: _, _, _, hc, _ => hc.elim
  | .timeout .. :: _, _, _, hc, _ => hc.elim
  | .sim .. :: _, _, _, hc, _ => hc.elim
  | .unwind .. :: _, _, _, hc, _ => hc.elim

/-- `TParked` in a new state where the cells of the frames keep their values or shapes. -/
theorem TParked.keep {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s s' : State} {fs : List SFrame}
    (h : TParked env tys B ann s fs)
    (hh : ∀ w ∈ fs, ∀ (l : LocalId) (a : Addr), w.ownCell l = some a →
      Keeps s s' a ∧ s'.kept.getD a false = s.kept.getD a false)
    (hn : s.nextId ≤ s'.nextId) : TParked env tys B ann s' fs := by
  obtain ⟨f0, Q, i, c, o, vk, rfl, hfl, hpk, hid, hch⟩ := h
  exact ⟨f0, Q, i, c, o, vk, rfl, hfl, hpk.keep (hh _ (List.mem_cons_self ..)),
    fun p hp => Nat.lt_of_lt_of_le (hid p hp) hn,
    hch.keep hn Q _ _ fun w hw => hh w (List.mem_cons_of_mem _ (List.mem_append_left _ hw))⟩

/-- The strip of a frame of the template of a record is a frame of the stripped
template. -/
theorem strip_mem_templFr {r : ContRec} {w : SFrame} (hw : w ∈ templR r) :
    stripF w ∈ templFr r := by
  rw [templFr_eq]; exact List.mem_map_of_mem hw

/-- A frame of the template of a record is a frame of the templates. -/
theorem mem_templFrames_fr {s : State} {k : Nat} {r : ContRec} (hk : s.conts[k]? = some r)
    {w : SFrame} (hw : w ∈ templFr r) : w ∈ templFrames s := by
  have hmem : r ∈ s.conts.toList := by
    obtain ⟨hlt, e⟩ := Array.getElem?_eq_some_iff.mp hk
    rw [← e]; exact Array.getElem_mem_toList hlt
  exact List.mem_flatMap.mpr ⟨r, hmem, hw⟩

/-- With no template frame, each record has no template. -/
theorem templFr_nil_of {s : State} (h : templFrames s = []) {k : Nat} {r : ContRec}
    (hk : s.conts[k]? = some r) : templFr r = [] :=
  List.eq_nil_iff_forall_not_mem.mpr fun w hw => by
    have := mem_templFrames_fr hk hw; rw [h] at this; cases this

theorem TemplsP.of_nil {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} (h : templFrames s = []) :
    TemplsP env tys B ann s :=
  fun _ _ hk hne => absurd ((templFr_nil_iff _).mp (templFr_nil_of h hk)) hne

/-- A step that makes no new template (`TemplBack`) and keeps the cells of the templates
keeps `TemplsP`. -/
theorem TemplsP.keep {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s s' : State} (h : TemplsP env tys B ann s)
    (hb : TemplBack s s')
    (hh : ∀ w ∈ templFrames s, w ∈ templFrames s' → ∀ (l : LocalId) (a : Addr),
      w.cellOf l = some a → Keeps s s' a ∧ s'.kept.getD a false = s.kept.getD a false)
    (hn : s.nextId ≤ s'.nextId) : TemplsP env tys B ann s' := by
  intro k r' hk hne
  obtain ⟨r, hr, e⟩ := hb k r' hk hne
  rw [← e]
  have hp := h k r hr (by rw [e]; exact hne)
  refine hp.keep (fun w hw l a ha => ?_) hn
  rw [← cellOf_stripF] at ha
  exact hh _ (mem_templFrames_fr hr (strip_mem_templFr hw))
    (mem_templFrames_fr hk (strip_mem_templFr (e ▸ hw))) l a ha

/-- The templates of the `multi` continuations are good (stage MM): the flat facts of
all the template frames (`TemplRec`), the facts of `TemplDrop`, a program with a
template has a `multi` operation, and each template has the facts of its frames
(`TemplsP`). -/
def TemplsOk (env : Env) (tys : Tys) (B : BodyId → Prop) (ann : BodyId → CellAnn × CellAnn)
    (s : State) : Prop :=
  TemplRec env s (templRs s) ∧ (templFrames s).Pairwise DisjR ∧
    (templFrames s ≠ [] → HasMulti env) ∧ TemplsP env tys B ann s

/-- The frames of the templates have no cell in common with the frames of the other
tasks (stage MM). `Sep` gives it (`SepT`). -/
def TemplSepO (s : State) : Prop :=
  ∀ w ∈ templFrames s, ∀ w' ∈ otherTaskFrames s, DisjR w w'

theorem TemplSepO.of_nil {s : State} (h : templFrames s = []) : TemplSepO s := by
  intro w hw; rw [h] at hw; cases hw

theorem TemplsOk.toD {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} (h : TemplsOk env tys B ann s)
    (hS : TemplSepO s) : TemplDrop env s := ⟨h.1, h.2.1, hS⟩

/-- With no template, `TemplsOk` holds. -/
theorem TemplsOk.of_nil {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} (h : templFrames s = []) :
    TemplsOk env tys B ann s :=
  ⟨by rw [templRs_nil h]; exact templRec_nil env s, by rw [h]; exact List.Pairwise.nil,
    fun hne => absurd h hne, .of_nil h⟩

/-- A cell that a drop of frames can free is a cell of one of the frames. -/
theorem mem_dropCells {env : Env} {fs : List SFrame} {a : Addr} (h : a ∈ dropCells env fs) :
    ∃ w ∈ fs, ∃ l : LocalId, w.cellOf l = some a := by
  obtain ⟨w, hw, ha⟩ := List.mem_flatMap.mp h
  refine ⟨w, hw, ?_⟩
  cases w with
  | code cf =>
    simp only [ownLocalCells] at ha
    split at ha
    · obtain ⟨l, -, hl⟩ := List.mem_filterMap.mp ha
      split at hl
      · cases hl
      · exact ⟨l, hl⟩
    · cases ha
  | _ => simp [ownLocalCells] at ha

/-- Two maps that agree on a list give the same `filterMap`. -/
theorem filterMap_congr' {α β} {p q : α → Option β} :
    ∀ {xs : List α}, (∀ x ∈ xs, p x = q x) → xs.filterMap p = xs.filterMap q
  | [], _ => rfl
  | x :: xs, h => by
    rw [List.filterMap_cons, List.filterMap_cons, h x (List.mem_cons_self ..),
      filterMap_congr' fun y hy => h y (List.mem_cons_of_mem _ hy)]

/-- `ownPredK` reads only whether a cell holds a value. -/
theorem ownPredK_keep {s s' : State} {bd : Body} {cf : Frame} {l : LocalId}
    (h : ∀ a : Addr, cf.cells[l]? = some (some a) → Keeps s s' a) :
    ownPredK s' bd cf l = ownPredK s bd cf l := by
  unfold ownPredK
  split
  · rfl
  · cases e : cf.cells[l]? with
    | none => rfl
    | some c =>
      cases c with
      | none => rfl
      | some a =>
        simp only
        rcases h a e with hk | ⟨-, w, w', -, h1, h2, -, -⟩
        · rw [hk]
        · rw [h1, h2]

/-- In frames of the copy shape, the cell of a local that is not foreign is an own
cell (stage MM-g): a lent cell is the cell of a foreign local. -/
theorem ownCell_of_shape {env : Env} {fs : List SFrame} (hsh : CopyShape env fs) {cf : Frame}
    {bd : Body} {l : LocalId} {a : Addr} (hw : .code cf ∈ fs) (hb : env.prog.bodies[cf.body]? = some bd)
    (hl : bd.foreign l = false) (ha : cf.cells[l]? = some (some a)) :
    (SFrame.code cf).ownCell l = some a := by
  rcases hsh _ hw with ⟨cf', bd', e, -, -, hb', hlf⟩ | ⟨_, _, _, e, -⟩
  · cases e
    rw [hb] at hb'; cases hb'
    have hn : l ∉ cf.lent := fun h => by rw [hlf l h] at hl; cases hl
    show (if l ∈ cf.lent then none else cf.cells[l]?.join) = some a
    simp only [hn, ↓reduceIte, ha]; rfl
  · cases e

/-- In frames of the copy shape, a cell that a drop can free is an own cell of a frame. -/
theorem mem_dropCells_own {env : Env} {fs : List SFrame} (hsh : CopyShape env fs) {a : Addr}
    (h : a ∈ dropCells env fs) : ∃ w ∈ fs, ∃ l : LocalId, w.ownCell l = some a := by
  obtain ⟨w, hw, ha⟩ := List.mem_flatMap.mp h
  refine ⟨w, hw, ?_⟩
  cases w with
  | code cf =>
    cases hb : env.prog.bodies[cf.body]? with
    | none => simp only [ownLocalCells, hb] at ha; cases ha
    | some bd =>
      simp only [ownLocalCells, hb] at ha
      obtain ⟨l, -, hl⟩ := List.mem_filterMap.mp ha
      cases hf : bd.foreign l with
      | true => simp only [hf, ↓reduceIte] at hl; cases hl
      | false =>
        simp only [hf, Bool.false_eq_true, ↓reduceIte] at hl
        refine ⟨l, ownCell_of_shape hsh hw hb hf ?_⟩
        cases e : cf.cells[l]? with
        | none => rw [e] at hl; cases hl
        | some c => rw [e] at hl; cases c with
          | none => cases hl
          | some x => cases hl; rfl
  | _ => simp [ownLocalCells] at ha

/-- The cells that a copy copies are the same in a state where the cells of the frames
keep their values or shapes. -/
theorem ownedOf_keep {env : Env} {s s' : State} {fs : List SFrame} (hsh : CopyShape env fs)
    (h : ∀ w ∈ fs, ∀ (l : LocalId) (a : Addr), w.ownCell l = some a → Keeps s s' a) :
    ownedOf env s' fs = ownedOf env s fs := by
  unfold ownedOf
  induction fs with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.flatMap_cons]
    rw [ih (fun w' hw' => hsh w' (List.mem_cons_of_mem _ hw'))
      fun w' hw' => h w' (List.mem_cons_of_mem _ hw')]
    congr 1
    cases w with
    | code cf =>
      simp only [copyOwn]
      split
      · rename_i bd hb
        refine filterMap_congr' fun l _ => ?_
        cases hf : bd.foreign l with
        | true => unfold ownPredK; simp only [hf, ↓reduceIte]
        | false =>
          exact ownPredK_keep fun a ha => h _ (List.mem_cons_self ..) l a
            (ownCell_of_shape hsh (List.mem_cons_self ..) hb hf ha)
      · rfl
    | _ => rfl

/-- `TemplRec` holds in a state where the cells of the frames keep their values or
their flat shapes. -/
theorem TemplRec.keep {env : Env} {s s' : State} {fs : List SFrame} (h : TemplRec env s fs)
    (hk : ∀ w ∈ fs, ∀ (l : LocalId) (a : Addr), w.ownCell l = some a → Keeps s s' a) :
    TemplRec env s' fs := by
  obtain ⟨hsh, hnd, hv⟩ := h
  refine ⟨hsh, by rw [ownedOf_keep hsh hk]; exact hnd, fun a ha v hav => ?_⟩
  obtain ⟨w, hw, l, hl⟩ := mem_dropCells_own hsh ha
  rcases hk w hw l a hl with e | ⟨k, w0, w', ⟨-, hf⟩, -, h2, -, hv'⟩
  · exact hv a ha v (e ▸ hav)
  · rw [h2] at hav; cases hav; exact .inl (addrFree_of_flat hf hv')

/-- The `flatMap` of a sublist is a sublist. -/
theorem sublist_flatMap {α β : Type} (f : α → List β) {a b : List α} (h : a.Sublist b) :
    (a.flatMap f).Sublist (b.flatMap f) := by
  induction h with
  | slnil => exact .slnil
  | cons x _ ih => simp only [List.flatMap_cons]; exact ih.trans (List.sublist_append_right _ _)
  | cons_cons x _ ih => simp only [List.flatMap_cons]; exact ih.append_left _

/-- `TemplRec` holds for a sublist of the frames. -/
theorem TemplRec.sub {env : Env} {s : State} {fs fs' : List SFrame} (h : TemplRec env s fs)
    (hs : fs'.Sublist fs) : TemplRec env s fs' := by
  obtain ⟨hsh, hnd, hv⟩ := h
  refine ⟨fun w hw => hsh w (hs.subset hw), hnd.sublist (sublist_flatMap _ hs), fun a ha v hav => ?_⟩
  exact hv a ((sublist_flatMap _ hs).subset ha) v hav

/-- `TemplRec` holds in a state with the same heap. -/
theorem TemplRec.congr {env : Env} {s s' : State} {fs : List SFrame} (h : TemplRec env s fs)
    (hh : s'.heap = s.heap) : TemplRec env s' fs :=
  h.keep fun _ _ _ a _ => keeps_of_eq (by rw [hh])

/-- The template of a record that is not fresh has the facts of `TemplRec`. -/
theorem TemplFacts.rec_of {env : Env} {s : State} (h : TemplFacts env s) {k : Nat} {r : ContRec}
    (hk : s.conts[k]? = some r) (hst : r.st ≠ .fresh) : TemplRec env s r.frames := by
  have hlt : k < s.conts.size := lt_of_getElem? hk
  have hrk : s.conts[k] = r := by
    rw [Array.getElem?_eq_getElem hlt] at hk; cases hk; rfl
  obtain ⟨A, C, e1, -⟩ := flatMap_split templR s.conts k hlt r
  rw [hrk, templR_of_ne hst] at e1
  have h1 : templRs s = A ++ r.frames ++ C := e1
  refine h.1.sub ?_
  rw [h1]
  exact (List.sublist_append_right A r.frames).trans (List.sublist_append_left _ C)

/-- With no template, a settled `multi` record is dropped. -/
theorem settled_dropped_nil {s : State} (h0 : templFrames s = []) {k : Nat}
    {r : ContRec} (hk : s.conts[k]? = some r) (hS : Settled r) (hm : r.multi = true) :
    r.st = .dropped := by
  rcases hS.2 with ⟨e, -⟩ | ⟨-, hd | hne⟩
  · rw [hm] at e; cases e
  · exact hd
  · exfalso
    have hmem : r ∈ s.conts.toList := by
      obtain ⟨hlt, e⟩ := Array.getElem?_eq_some_iff.mp hk
      rw [← e]; exact Array.getElem_mem_toList hlt
    obtain ⟨w, hw⟩ := List.exists_mem_of_ne_nil _ hne
    have : stripF w ∈ templFrames s := by
      unfold templFrames
      refine List.mem_flatMap.mpr ⟨r, hmem, ?_⟩
      rw [templFr_of_ne hS.1]
      exact List.mem_map_of_mem hw
    rw [h0] at this; cases this

/-- In a program with no `multi` operation, a settled `multi` record is dropped. -/
theorem TemplsOk.dropped {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} (h : TemplsOk env tys B ann s)
    (hnm : ¬ HasMulti env) {k : Nat}
    {r : ContRec} (hk : s.conts[k]? = some r) (hS : Settled r) (hm : r.multi = true) :
    r.st = .dropped := by
  refine settled_dropped_nil ?_ hk hS hm
  cases e : templFrames s with
  | nil => rfl
  | cons w ws => exact absurd (h.2.2.1 (by rw [e]; exact List.cons_ne_nil w ws)) hnm

theorem NoFresh.frames {s : State} (h : NoFresh s) : contFrames s = [] := by
  unfold contFrames
  refine List.flatMap_eq_nil_iff.mpr fun r hr => ?_
  obtain ⟨k, hk, e⟩ := List.getElem_of_mem hr
  rw [Array.getElem_toList] at e
  unfold freshFrT freshFr
  split
  · rename_i ho
    have h1 := (h k r (by rw [← e]; exact Array.getElem?_eq_getElem _) (.inr ho)).1
    cases e' : r.st with
    | fresh => exact absurd e' h1
    | _ => rfl
  · rfl

/-- Frame `g` (with the frames `fs` below it) waits at a `perform` in a fresh
continuation (M9 step B.2). A `resume` gives it a value of the shape `vk` in local `l`,
then the frame goes on at block `n`. -/
structure Parked (env : Env) (tys : Tys) (B : BodyId → Prop) (ann : BodyId → CellAnn × CellAnn)
    (s : State) (g : Frame) (fs : List SFrame) (vk : VTy) : Prop where
  views : ∀ bd, env.prog.bodies[g.body]? = some bd → ViewsOk tys bd s g fs
  inB : B g.body
  /-- The frame owns no closure cell (M9 step D: the unwinder drops such cells). -/
  owned : g.owned = []
  /-- A clause frame right above its mark keeps its continuation cell (MM-d1), or the
  mark is of a fresh record (a nested record, stage N). -/
  kont : TopKont env s (waitTop g) fs ∨ ∃ j rest, fs = .clause j :: rest ∧ FreshK s j
  /-- No element reference has a value at the terminator (stage EL, `BlockFrag`). -/
  eref : ∀ bd blk c0 i0, env.prog.bodies[g.body]? = some bd → bd.blocks[g.block]? = some blk →
    (ann g.body).1[g.block]? = some (some c0) → (ann g.body).2[g.block]? = some (some i0) →
    erefFree tys bd (i0.run (stmtsInit blk blk.stmts.size)) = true
  pos : ∃ (bd : Body) (blk : Block) (c0 i0 : Cells) (cap : CapOperand) (op : OpIdx)
      (args : Array Operand) (l : LocalId) (n : BlockId) (u : Option BlockId),
    env.prog.bodies[g.body]? = some bd ∧ bd.blocks[g.block]? = some blk ∧
    (ann g.body).1[g.block]? = some (some c0) ∧ (ann g.body).2[g.block]? = some (some i0) ∧
    blk.cleanup = false ∧ g.stmt = blk.stmts.size ∧
    blk.term.kind = .Perform cap op args ⟨l, #[]⟩ n u ∧
    g.pending = some ⟨⟨l, #[]⟩, some n⟩ ∧ g.chain = false ∧ kindOf tys bd l = some vk ∧
    FrameInv tys bd { s with frames := .code g :: fs } g
      (c0.run (stmtsOps bd blk blk.stmts.size))
      ((i0.run (stmtsInit blk blk.stmts.size)).run (blk.term.kind.initOps bd.ret))

/-- A top frame `g` of `B` with its frame invariant above the frames `fs`: all that the
unwinder needs of a parked frame that never runs again (stage X4). It is a frame that waits
at the mark of an interrupt (U5e), or a frame whose terminator ran `fail` for a child that
failed (`ScopeWait`, `Join`). -/
def DropT (env : Env) (tys : Tys) (B : BodyId → Prop) (s : State) (g : Frame)
    (fs : List SFrame) : Prop :=
  B g.body ∧ g.owned = [] ∧ ∃ bd c i, env.prog.bodies[g.body]? = some bd ∧
    erefFreeL tys bd i = true ∧ FrameInv tys bd { s with frames := .code g :: fs } g c i

theorem Waits.dropT {env : Env} {tys : Tys} {B : BodyId → Prop} {ann : BodyId → CellAnn × CellAnn}
    {s : State} {g : Frame} {fs : List SFrame} {b : BodyId} (h : Waits env tys B ann s g fs b) :
    DropT env tys B s g fs := by
  obtain ⟨bd, blk, c0, i0, args, _, _, _, hb, hbl, hc0, hi0, -, -, -, -, -, -, -, hinv⟩ := h.pos
  exact ⟨h.inB, h.owned, bd, _, _, hb, erefFreeL_mono (h.eref bd blk c0 i0 hb hbl hc0 hi0)
    fun x hx => has_of_initOps _ _ x hx, hinv⟩

/-- A frame that waits at a `Fork` gives the facts that the unwinder needs of a parked frame. -/
theorem ForkWaits.dropT {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} {g : Frame} {fs : List SFrame} {sid : Nat}
    {ts : List Nat} (h : ForkWaits env tys B ann s g fs sid ts) : DropT env tys B s g fs := by
  obtain ⟨bd, blk, c0, i0, _, _, _, _, _, _, hb, hbl, hc0, hi0, -, -, -, -, -, -, -, hinv⟩ := h.pos
  exact ⟨h.inB, h.owned, bd, _, _, hb,
    erefFreeL_of (erefFree_args (h.eref bd blk c0 i0 hb hbl hc0 hi0) _), hinv⟩

/-- The body of a frame that waits at a `Fork` is no leaf body. -/
theorem ForkWaits.not_leaf {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} {g : Frame} {fs : List SFrame} {sid : Nat}
    {ts : List Nat} (h : ForkWaits env tys B ann s g fs sid ts) (hl : LeafB env g.body) : False := by
  obtain ⟨bd, blk, _, _, _, _, _, _, _, _, hb, hblk, -, -, -, -, hkd, -⟩ := h.pos
  have ht := (hl bd hb).2 g.block blk hblk
  rw [hkd] at ht
  rcases ht with ht | ⟨_, _, _, _, _, _, _, _, ht, -⟩ | ⟨_, _, _, _, _, _, _, _, ht, -⟩
  · rcases ht with h | h | h | ⟨_, h⟩ | ⟨_, _, _, h⟩ <;> cases h
  · cases ht
  · cases ht

/-- A frame that waits at a `Fork` is at a `Fork` terminator. -/
theorem ForkWaits.atFork {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} {g : Frame} {fs : List SFrame} {sid : Nat}
    {ts : List Nat} (h : ForkWaits env tys B ann s g fs sid ts) : AtForkT env g := by
  obtain ⟨bd, blk, _, _, sites, branches, l, n, u, _, hb, hblk, -, -, -, -, hkd, -⟩ := h.pos
  exact ⟨bd, blk, sites, branches, _, n, u, hb, hblk, hkd⟩

theorem WaitsK.dropT {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} {g : Frame} {fs : List SFrame} {b : BodyId}
    (h : WaitsK env tys B ann s g fs b) : DropT env tys B s g fs :=
  h.elim Waits.dropT fun ⟨_, _, h⟩ => h.dropT

theorem WaitsK.not_leaf {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} {g : Frame} {fs : List SFrame} {b : BodyId}
    (h : WaitsK env tys B ann s g fs b) (hl : LeafB env g.body) : False :=
  h.elim (fun h => h.not_leaf hl) fun ⟨_, _, h⟩ => h.not_leaf hl

theorem WaitsK.inB {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} {g : Frame} {fs : List SFrame} {b : BodyId}
    (h : WaitsK env tys B ann s g fs b) : B g.body :=
  h.elim Waits.inB fun ⟨_, _, h⟩ => h.inB

theorem WaitsK.owned {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} {g : Frame} {fs : List SFrame} {b : BodyId}
    (h : WaitsK env tys B ann s g fs b) : g.owned = [] :=
  h.elim Waits.owned fun ⟨_, _, h⟩ => h.owned

theorem WaitsK.kont {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} {g : Frame} {fs : List SFrame} {b : BodyId}
    (h : WaitsK env tys B ann s g fs b) : TopKont env s (waitTop g) fs :=
  h.elim Waits.kont fun ⟨_, _, h⟩ => h.kont

theorem WaitsK.views {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} {g : Frame} {fs : List SFrame} {b : BodyId}
    (h : WaitsK env tys B ann s g fs b) :
    ∀ bd, env.prog.bodies[g.body]? = some bd → ViewsOk tys bd s g fs :=
  h.elim Waits.views fun ⟨_, _, h⟩ => h.views

/-- Frame `f` is in the entry block of body `bd`, which is block 0, after `Live`
statements of locals that are not the continuation local (U5g.7 part 3). -/
def LivePre (bd : Body) (f : Frame) : Prop :=
  f.block = bd.entry ∧ bd.entry = 0 ∧ ∀ blk, bd.blocks[f.block]? = some blk →
    ∀ (j : Nat) (hj : j < blk.stmts.size), j < f.stmt →
      ∃ l, blk.stmts[j].kind = .Live l ∧ ∀ t, bd.kont ≠ some (l, t)

/-- The cell of the continuation local of body `bd` in frame `f` holds each fresh
continuation (U5g.7 part 3). -/
def KontFresh (bd : Body) (s : State) (f : Frame) : Prop :=
  ∃ (kl : LocalId) (t : Bool) (a : Addr), bd.kont = some (kl, t) ∧ f.cells[kl]? = some (some a) ∧
    ∀ (k : Nat) (r : ContRec), s.conts[k]? = some r → r.st = .fresh → r.owner = s.cur →
      s.heap[a]? = some (some (.kont k))

/-- The facts of a fresh `multi` continuation (stage MM): the program has a `multi`
operation, the frames of the record are flat, and each `resume` of the clause body `b`
gives a value of the kind `vk` of the result of the `perform`. The frames between the
frame at the `perform` and the `handle` mark are code frames. -/
def FreshMulti (env : Env) (tys : Tys) (ann : BodyId → CellAnn × CellAnn) (b : BodyId)
    (vk : VTy) (fs : List SFrame) : Prop :=
  HasMulti env ∧ FlatTempl env tys ann fs ∧ ResumeAll env tys (ann b).2 b vk ∧
    ∀ (f0 : Frame) (Q : List SFrame) (i : Nat) (c : List Clause) (o : HEnv),
      fs = .code f0 :: (Q ++ [.handle i c o]) → ∀ w ∈ Q, ∃ cf, w = .code cf

/-- `Chain` of the frames below a parked frame, or (stage N) these frames start with the
mark of a fresh record: the parked frame is the clause frame of that record, and it
performed. -/
def ChainF (env : Env) (tys : Tys) (B : BodyId → Prop) (ann : BodyId → CellAnn × CellAnn)
    (s : State) (b : BodyId) (h : HEnv) (ws : List SFrame) : Prop :=
  Chain env tys B ann s b h ws ∨
    ∃ (k : Nat) (g : Frame) (fs : List SFrame), ws = .clause k :: .code g :: fs ∧
      Waits env tys B ann s g fs b ∧ FreshK s k ∧ h = g.henv ∧
      Chain env tys B ann s g.body g.henv fs ∧ ClauseBody env b

/-- The facts of the nested fresh records of frames `F` (stage N), to the depth `n`. The
frames `F` of a fresh record hold no fresh clause mark (`N = []`), or they start with the
clause frame `f1` of a fresh record `j` (it waits at a `perform`) and the mark of `j`.
Then `N` holds the nested frames of `j` and its frames, `ids` holds `j` and the ids of
its nested records, and the facts are the facts of `FreshInv` for `j` that do not read
the top of the stack. The frames below the mark of `j` are `Q1` and then `below`, the
frames below the record of `F`. -/
def NestW (env : Env) (tys : Tys) (B : BodyId → Prop) (ann : BodyId → CellAnn × CellAnn) :
    Nat → State → List SFrame → List SFrame → List Nat → List SFrame → Prop
  | 0, _, _, N, ids, _ => N = [] ∧ ids = []
  | n + 1, s, F, N, ids, below => (N = [] ∧ ids = []) ∨
    ∃ (f1 : Frame) (j : Nat) (Q1 : List SFrame) (r : ContRec) (f0 : Frame) (Q0 : List SFrame)
      (i : Nat) (c : List Clause) (o : HEnv) (N' : List SFrame) (ids' : List Nat) (vk : VTy)
      (bd : Body),
      F = .code f1 :: .clause j :: Q1 ∧ s.conts[j]? = some r ∧ r.st = .fresh ∧
      r.multi = false ∧ r.frames = .code f0 :: (Q0 ++ [.handle i c o]) ∧ N = N' ++ r.frames ∧
      ids = j :: ids' ∧ (∀ x ∈ ids', x < j) ∧ NestW env tys B ann n s r.frames N' ids' (Q1 ++ below) ∧
      env.prog.bodies[f1.body]? = some bd ∧
      (∃ P, P (pendNext f1) ∧ PreRes env tys bd (ann f1.body).2 vk P) ∧
      List.Pairwise Disj (.code f1 :: .clause j :: (N' ++ r.frames ++ Q1 ++ below)) ∧
      Parked env tys B ann s f0 (Q0 ++ .handle i c o :: (Q1 ++ below)) vk ∧
      (∀ p ∈ f0.henv, p.2 < s.nextId) ∧
      ChainF env tys B ann s f0.body f0.henv (Q0 ++ .handle i c o :: (Q1 ++ below)) ∧
      (∃ cl ∈ c, cl.body = f1.body) ∧ (∀ w ∈ Q0, isUnwind w = false) ∧
      Q0.head? ≠ some (.clause j) ∧
      (N' ≠ [] → KontCell bd s f1 j ∧ NestBody env tys bd ∧ f1.block ∈ preRegion bd) ∧
      f1.block < pendNext f1 ∧
      ∀ x, Q0.head? = some (.clause x) → x ∈ ids' ∨ ∃ r', s.conts[x]? = some r' ∧ r'.st ≠ .fresh

/-- The records `ids` are records of the running task (U5g.3). -/
def OwnedIds (s : State) (ids : List Nat) : Prop :=
  ∀ j ∈ ids, ∀ r, s.conts[j]? = some r → r.owner = s.cur

theorem OwnedIds.nil (s : State) : OwnedIds s [] := fun _ h => by cases h

/-- The stack while a clause runs with a fresh continuation (M9 step B.2). The top
frame `f` is the frame of the clause, at a block of its body before the `resume`
(`PreRes`), or the clause can return while the continuation is fresh (`RetAbort`). Below it are the mark of continuation `k` and the frame `g`
that waits at the `handle`. Continuation `k` holds the parked frames: the frame `f0`
that waits at the `perform` (`Parked`), then the frames `Q` and the `handle` mark. These
frames make a chain down to `g`. No two frames of the stack and of the continuations
have a cell in common: in `Disj` order the parked frames are below the clause mark and
above `g`, because a parked frame can have lent cells of `g` or of a frame below it.
The clause is a clause of the mark. At the entry block 0, after `Live` statements only,
the cell of the continuation local holds `k` (`KontCell`). The other fresh records
(stage N) are nested in the frames of `k` (`NestW`, their frames `N` and ids `ids`);
each other record is `Settled`. The ids of the nested records are smaller than `k`.
The mark of `k` is in no other frame list. With nested records, the clause body is a
body of `NestOp` and keeps its continuation local. -/
def FreshInv (env : Env) (tys : Tys) (B : BodyId → Prop) (ann : BodyId → CellAnn × CellAnn)
    (s : State) : Prop :=
  ∃ (f : Frame) (ws : List SFrame) (bd : Body) (k : Nat) (r : ContRec) (f0 : Frame)
    (Q : List SFrame) (i : Nat) (c : List Clause) (o : HEnv) (g : Frame) (fs : List SFrame)
    (vk : VTy) (N : List SFrame) (ids : List Nat) (n : Nat),
    s.frames = .code f :: ws ∧ ws = .clause k :: .code g :: fs ∧ B f.body ∧
    env.prog.bodies[f.body]? = some bd ∧ At env tys bd (ann f.body).1 (ann f.body).2 s f ∧
    f.chain = false ∧ ViewsOk tys bd s f ws ∧ PreMove tys bd s f ∧
    (∀ p ∈ f.henv, p.2 < s.nextId) ∧ f.owned = [] ∧
    List.Pairwise Disj (.code f :: .clause k :: (contFrames s ++ .code g :: fs)) ∧
    ((∃ P, P f.block ∧ PreRes env tys bd (ann f.body).2 vk P) ∨ RetAbort env tys B (ann f.body).2 bd) ∧
    Waits env tys B ann s g fs f.body ∧ f.henv = g.henv ∧
    Chain env tys B ann s g.body g.henv fs ∧
    s.conts[k]? = some r ∧ r.st = .fresh ∧
    (r.multi = false ∨ FreshMulti env tys ann f.body vk r.frames) ∧
    r.frames = .code f0 :: (Q ++ [.handle i c o]) ∧ contFrames s = N ++ r.frames ∧
    (∀ (j : Nat) (r' : ContRec), j ≠ k → j ∉ ids → s.conts[j]? = some r' →
      (r'.st ≠ .fresh ∨ r'.owner = s.cur) → Settled r') ∧
    ((Parked env tys B ann s f0 (Q ++ .handle i c o :: .code g :: fs) vk ∧
        ∀ p ∈ f0.henv, p.2 < s.nextId) ∨
      (DropT env tys B s f0 (Q ++ .handle i c o :: .code g :: fs) ∧ RetAbort env tys B (ann f.body).2 bd)) ∧
    ChainF env tys B ann s f0.body f0.henv (Q ++ .handle i c o :: .code g :: fs) ∧
    (∃ cl ∈ c, cl.body = f.body) ∧ (∀ w ∈ Q, isUnwind w = false) ∧
    (LivePre bd f → KontCell bd s f k) ∧ (HasMulti env → RetT env bd ∨ KontCell bd s f k) ∧
    NestW env tys B ann n s r.frames N ids (.code g :: fs) ∧
    Q.head? ≠ some (.clause k) ∧ (∀ j ∈ ids, j < k) ∧
    (N ≠ [] → KontCell bd s f k ∧ NestBody env tys bd ∧ f.block ∈ preRegion bd ∧
      ¬ HasMulti env ∧ NoTmFn env) ∧
    /- The running task made the record and the nested records (U5g.3). -/
    r.owner = s.cur ∧ OwnedIds s ids

/-- `Waits` with no fact about the continuation cell (U5g.2): a clause frame that waits at
a call before its `resume`, above the mark of a fresh continuation, is in its resume region
but not in its after region, so `TopKont` does not hold for it. -/
structure WaitsN (env : Env) (tys : Tys) (B : BodyId → Prop) (ann : BodyId → CellAnn × CellAnn)
    (s : State) (g : Frame) (fs : List SFrame) (b : BodyId) : Prop where
  views : ∀ bd, env.prog.bodies[g.body]? = some bd → ViewsOk tys bd s g fs
  inB : B g.body
  owned : g.owned = []
  edge : ∀ bd blk, env.prog.bodies[g.body]? = some bd → bd.blocks[g.block]? = some blk →
    TermEdge env tys bd g.body blk.term.kind b
  eref : ∀ bd blk c0 i0, env.prog.bodies[g.body]? = some bd → bd.blocks[g.block]? = some blk →
    (ann g.body).1[g.block]? = some (some c0) → (ann g.body).2[g.block]? = some (some i0) →
    erefFreeL tys bd (i0.run (stmtsInit blk blk.stmts.size)) = true
  pos : ∃ (bd : Body) (blk : Block) (c0 i0 : Cells) (args : Array Operand) (l : LocalId)
      (n : BlockId) (cb : Body),
    env.prog.bodies[g.body]? = some bd ∧ bd.blocks[g.block]? = some blk ∧
    (ann g.body).1[g.block]? = some (some c0) ∧ (ann g.body).2[g.block]? = some (some i0) ∧
    blk.cleanup = false ∧ g.stmt = blk.stmts.size ∧ WTerm env b g.body blk.term.kind args l n ∧
    g.pending = some ⟨⟨l, #[]⟩, some n⟩ ∧ g.chain = false ∧ env.prog.bodies[b]? = some cb ∧
    RetOk tys cb bd l ∧
    FrameInv tys bd { s with frames := .code g :: fs } g
      (c0.run (stmtsOps bd blk blk.stmts.size))
      ((i0.run (stmtsInit blk blk.stmts.size)).run (args.toList.flatMap Operand.initOps))

theorem Waits.toN {env : Env} {tys : Tys} {B : BodyId → Prop} {ann : BodyId → CellAnn × CellAnn}
    {s : State} {g : Frame} {fs : List SFrame} {b : BodyId} (h : Waits env tys B ann s g fs b) :
    WaitsN env tys B ann s g fs b :=
  ⟨h.views, h.inB, h.owned, h.edge, h.eref, h.pos⟩

theorem WaitsN.dropT {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} {g : Frame} {fs : List SFrame} {b : BodyId}
    (h : WaitsN env tys B ann s g fs b) : DropT env tys B s g fs := by
  obtain ⟨bd, blk, c0, i0, args, _, _, _, hb, hbl, hc0, hi0, -, -, -, -, -, -, -, hinv⟩ := h.pos
  exact ⟨h.inB, h.owned, bd, _, _, hb, erefFreeL_mono (h.eref bd blk c0 i0 hb hbl hc0 hi0)
    fun x hx => has_of_initOps _ _ x hx, hinv⟩

/-- A plain callee above a clause frame with a fresh continuation (U5g.2). The top frame
`c` runs a plain body of the fragment (`PlainB`). The frame below is the clause frame `f`
of body `bd`: it waits for `c` at a call of its region before the `resume`, and it goes
on at a block of that region (`PreRes` of `pendNext f`). The other facts are the facts of
`FreshInv` about the record `k`, with `c` on top of the disjoint frames. -/
def FreshCall (env : Env) (tys : Tys) (B : BodyId → Prop) (ann : BodyId → CellAnn × CellAnn)
    (s : State) : Prop :=
  ∃ (c : Frame) (cbd : Body) (f : Frame) (ws : List SFrame) (bd : Body) (k : Nat) (r : ContRec)
    (f0 : Frame) (Q : List SFrame) (i : Nat) (cl : List Clause) (o : HEnv) (g : Frame)
    (fs : List SFrame) (vk : VTy),
    s.frames = .code c :: .code f :: ws ∧ ws = .clause k :: .code g :: fs ∧
    B c.body ∧ env.prog.bodies[c.body]? = some cbd ∧
    At env tys cbd (ann c.body).1 (ann c.body).2 s c ∧ c.chain = false ∧ c.owned = [] ∧
    ViewsOk tys cbd s c (.code f :: ws) ∧ PreMove tys cbd s c ∧ PlainB env c.body ∧
    c.henv = f.henv ∧ (∀ p ∈ c.henv, p.2 < s.nextId) ∧
    B f.body ∧ env.prog.bodies[f.body]? = some bd ∧ WaitsN env tys B ann s f ws c.body ∧
    f.chain = false ∧ (∃ P, P (pendNext f) ∧ PreRes env tys bd (ann f.body).2 vk P) ∧
    List.Pairwise Disj (.code c :: .code f :: .clause k :: (contFrames s ++ .code g :: fs)) ∧
    Waits env tys B ann s g fs f.body ∧ f.henv = g.henv ∧
    Chain env tys B ann s g.body g.henv fs ∧
    s.conts[k]? = some r ∧ r.st = .fresh ∧ r.multi = false ∧
    r.frames = .code f0 :: (Q ++ [.handle i cl o]) ∧ contFrames s = r.frames ∧
    (∀ (j : Nat) (r' : ContRec), j ≠ k → s.conts[j]? = some r' → (r'.st ≠ .fresh ∨ r'.owner = s.cur) → Settled r') ∧
    Parked env tys B ann s f0 (Q ++ .handle i cl o :: .code g :: fs) vk ∧
    (∀ p ∈ f0.henv, p.2 < s.nextId) ∧
    ChainF env tys B ann s f0.body f0.henv (Q ++ .handle i cl o :: .code g :: fs) ∧
    (∃ x ∈ cl, x.body = f.body) ∧ (∀ w ∈ Q, isUnwind w = false) ∧
    Q.head? ≠ some (.clause k) ∧ ¬ HasMulti env ∧ f.block < pendNext f ∧
    (∀ l n, f.pending = some ⟨⟨l, #[]⟩, some n⟩ → tskOf tys bd l = false) ∧ r.owner = s.cur

/-- `DropT` holds in a new state where the cells of the frame have the same contents. -/
theorem dropT_keep {env : Env} {tys : Tys} {B : BodyId → Prop}
    {s s' : State} (g : Frame) (ws : List SFrame) (h : DropT env tys B s g ws)
    (hh : ∀ w ∈ (SFrame.code g :: ws), ∀ (l : LocalId) (a : Addr), w.cellOf l = some a →
      Keeps s s' a ∧ s'.kept.getD a false = s.kept.getD a false)
    (hkc : ∀ a : Addr, s.capture.getD a false = true →
      Keeps s s' a ∧ s'.capture.getD a false = true)
    (hks : s'.kept.size ≤ s'.heap.size) (hown : OwnInv s')
    (hsub : ∀ w ∈ (SFrame.code g :: ws), w ∈ s'.frames ∨ w ∈ contFrames s')
    (hlk : ∀ w ∈ (SFrame.code g :: ws), ∀ (l : LocalId) (a : Addr), w.cellOf l = some a →
      LinKeepAt s s' a)
    (hct : s.conts.size ≤ s'.conts.size := by conts_le)
    (hsc : ScopesKeep s s' := by scopes_le)
    (hob : OthersHoldB s s' := by others_heapB) (hkm : KMineUp s s' := by kmine) :
    DropT env tys B s' g ws := by
  obtain ⟨hB, hwo, bd, c, i, hb, hne, hinv⟩ := h
  refine ⟨hB, hwo, bd, c, i, hb, hne, ?_⟩
  refine inv_keepB (s' := { s' with frames := .code g :: ws }) hinv ⟨ws, rfl⟩ ?_ hks rfl ?_
    (own_subC hown rfl rfl rfl fun a ⟨w, hw, l, hl⟩ =>
      (hsub w hw).elim (fun h => .inl ⟨w, h, l, hl⟩) (fun h => .inr ⟨w, park_of_cont h, l, hl⟩))
    (fun a hc => hkc a hc)
    (fun l' a ha => hlk (.code g) (List.mem_cons_self ..) l' a ((cellOf_code g l' a).mpr ha)) hct hsc
    (fun he => absurd he (erefFreeL_none hne)) fun _ => OthersHoldB.frames hob
  · intro l' a ha
    exact hh (.code g) (List.mem_cons_self ..) l' a ((cellOf_code g l' a).mpr ha)
  · intro w hw l' b hb
    exact (hh w (List.mem_cons_of_mem _ hw) l' b hb).1

/-- A frame that waits keeps its invariant in a new state where its cells and the
cells of the frames below it have the same contents. -/
theorem waits_keepP {env : Env} {tys : Tys} {B : BodyId → Prop} {ann : BodyId → CellAnn × CellAnn}
    {s s' : State} (g : Frame) (ws : List SFrame) (b : BodyId) (h : Waits env tys B ann s g ws b)
    (hh : ∀ w ∈ (SFrame.code g :: ws), ∀ (l : LocalId) (a : Addr), w.cellOf l = some a →
      Keeps s s' a ∧ s'.kept.getD a false = s.kept.getD a false)
    (hkc : ∀ a : Addr, s.capture.getD a false = true →
      Keeps s s' a ∧ s'.capture.getD a false = true)
    (hks : s'.kept.size ≤ s'.heap.size) (hown : OwnInv s')
    (hsub : ∀ w ∈ (SFrame.code g :: ws), w ∈ s'.frames ∨ w ∈ parkFrames s')
    (hlk : ∀ w ∈ (SFrame.code g :: ws), ∀ (l : LocalId) (a : Addr), w.cellOf l = some a →
      LinKeepAt s s' a)
    (hct : s.conts.size ≤ s'.conts.size := by conts_le)
    (hsc : ScopesKeep s s' := by scopes_le)
    (hob : OthersHoldB s s' := by others_heapB) (hkm : KMineUp s s' := by kmine) :
    Waits env tys B ann s' g ws b := by
  obtain ⟨hvw, hB, hwo, htk, hed, her, bd, blk, c0, i0, args, l, n, cb, h1, h2, h3, h4, h0, h5, h6,
    h7, h8, h11, h12, hinv⟩ := h
  refine ⟨fun bd' hb' => views_keep (hvw bd' hb') rfl (fun l a h => .inl ⟨l, h⟩)
      (fun w hw y a hy => (hh w (List.mem_cons_of_mem _ hw) y a hy).1) hkc
      (hot := fun _ => hob),
    hB, hwo, topKont_keep htk fun l' a ha =>
      (hh (.code g) (List.mem_cons_self ..) l' a ((cellOf_code g l' a).mpr ha)).1, hed, her,
    bd, blk, c0, i0, args, l, n, cb, h1, h2, h3, h4, h0, h5, h6,
    h7, h8, h11, h12, ?_⟩
  refine inv_keepB (s' := { s' with frames := .code g :: ws }) hinv ⟨ws, rfl⟩ ?_ hks rfl ?_
    (own_subC hown rfl rfl rfl fun a ⟨w, hw, l, hl⟩ =>
      (hsub w hw).elim (fun h => .inl ⟨w, h, l, hl⟩) (fun h => .inr ⟨w, h, l, hl⟩))
    (fun a hc => hkc a hc)
    (fun l' a ha => hlk (.code g) (List.mem_cons_self ..) l' a ((cellOf_code g l' a).mpr ha)) hct hsc
    (fun he => absurd he (erefFreeL_none (erefFreeL_mono (her bd blk c0 i0 h1 h2 h3 h4)
      fun x hx => has_of_initOps _ _ x hx)))
    fun _ => OthersHoldB.frames hob
  · intro l' a ha
    exact hh (.code g) (List.mem_cons_self ..) l' a ((cellOf_code g l' a).mpr ha)
  · intro w hw l' b hb
    exact (hh w (List.mem_cons_of_mem _ hw) l' b hb).1

/-- `waits_keepP` with the frames of the stack or of a fresh continuation. -/
theorem waits_keep {env : Env} {tys : Tys} {B : BodyId → Prop} {ann : BodyId → CellAnn × CellAnn}
    {s s' : State} (g : Frame) (ws : List SFrame) (b : BodyId) (h : Waits env tys B ann s g ws b)
    (hh : ∀ w ∈ (SFrame.code g :: ws), ∀ (l : LocalId) (a : Addr), w.cellOf l = some a →
      Keeps s s' a ∧ s'.kept.getD a false = s.kept.getD a false)
    (hkc : ∀ a : Addr, s.capture.getD a false = true →
      Keeps s s' a ∧ s'.capture.getD a false = true)
    (hks : s'.kept.size ≤ s'.heap.size) (hown : OwnInv s')
    (hsub : ∀ w ∈ (SFrame.code g :: ws), w ∈ s'.frames ∨ w ∈ contFrames s')
    (hlk : ∀ w ∈ (SFrame.code g :: ws), ∀ (l : LocalId) (a : Addr), w.cellOf l = some a →
      LinKeepAt s s' a)
    (hct : s.conts.size ≤ s'.conts.size := by conts_le)
    (hsc : ScopesKeep s s' := by scopes_le)
    (hob : OthersHoldB s s' := by others_heapB) (hkm : KMineUp s s' := by kmine) :
    Waits env tys B ann s' g ws b :=
  waits_keepP g ws b h hh hkc hks hown (fun w hw => (hsub w hw).imp id park_of_cont) hlk hct hsc hob

theorem ForkTasks.keep {s s' : State} {sid : Nat} {ts : List Nat} {ks : List VTy}
    (h : ForkTasks s sid ts ks) (ht : TasksOld s s') : ForkTasks s' sid ts ks := by
  refine ⟨h.1, h.2.1, fun k t hk => ?_⟩
  obtain ⟨x, hx, hs, hsh⟩ := h.2.2 k t hk
  obtain ⟨x', hx', hs', hsh'⟩ := ht t x hx
  exact ⟨x', hx', hs'.trans hs, hsh'.trans hsh⟩

/-- A frame that waits at a `Fork` keeps its invariant in a new state where its cells and
the cells of the frames below it have the same contents (as `waits_keepP`). -/
theorem forkWaits_keepP {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s s' : State} (g : Frame) (ws : List SFrame)
    (sid : Nat) (ts : List Nat) (h : ForkWaits env tys B ann s g ws sid ts)
    (hh : ∀ w ∈ (SFrame.code g :: ws), ∀ (l : LocalId) (a : Addr), w.cellOf l = some a →
      Keeps s s' a ∧ s'.kept.getD a false = s.kept.getD a false)
    (hkc : ∀ a : Addr, s.capture.getD a false = true →
      Keeps s s' a ∧ s'.capture.getD a false = true)
    (hks : s'.kept.size ≤ s'.heap.size) (hown : OwnInv s')
    (hsub : ∀ w ∈ (SFrame.code g :: ws), w ∈ s'.frames ∨ w ∈ parkFrames s')
    (hlk : ∀ w ∈ (SFrame.code g :: ws), ∀ (l : LocalId) (a : Addr), w.cellOf l = some a →
      LinKeepAt s s' a)
    (hct : s.conts.size ≤ s'.conts.size := by conts_le)
    (hsc : ScopesKeep s s' := by scopes_le)
    (hob : OthersHoldB s s' := by others_heapB) (hkm : KMineUp s s' := by kmine) :
    ForkWaits env tys B ann s' g ws sid ts := by
  obtain ⟨hvw, hB, hwo, htk, her, bd, blk, c0, i0, sites, branches, l, n, u, ks, h1, h2, h3, h4, h0,
    h5, h6, h7, h8, h9, hft, hinv⟩ := h
  refine ⟨fun bd' hb' => views_keep (hvw bd' hb') rfl (fun l a h => .inl ⟨l, h⟩)
      (fun w hw y a hy => (hh w (List.mem_cons_of_mem _ hw) y a hy).1) hkc
      (hot := fun _ => hob),
    hB, hwo, topKont_keep htk fun l' a ha =>
      (hh (.code g) (List.mem_cons_self ..) l' a ((cellOf_code g l' a).mpr ha)).1, her,
    bd, blk, c0, i0, sites, branches, l, n, u, ks, h1, h2, h3, h4, h0, h5, h6, h7, h8, h9,
    hft.keep hsc.2.2.2, ?_⟩
  refine inv_keep (s' := { s' with frames := .code g :: ws }) hinv ⟨ws, rfl⟩ ?_ hks rfl ?_
    (own_subC hown rfl rfl rfl fun a ⟨w, hw, l, hl⟩ =>
      (hsub w hw).elim (fun h => .inl ⟨w, h, l, hl⟩) (fun h => .inr ⟨w, h, l, hl⟩))
    (fun a hc => hkc a hc)
    (fun l' a ha => hlk (.code g) (List.mem_cons_self ..) l' a ((cellOf_code g l' a).mpr ha)) hct hsc
    (fun he => absurd he (erefFree_none (erefFree_args (her bd blk c0 i0 h1 h2 h3 h4) _)))
    (hot := fun he => absurd he (erefFree_none (erefFree_args (her bd blk c0 i0 h1 h2 h3 h4) _)))
  · intro l' a ha
    exact hh (.code g) (List.mem_cons_self ..) l' a ((cellOf_code g l' a).mpr ha)
  · intro w hw l' b hb
    exact (hh w (List.mem_cons_of_mem _ hw) l' b hb).1

/-- `WaitsK` keeps in a new state where the cells of the frames keep their values
(`waits_keepP`, `forkWaits_keepP`). -/
theorem waitsK_keepP {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s s' : State} (g : Frame) (ws : List SFrame) (b : BodyId)
    (h : WaitsK env tys B ann s g ws b)
    (hh : ∀ w ∈ (SFrame.code g :: ws), ∀ (l : LocalId) (a : Addr), w.cellOf l = some a →
      Keeps s s' a ∧ s'.kept.getD a false = s.kept.getD a false)
    (hkc : ∀ a : Addr, s.capture.getD a false = true →
      Keeps s s' a ∧ s'.capture.getD a false = true)
    (hks : s'.kept.size ≤ s'.heap.size) (hown : OwnInv s')
    (hsub : ∀ w ∈ (SFrame.code g :: ws), w ∈ s'.frames ∨ w ∈ parkFrames s')
    (hlk : ∀ w ∈ (SFrame.code g :: ws), ∀ (l : LocalId) (a : Addr), w.cellOf l = some a →
      LinKeepAt s s' a)
    (hct : s.conts.size ≤ s'.conts.size := by conts_le)
    (hsc : ScopesKeep s s' := by scopes_le)
    (hob : OthersHoldB s s' := by others_heapB) (hkm : KMineUp s s' := by kmine) :
    WaitsK env tys B ann s' g ws b :=
  h.elim (fun h => .inl (waits_keepP g ws b h hh hkc hks hown hsub hlk hct hsc hob))
    fun ⟨sid, ts, h⟩ => .inr ⟨sid, ts, forkWaits_keepP g ws sid ts h hh hkc hks hown hsub hlk hct hsc hob⟩

theorem waitsK_keep {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s s' : State} (g : Frame) (ws : List SFrame) (b : BodyId)
    (h : WaitsK env tys B ann s g ws b)
    (hh : ∀ w ∈ (SFrame.code g :: ws), ∀ (l : LocalId) (a : Addr), w.cellOf l = some a →
      Keeps s s' a ∧ s'.kept.getD a false = s.kept.getD a false)
    (hkc : ∀ a : Addr, s.capture.getD a false = true →
      Keeps s s' a ∧ s'.capture.getD a false = true)
    (hks : s'.kept.size ≤ s'.heap.size) (hown : OwnInv s')
    (hsub : ∀ w ∈ (SFrame.code g :: ws), w ∈ s'.frames ∨ w ∈ contFrames s')
    (hlk : ∀ w ∈ (SFrame.code g :: ws), ∀ (l : LocalId) (a : Addr), w.cellOf l = some a →
      LinKeepAt s s' a)
    (hct : s.conts.size ≤ s'.conts.size := by conts_le)
    (hsc : ScopesKeep s s' := by scopes_le)
    (hob : OthersHoldB s s' := by others_heapB) (hkm : KMineUp s s' := by kmine) :
    WaitsK env tys B ann s' g ws b :=
  waitsK_keepP g ws b h hh hkc hks hown (fun w hw => (hsub w hw).imp id park_of_cont) hlk hct hsc hob

/-- A parked frame keeps its invariant in a new state where its cells and the cells
of the frames below it have the same contents (`waits_keep`). -/
theorem parked_keepP {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s s' : State} (g : Frame) (ws : List SFrame) (vk : VTy)
    (h : Parked env tys B ann s g ws vk)
    (hh : ∀ w ∈ (SFrame.code g :: ws), ∀ (l : LocalId) (a : Addr), w.cellOf l = some a →
      Keeps s s' a ∧ s'.kept.getD a false = s.kept.getD a false)
    (hkc : ∀ a : Addr, s.capture.getD a false = true →
      Keeps s s' a ∧ s'.capture.getD a false = true)
    (hks : s'.kept.size ≤ s'.heap.size) (hown : OwnInv s')
    (hsub : ∀ w ∈ (SFrame.code g :: ws), w ∈ s'.frames ∨ w ∈ parkFrames s')
    (hlk : ∀ w ∈ (SFrame.code g :: ws), ∀ (l : LocalId) (a : Addr), w.cellOf l = some a →
      LinKeepAt s s' a)
    (hct : s.conts.size ≤ s'.conts.size := by conts_le)
    (hsc : ScopesKeep s s' := by scopes_le)
    (hfk : ∀ j rest, ws = .clause j :: rest → FreshK s j → FreshK s' j := by
      exact fun _ _ _ h => h.keep (by conts_same))
    (hob : OthersHoldB s s' := by others_heapB) (hkm : KMineUp s s' := by kmine) :
    Parked env tys B ann s' g ws vk := by
  obtain ⟨hvw, hB, hwo, htk, her, bd, blk, c0, i0, cap, op, args, l, n, u, h1, h2, h3, h4, h0, h5, h6,
    h7, h8, h11, hinv⟩ := h
  refine ⟨fun bd' hb' => views_keep (hvw bd' hb') rfl (fun l a h => .inl ⟨l, h⟩)
      (fun w hw y a hy => (hh w (List.mem_cons_of_mem _ hw) y a hy).1) hkc
      (hot := fun _ => hob),
    hB, hwo, htk.imp (fun htk => topKont_keep htk fun l a ha =>
      (hh (.code g) (List.mem_cons_self ..) l a ((cellOf_code g l a).mpr ha)).1)
      (fun ⟨j, rest, e, hf⟩ => ⟨j, rest, e, hfk j rest e hf⟩), her,
    bd, blk, c0, i0, cap, op, args, l, n, u, h1, h2, h3, h4, h0, h5, h6,
    h7, h8, h11, ?_⟩
  refine inv_keep (s' := { s' with frames := .code g :: ws }) hinv ⟨ws, rfl⟩ ?_ hks rfl ?_
    (own_subC hown rfl rfl rfl fun a ⟨w, hw, l, hl⟩ =>
      (hsub w hw).elim (fun h => .inl ⟨w, h, l, hl⟩) (fun h => .inr ⟨w, h, l, hl⟩))
    (fun a hc => hkc a hc)
    (fun l' a ha => hlk (.code g) (List.mem_cons_self ..) l' a ((cellOf_code g l' a).mpr ha)) hct hsc
    (fun he => absurd he (erefFree_none (erefFree_term (her bd blk c0 i0 h1 h2 h3 h4) _ _)))
    (hot := fun he => absurd he (erefFree_none (erefFree_term (her bd blk c0 i0 h1 h2 h3 h4) _ _)))
  · intro l' a ha
    exact hh (.code g) (List.mem_cons_self ..) l' a ((cellOf_code g l' a).mpr ha)
  · intro w hw l' b hb
    exact (hh w (List.mem_cons_of_mem _ hw) l' b hb).1

/-- `parked_keepP` with the frames of the stack or of a fresh continuation. -/
theorem parked_keep {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s s' : State} (g : Frame) (ws : List SFrame) (vk : VTy)
    (h : Parked env tys B ann s g ws vk)
    (hh : ∀ w ∈ (SFrame.code g :: ws), ∀ (l : LocalId) (a : Addr), w.cellOf l = some a →
      Keeps s s' a ∧ s'.kept.getD a false = s.kept.getD a false)
    (hkc : ∀ a : Addr, s.capture.getD a false = true →
      Keeps s s' a ∧ s'.capture.getD a false = true)
    (hks : s'.kept.size ≤ s'.heap.size) (hown : OwnInv s')
    (hsub : ∀ w ∈ (SFrame.code g :: ws), w ∈ s'.frames ∨ w ∈ contFrames s')
    (hlk : ∀ w ∈ (SFrame.code g :: ws), ∀ (l : LocalId) (a : Addr), w.cellOf l = some a →
      LinKeepAt s s' a)
    (hct : s.conts.size ≤ s'.conts.size := by conts_le)
    (hsc : ScopesKeep s s' := by scopes_le)
    (hfk : ∀ j rest, ws = .clause j :: rest → FreshK s j → FreshK s' j := by
      exact fun _ _ _ h => h.keep (by conts_same))
    (hob : OthersHoldB s s' := by others_heapB) (hkm : KMineUp s s' := by kmine) :
    Parked env tys B ann s' g ws vk :=
  parked_keepP g ws vk h hh hkc hks hown (fun w hw => (hsub w hw).imp id park_of_cont) hlk hct hsc
    hfk hob

/-- The views of a frame keep `ViewsOk` with more frames below it. -/
theorem viewsOk_mono {tys : Tys} {bd : Body} {s : State} {f : Frame} {fs fs' : List SFrame}
    (h : ViewsOk tys bd s f fs) (hm : ∀ w ∈ fs, w ∈ fs') : ViewsOk tys bd s f fs' := by
  refine ⟨h.vals, fun l caps hl j hj => ?_, fun l caps hl j hj e b ps he hr hb => ?_⟩
  · rcases h.cells l caps hl j hj with h' | ⟨hnf, ⟨w, hw, y, hy⟩ | hc⟩
    · exact .inl h'
    · exact .inr ⟨hnf, .inl ⟨w, hm w hw, y, hy⟩⟩
    · exact .inr ⟨hnf, .inr hc⟩
  · obtain ⟨hnf, w, hw, y, hy⟩ := h.refs l caps hl j hj e b ps he hr hb
    exact ⟨hnf, w, hm w hw, y, hy⟩

/-- A frame that waits keeps `Waits` with more frames below it, when each of these
frames is a frame of the stack or of a continuation (M9 step B.2). -/
theorem waits_mono {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} {g : Frame} {fs fs' : List SFrame}
    {b : BodyId} (h : Waits env tys B ann s g fs b) (hm : ∀ w ∈ fs, w ∈ fs')
    (hhd : fs'.head? = fs.head?)
    (hown : OwnInv s) (hsub : ∀ w ∈ SFrame.code g :: fs', w ∈ s.frames ∨ w ∈ contFrames s) :
    Waits env tys B ann s g fs' b := by
  obtain ⟨hvw, hB, hwo, htk, hed, her, bd, blk, c0, i0, args, l, n, cb, h1, h2, h3, h4, h0, h5, h6,
    h7, h8, h11, h12, hinv⟩ := h
  refine ⟨fun bd' hb' => viewsOk_mono (hvw bd' hb') hm, hB, hwo, topKont_head htk hhd, hed, her,
    bd, blk, c0, i0, args, l, n, cb,
    h1, h2, h3, h4, h0, h5, h6, h7, h8, h11, h12, ?_⟩
  refine inv_keepT (s' := { s with frames := .code g :: fs' }) hinv ⟨fs', rfl⟩
    (fun _ _ _ => ⟨keeps_of_eq rfl, rfl⟩) hinv.ksz
    (fun a ⟨w, hw, y, hy⟩ => ⟨w, hm w hw, y, hy⟩) (fun _ _ _ _ _ => keeps_of_eq rfl)
    (own_subC hown rfl rfl rfl fun a ⟨w, hw, l, hl⟩ =>
      (hsub w hw).elim (fun h => .inl ⟨w, h, l, hl⟩) (fun h => .inr ⟨w, park_of_cont h, l, hl⟩))
    (fun _ hc => ⟨keeps_of_eq rfl, hc⟩) (fun _ _ _ => linKeepAt_of_eq rfl) (Nat.le_refl _)

/-- A mark keeps `MarkOk` when the next id does not get smaller and the cells of the frames
below keep their values. -/
theorem MarkOk.keep {env : Env} {tys : Tys} {B : BodyId → Prop} {ann : BodyId → CellAnn × CellAnn}
    {s s' : State} {h : HEnv} {i : Nat} {c : List Clause} {o gh : HEnv} {b : BodyId}
    {W W' : BodyId → Prop} {bl bl' : List SFrame} (hm : MarkOk env tys B ann s h i c o gh b W bl)
    (hn : s.nextId ≤ s'.nextId)
    (hk : ∀ w ∈ bl, ∀ (x : LocalId) (a : Addr), w.cellOf x = some a → Keeps s s' a)
    (hs : ∀ w ∈ bl, w ∈ bl')
    (hw : ∀ b', W b' → W' b') :
    MarkOk env tys B ann s' h i c o gh b W' bl' := by
  obtain ⟨hid, hd, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hm
  exact ⟨hid, hd, h1, h2, h3.keep hk hs, h4, h5, Nat.lt_of_lt_of_le h6 hn, h7, h8,
    fun b' hb' => hw b' (h9 b' hb')⟩

/-- The frame below a mark waits for the handled body. -/
theorem MarkOk.waits {env : Env} {tys : Tys} {B : BodyId → Prop} {ann : BodyId → CellAnn × CellAnn}
    {s : State} {h : HEnv} {i : Nat} {c : List Clause} {o gh : HEnv} {b : BodyId}
    {W : BodyId → Prop} {bl : List SFrame} (hm : MarkOk env tys B ann s h i c o gh b W bl) :
    W b := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, h9⟩ := hm
  exact h9 b (.inl rfl)

/-- The default proof that the record of the running task has the same bottom frame. -/
syntax "root_eq" : tactic
macro_rules
  | `(tactic| root_eq) => `(tactic| first
    | rfl
    | (simp [RootOf]; done)
    | (simp_all [RootOf]; done))

/-- The default proof that a step keeps the bottom frame of the record of the running
task (`RootFits`, M10 part 3). -/
syntax "root_keep" : tactic
macro_rules
  | `(tactic| root_keep) => `(tactic| first
    | exact fun h => h
    | exact fun h => RootFits.of_eq h (by simp [RootOf]; done)
    | exact fun h => RootFits.of_eq h (by simp_all [RootOf]; done))
macro_rules
  | `(tactic| root_keep) => `(tactic| exact fun h => RootFits.of_eq h (Calm.rootOf ‹_›))
macro_rules
  | `(tactic| root_keep) => `(tactic| exact fun h => RootFits.of_eq h (CalmP.rootOf ‹_›))
macro_rules
  | `(tactic| root_keep) => `(tactic| exact fun h => RootFits.of_eq h (Still.rootOf ‹_›))
macro_rules
  | `(tactic| root_keep) => `(tactic| exact fun h => RootFits.of_eq h (StillD.rootOf ‹_›))

/-- A frame of an unwinding keeps `FrameU` when each of its cells keeps its value or a
value of a flat shape, and the child tasks stay child tasks. -/
theorem frameU_keep {env : Env} {s s' : State} {g : Frame} (h : FrameU env s g)
    (hk : ∀ (l : LocalId) (a : Addr), g.cells[l]? = some (some a) → Keeps s s' a)
    (hl : ∀ (l : LocalId) (a : Addr), g.cells[l]? = some (some a) → LinKeepAt s s' a := by
      lin_keep)
    (hz : ∀ t, ResT s t → ResT s' t := by first | exact fun _ h => h | exact MarksLe.tsk (by marks_le))
    (hkm : KMineUp s s' := by first | kmine | exact MarksLe.km (by marks_le))
    (hc : s.conts.size ≤ s'.conts.size := by first | assumption | conts_le) :
    FrameU env s' g := by
  refine ⟨h.body, h.noRegion, h.owned, fun l a ha => ?_, h.distinct, h.lent, fun l a k ha hv => ?_⟩
  · obtain ⟨v, hv, hn, hln⟩ := h.cells l a ha
    rcases hk l a ha with e | ⟨k, w, w', ⟨-, hfl⟩, -, hw', -, hok⟩
    · exact ⟨v, by rw [e]; exact hv, cellU_keep hn (hl l a ha) hv hz, hln⟩
    · have hx := noLinT_of_noLinD _ _ (noLin_of_valOk' hok hfl)
      exact ⟨w', hw', .inl hx, fun _ => hx⟩
  · rcases hk l a ha with e | ⟨k', w, w', ⟨-, hfl⟩, -, hw', -, hok⟩
    · obtain ⟨hlt, hm⟩ := h.kmine l a k ha (by rw [← e]; exact hv)
      exact ⟨Nat.lt_of_lt_of_le hlt hc, hkm k hlt hm⟩
    · rw [hv] at hw'; cases hw'
      exact absurd rfl (noKont_of_valOk hok hfl k)

theorem MarkU.keepSz {s s' : State} {w : SFrame} (h : MarkU s w)
    (hc : s.conts.size ≤ s'.conts.size) (hz : MarksLe s s') : MarkU s' w := by
  rcases h with hm | ⟨k, r, hw, hr, hkm⟩ | hm | ⟨si, hw, hs⟩ | ⟨sid, sc, hw, hs, ho⟩ |
    ⟨sid, ts, h, sc, hw, hs, ho⟩
  · exact .inl hm
  · have hk : k < s'.conts.size := Nat.lt_of_lt_of_le (lt_of_getElem? hr) hc
    exact .inr (.inl ⟨k, _, hw, Array.getElem?_eq_getElem hk, hz.km k (lt_of_getElem? hr) hkm⟩)
  · exact .inr (.inr (.inl hm))
  · exact .inr (.inr (.inr (.inl ⟨si, hw, Nat.lt_of_lt_of_le hs hz.sims⟩)))
  · obtain ⟨sc', h1, h2⟩ := hz.scps sid sc hs ho
    exact .inr (.inr (.inr (.inr (.inl ⟨sid, sc', hw, h1, h2⟩))))
  · obtain ⟨sc', h1, h2⟩ := hz.scps sid sc hs ho
    exact .inr (.inr (.inr (.inr (.inr ⟨sid, ts, h, sc', hw, h1, h2⟩))))

/-- The frame rule for `FramesUS`: the cells of the frames keep their values. -/
theorem FramesUS.keep {env : Env} {s s' : State} {W : List SFrame} (h : FramesUS env s W)
    (hk : ∀ w ∈ W, ∀ (l : LocalId) (a : Addr), w.cellOf l = some a → Keeps s s' a ∧ LinKeepAt s s' a)
    (hc : s.conts.size ≤ s'.conts.size) (hz : MarksLe s s') :
    FramesUS env s' W := by
  refine ⟨h.disj, fun w hw => ?_, h.lentIn⟩
  rcases h.each w hw with ⟨f, rfl, hf⟩ | hm
  · exact .inl ⟨f, rfl, frameU_keep hf (fun l a ha => (hk _ hw l a ((cellOf_code f l a).mpr ha)).1)
      (fun l a ha => (hk _ hw l a ((cellOf_code f l a).mpr ha)).2) hz.tsk hz.km hc⟩
  · exact .inr (hm.keepSz hc hz)

/-- The frame rule for `OnAbBase`: the cells of the unwinding frame and of the frames below
keep their values. -/
theorem OnAbBase.keep {env : Env} {B : BodyId → Prop} {s s' : State} {b : BodyId} {he : HEnv}
    {W : List SFrame} {ab : List Val} {af : After} {p : Bool} {k : List Nat}
    {rest : List SFrame} (h : OnAbBase env B s b he W ab p k rest)
    (hk : ∀ w ∈ SFrame.unwind W ab af p k :: rest, ∀ (l : LocalId) (a : Addr),
      w.cellOf l = some a → Keeps s s' a ∧ LinKeepAt s s' a)
    (hc : s.conts.size ≤ s'.conts.size) (hz : MarksLe s s') :
    OnAbBase env B s' b he W ab p k rest := by
  obtain ⟨h1, h2, h3, h4, h5, hU, hl, hbf, hlf⟩ := h
  refine ⟨h1, h2.mono hz.tsk, h3, h4, h5, hU.keep (fun w hw l a ha => ?_) hc hz, hl, hbf, hlf⟩
  rcases List.mem_append.mp hw with hw | hw
  · rcases hU.each w (List.mem_append_left _ hw) with ⟨f, rfl, -⟩ | hm
    · obtain ⟨l', hl'⟩ := cellOf_unwind_of_mem (ab := ab) (af := af) (p := p) (k := k) hw ha
      exact hk _ (List.mem_cons_self ..) l' a hl'
    · rw [hm.no_cell] at ha; cases ha
  · rcases hU.each w (List.mem_append_right _ hw) with ⟨f, rfl, -⟩ | hm
    · obtain ⟨w', hw', l', hl'⟩ := cellOf_unwList hw ha
      exact hk w' (List.mem_cons_of_mem _ hw') l' a hl'
    · rw [hm.no_cell] at ha; cases ha

/-- The expired ids do not grow: the default proof of `chain_keep` (U5f.2b). In a step of
a task no timer fires. -/
syntax "exp_le" : tactic
macro_rules
  | `(tactic| exp_le) => `(tactic| first
    | exact fun _ h => h
    | assumption
    | exact StillD.exp ‹_›
    | (intro _ h; simp_all; done))

/-- The frames of a chain keep their invariants in a new state where their cells
have the same contents. -/
theorem chain_keep {env : Env} {tys : Tys} {B : BodyId → Prop} {ann : BodyId → CellAnn × CellAnn}
    {s s' : State} : (ws : List SFrame) → (b : BodyId) → (he : HEnv) →
    (h : Chain env tys B ann s b he ws) →
    (hh : ∀ w ∈ ws, ∀ (l : LocalId) (a : Addr), w.cellOf l = some a →
      Keeps s s' a ∧ s'.kept.getD a false = s.kept.getD a false) →
    (hkc : ∀ a : Addr, s.capture.getD a false = true →
      Keeps s s' a ∧ s'.capture.getD a false = true) →
    (hks : s'.kept.size ≤ s'.heap.size) → (hown : OwnInv s') →
    (hsub : ∀ w ∈ ws, w ∈ s'.frames ∨ w ∈ contFrames s') →
    (hlk : ∀ w ∈ ws, ∀ (l : LocalId) (a : Addr), w.cellOf l = some a → LinKeepAt s s' a := by
      lin_keep) →
    (hct : s.conts.size ≤ s'.conts.size := by conts_le) →
    (hnid : s.nextId ≤ s'.nextId := by nid_le) →
    (hcs : ∀ j h, ClauseDone s j h → ClauseDone s' j h := by exact fun _ _ h => h.keep (by conts_same)) →
    (hsco : ScopesKeep s s' := by scopes_le) →
    (hrf : RootFits s (botBody b ws) → RootFits s' (botBody b ws) := by root_keep) →
    (hsz : s.sims.size ≤ s'.sims.size := by sims_le) →
    (hob : OthersHoldB s s' := by others_heapB) →
    (hkm : KMineUp s s' := by kmine) →
    Chain env tys B ann s' b he ws
  | [], _, _, h, _, _, _, _, _, _, _, _, _, hsco, hrf, _, _, _ => ⟨hrf h.1, h.2.keep hsco⟩
  | .code g :: ws, _, _, ⟨hw, he, hc⟩, hh, hkc, hks, hown, hsub, hlk, hct, hnid, hcs, hsco, hrf, hsz, hob, hkm =>
    ⟨waits_keep g ws _ hw hh hkc hks hown hsub hlk hct hsco hob, he,
      chain_keep ws g.body g.henv hc (fun w hw => hh w (List.mem_cons_of_mem _ hw)) hkc hks hown
        (fun w hw => hsub w (List.mem_cons_of_mem _ hw))
        (fun w hw => hlk w (List.mem_cons_of_mem _ hw)) hct hnid hcs hsco hrf hsz hob hkm⟩
  | .handle i c o :: .code g :: ws, _, _, ⟨hm, hc⟩, hh, hkc, hks, hown, hsub, hlk, hct, hnid, hcs, hsco,
      hrf, hsz, hob, hkm =>
    ⟨hm.keep hnid (fun w hw y a hy => (hh w (List.mem_cons_of_mem _ hw) y a hy).1)
        (fun _ hw => hw) fun _ hw => waits_keep g ws _ hw (fun w hw => hh w (List.mem_cons_of_mem _ hw))
        hkc hks hown (fun w hw => hsub w (List.mem_cons_of_mem _ hw))
        (fun w hw => hlk w (List.mem_cons_of_mem _ hw)) hct hsco hob,
      chain_keep ws g.body g.henv hc
        (fun w hw => hh w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw)))
        hkc hks hown (fun w hw => hsub w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw)))
        (fun w hw => hlk w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw))) hct hnid hcs hsco hrf hsz hob hkm⟩
  | .clause k :: .code g :: ws, _, _, ⟨hw, hcd, he, hc, hcb⟩, hh, hkc, hks, hown, hsub, hlk, hct, hnid,
      hcs, hsco, hrf, hsz, hob, hkm =>
    ⟨waits_keep g ws _ hw (fun w hw => hh w (List.mem_cons_of_mem _ hw)) hkc hks hown
        (fun w hw => hsub w (List.mem_cons_of_mem _ hw))
        (fun w hw => hlk w (List.mem_cons_of_mem _ hw)) hct hsco hob, hcs k _ hcd, he,
      chain_keep ws g.body g.henv hc
        (fun w hw => hh w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw)))
        hkc hks hown (fun w hw => hsub w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw)))
        (fun w hw => hlk w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw))) hct hnid hcs hsco hrf hsz hob hkm, hcb.1,
        hcb.2.keepC hcd hcs fun w hw => hh w (List.mem_cons_of_mem _ hw)⟩
  | .scope _ :: .code g :: ws, _, _, ⟨hw, hsc, he, hc⟩, hh, hkc, hks, hown, hsub, hlk, hct, hnid,
      hcs, hsco, hrf, hsz, hob, hkm =>
    ⟨waits_keep g ws _ hw (fun w hw => hh w (List.mem_cons_of_mem _ hw)) hkc hks hown
        (fun w hw => hsub w (List.mem_cons_of_mem _ hw))
        (fun w hw => hlk w (List.mem_cons_of_mem _ hw)) hct hsco hob, ⟨hsc.1, hsc.2.keep hsco⟩, he,
      chain_keep ws g.body g.henv hc
        (fun w hw => hh w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw)))
        hkc hks hown (fun w hw => hsub w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw)))
        (fun w hw => hlk w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw))) hct hnid hcs hsco hrf hsz hob hkm⟩
  | .timeout _ _ :: .code g :: ws, _, _, ⟨hw, hsc, he, hth, hc⟩, hh, hkc, hks, hown, hsub, hlk, hct, hnid,
      hcs, hsco, hrf, hsz, hob, hkm =>
    ⟨waits_keep g ws _ hw (fun w hw => hh w (List.mem_cons_of_mem _ hw)) hkc hks hown
        (fun w hw => hsub w (List.mem_cons_of_mem _ hw))
        (fun w hw => hlk w (List.mem_cons_of_mem _ hw)) hct hsco hob, hsc, he, hth,
      chain_keep ws g.body g.henv hc
        (fun w hw => hh w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw)))
        hkc hks hown (fun w hw => hsub w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw)))
        (fun w hw => hlk w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw))) hct hnid hcs hsco hrf hsz hob hkm⟩
  | .handle _ _ _ :: [], _, _, h, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => absurd h (by simp [Chain])
  | .handle _ _ _ :: .handle _ _ _ :: _, _, _, h, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => absurd h (by simp [Chain])
  | .handle _ _ _ :: .clause _ :: _, _, _, h, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => absurd h (by simp [Chain])
  | .handle _ _ _ :: .unwind .. :: _, _, _, h, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => absurd h (by simp [Chain])
  | .handle _ _ _ :: .scope _ :: _, _, _, h, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => absurd h (by simp [Chain])
  | .handle _ _ _ :: .timeout .. :: _, _, _, h, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => absurd h (by simp [Chain])
  | .handle _ _ _ :: .sim .. :: _, _, _, h, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => absurd h (by simp [Chain])
  | .handle _ _ _ :: .fork .. :: _, _, _, h, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => absurd h (by simp [Chain])
  | .clause _ :: [], _, _, h, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => absurd h (by simp [Chain])
  | .clause _ :: .handle _ _ _ :: _, _, _, h, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => absurd h (by simp [Chain])
  | .clause _ :: .clause _ :: _, _, _, h, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => absurd h (by simp [Chain])
  | .clause _ :: .unwind .. :: _, _, _, h, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => absurd h (by simp [Chain])
  | .clause _ :: .scope _ :: _, _, _, h, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => absurd h (by simp [Chain])
  | .clause _ :: .timeout .. :: _, _, _, h, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => absurd h (by simp [Chain])
  | .clause _ :: .sim .. :: _, _, _, h, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => absurd h (by simp [Chain])
  | .clause _ :: .fork .. :: _, _, _, h, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => absurd h (by simp [Chain])
  | .unwind W ab af p k :: .code g :: ws, _, _, ⟨hB, hK⟩, hh, hkc, hks, hown, hsub, hlk, hct, hnid,
      hcs, hsco, hrf, hsz, hob, hkm =>
    ⟨hB.keep (fun w hw l a ha => ⟨(hh w hw l a ha).1, hlk w hw l a ha⟩) hct (.of hsco hsz), hK.imp
      (fun ⟨hnu, hK⟩ => ⟨hnu, hK.imp id fun ⟨⟨b', hw, hty, hk⟩, hc⟩ =>
      ⟨⟨b', waitsK_keep g ws _ hw
          (fun w hw => hh w (List.mem_cons_of_mem _ hw)) hkc hks hown
          (fun w hw => hsub w (List.mem_cons_of_mem _ hw))
          (fun w hw => hlk w (List.mem_cons_of_mem _ hw)) hct hsco hob, hty,
          hk.imp (fun ⟨haa, hw1, v, bd, l, n, k', haf, hhe, hbd, hp, hkd, hv⟩ =>
              ⟨haa, waits_keep g ws _ hw1
                (fun w hw => hh w (List.mem_cons_of_mem _ hw)) hkc hks hown
                (fun w hw => hsub w (List.mem_cons_of_mem _ hw))
                (fun w hw => hlk w (List.mem_cons_of_mem _ hw)) hct hsco hob,
                v, bd, l, n, k', haf, fun q hq => Nat.lt_of_lt_of_le (hhe q hq) hnid, hbd, hp, hkd,
                hv⟩)
            id⟩,
        chain_keep ws g.body g.henv hc
          (fun w hw => hh w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw)))
          hkc hks hown (fun w hw => hsub w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw)))
          (fun w hw => hlk w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw))) hct hnid hcs hsco
          hrf hsz hob hkm⟩⟩)
      fun ⟨haf, hca, hfs, hc⟩ => ⟨haf, hca, hfs,
        chain_keep ws _ [] hc
          (fun w hw => hh w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw)))
          hkc hks hown (fun w hw => hsub w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw)))
          (fun w hw => hlk w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw))) hct hnid hcs hsco
          (fun hr => by
            obtain ⟨fs0, af0, rest0, e⟩ := hfs
            rw [e] at hr ⊢
            rw [botBody_unwind _ g.body] at hr ⊢
            rw [← e] at hr ⊢
            exact hrf hr) hsz hob⟩⟩
  | .unwind W ab af p k :: [], _, _, ⟨hB, hK⟩, hh, _, _, _, _, hlk, hct, _, _, hsco, _, hsz, _, _ =>
    ⟨hB.keep (fun w hw l a ha => ⟨(hh w hw l a ha).1, hlk w hw l a ha⟩) hct (.of hsco hsz), hK⟩
  | .unwind W ab af p k :: .handle _ _ _ :: _, _, _, ⟨hB, hK⟩, hh, _, _, _, _, hlk, hct, _, _, hsco, _, hsz, _, _ =>
    ⟨hB.keep (fun w hw l a ha => ⟨(hh w hw l a ha).1, hlk w hw l a ha⟩) hct (.of hsco hsz), hK⟩
  | .unwind W ab af p k :: .clause _ :: _, _, _, ⟨hB, hK⟩, hh, _, _, _, _, hlk, hct, _, _, hsco, _, hsz, _, _ =>
    ⟨hB.keep (fun w hw l a ha => ⟨(hh w hw l a ha).1, hlk w hw l a ha⟩) hct (.of hsco hsz), hK⟩
  | .unwind W ab af p k :: .unwind .. :: _, _, _, ⟨hB, hK⟩, hh, _, _, _, _, hlk, hct, _, _, hsco, _, hsz, _, _ =>
    ⟨hB.keep (fun w hw l a ha => ⟨(hh w hw l a ha).1, hlk w hw l a ha⟩) hct (.of hsco hsz), hK⟩
  | .unwind W ab af p k :: .scope _ :: _, _, _, ⟨hB, hK⟩, hh, _, _, _, _, hlk, hct, _, _, hsco, _, hsz, _, _ =>
    ⟨hB.keep (fun w hw l a ha => ⟨(hh w hw l a ha).1, hlk w hw l a ha⟩) hct (.of hsco hsz), hK⟩
  | .unwind W ab af p k :: .timeout .. :: _, _, _, ⟨hB, hK⟩, hh, _, _, _, _, hlk, hct, _, _, hsco, _, hsz, _, _ =>
    ⟨hB.keep (fun w hw l a ha => ⟨(hh w hw l a ha).1, hlk w hw l a ha⟩) hct (.of hsco hsz), hK⟩
  | .unwind W ab af p k :: .sim .. :: _, _, _, ⟨hB, hK⟩, hh, _, _, _, _, hlk, hct, _, _, hsco, _, hsz, _, _ =>
    ⟨hB.keep (fun w hw l a ha => ⟨(hh w hw l a ha).1, hlk w hw l a ha⟩) hct (.of hsco hsz), hK⟩
  | .unwind W ab af p k :: .fork .. :: _, _, _, ⟨hB, hK⟩, hh, _, _, _, _, hlk, hct, _, _, hsco, _, hsz, _, _ =>
    ⟨hB.keep (fun w hw l a ha => ⟨(hh w hw l a ha).1, hlk w hw l a ha⟩) hct (.of hsco hsz), hK⟩
  | .scope _ :: [], _, _, h, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => absurd h (by simp [Chain])
  | .scope _ :: .handle _ _ _ :: _, _, _, h, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => absurd h (by simp [Chain])
  | .scope _ :: .clause _ :: _, _, _, h, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => absurd h (by simp [Chain])
  | .scope _ :: .unwind .. :: _, _, _, h, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => absurd h (by simp [Chain])
  | .scope _ :: .scope _ :: _, _, _, h, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => absurd h (by simp [Chain])
  | .scope _ :: .timeout .. :: _, _, _, h, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => absurd h (by simp [Chain])
  | .scope _ :: .sim .. :: _, _, _, h, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => absurd h (by simp [Chain])
  | .scope _ :: .fork .. :: _, _, _, h, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => absurd h (by simp [Chain])
  | .timeout _ _ :: [], _, _, h, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => absurd h (by simp [Chain])
  | .timeout _ _ :: .handle _ _ _ :: _, _, _, h, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => absurd h (by simp [Chain])
  | .timeout _ _ :: .clause _ :: _, _, _, h, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => absurd h (by simp [Chain])
  | .timeout _ _ :: .unwind .. :: _, _, _, h, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => absurd h (by simp [Chain])
  | .timeout _ _ :: .scope _ :: _, _, _, h, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => absurd h (by simp [Chain])
  | .timeout _ _ :: .timeout .. :: _, _, _, h, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => absurd h (by simp [Chain])
  | .timeout _ _ :: .sim .. :: _, _, _, h, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => absurd h (by simp [Chain])
  | .timeout _ _ :: .fork .. :: _, _, _, h, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => absurd h (by simp [Chain])
  | .sim _ _ :: .code g :: ws, _, _, ⟨hw, hsc, he, ho, hsi, hc⟩, hh, hkc, hks, hown, hsub, hlk, hct, hnid,
      hcs, hsco, hrf, hsz, hob, hkm =>
    ⟨waits_keep g ws _ hw (fun w hw => hh w (List.mem_cons_of_mem _ hw)) hkc hks hown
        (fun w hw => hsub w (List.mem_cons_of_mem _ hw))
        (fun w hw => hlk w (List.mem_cons_of_mem _ hw)) hct hsco hob, hsc, he, ho,
      Nat.lt_of_lt_of_le hsi hsz,
      chain_keep ws g.body g.henv hc
        (fun w hw => hh w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw)))
        hkc hks hown (fun w hw => hsub w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw)))
        (fun w hw => hlk w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw))) hct hnid hcs hsco hrf hsz hob hkm⟩
  | .sim _ _ :: [], _, _, h, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => absurd h (by simp [Chain])
  | .sim _ _ :: .handle _ _ _ :: _, _, _, h, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => absurd h (by simp [Chain])
  | .sim _ _ :: .clause _ :: _, _, _, h, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => absurd h (by simp [Chain])
  | .sim _ _ :: .unwind .. :: _, _, _, h, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => absurd h (by simp [Chain])
  | .sim _ _ :: .scope _ :: _, _, _, h, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => absurd h (by simp [Chain])
  | .sim _ _ :: .timeout .. :: _, _, _, h, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => absurd h (by simp [Chain])
  | .sim _ _ :: .sim .. :: _, _, _, h, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => absurd h (by simp [Chain])
  | .sim _ _ :: .fork .. :: _, _, _, h, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => absurd h (by simp [Chain])
  | .fork .. :: _, _, _, h, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => absurd h (by simp [Chain])

/-- The kinds of an unwinding below the frame of an `on abort` function (U5f.2b, U5f.4):
a light kind (`UnwKindL`) or a kind on a frame that waits (`UnwKindH`), with no unwinding
frame below; or the inner unwinding of a frame `g` that runs its cleanup chain on an
unwinding (`UnwindValue` of a live linear value), whose frames below are the chain of the
`on abort` function on that outer unwinding. -/
def UnwKinds (env : Env) (tys : Tys) (B : BodyId → Prop) (ann : BodyId → CellAnn × CellAnn)
    (s : State) (b : BodyId) (_W : List SFrame) (af : After) (rest : List SFrame) : Prop :=
  (NoU rest ∧ (UnwKindL env tys B af rest ∨
    ∃ g fs, rest = .code g :: fs ∧ UnwKindH env tys B ann s af g fs ∧
      Chain env tys B ann s g.body g.henv fs)) ∨
  ∃ g fs, rest = .code g :: fs ∧ af = .deliver .unit ∧ ChainAt env g ∧
    (∃ fs0 af0 rest0, fs = .unwind fs0 [] af0 true [] :: rest0) ∧
    Chain env tys B ann s b [] fs

/-- The base facts of a chain on an unwinding frame (U5f.2b). -/
theorem chain_unwind_base {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} {b : BodyId} {h : HEnv} {W : List SFrame}
    {ab : List Val} {af : After} {p : Bool} {k : List Nat} {rest : List SFrame}
    (hc : Chain env tys B ann s b h (.unwind W ab af p k :: rest)) :
    OnAbBase env B s b h W ab p k rest := by
  cases rest with
  | nil => exact hc.1
  | cons x r => cases x <;> exact hc.1

/-- The facts of a chain on an unwinding frame (U5f.2b). -/
theorem chain_unwind {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} {b : BodyId} {h : HEnv} {W : List SFrame}
    {ab : List Val} {af : After} {p : Bool} {k : List Nat} {rest : List SFrame}
    (hc : Chain env tys B ann s b h (.unwind W ab af p k :: rest)) :
    OnAbBase env B s b h W ab p k rest ∧ UnwKinds env tys B ann s b W af rest := by
  cases rest with
  | nil => exact ⟨hc.1, .inl ⟨hc.2.1, .inl hc.2.2⟩⟩
  | cons x r =>
    cases x with
    | code g =>
      refine ⟨hc.1, hc.2.imp (fun ⟨hnu, hk⟩ => ⟨noU_code hnu, hk.imp id fun hh => ⟨g, r, rfl, hh⟩⟩)
        fun hk => ⟨g, r, rfl, hk⟩⟩
    | _ => exact ⟨hc.1, .inl ⟨hc.2.1, .inl hc.2.2⟩⟩

/-- The bottom frame of a stack whose frames below the top are an unwinding on `rest`. -/
theorem lastBody_unw {W : List SFrame} {ab : List Val} {af : After} {p : Bool} {k : List Nat}
    (b : BodyId) (g : Frame) (rest : List SFrame) (hbf : BotFits rest) :
    lastBody (.code g :: .unwind W ab af p k :: rest) =
        some (botBody b (.unwind W ab af p k :: rest)) ∨
      lastBody (.code g :: .unwind W ab af p k :: rest) = none := by
  rw [show lastBody (.code g :: .unwind W ab af p k :: rest) =
      lastBody (.unwind W ab af p k :: rest) by simp [lastBody, List.getLast?_cons_cons]]
  cases rest with
  | nil => exact .inr (by simp [lastBody])
  | cons x r =>
    rw [show lastBody (.unwind W ab af p k :: x :: r) = lastBody (x :: r) by
      simp [lastBody, List.getLast?_cons_cons]]
    cases x with
    | code g' => simpa [botBody] using hbf b
    | _ =>
      simp only [botBody]
      cases lastBody _ <;> simp

/-- The bottom frame of a stack whose frames below the top are a chain is a code frame of
the body at the base of the chain (M10 part 3, step 3f). -/
theorem chain_lastBody {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} : (ws : List SFrame) → (b : BodyId) →
    (he : HEnv) → (g : Frame) → g.body = b → Chain env tys B ann s b he ws →
    lastBody (.code g :: ws) = some (botBody b ws) ∨ lastBody (.code g :: ws) = none
  | [], _, _, _, hg, _ => .inl (by simp [lastBody, botBody, hg])
  | .code g' :: ws, _, _, _, _, ⟨_, _, hc⟩ => by
    have := chain_lastBody ws g'.body g'.henv g' rfl hc
    simpa [lastBody, List.getLast?_cons_cons, botBody] using this
  | .handle _ _ _ :: .code g' :: ws, _, _, _, _, ⟨_, hc⟩ => by
    have := chain_lastBody ws g'.body g'.henv g' rfl hc
    simpa [lastBody, List.getLast?_cons_cons, botBody] using this
  | .clause _ :: .code g' :: ws, _, _, _, _, ⟨_, _, _, hc, _⟩ => by
    have := chain_lastBody ws g'.body g'.henv g' rfl hc
    simpa [lastBody, List.getLast?_cons_cons, botBody] using this
  | .scope _ :: .code g' :: ws, _, _, _, _, ⟨_, _, _, hc⟩ => by
    have := chain_lastBody ws g'.body g'.henv g' rfl hc
    simpa [lastBody, List.getLast?_cons_cons, botBody] using this
  | .timeout _ _ :: .code g' :: ws, _, _, _, _, ⟨_, _, _, _, hc⟩ => by
    have := chain_lastBody ws g'.body g'.henv g' rfl hc
    simpa [lastBody, List.getLast?_cons_cons, botBody] using this
  | .handle _ _ _ :: [], _, _, _, _, h => absurd h (by simp [Chain])
  | .handle _ _ _ :: .handle _ _ _ :: _, _, _, _, _, h => absurd h (by simp [Chain])
  | .handle _ _ _ :: .clause _ :: _, _, _, _, _, h => absurd h (by simp [Chain])
  | .handle _ _ _ :: .unwind .. :: _, _, _, _, _, h => absurd h (by simp [Chain])
  | .handle _ _ _ :: .scope _ :: _, _, _, _, _, h => absurd h (by simp [Chain])
  | .handle _ _ _ :: .timeout .. :: _, _, _, _, _, h => absurd h (by simp [Chain])
  | .handle _ _ _ :: .sim .. :: _, _, _, _, _, h => absurd h (by simp [Chain])
  | .handle _ _ _ :: .fork .. :: _, _, _, _, _, h => absurd h (by simp [Chain])
  | .clause _ :: [], _, _, _, _, h => absurd h (by simp [Chain])
  | .clause _ :: .handle _ _ _ :: _, _, _, _, _, h => absurd h (by simp [Chain])
  | .clause _ :: .clause _ :: _, _, _, _, _, h => absurd h (by simp [Chain])
  | .clause _ :: .unwind .. :: _, _, _, _, _, h => absurd h (by simp [Chain])
  | .clause _ :: .scope _ :: _, _, _, _, _, h => absurd h (by simp [Chain])
  | .clause _ :: .timeout .. :: _, _, _, _, _, h => absurd h (by simp [Chain])
  | .clause _ :: .sim .. :: _, _, _, _, _, h => absurd h (by simp [Chain])
  | .clause _ :: .fork .. :: _, _, _, _, _, h => absurd h (by simp [Chain])
  | .unwind W ab af p k :: rest, b, _, g, _, hc =>
    lastBody_unw b g rest (chain_unwind_base hc).2.2.2.2.2.2.2.1
  | .scope _ :: [], _, _, _, _, h => absurd h (by simp [Chain])
  | .scope _ :: .handle _ _ _ :: _, _, _, _, _, h => absurd h (by simp [Chain])
  | .scope _ :: .clause _ :: _, _, _, _, _, h => absurd h (by simp [Chain])
  | .scope _ :: .unwind .. :: _, _, _, _, _, h => absurd h (by simp [Chain])
  | .scope _ :: .scope _ :: _, _, _, _, _, h => absurd h (by simp [Chain])
  | .scope _ :: .timeout .. :: _, _, _, _, _, h => absurd h (by simp [Chain])
  | .scope _ :: .sim .. :: _, _, _, _, _, h => absurd h (by simp [Chain])
  | .scope _ :: .fork .. :: _, _, _, _, _, h => absurd h (by simp [Chain])
  | .timeout _ _ :: [], _, _, _, _, h => absurd h (by simp [Chain])
  | .timeout _ _ :: .handle _ _ _ :: _, _, _, _, _, h => absurd h (by simp [Chain])
  | .timeout _ _ :: .clause _ :: _, _, _, _, _, h => absurd h (by simp [Chain])
  | .timeout _ _ :: .unwind .. :: _, _, _, _, _, h => absurd h (by simp [Chain])
  | .timeout _ _ :: .scope _ :: _, _, _, _, _, h => absurd h (by simp [Chain])
  | .timeout _ _ :: .timeout .. :: _, _, _, _, _, h => absurd h (by simp [Chain])
  | .timeout _ _ :: .sim .. :: _, _, _, _, _, h => absurd h (by simp [Chain])
  | .timeout _ _ :: .fork .. :: _, _, _, _, _, h => absurd h (by simp [Chain])
  | .sim _ _ :: .code g' :: ws, _, _, _, _, ⟨_, _, _, _, _, hc⟩ => by
    have := chain_lastBody ws g'.body g'.henv g' rfl hc
    simpa [lastBody, List.getLast?_cons_cons, botBody] using this
  | .sim _ _ :: [], _, _, _, _, h => absurd h (by simp [Chain])
  | .sim _ _ :: .handle _ _ _ :: _, _, _, _, _, h => absurd h (by simp [Chain])
  | .sim _ _ :: .clause _ :: _, _, _, _, _, h => absurd h (by simp [Chain])
  | .sim _ _ :: .unwind .. :: _, _, _, _, _, h => absurd h (by simp [Chain])
  | .sim _ _ :: .scope _ :: _, _, _, _, _, h => absurd h (by simp [Chain])
  | .sim _ _ :: .timeout .. :: _, _, _, _, _, h => absurd h (by simp [Chain])
  | .sim _ _ :: .sim .. :: _, _, _, _, _, h => absurd h (by simp [Chain])
  | .sim _ _ :: .fork .. :: _, _, _, _, _, h => absurd h (by simp [Chain])
  | .fork .. :: _, _, _, _, _, h => absurd h (by simp [Chain])

/-- A code frame on a chain of its body fits the bottom of the stack (`BotFits`). -/
theorem botFits_code {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} {g : Frame} {fs : List SFrame} {he : HEnv}
    (hc : Chain env tys B ann s g.body he fs) : BotFits (.code g :: fs) := fun b => by
  simpa [botBody] using chain_lastBody fs g.body he g rfl hc

/-- `RootFits` at the base of a chain after a change of the record of the running task:
the record is as before, or it ends with the bottom frame of the stack. -/
theorem rootFits_re {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s s' : State} {g : Frame} {ws : List SFrame}
    {he : HEnv} (hc : Chain env tys B ann s g.body he ws)
    (hro : RootOf s' = RootOf s ∨ RootOf s' = lastBody (.code g :: ws))
    (h : RootFits s (botBody g.body ws)) : RootFits s' (botBody g.body ws) := by
  rcases hro with e | e
  · exact h.of_eq e
  · intro x hx
    rcases chain_lastBody ws g.body he g rfl hc with e' | e' <;> rw [e, e'] at hx <;> cases hx
    rfl

theorem readsOk_append (u : Cells) (xs ys : List CellOp) :
    readsOk u (xs ++ ys) = (readsOk u xs && readsOk (u.run xs) ys) := by
  induction xs generalizing u with
  | nil => simp [readsOk, Cells.run]
  | cons x xs ih =>
    simp only [List.cons_append, readsOk, ih, Bool.and_assoc]
    rfl

theorem readsOk_uses (u : Cells) (ops : List CellOp) (hu : UsesOnly ops)
    (h : readsOk u ops = true) (l : LocalId) (hl : CellOp.use l ∈ ops) : u.has l = true := by
  induction ops with
  | nil => cases hl
  | cons op ops ih =>
    obtain ⟨j, rfl⟩ := hu op (List.mem_cons_self ..)
    simp only [readsOk, Bool.and_eq_true] at h
    have hst : u.step (.use j) = u := run_usesOnly u [.use j] (fun o ho => by
      simp at ho; exact ⟨j, ho⟩)
    rcases List.mem_cons.mp hl with e | hl
    · cases e; exact h.1
    · rw [hst] at h
      exact ih (fun o ho => hu o (List.mem_cons_of_mem _ ho)) h.2 hl

/-- A chain: empty, or a frame `g` that waits (under a `handle` mark or not), with a
chain below it. -/
theorem chain_cases {env : Env} {tys : Tys} {B : BodyId → Prop} {ann : BodyId → CellAnn × CellAnn}
    {s : State} {b : BodyId} {he : HEnv} {ws : List SFrame} (h : Chain env tys B ann s b he ws) :
    ws = [] ∨ (∃ g fs, Waits env tys B ann s g fs b ∧ Chain env tys B ann s g.body g.henv fs ∧
      ((ws = .code g :: fs ∧ he = g.henv) ∨
        (∃ i c o, ws = .handle i c o :: .code g :: fs ∧
          MarkOk env tys B ann s he i c o g.henv b (Waits env tys B ann s g fs) (.code g :: fs)) ∨
        (∃ k, ws = .clause k :: .code g :: fs ∧
          ClauseDone s k (TemplFor env tys ann he b) ∧ he = g.henv ∧ ClauseBody env b ∧
          LentV env tys s k (.code g :: fs)) ∨
        (∃ sid, ws = .scope sid :: .code g :: fs ∧ (AtScope env g ∧ ScopeCur s sid g.henv) ∧ he = g.henv) ∨
        (∃ id th, ws = .timeout id th :: .code g :: fs ∧ (AtTimeout env g ∧ TmOk env tys B) ∧
          he = g.henv ∧ th = g.henv) ∨
        ∃ si o, ws = .sim si o :: .code g :: fs ∧ AtSim env g ∧ he = g.henv ∧ o = 0 ∧
          si < s.sims.size)) ∨
      ∃ W ab af p k rest, ws = .unwind W ab af p k :: rest ∧ OnAbBase env B s b he W ab p k rest ∧
        UnwKinds env tys B ann s b W af rest := by
  match ws, h with
  | [], _ => exact .inl rfl
  | .code g :: fs, ⟨hw, he, hc⟩ => exact .inr (.inl ⟨g, fs, hw, hc, .inl ⟨rfl, he⟩⟩)
  | .handle i c o :: .code g :: fs, ⟨hm, hc⟩ =>
    exact .inr (.inl ⟨g, fs, hm.waits, hc, .inr (.inl ⟨i, c, o, rfl, hm⟩)⟩)
  | .clause k :: .code g :: fs, ⟨hw, hcd, he, hc, hcb, hlv⟩ =>
    exact .inr (.inl ⟨g, fs, hw, hc, .inr (.inr (.inl ⟨k, rfl, hcd, he, hcb, hlv⟩))⟩)
  | .scope sid :: .code g :: fs, ⟨hw, hsc, he, hc⟩ =>
    exact .inr (.inl ⟨g, fs, hw, hc, .inr (.inr (.inr (.inl ⟨sid, rfl, hsc, he⟩)))⟩)
  | .timeout id th :: .code g :: fs, ⟨hw, hat, he, hth, hc⟩ =>
    exact .inr (.inl ⟨g, fs, hw, hc, .inr (.inr (.inr (.inr (.inl ⟨id, th, rfl, hat, he, hth⟩))))⟩)
  | .sim si o :: .code g :: fs, ⟨hw, hat, he, ho, hsi, hc⟩ =>
    exact .inr (.inl ⟨g, fs, hw, hc, .inr (.inr (.inr (.inr (.inr ⟨si, o, rfl, hat, he, ho, hsi⟩))))⟩)
  | .handle _ _ _ :: [], h => exact absurd h (by simp [Chain])
  | .handle _ _ _ :: .handle _ _ _ :: _, h => exact absurd h (by simp [Chain])
  | .handle _ _ _ :: .clause _ :: _, h => exact absurd h (by simp [Chain])
  | .handle _ _ _ :: .unwind .. :: _, h => exact absurd h (by simp [Chain])
  | .handle _ _ _ :: .scope _ :: _, h => exact absurd h (by simp [Chain])
  | .handle _ _ _ :: .timeout .. :: _, h => exact absurd h (by simp [Chain])
  | .handle _ _ _ :: .sim .. :: _, h => exact absurd h (by simp [Chain])
  | .handle _ _ _ :: .fork .. :: _, h => exact absurd h (by simp [Chain])
  | .clause _ :: [], h => exact absurd h (by simp [Chain])
  | .clause _ :: .handle _ _ _ :: _, h => exact absurd h (by simp [Chain])
  | .clause _ :: .clause _ :: _, h => exact absurd h (by simp [Chain])
  | .clause _ :: .unwind .. :: _, h => exact absurd h (by simp [Chain])
  | .clause _ :: .scope _ :: _, h => exact absurd h (by simp [Chain])
  | .clause _ :: .timeout .. :: _, h => exact absurd h (by simp [Chain])
  | .clause _ :: .sim .. :: _, h => exact absurd h (by simp [Chain])
  | .clause _ :: .fork .. :: _, h => exact absurd h (by simp [Chain])
  | .unwind W ab af p k :: rest, h => exact .inr (.inr ⟨W, ab, af, p, k, rest, rfl, chain_unwind h⟩)
  | .scope _ :: [], h => exact absurd h (by simp [Chain])
  | .scope _ :: .handle _ _ _ :: _, h => exact absurd h (by simp [Chain])
  | .scope _ :: .clause _ :: _, h => exact absurd h (by simp [Chain])
  | .scope _ :: .unwind .. :: _, h => exact absurd h (by simp [Chain])
  | .scope _ :: .scope _ :: _, h => exact absurd h (by simp [Chain])
  | .scope _ :: .timeout .. :: _, h => exact absurd h (by simp [Chain])
  | .scope _ :: .sim .. :: _, h => exact absurd h (by simp [Chain])
  | .scope _ :: .fork .. :: _, h => exact absurd h (by simp [Chain])
  | .timeout _ _ :: [], h => exact absurd h (by simp [Chain])
  | .timeout _ _ :: .handle _ _ _ :: _, h => exact absurd h (by simp [Chain])
  | .timeout _ _ :: .clause _ :: _, h => exact absurd h (by simp [Chain])
  | .timeout _ _ :: .unwind .. :: _, h => exact absurd h (by simp [Chain])
  | .timeout _ _ :: .scope _ :: _, h => exact absurd h (by simp [Chain])
  | .timeout _ _ :: .timeout .. :: _, h => exact absurd h (by simp [Chain])
  | .timeout _ _ :: .sim .. :: _, h => exact absurd h (by simp [Chain])
  | .timeout _ _ :: .fork .. :: _, h => exact absurd h (by simp [Chain])
  | .sim _ _ :: [], h => exact absurd h (by simp [Chain])
  | .sim _ _ :: .handle _ _ _ :: _, h => exact absurd h (by simp [Chain])
  | .sim _ _ :: .clause _ :: _, h => exact absurd h (by simp [Chain])
  | .sim _ _ :: .unwind .. :: _, h => exact absurd h (by simp [Chain])
  | .sim _ _ :: .scope _ :: _, h => exact absurd h (by simp [Chain])
  | .sim _ _ :: .timeout .. :: _, h => exact absurd h (by simp [Chain])
  | .sim _ _ :: .sim .. :: _, h => exact absurd h (by simp [Chain])
  | .sim _ _ :: .fork .. :: _, h => exact absurd h (by simp [Chain])
  | .fork .. :: _, h => exact absurd h (by simp [Chain])

/-- A `resume` puts the frame `f'` of the clause, with the clause mark `k`, below the
`handle` mark of the parked frames `Q` (M9 step B.2): the chain stays a chain. -/
theorem chain_ins {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} {i k : Nat} {c : List Clause} {o : HEnv}
    {f' g : Frame} {fs : List SFrame} (hown : OwnInv s)
    (hW : ∀ b h W, MarkOk env tys B ann s h i c o g.henv b W (.code g :: fs) →
      MarkOk env tys B ann s h i c o f'.henv b (Waits env tys B ann s f' (.clause k :: .code g :: fs))
        (.code f' :: .clause k :: .code g :: fs))
    (hc : Chain env tys B ann s f'.body f'.henv (.clause k :: .code g :: fs)) :
    ∀ (n : Nat) (Q : List SFrame) (b : BodyId) (h : HEnv), Q.length ≤ n →
      (∀ w ∈ Q, isUnwind w = false) →
      (∀ w ∈ Q ++ .handle i c o :: .code f' :: .clause k :: .code g :: fs,
        w ∈ s.frames ∨ w ∈ contFrames s) →
      Chain env tys B ann s b h (Q ++ .handle i c o :: .code g :: fs) →
      Chain env tys B ann s b h (Q ++ .handle i c o :: .code f' :: .clause k :: .code g :: fs) := by
  -- The old frames below a frame of `Q` are among the new ones.
  have hm : ∀ Q' : List SFrame, ∀ w ∈ Q' ++ .handle i c o :: .code g :: fs,
      w ∈ Q' ++ .handle i c o :: .code f' :: .clause k :: .code g :: fs := by
    intro Q' w hw
    simp only [List.mem_append, List.mem_cons] at hw ⊢
    rcases hw with h | h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inr (.inr (.inl h))))
    · exact .inr (.inr (.inr (.inr (.inr h))))
  intro n
  induction n with
  | zero =>
    intro Q b h hQ _ _ hch
    rw [List.length_eq_zero_iff.mp (Nat.le_zero.mp hQ)] at hch ⊢
    obtain ⟨hmk, -⟩ := hch
    exact ⟨hW b h _ hmk, hc⟩
  | succ n ih =>
    intro Q b h hQ hQu hsub hch
    match Q, hQ, hQu, hsub, hch with
    | [], _, _, _, hch =>
      obtain ⟨hmk, -⟩ := hch
      exact ⟨hW b h _ hmk, hc⟩
    | x :: Q', hQ, hQu, hsub, hch =>
      rcases chain_cases hch with heq | ⟨g1, fs1, hw1, hc1, ⟨heq, hhe⟩ |
          ⟨i', c', o', heq, hmk⟩ | ⟨k', heq, hcd, hhe, hcb⟩ | ⟨sid', heq, hsc, hhe⟩ |
          ⟨id', th', heq, hsc, hhe, hth⟩ | ⟨si', o', heq, hsc, hhe, ho, hsi⟩⟩ |
          ⟨W, ab, af, p, k0, rest, heq, -⟩
      · cases heq
      · obtain ⟨rfl, rfl⟩ := List.cons.inj heq
        refine ⟨waits_mono hw1 (hm Q') (by cases Q' <;> rfl) hown hsub, hhe,
          ih Q' g1.body g1.henv (by simp at hQ; omega)
          (fun w hw => hQu w (List.mem_cons_of_mem _ hw))
            (fun w hw => hsub w (List.mem_cons_of_mem _ hw)) hc1⟩
      · obtain ⟨rfl, heq'⟩ := List.cons.inj heq
        match Q', hQ, hQu, hsub, heq' with
        | [], _, _, _, heq' => cases heq'
        | y :: Q'', hQ, hQu, hsub, heq' =>
          obtain ⟨rfl, rfl⟩ := List.cons.inj heq'
          refine ⟨hmk.keep (Nat.le_refl _) (fun _ _ _ _ _ => keeps_of_eq rfl)
            (List.forall_mem_cons.mpr ⟨List.mem_cons_self .., fun w hw =>
              List.mem_cons_of_mem _ (hm Q'' w hw)⟩) fun _ hw => waits_mono hw (hm Q'')
                (by cases Q'' <;> rfl) hown
            (fun w hw => hsub w (List.mem_cons_of_mem _ hw)),
            ih Q'' g1.body g1.henv (by simp at hQ; omega)
              (fun w hw => hQu w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw)))
              (fun w hw => hsub w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw))) hc1⟩
      · obtain ⟨rfl, heq'⟩ := List.cons.inj heq
        match Q', hQ, hQu, hsub, heq' with
        | [], _, _, _, heq' => cases heq'
        | y :: Q'', hQ, hQu, hsub, heq' =>
          obtain ⟨rfl, rfl⟩ := List.cons.inj heq'
          refine ⟨waits_mono hw1 (hm Q'') (by cases Q'' <;> rfl) hown
            (fun w hw => hsub w (List.mem_cons_of_mem _ hw)), hcd, hhe,
            ih Q'' g1.body g1.henv (by simp at hQ; omega)
              (fun w hw => hQu w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw)))
              (fun w hw => hsub w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw))) hc1, hcb.1,
            hcb.2.mono fun w hw => by
              rcases List.mem_cons.mp hw with rfl | hw
              · exact List.mem_cons_self ..
              · exact List.mem_cons_of_mem _ (hm Q'' w hw)⟩
      · obtain ⟨rfl, heq'⟩ := List.cons.inj heq
        match Q', hQ, hQu, hsub, heq' with
        | [], _, _, _, heq' => cases heq'
        | y :: Q'', hQ, hQu, hsub, heq' =>
          obtain ⟨rfl, rfl⟩ := List.cons.inj heq'
          refine ⟨waits_mono hw1 (hm Q'') (by cases Q'' <;> rfl) hown
            (fun w hw => hsub w (List.mem_cons_of_mem _ hw)), hsc, hhe,
            ih Q'' g1.body g1.henv (by simp at hQ; omega)
              (fun w hw => hQu w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw)))
              (fun w hw => hsub w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw))) hc1⟩
      · obtain ⟨rfl, heq'⟩ := List.cons.inj heq
        match Q', hQ, hQu, hsub, heq' with
        | [], _, _, _, heq' => cases heq'
        | y :: Q'', hQ, hQu, hsub, heq' =>
          obtain ⟨rfl, rfl⟩ := List.cons.inj heq'
          refine ⟨waits_mono hw1 (hm Q'') (by cases Q'' <;> rfl) hown
            (fun w hw => hsub w (List.mem_cons_of_mem _ hw)), hsc, hhe, hth,
            ih Q'' g1.body g1.henv (by simp at hQ; omega)
              (fun w hw => hQu w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw)))
              (fun w hw => hsub w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw))) hc1⟩
      · obtain ⟨rfl, heq'⟩ := List.cons.inj heq
        match Q', hQ, hQu, hsub, heq' with
        | [], _, _, _, heq' => cases heq'
        | y :: Q'', hQ, hQu, hsub, heq' =>
          obtain ⟨rfl, rfl⟩ := List.cons.inj heq'
          refine ⟨waits_mono hw1 (hm Q'') (by cases Q'' <;> rfl) hown
            (fun w hw => hsub w (List.mem_cons_of_mem _ hw)), hsc, hhe, ho, hsi,
            ih Q'' g1.body g1.henv (by simp at hQ; omega)
              (fun w hw => hQu w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw)))
              (fun w hw => hsub w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw))) hc1⟩
      · obtain ⟨rfl, -⟩ := List.cons.inj heq
        exact absurd (hQu _ (List.mem_cons_self ..)) (by simp [isUnwind])

/-- A chain through the frames `Q` (with no unwinding) and a `handle` mark has the facts
of the mark (`MarkOk`, stage MM). -/
theorem chain_markAt {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} {i : Nat} {c : List Clause} {o : HEnv}
    {g : Frame} {fs : List SFrame} :
    ∀ (n : Nat) (Q : List SFrame) (b : BodyId) (h : HEnv), Q.length ≤ n →
      (∀ w ∈ Q, isUnwind w = false) →
      Chain env tys B ann s b h (Q ++ .handle i c o :: .code g :: fs) →
      ∃ b' h', MarkOk env tys B ann s h' i c o g.henv b' (Waits env tys B ann s g fs)
        (.code g :: fs) := by
  intro n
  induction n with
  | zero =>
    intro Q b h hQ _ hch
    match Q, hQ, hch with
    | [], _, hch => exact ⟨b, h, hch.1⟩
  | succ n ih =>
    intro Q b h hQ hQu hch
    match Q, hQ, hQu, hch with
    | [], _, _, hch => exact ⟨b, h, hch.1⟩
    | x :: Q', hQ, hQu, hch =>
      have hQ' : Q'.length ≤ n := by simp at hQ; omega
      rcases chain_cases hch with heq | ⟨g1, fs1, -, hc1, ⟨heq, -⟩ | ⟨_, _, _, heq, -⟩ |
          ⟨_, heq, -⟩ | ⟨_, heq, -⟩ | ⟨_, _, heq, -⟩ | ⟨_, _, heq, -⟩⟩ |
          ⟨_, _, _, _, _, _, heq, -⟩
      · cases heq
      · obtain ⟨rfl, rfl⟩ := List.cons.inj heq
        exact ih Q' g1.body g1.henv hQ' (fun w hw => hQu w (List.mem_cons_of_mem _ hw)) hc1
      all_goals first
        | (obtain ⟨rfl, -⟩ := List.cons.inj heq
           have hu := hQu _ (List.mem_cons_self ..)
           simp [isUnwind] at hu
           done)
        | (obtain ⟨rfl, heq'⟩ := List.cons.inj heq
           match Q', hQ', hQu, heq' with
           | [], _, _, heq' => cases heq'
           | y :: Q'', hQ', hQu, heq' =>
             obtain ⟨rfl, rfl⟩ := List.cons.inj heq'
             exact ih Q'' g1.body g1.henv (by simp at hQ'; omega)
               (fun w hw => hQu w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw))) hc1)

/-- The cells of the frames of `FramesUS` are addresses of the heap. -/
theorem FramesUS.lt {env : Env} {s : State} {W : List SFrame} (h : FramesUS env s W) :
    ∀ w ∈ W, ∀ (l : LocalId) (a : Addr), w.cellOf l = some a → a < s.heap.size := by
  intro w hw l a ha
  rcases h.each w hw with ⟨f, rfl, hf⟩ | hm
  · obtain ⟨v, hv, -⟩ := hf.cells l a ((cellOf_code f l a).mp ha)
    exact lt_of_getElem? hv
  · rw [hm.no_cell] at ha; cases ha

/-- A frame of the base of a chain on an unwinding (U5f.2b): the unwinding frame, or a
frame below it, which has the facts of `FramesUS`. -/
theorem onAbBase_mem {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} {b : BodyId} {he : HEnv}
    {W : List SFrame} {ab : List Val} {af : After} {p : Bool} {k : List Nat}
    {rest : List SFrame} (h : OnAbBase env B s b he W ab p k rest) :
    ∀ w ∈ SFrame.unwind W ab af p k :: rest,
      (∃ g fs b', w = .code g ∧ WaitsK env tys B ann s g fs b') ∨ (∃ i c o, w = .handle i c o) ∨
        (∃ k, w = .clause k) ∨ (∃ sid, w = .scope sid) ∨ (∃ id th, w = .timeout id th) ∨
        (∃ si o, w = .sim si o) ∨ ∃ U, FramesUS env s U ∧ ((∃ g, w = .code g ∧ w ∈ U) ∨
          (∃ W ab af p k, w = .unwind W ab af p k ∧ ∀ x ∈ W, x ∈ U) ∨ ∃ sid ts h, w = .fork sid ts h) := by
  obtain ⟨-, -, -, -, -, hU, -⟩ := h
  intro w hw
  rcases List.mem_cons.mp hw with rfl | hw
  · exact .inr (.inr (.inr (.inr (.inr (.inr ⟨_, hU, .inr (.inl ⟨W, ab, af, p, k, rfl,
      fun x hx => List.mem_append_left _ hx⟩)⟩)))))
  cases w with
  | unwind W0 ab0 af0 p0 k0 =>
    exact .inr (.inr (.inr (.inr (.inr (.inr ⟨_, hU, .inr (.inl ⟨W0, ab0, af0, p0, k0, rfl,
      fun x hx => List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, hw, hx⟩)⟩)⟩)))))
  | _ =>
    have hw' := List.mem_append_right W
      (List.mem_flatMap.mpr ⟨_, hw, List.mem_singleton_self _⟩ : _ ∈ rest.flatMap stripW)
    rcases hU.each _ hw' with ⟨g, e, -⟩ | ⟨i, c, o, e⟩ | ⟨k', r, e, -⟩ | ⟨id, th, e⟩ |
      ⟨si, e, -⟩ | ⟨sid, sc, e, -⟩ | ⟨sid, ts, h, sc, e, -⟩ <;> cases e
    all_goals first
      | exact .inr (.inr (.inr (.inl ⟨_, rfl⟩)))
      | exact .inr (.inr (.inr (.inr (.inr (.inr ⟨_, hU, .inl ⟨_, rfl, hw'⟩⟩)))))
      | exact .inr (.inl ⟨_, _, _, rfl⟩)
      | exact .inr (.inr (.inl ⟨_, rfl⟩))
      | exact .inr (.inr (.inr (.inr (.inl ⟨_, _, rfl⟩))))
      | exact .inr (.inr (.inr (.inr (.inr (.inl ⟨_, _, rfl⟩)))))
      | exact .inr (.inr (.inr (.inr (.inr (.inr ⟨_, hU, .inr (.inr ⟨_, _, _, rfl⟩)⟩)))))

/-- The record of the clause mark at the head of a chain is not fresh (stage N). -/
theorem chain_clause_nf {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} {b : BodyId} {he : HEnv} {j : Nat}
    {rest : List SFrame} (h : Chain env tys B ann s b he (.clause j :: rest)) :
    ∃ r, s.conts[j]? = some r ∧ r.st ≠ .fresh := by
  rcases rest with _ | ⟨w, fs⟩
  · simp [Chain] at h
  cases w <;> first
    | (obtain ⟨-, ⟨r, hr, hst, -⟩, -⟩ := h; exact ⟨r, hr, hst⟩)
    | (simp [Chain] at h; done)

/-- The mark at the top of a `Chain` names a record (stage N). -/
theorem chain_clause_rec {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} {b : BodyId} {he : HEnv} {j : Nat}
    {rest : List SFrame} (h : Chain env tys B ann s b he (.clause j :: rest)) :
    ∃ r, s.conts[j]? = some r := by
  rcases rest with _ | ⟨w, fs⟩
  · simp [Chain] at h
  cases w <;> first
    | (obtain ⟨-, ⟨r, hr, -⟩, -⟩ := h; exact ⟨r, hr⟩)
    | (simp [Chain] at h; done)

/-- A frame of a chain is a code frame of the chain or a `handle` mark, which has no
cell. -/
theorem chain_mem {env : Env} {tys : Tys} {B : BodyId → Prop} {ann : BodyId → CellAnn × CellAnn}
    {s : State} : (ws : List SFrame) → (b : BodyId) → (he : HEnv) →
      Chain env tys B ann s b he ws → ∀ w ∈ ws,
      (∃ g fs b', w = .code g ∧ WaitsK env tys B ann s g fs b') ∨ (∃ i c o, w = .handle i c o) ∨
        (∃ k, w = .clause k) ∨ (∃ sid, w = .scope sid) ∨ (∃ id th, w = .timeout id th) ∨
        (∃ si o, w = .sim si o) ∨ ∃ U, FramesUS env s U ∧ ((∃ g, w = .code g ∧ w ∈ U) ∨
          (∃ W ab af p k, w = .unwind W ab af p k ∧ ∀ x ∈ W, x ∈ U) ∨ ∃ sid ts h, w = .fork sid ts h)
  | [], _, _, _, _, hw => absurd hw (by simp)
  | .code g :: ws, b, _, ⟨hw0, _, hc⟩, w, hw => by
    rcases List.mem_cons.mp hw with rfl | hw
    · exact .inl ⟨g, ws, b, rfl, .inl hw0⟩
    · exact chain_mem ws g.body g.henv hc w hw
  | .handle i c o :: .code g :: ws, b, _, ⟨hm0, hc⟩, w, hw => by
    rcases List.mem_cons.mp hw with rfl | hw
    · exact .inr (.inl ⟨i, c, o, rfl⟩)
    rcases List.mem_cons.mp hw with rfl | hw
    · exact .inl ⟨g, ws, b, rfl, .inl hm0.waits⟩
    · exact chain_mem ws g.body g.henv hc w hw
  | .clause k :: .code g :: ws, b, _, ⟨hw0, _, _, hc, _⟩, w, hw => by
    rcases List.mem_cons.mp hw with rfl | hw
    · exact .inr (.inr (.inl ⟨k, rfl⟩))
    rcases List.mem_cons.mp hw with rfl | hw
    · exact .inl ⟨g, ws, b, rfl, .inl hw0⟩
    · exact chain_mem ws g.body g.henv hc w hw
  | .scope sid :: .code g :: ws, b, _, ⟨hw0, _, _, hc⟩, w, hw => by
    rcases List.mem_cons.mp hw with rfl | hw
    · exact .inr (.inr (.inr (.inl ⟨sid, rfl⟩)))
    rcases List.mem_cons.mp hw with rfl | hw
    · exact .inl ⟨g, ws, b, rfl, .inl hw0⟩
    · exact chain_mem ws g.body g.henv hc w hw
  | .timeout id th :: .code g :: ws, b, _, ⟨hw0, _, _, _, hc⟩, w, hw => by
    rcases List.mem_cons.mp hw with rfl | hw
    · exact .inr (.inr (.inr (.inr (.inl ⟨id, th, rfl⟩))))
    rcases List.mem_cons.mp hw with rfl | hw
    · exact .inl ⟨g, ws, b, rfl, .inl hw0⟩
    · exact chain_mem ws g.body g.henv hc w hw
  | .unwind W ab af p k :: .code g :: ws, b, _, hc, w, hw => by
    obtain ⟨hB, hK⟩ := chain_unwind hc
    rcases hK with ⟨-, hL | ⟨g', fs', e, ⟨b', hw0, -⟩, hc'⟩⟩ | hC
    · exact onAbBase_mem hB w hw
    · cases e
      rcases List.mem_cons.mp hw with rfl | hw
      · exact onAbBase_mem hB _ (List.mem_cons_self ..)
      rcases List.mem_cons.mp hw with rfl | hw
      · exact .inl ⟨g, ws, b', rfl, hw0⟩
      · exact chain_mem ws g.body g.henv hc' w hw
    · exact onAbBase_mem hB w hw
  | .handle _ _ _ :: [], _, _, h, _, _ => absurd h (by simp [Chain])
  | .handle _ _ _ :: .handle _ _ _ :: _, _, _, h, _, _ => absurd h (by simp [Chain])
  | .handle _ _ _ :: .clause _ :: _, _, _, h, _, _ => absurd h (by simp [Chain])
  | .handle _ _ _ :: .unwind .. :: _, _, _, h, _, _ => absurd h (by simp [Chain])
  | .handle _ _ _ :: .scope _ :: _, _, _, h, _, _ => absurd h (by simp [Chain])
  | .handle _ _ _ :: .timeout .. :: _, _, _, h, _, _ => absurd h (by simp [Chain])
  | .handle _ _ _ :: .sim .. :: _, _, _, h, _, _ => absurd h (by simp [Chain])
  | .handle _ _ _ :: .fork .. :: _, _, _, h, _, _ => absurd h (by simp [Chain])
  | .clause _ :: [], _, _, h, _, _ => absurd h (by simp [Chain])
  | .clause _ :: .handle _ _ _ :: _, _, _, h, _, _ => absurd h (by simp [Chain])
  | .clause _ :: .clause _ :: _, _, _, h, _, _ => absurd h (by simp [Chain])
  | .clause _ :: .unwind .. :: _, _, _, h, _, _ => absurd h (by simp [Chain])
  | .clause _ :: .scope _ :: _, _, _, h, _, _ => absurd h (by simp [Chain])
  | .clause _ :: .timeout .. :: _, _, _, h, _, _ => absurd h (by simp [Chain])
  | .clause _ :: .sim .. :: _, _, _, h, _, _ => absurd h (by simp [Chain])
  | .clause _ :: .fork .. :: _, _, _, h, _, _ => absurd h (by simp [Chain])
  | .scope _ :: [], _, _, h, _, _ => absurd h (by simp [Chain])
  | .scope _ :: .handle _ _ _ :: _, _, _, h, _, _ => absurd h (by simp [Chain])
  | .scope _ :: .clause _ :: _, _, _, h, _, _ => absurd h (by simp [Chain])
  | .scope _ :: .unwind .. :: _, _, _, h, _, _ => absurd h (by simp [Chain])
  | .scope _ :: .scope _ :: _, _, _, h, _, _ => absurd h (by simp [Chain])
  | .scope _ :: .timeout .. :: _, _, _, h, _, _ => absurd h (by simp [Chain])
  | .scope _ :: .sim .. :: _, _, _, h, _, _ => absurd h (by simp [Chain])
  | .scope _ :: .fork .. :: _, _, _, h, _, _ => absurd h (by simp [Chain])
  | .unwind W ab af p k :: [], _, _, hc, w, hw => onAbBase_mem (chain_unwind_base hc) w hw
  | .unwind W ab af p k :: .handle _ _ _ :: _, _, _, hc, w, hw => onAbBase_mem (chain_unwind_base hc) w hw
  | .unwind W ab af p k :: .clause _ :: _, _, _, hc, w, hw => onAbBase_mem (chain_unwind_base hc) w hw
  | .unwind W ab af p k :: .unwind .. :: _, _, _, hc, w, hw => onAbBase_mem (chain_unwind_base hc) w hw
  | .unwind W ab af p k :: .scope _ :: _, _, _, hc, w, hw => onAbBase_mem (chain_unwind_base hc) w hw
  | .unwind W ab af p k :: .timeout .. :: _, _, _, hc, w, hw => onAbBase_mem (chain_unwind_base hc) w hw
  | .unwind W ab af p k :: .sim .. :: _, _, _, hc, w, hw => onAbBase_mem (chain_unwind_base hc) w hw
  | .unwind W ab af p k :: .fork .. :: _, _, _, hc, w, hw => onAbBase_mem (chain_unwind_base hc) w hw
  | .timeout _ _ :: [], _, _, h, _, _ => absurd h (by simp [Chain])
  | .timeout _ _ :: .handle _ _ _ :: _, _, _, h, _, _ => absurd h (by simp [Chain])
  | .timeout _ _ :: .clause _ :: _, _, _, h, _, _ => absurd h (by simp [Chain])
  | .timeout _ _ :: .unwind .. :: _, _, _, h, _, _ => absurd h (by simp [Chain])
  | .timeout _ _ :: .scope _ :: _, _, _, h, _, _ => absurd h (by simp [Chain])
  | .timeout _ _ :: .timeout .. :: _, _, _, h, _, _ => absurd h (by simp [Chain])
  | .timeout _ _ :: .sim .. :: _, _, _, h, _, _ => absurd h (by simp [Chain])
  | .timeout _ _ :: .fork .. :: _, _, _, h, _, _ => absurd h (by simp [Chain])
  | .sim si o :: .code g :: ws, b, _, ⟨hw0, _, _, _, _, hc⟩, w, hw => by
    rcases List.mem_cons.mp hw with rfl | hw
    · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨si, o, rfl⟩)))))
    rcases List.mem_cons.mp hw with rfl | hw
    · exact .inl ⟨g, ws, b, rfl, .inl hw0⟩
    · exact chain_mem ws g.body g.henv hc w hw
  | .sim _ _ :: [], _, _, h, _, _ => absurd h (by simp [Chain])
  | .sim _ _ :: .handle _ _ _ :: _, _, _, h, _, _ => absurd h (by simp [Chain])
  | .sim _ _ :: .clause _ :: _, _, _, h, _, _ => absurd h (by simp [Chain])
  | .sim _ _ :: .unwind .. :: _, _, _, h, _, _ => absurd h (by simp [Chain])
  | .sim _ _ :: .scope _ :: _, _, _, h, _, _ => absurd h (by simp [Chain])
  | .sim _ _ :: .timeout .. :: _, _, _, h, _, _ => absurd h (by simp [Chain])
  | .sim _ _ :: .sim .. :: _, _, _, h, _, _ => absurd h (by simp [Chain])
  | .sim _ _ :: .fork .. :: _, _, _, h, _, _ => absurd h (by simp [Chain])
  | .fork .. :: _, _, _, h, _, _ => absurd h (by simp [Chain])

/-- The cells of the frames of a chain are in the heap. -/
theorem chain_lt {env : Env} {tys : Tys} {B : BodyId → Prop} {ann : BodyId → CellAnn × CellAnn}
    {s : State} (ws : List SFrame) (b : BodyId) {he : HEnv} (h : Chain env tys B ann s b he ws) :
    ∀ w ∈ ws, ∀ (l : LocalId) (a : Addr), w.cellOf l = some a → a < s.heap.size := by
  intro w hw l a ha
  rcases chain_mem ws b he h w hw with ⟨g, fs, b', rfl, hw0⟩ | ⟨i, c, o, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩ |
    ⟨k, th, rfl⟩ | ⟨si, o, rfl⟩ | ⟨U, hU, ⟨g, rfl, hgU⟩ | ⟨W, ab, af, p, k, rfl, hWU⟩ |
      ⟨_, _, _, rfl⟩⟩
  · obtain ⟨-, -, bd, _, _, -, -, hinv⟩ := hw0.dropT
    exact addr_lt hinv ((cellOf_code g l a).mp ha)
  rotate_left 5
  · exact hU.lt _ hgU l a ha
  · obtain ⟨w', hw', l', hl'⟩ := cellOf_unwind_mem ha
    exact hU.lt w' (hWU w' hw') l' a hl'
  all_goals simp [SFrame.cellOf] at ha

theorem frag_unique {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} (hP : ProgFrag env tys B ann) (b : BodyId) (bd : Body)
    (hB : B b) (hb : env.prog.bodies[b]? = some bd) :
    Frag tys bd (ann b).1 (ann b).2 ∧ NoRegion env b := by
  obtain ⟨bd', hb', hf, hr⟩ := hP.body b hB
  rw [hb] at hb'; cases hb'
  exact ⟨hf, hr⟩

/-- No element reference has a value at a terminator of the fragment that is not flat
(stage EL). -/
theorem ProgFrag.erefAt {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} (hP : ProgFrag env tys B ann) {b : BodyId} {bd : Body}
    {k : BlockId} {blk : Block} {c0 i0 : Cells} (hB : B b) (hb : env.prog.bodies[b]? = some bd)
    (hblk : bd.blocks[k]? = some blk) (hc0 : (ann b).1[k]? = some (some c0))
    (hi0 : (ann b).2[k]? = some (some i0)) (hcl : blk.cleanup = false)
    (hnf : flatTerm blk.term.kind = false) (hnv : valueTerm blk.term.kind = false)
    (hni : itemTerm tys bd blk.term.kind = false) :
    erefFree tys bd (i0.run (stmtsInit blk blk.stmts.size)) = true :=
  ((((frag_unique hP b bd hB hb).1.blocks k blk c0 i0 hblk hc0 hi0 hcl).2.2.2.resolve_left
    fun h => by rw [hnf] at h; cases h).resolve_left fun h => by rw [hni] at h; cases h).resolve_right
    fun h => by rw [hnv] at h; cases h.1

/-- `ProgFrag.erefAt` for a terminator where the frame can wait with an item reference
(stage C2): no element reference that is no item reference has a value. -/
theorem ProgFrag.erefAtL {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} (hP : ProgFrag env tys B ann) {b : BodyId} {bd : Body}
    {k : BlockId} {blk : Block} {c0 i0 : Cells} (hB : B b) (hb : env.prog.bodies[b]? = some bd)
    (hblk : bd.blocks[k]? = some blk) (hc0 : (ann b).1[k]? = some (some c0))
    (hi0 : (ann b).2[k]? = some (some i0)) (hcl : blk.cleanup = false)
    (hnf : flatTerm blk.term.kind = false) (hni : itemTerm tys bd blk.term.kind = false) :
    erefFreeL tys bd (i0.run (stmtsInit blk blk.stmts.size)) = true := by
  rcases (((frag_unique hP b bd hB hb).1.blocks k blk c0 i0 hblk hc0 hi0 hcl).2.2.2.resolve_left
    fun h => by rw [hnf] at h; cases h).resolve_left (fun h => by rw [hni] at h; cases h) with
    h | ⟨-, h⟩
  · exact erefFreeL_of h
  · exact h

/-- `ProgFrag.erefAt` in the form of the field `eref` of a waiting frame. -/
theorem ProgFrag.erefW {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} (hP : ProgFrag env tys B ann) {b : BodyId} {bd : Body}
    {k : BlockId} {blk : Block} {c0 i0 : Cells} (hB : B b) (hb : env.prog.bodies[b]? = some bd)
    (hblk : bd.blocks[k]? = some blk) (hc0 : (ann b).1[k]? = some (some c0))
    (hi0 : (ann b).2[k]? = some (some i0)) (hcl : blk.cleanup = false)
    (hnf : flatTerm blk.term.kind = false) (hnv : valueTerm blk.term.kind = false)
    (hni : itemTerm tys bd blk.term.kind = false) :
    ∀ bd' blk' c0' i0', env.prog.bodies[b]? = some bd' → bd'.blocks[k]? = some blk' →
      (ann b).1[k]? = some (some c0') → (ann b).2[k]? = some (some i0') →
      erefFree tys bd' (i0'.run (stmtsInit blk' blk'.stmts.size)) = true := by
  intro bd' blk' c0' i0' hb' hblk' hc0' hi0'
  rw [hb] at hb'; cases hb'
  rw [hblk] at hblk'; cases hblk'
  rw [hc0] at hc0'; cases hc0'
  rw [hi0] at hi0'; cases hi0'
  exact hP.erefAt hB hb hblk hc0 hi0 hcl hnf hnv hni

/-- `ProgFrag.erefAtL` in the form of the field `eref` of a frame that waits at a call
(`Waits`, stage C2). -/
theorem ProgFrag.erefWL {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} (hP : ProgFrag env tys B ann) {b : BodyId} {bd : Body}
    {k : BlockId} {blk : Block} {c0 i0 : Cells} (hB : B b) (hb : env.prog.bodies[b]? = some bd)
    (hblk : bd.blocks[k]? = some blk) (hc0 : (ann b).1[k]? = some (some c0))
    (hi0 : (ann b).2[k]? = some (some i0)) (hcl : blk.cleanup = false)
    (hnf : flatTerm blk.term.kind = false) (hni : itemTerm tys bd blk.term.kind = false) :
    ∀ bd' blk' c0' i0', env.prog.bodies[b]? = some bd' → bd'.blocks[k]? = some blk' →
      (ann b).1[k]? = some (some c0') → (ann b).2[k]? = some (some i0') →
      erefFreeL tys bd' (i0'.run (stmtsInit blk' blk'.stmts.size)) = true := by
  intro bd' blk' c0' i0' hb' hblk' hc0' hi0'
  rw [hb] at hb'; cases hb'
  rw [hblk] at hblk'; cases hblk'
  rw [hc0] at hc0'; cases hc0'
  rw [hi0] at hi0'; cases hi0'
  exact hP.erefAtL hB hb hblk hc0 hi0 hcl hnf hni

theorem lins_callState (b : BodyId) (cb : Body) (henv : HEnv) (f : Frame) (dest : Place)
    (next : Option BlockId) (vs : List Val) (s : State) (caps : Array Addr := #[]) :
    (callState b cb henv f dest next vs s caps).lins = s.lins := by
  show (allocState (argCells cb vs _).2 .moved).lins = s.lins
  simp only [allocState, argCells, foldl_argStep_lins]
  exact lins_withTop _ _

/-- A cell of a frame below the top frame `f` keeps a live linear id over a step of `f`
with the linear footprint `LinFoot` (M8). -/
theorem linKeep_below {f : Frame} {O : Addr → Prop} {s s1 s' : State} {ws : List SFrame}
    {w : SFrame} {l : LocalId} {b : Addr}
    (hfr : s.frames = .code f :: ws) (hlf : LinFoot f O s s1) (hl : s'.lins = s1.lins)
    (hw : w ∈ ws ++ contFrames s) (hb : w.cellOf l = some b) (hbs : b < s.heap.size)
    (hnf : ∀ l' : LocalId, l' ∉ f.lent → f.cells[l']? ≠ some (some b)) (hO : ¬ O b) :
    LinKeepAt s s' b := by
  intro v hv n oa hn h
  rcases hlf n oa h with e | hno
  · rw [hl]; exact e
  · exact absurd (by rw [cellId_some hv]; exact hn)
      (hno w (by
        rw [hfr]
        exact List.mem_append.mpr ((List.mem_append.mp hw).imp id park_of_cont)) l b hb hbs hnf hO)

/-! ### The frames of the other tasks (M10 part 2)

A step of the current task reads and writes only cells of its own stack, buffers of
its cells and new addresses. The frames of the other tasks are like the frames below
the top frame: their cells keep their values. -/

/-- The frames of the other tasks and the templates of the `multi` continuations (stage
MM): their cells are addresses of the heap, and no frame of the stack or of a fresh
continuation has one of them. -/
def Others (s : State) : Prop :=
  ∀ w ∈ taskFrames s, ∀ (l : LocalId) (a : Addr), w.cellOf l = some a →
    a < s.heap.size ∧ ∀ w' ∈ s.frames ++ contFrames s, ∀ l' : LocalId, w'.cellOf l' ≠ some a

/-- A step that changes only cell `b` of the top frame keeps `OthersHoldB` (stage C2): a
cell of another task is not `b`, and a buffer is not a cell. -/
theorem othersHoldB_store' {s s' : State} {b : Addr} (hown : OwnInv s) (hbc : IsCell s b)
    (hnb : ∀ b', ForkHeld s b' → b' ≠ b) (hh : ∀ x, x ≠ b → s'.heap[x]? = s.heap[x]?)
    (hfh : ∀ b, ForkHeld s b → ForkHeld s' b) : OthersHoldB s s' :=
  OthersHold.withBufs (fun b' hb' => ⟨hfh b' hb', fun _ => keeps_of_eq (hh b' (hnb b' hb'))⟩) hown
    fun a y ha hy => hh y fun e => (hown.out a y ha hy).1 (e ▸ hbc)

/-- A cell of a frame of the running task is not a cell of `ForkHeld`. -/
theorem ForkHeld.ne_run {s : State} {b b' : Addr} {w : SFrame} {l : LocalId} (hO : Others s)
    (hw : w ∈ s.frames ++ contFrames s) (hl : w.cellOf l = some b) (hb' : ForkHeld s b') :
    b' ≠ b := by
  intro e
  obtain ⟨w', hw', l', hl'⟩ := hb'.task
  exact (hO w' hw' l' b' hl').2 w hw l (e ▸ hl)

theorem othersHoldB_store {s s' : State} {f : Frame} {ws : List SFrame} {l : LocalId} {b : Addr}
    (hown : OwnInv s) (hO : Others s) (hfr : s.frames = .code f :: ws)
    (hbc : f.cells[l]? = some (some b)) (hh : ∀ x, x ≠ b → s'.heap[x]? = s.heap[x]?)
    (hfh : ∀ b, ForkHeld s b → ForkHeld s' b) : OthersHoldB s s' := by
  have hcb : (SFrame.code f).cellOf l = some b := (cellOf_code f l b).mpr hbc
  have hmf : SFrame.code f ∈ s.frames := by rw [hfr]; exact List.mem_cons_self ..
  exact othersHoldB_store' hown (.inl ⟨_, hmf, l, hcb⟩)
    (fun _ hb' => hb'.ne_run hO (List.mem_append_left _ hmf) hcb) hh hfh

/-- The cells of the frames of the other tasks and of the templates that are still
there after the step keep their values, their `kept` flags and their live linear ids. A
template that the step drops (stage MM, the end of a clause) can lose its cells. The
buffers of these cells keep their values too (stage C1): a step changes only the buffers
of the running task. -/
def OthersKept (s s' : State) : Prop :=
  ∀ w ∈ taskFrames s, w ∈ taskFrames s' → ∀ (l : LocalId) (a : Addr), w.cellOf l = some a →
    Keeps s s' a ∧ s'.kept.getD a false = s.kept.getD a false ∧ LinKeepAt s s' a ∧
      ∀ b ∈ bufsAt s.heap a, Keeps s s' b

/-- A buffer of a cell of another task (stage C1). -/
def TaskBuf (s : State) (b : Addr) : Prop :=
  ∃ w ∈ taskFrames s, ∃ (l : LocalId) (a : Addr), w.cellOf l = some a ∧ b ∈ bufsAt s.heap a

/-- Each cell of a frame of the stack or of a continuation after the step is a cell of
such a frame before it, or a new address. -/
def CellsFrom (s s' : State) : Prop :=
  ∀ w ∈ s'.frames ++ contFrames s', ∀ (l : LocalId) (a : Addr), w.cellOf l = some a →
    (∃ w0 ∈ s.frames ++ contFrames s, ∃ l0 : LocalId, w0.cellOf l0 = some a) ∨ s.heap.size ≤ a

/-- The facts on the rest of the state that the frames of a stack that does not run
need to keep their invariant (`chain_keep`): the capture cells keep their values and
flags, no continuation goes, the next handler id does not get smaller, a clause that is
done stays done, and the facts `T` on the templates. -/
def BgKeepG (T : State → State → Prop) (s s' : State) : Prop :=
  (∀ a : Addr, s.capture.getD a false = true → Keeps s s' a ∧ s'.capture.getD a false = true) ∧
  s.conts.size ≤ s'.conts.size ∧ s.nextId ≤ s'.nextId ∧
  (∀ j h, ClauseDone s j h → ClauseDone s' j h) ∧ ScopesKeep s s' ∧ s.sims.size ≤ s'.sims.size ∧
  T s s' ∧
  /- No old record becomes fresh, and no fresh record gets a new owner (U5g.3). -/
  KMineAll s s'

/-- `BgKeepG` with `KMineUp` in place of `KMineAll`: the facts for the view of a task that
does not run (`UnwS.keep`). -/
def BgKeepU (T : State → State → Prop) (s s' : State) : Prop :=
  (∀ a : Addr, s.capture.getD a false = true → Keeps s s' a ∧ s'.capture.getD a false = true) ∧
  s.conts.size ≤ s'.conts.size ∧ s.nextId ≤ s'.nextId ∧
  (∀ j h, ClauseDone s j h → ClauseDone s' j h) ∧ ScopesKeep s s' ∧ s.sims.size ≤ s'.sims.size ∧
  T s s' ∧ KMineUp s s'

theorem BgKeepG.kmA {T : State → State → Prop} {s s' : State} (h : BgKeepG T s s') :
    KMineAll s s' := h.2.2.2.2.2.2.2

/-- The step keeps the templates of the `multi` continuations (stage MM). -/
def TemplEq (s s' : State) : Prop :=
  templRs s' = templRs s ∧ TemplBack s s' ∧
    /- The step keeps the fresh records of the other tasks (U5g.3). -/
    heldFrames s' = heldFrames s

/-- With the same templates, the stripped templates are the same. -/
theorem TemplEq.fr {s s' : State} (h : TemplEq s s') : templFrames s' = templFrames s := by
  rw [templFrames_eq, templFrames_eq, h.1]

theorem templEq_of_map {s s' : State}
    (h : s'.conts.toList.map templR = s.conts.toList.map templR)
    (hh : heldFrames s' = heldFrames s) : TemplEq s s' :=
  ⟨templRs_eq_of_map h, .of_map h, hh⟩

theorem templEq_of_conts {s s' : State} (h : s'.conts = s.conts)
    (hcur : s'.cur = s.cur := by cur_eq) : TemplEq s s' :=
  ⟨templRs_of_conts h, .of_conts h, heldFrames_of h hcur⟩

theorem TemplEq.held {s s' : State} (h : TemplEq s s') : heldFrames s' = heldFrames s := h.2.2

theorem TemplEq.refl (s : State) : TemplEq s s := templEq_of_conts rfl

theorem TemplEq.trans {s s' s'' : State} (h1 : TemplEq s s') (h2 : TemplEq s' s'') :
    TemplEq s s'' := ⟨h2.1.trans h1.1, h1.2.1.trans h2.2.1, h2.2.2.trans h1.2.2⟩

/-- `BgKeepG` with the same templates: the facts of most steps. A `resume` of a fresh
`multi` continuation adds a template, and it gives `BgKeepG` with other facts on the
templates (stage MM). -/
def BgKeep (s s' : State) : Prop := BgKeepG TemplEq s s'

/-- `TemplsOk` in a state with the same heap, `kept` table, records and ids. -/
theorem TemplsOk.congr {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s s' : State} (h : TemplsOk env tys B ann s)
    (hh : s'.heap = s.heap) (hk : s'.kept = s.kept) (hc : s'.conts = s.conts)
    (hn : s'.nextId = s.nextId) : TemplsOk env tys B ann s' := by
  refine ⟨?_, by rw [templFrames_of_conts hc]; exact h.2.1,
    by rw [templFrames_of_conts hc]; exact h.2.2.1,
    h.2.2.2.keep (.of_conts hc) (fun _ _ _ _ a _ => ⟨keeps_of_eq (by rw [hh]), by rw [hk]⟩)
      (Nat.le_of_eq hn.symm)⟩
  rw [templRs_of_conts hc]; exact h.1.congr hh

/-- The strip of a frame of a template is a frame of the stripped templates. -/
theorem strip_mem_templFrames {s : State} {w : SFrame} (hw : w ∈ templRs s) :
    stripF w ∈ templFrames s := by
  rw [templFrames_eq]; exact List.mem_map_of_mem hw

/-- A step with `BgKeep` keeps `TemplsOk`. -/
theorem TemplsOk.keep {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s s' : State} (h : TemplsOk env tys B ann s)
    (hbg : BgKeep s s') (hok : OthersKept s s') : TemplsOk env tys B ann s' := by
  have e := hbg.2.2.2.2.2.2.1.1
  have ef := TemplEq.fr hbg.2.2.2.2.2.2.1
  refine ⟨?_, by rw [ef]; exact h.2.1, by rw [ef]; exact h.2.2.1,
    h.2.2.2.keep hbg.2.2.2.2.2.2.1.2.1 (fun w hw hw' l a hl =>
      let x := hok w (List.mem_append_right _ hw) (List.mem_append_right _ hw') l a hl
      ⟨x.1, x.2.1⟩) hbg.2.2.1⟩
  rw [e]
  exact h.1.keep fun w hw l a hl => (hok (stripF w)
    (List.mem_append_right _ (strip_mem_templFrames hw))
    (List.mem_append_right _ (strip_mem_templFrames (e ▸ hw))) l a
    (by rw [cellOf_stripF]; exact hl)).1


/-- The templates after the step are a sublist of the templates before it: the end of a
clause drops a template (stage MM). -/
def TemplSub (s s' : State) : Prop :=
  (templRs s').Sublist (templRs s) ∧ TemplBack s s' ∧ heldFrames s' = heldFrames s

/-- Under `TemplSub` the stripped templates are a sublist. -/
theorem TemplSub.fr {s s' : State} (h : TemplSub s s') :
    (templFrames s').Sublist (templFrames s) := by
  rw [templFrames_eq, templFrames_eq]; exact h.1.map _

/-- `BgKeepG` with `TemplSub`: the facts of the steps that do not resume a `multi`
continuation (stage MM). -/
def BgKeepS (s s' : State) : Prop := BgKeepG TemplSub s s'

theorem ContsSameD.templS {s s' : State} (h : ContsSameD s s') : TemplSub s s' :=
  ⟨h.templSubR, h.tback, h.held⟩

theorem BgKeep.toS {s s' : State} (h : BgKeep s s') : BgKeepS s s' :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
    ⟨by rw [h.2.2.2.2.2.2.1.1]; exact List.Sublist.refl _, h.2.2.2.2.2.2.1.2.1, TemplEq.held h.2.2.2.2.2.2.1⟩,
    h.kmA⟩

/-- A step with `BgKeepS` keeps `TemplsOk`. -/
theorem TemplsOk.keepS {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s s' : State} (h : TemplsOk env tys B ann s)
    (hbg : BgKeepS s s') (hok : OthersKept s s') : TemplsOk env tys B ann s' := by
  have eR : (templRs s').Sublist (templRs s) := hbg.2.2.2.2.2.2.1.1
  have e : (templFrames s').Sublist (templFrames s) := TemplSub.fr hbg.2.2.2.2.2.2.1
  refine ⟨(h.1.sub eR).keep fun w hw l a hl => (hok (stripF w)
      (List.mem_append_right _ (strip_mem_templFrames (eR.subset hw)))
      (List.mem_append_right _ (strip_mem_templFrames hw)) l a
      (by rw [cellOf_stripF]; exact hl)).1, ?_, fun hne => h.2.2.1 fun h0 => ?_,
    h.2.2.2.keep hbg.2.2.2.2.2.2.1.2.1 (fun w hw hw' l a hl =>
      let x := hok w (List.mem_append_right _ hw) (List.mem_append_right _ hw') l a hl
      ⟨x.1, x.2.1⟩) hbg.2.2.1⟩
  · exact h.2.1.sublist e
  · rw [h0] at e; exact hne (List.sublist_nil.mp e)

/-- The facts on the templates after a step of the running task (stage MM): the
templates are good, they are the same or the program has a `multi` operation, and they
come from the templates or the continuations before the step (`TemplFrom`). -/
def TemplOut (env : Env) (tys : Tys) (B : BodyId → Prop) (ann : BodyId → CellAnn × CellAnn)
    (s s' : State) : Prop :=
  TemplsOk env tys B ann s' ∧ (templFrames s' = templFrames s ∨ HasMulti env) ∧ TemplFrom s s' ∧
    heldFrames s' = heldFrames s

/-- A step with `BgKeep` gives `BgKeepG` with `TemplOut`. -/
theorem BgKeep.out {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s s' : State} (hT : TemplsOk env tys B ann s)
    (hbg : BgKeep s s') (hok : OthersKept s s') : BgKeepG (TemplOut env tys B ann) s s' :=
  ⟨hbg.1, hbg.2.1, hbg.2.2.1, hbg.2.2.2.1, hbg.2.2.2.2.1, hbg.2.2.2.2.2.1, ⟨hT.keep hbg hok,
    .inl (TemplEq.fr hbg.2.2.2.2.2.2.1), .of_eq (TemplEq.fr hbg.2.2.2.2.2.2.1), TemplEq.held hbg.2.2.2.2.2.2.1⟩,
    hbg.kmA⟩

/-- A step with `BgKeepS` gives `BgKeepG` with `TemplOut`. -/
theorem BgKeepS.out {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s s' : State} (hT : TemplsOk env tys B ann s)
    (hbg : BgKeepS s s') (hok : OthersKept s s') : BgKeepG (TemplOut env tys B ann) s s' := by
  have e : (templFrames s').Sublist (templFrames s) := TemplSub.fr hbg.2.2.2.2.2.2.1
  refine ⟨hbg.1, hbg.2.1, hbg.2.2.1, hbg.2.2.2.1, hbg.2.2.2.2.1, hbg.2.2.2.2.2.1, ⟨hT.keepS hbg hok,
    ?_, fun w hw => .inl (e.subset hw), hbg.2.2.2.2.2.2.1.2.2⟩, hbg.kmA⟩
  by_cases h0 : templFrames s = []
  · refine .inl ?_
    rw [h0] at e ⊢; exact List.sublist_nil.mp e
  · exact .inr (hT.2.2.1 h0)

/-- Timeout mark `x` is a frame of `fs`, or a frame of an unwinding in `fs` (U5b.2b). -/
def TmIn (x : Nat) (fs : List SFrame) : Prop := ∃ th, SFrame.timeout x th ∈ flatU fs

/-- Each element of `takeWhile p` satisfies `p`. -/
theorem of_mem_takeWhile {α : Type} {p : α → Bool} {l : List α} {a : α}
    (h : a ∈ l.takeWhile p) : p a = true := by
  induction l with
  | nil => simp at h
  | cons x xs ih =>
    simp only [List.takeWhile_cons] at h
    split at h
    · rcases List.mem_cons.mp h with rfl | h
      · assumption
      · exact ih h
    · simp at h

/-- A mark of the live frames is a mark of the stack. -/
theorem TmIn.of_live {x : Nat} {fs : List SFrame}
    (h : TmIn x (fs.takeWhile (fun w => !isUnwind w))) : TmIn x fs := by
  obtain ⟨th, hm⟩ := h
  refine ⟨th, mem_flatU.mpr (.inl ?_)⟩
  rcases mem_flatU.mp hm with hm | ⟨W, ab, af, p, k, hu, -⟩
  · exact (List.takeWhile_sublist _).subset hm
  · have := of_mem_takeWhile hu
    simp [isUnwind] at this

/-- The timeout marks after a step (U5b.2b): a mark with an old id was a mark of the stack
or of a continuation before the step, and an id that goes from `expired` is the id of
such a mark. So the step does not touch the timeout marks of the other tasks. -/
def MarkFrom (s s' : State) : Prop :=
  ∀ x, (TmIn x (s'.frames ++ contFrames s') →
      TmIn x (s.frames ++ contFrames s) ∨ (s.nextId ≤ x ∧ x < s'.nextId)) ∧
    (x < s.nextId → x ∈ s.expired → x ∉ s'.expired → TmIn x (s.frames ++ contFrames s))

/-- What a step of the current task gives to the other tasks. -/
def OthersStep (s s' : State) : Prop :=
  OthersKept s s' ∧ CellsFrom s s' ∧ BgKeep s s' ∧ MarkFrom s s'

/-- A step that keeps the cells of the other tasks, their buffers and `ForkHeld` keeps
`OthersHoldB` (stage C2). -/
theorem othersHoldB_of_kept {s s' : State} (hown : OwnInv s) (hk : OthersKept s s')
    (ho : ∀ w ∈ otherTaskFrames s, w ∈ taskFrames s')
    (hfh : ∀ b, ForkHeld s b → ForkHeld s' b) : OthersHoldB s s' := by
  intro b hb
  obtain ⟨w, hw, l, hl⟩ := hb.other
  have hbc : IsCell s b := .inr ⟨w, List.mem_append_right _ (List.mem_append_left _ hw), l, hl⟩
  obtain ⟨hkb, -, -, hby⟩ := hk w (List.mem_append_left _ hw) (ho w hw) l b hl
  exact ⟨hfh b hb, fun _ => ⟨hkb, keeps_bufKeep hown hbc hkb fun y hy =>
    keeps_eq_of_bufV (hby y hy) (bufV_of_mem_bufsAt hy)⟩⟩

/-- The same scheduler view gives the same frames of the other tasks. -/
theorem otherTF_of_view {s s' : State} (hv : schedView s' = schedView s)
    (hh : heldFrames s' = heldFrames s := by held_eq) :
    otherTaskFrames s' = otherTaskFrames s := by
  simp only [schedView, Prod.mk.injEq] at hv
  unfold otherTaskFrames stackFrames; rw [hv.1, hv.2.1, hh]

/-- The same scheduler view and the same frames of the other tasks give the same held
frames (U5g.3). -/
theorem heldFrames_of_otherTF {s s' : State} (hv : schedView s' = schedView s)
    (ho : otherTaskFrames s' = otherTaskFrames s) : heldFrames s' = heldFrames s := by
  have hs : stackFrames s' = stackFrames s := by
    simp only [schedView, Prod.mk.injEq] at hv
    unfold stackFrames; rw [hv.1, hv.2.1]
  unfold otherTaskFrames at ho
  rw [hs] at ho
  exact List.append_cancel_left ho

theorem otherTF_tmDelM (ms : List SFrame) (s : State) :
    otherTaskFrames (tmDelM ms s) = otherTaskFrames s := by
  unfold tmDelM
  split <;> rfl

/-- `othersHoldB_of_kept` for a step with the same scheduler view. -/
theorem othersHoldB_of_view {s s' : State} (hown : OwnInv s) (hk : OthersKept s s')
    (hv : schedView s' = schedView s) (hh : heldFrames s' = heldFrames s := by held_eq) :
    OthersHoldB s s' := by
  refine othersHoldB_of_kept hown hk (fun w hw => List.mem_append_left _ ?_) (schedView_forkHeld hv)
  rw [otherTF_of_view hv hh]; exact hw

theorem BgKeep.templ {s s' : State} (h : BgKeep s s') : templFrames s' = templFrames s :=
  TemplEq.fr h.2.2.2.2.2.2.1

theorem BgKeep.held {s s' : State} (h : BgKeep s s') : heldFrames s' = heldFrames s :=
  TemplEq.held h.2.2.2.2.2.2.1

theorem ContsSame.templEq {s s' : State} (h : ContsSame s s') : TemplEq s s' :=
  ⟨by unfold templRs; simp only [List.flatMap_def, h.map _ fun _ _ hs => hs.frR], h.tback, h.held⟩

theorem OthersStep.templ {s s' : State} (h : OthersStep s s') : templFrames s' = templFrames s :=
  h.2.2.1.templ

theorem MarkFrom.refl (s : State) : MarkFrom s s := fun _ => ⟨.inl, fun _ h h' => absurd h h'⟩

theorem MarkFrom.trans {s1 s2 s3 : State} (h1 : MarkFrom s1 s2) (h2 : MarkFrom s2 s3)
    (hn : s1.nextId ≤ s2.nextId) (hn' : s2.nextId ≤ s3.nextId) : MarkFrom s1 s3 := by
  intro x
  have hm2 : TmIn x (s2.frames ++ contFrames s2) →
      TmIn x (s1.frames ++ contFrames s1) ∨ (s1.nextId ≤ x ∧ x < s3.nextId) := fun h =>
    ((h1 x).1 h).imp id fun ⟨a, b⟩ => ⟨a, Nat.lt_of_lt_of_le b hn'⟩
  refine ⟨fun h => ?_, fun hx he hn3 => ?_⟩
  · rcases (h2 x).1 h with h | ⟨a, b⟩
    · exact hm2 h
    · exact .inr ⟨Nat.le_trans hn a, b⟩
  by_cases he2 : x ∈ s2.expired
  · rcases hm2 ((h2 x).2 (Nat.lt_of_lt_of_le hx hn) he2 hn3) with h | ⟨a, -⟩
    · exact h
    · exact absurd hx (Nat.not_lt.mpr a)
  · exact (h1 x).2 hx he he2

theorem CalmP.expired {s s' : State} (h : CalmP s s') : s'.expired = s.expired :=
  congrArg (fun v => v.2.2.2.2.2.2.2.2) h.1

theorem Calm.expired {s s' : State} (h : Calm s s') : s'.expired = s.expired :=
  congrArg (fun v => v.2.2.2.2.2.2.2.2) h.1

macro_rules
  | `(tactic| exp_le) => `(tactic| (intro _ h; rw [Calm.expired ‹_›] at h; exact h))
macro_rules
  | `(tactic| exp_le) => `(tactic| (intro _ h; rw [CalmP.expired ‹_›] at h; exact h))

/-- A step whose new timeout marks have new ids, and that removes ids from `expired` only
for its own marks. -/
theorem markFrom_of {s s' : State}
    (hm : ∀ x th, SFrame.timeout x th ∈ flatU (s'.frames ++ contFrames s') →
      SFrame.timeout x th ∈ flatU (s.frames ++ contFrames s) ∨ (s.nextId ≤ x ∧ x < s'.nextId))
    (he : ∀ x ∈ s.expired, x ∈ s'.expired ∨ TmIn x (s.frames ++ contFrames s)) : MarkFrom s s' := by
  intro x
  refine ⟨fun ⟨th, h⟩ => ?_, fun _ h1 h2 => (he x h1).resolve_left h2⟩
  rcases hm x th h with h | h
  · exact .inl ⟨th, h⟩
  · exact .inr h

/-- A frame that is no timeout mark and no unwinding. -/
def noTm : SFrame → Bool
  | .timeout .. => false
  | .unwind .. => false
  | _ => true

/-- New frames with no timeout mark and no unwinding on top of the frames below the old
top code frame keep the timeout marks. -/
theorem markFrom_codes {s s' : State} {f : Frame} {ws pre : List SFrame}
    (hfr : s.frames = .code f :: ws) (hfr' : s'.frames = pre ++ ws)
    (hpre : ∀ w ∈ pre, noTm w = true)
    (hc : contFrames s' = contFrames s) (he : s'.expired = s.expired) : MarkFrom s s' := by
  have hin : ∀ w, w ∈ ws ++ contFrames s → w ∈ s.frames ++ contFrames s := fun w hw => by
    rw [hfr]; exact List.mem_cons_of_mem _ hw
  refine markFrom_of (fun x th h => .inl ?_) (fun x hx => .inl (he ▸ hx))
  rw [hfr', hc, List.append_assoc] at h
  rcases mem_flatU.mp h with h | ⟨fs, ds, a, p, xs, hu, hm⟩
  · refine mem_flatU.mpr (.inl (hin _ ?_))
    rcases List.mem_append.mp h with h | h
    · have := hpre _ h; simp [noTm] at this
    · exact h
  · refine mem_flatU.mpr (.inr ⟨fs, ds, a, p, xs, hin _ ?_, hm⟩)
    rcases List.mem_append.mp hu with h | h
    · have := hpre _ h; simp [noTm] at this
    · exact h

/-- The frames after the step that can be timeout marks or unwindings were frames before
it. -/
theorem markFrom_sub {s s' : State}
    (hsub : ∀ w ∈ s'.frames ++ contFrames s', noTm w = true ∨ w ∈ s.frames ++ contFrames s)
    (he : ∀ x ∈ s.expired, x ∈ s'.expired ∨ TmIn x (s.frames ++ contFrames s)) :
    MarkFrom s s' := by
  refine markFrom_of (fun x th h => .inl ?_) he
  rcases mem_flatU.mp h with h | ⟨fs, ds, a, p, xs, hu, hm⟩
  · rcases hsub _ h with h | h
    · simp [noTm] at h
    · exact mem_flatU.mpr (.inl h)
  · rcases hsub _ hu with h | h
    · simp [noTm] at h
    · exact mem_flatU.mpr (.inr ⟨fs, ds, a, p, xs, h, hm⟩)

/-- The frames after the step, with the frames of their unwindings, that can be timeout
marks were such frames before it. -/
theorem markFrom_flat {s s' : State}
    (hsub : ∀ w ∈ flatU (s'.frames ++ contFrames s'),
      noTm w = true ∨ isUnwind w = true ∨ w ∈ flatU (s.frames ++ contFrames s))
    (he : ∀ x ∈ s.expired, x ∈ s'.expired ∨ TmIn x (s.frames ++ contFrames s)) :
    MarkFrom s s' := by
  refine markFrom_of (fun x th h => .inl ?_) he
  rcases hsub _ h with h | h | h
  · simp [noTm] at h
  · simp [isUnwind] at h
  · exact h

/-- A step of an unwinding that takes its first frame: the timeout marks after it were
frames of the unwinding or below it. -/
theorem markFrom_pop {s s' : State} {w : SFrame} {more rest pre : List SFrame} {ds ds' : List Val}
    {a a' : After} {p p' : Bool} {xs xs' : List Nat}
    (hfr : s.frames = .unwind (w :: more) ds a p xs :: rest)
    (hfr' : s'.frames = pre ++ .unwind more ds' a' p' xs' :: rest)
    (hpre : ∀ v ∈ pre, noTm v = true) (hc : contFrames s' = contFrames s)
    (he : ∀ x ∈ s.expired, x ∈ s'.expired ∨ TmIn x (s.frames ++ contFrames s)) :
    MarkFrom s s' := by
  have hrest : ∀ v ∈ rest ++ contFrames s, v ∈ s.frames ++ contFrames s := fun v hv => by
    rw [hfr]; exact List.mem_cons_of_mem _ hv
  refine markFrom_flat (fun v hv => ?_) he
  rw [hfr', hc, List.append_assoc] at hv
  rcases mem_flatU.mp hv with hv | ⟨fs1, ds1, a1, p1, xs1, hu, hm⟩
  · rcases List.mem_append.mp hv with hv | hv
    · exact .inl (hpre v hv)
    · rcases List.mem_cons.mp hv with rfl | hv
      · exact .inr (.inl rfl)
      · exact .inr (.inr (mem_flatU.mpr (.inl (hrest v hv))))
  · rcases List.mem_append.mp hu with hu | hu
    · have := hpre _ hu; simp [noTm] at this
    · rcases List.mem_cons.mp hu with hu | hu
      · simp only [SFrame.unwind.injEq] at hu
        rw [hu.1] at hm
        exact .inr (.inr (mem_flatU.mpr (.inr ⟨w :: more, ds, a, p, xs,
          List.mem_append_left _ (by rw [hfr]; exact List.mem_cons_self ..), List.mem_cons_of_mem _ hm⟩)))
      · exact .inr (.inr (mem_flatU.mpr (.inr ⟨fs1, ds1, a1, p1, xs1, hrest _ hu, hm⟩)))

/-- An id that `tmDelM` takes from `expired` is the id of its timeout mark. -/
theorem tmDelM_exp (ms : List SFrame) (s : State) (x : Nat) (h1 : x ∈ s.expired)
    (h2 : x ∉ (tmDelM ms s).expired) : ∃ th, SFrame.timeout x th ∈ ms := by
  unfold tmDelM at h2
  split at h2
  · rename_i id th
    simp only [tmDel, List.mem_filter, bne_iff_ne, ne_eq, not_and, Decidable.not_not] at h2
    exact ⟨th, by rw [h2 h1]; exact List.mem_singleton_self _⟩
  · exact absurd h1 h2

/-- A change of the top code frame keeps the timeout marks. -/
theorem markFrom_top {s s' : State} {f g : Frame} {ws : List SFrame}
    (hfr : s.frames = .code f :: ws) (hfr' : s'.frames = .code g :: ws)
    (hc : contFrames s' = contFrames s) (he : s'.expired = s.expired) : MarkFrom s s' :=
  markFrom_codes (pre := [.code g]) hfr hfr' (by simp [noTm]) hc he

/-- Three new frames with no timeout mark (a handler or a scope) keep the timeout marks. -/
theorem markFrom_push3 {s s' : State} {f : Frame} {x1 x2 x3 : SFrame} {ws : List SFrame}
    (hfr : s.frames = .code f :: ws) (hfr' : s'.frames = x1 :: x2 :: x3 :: ws)
    (hn : noTm x1 = true ∧ noTm x2 = true ∧ noTm x3 = true)
    (hc : contFrames s' = contFrames s) (he : s'.expired = s.expired) : MarkFrom s s' :=
  markFrom_codes (pre := [x1, x2, x3]) hfr hfr' (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact hn.1
    · exact hn.2.1
    · exact hn.2.2) hc he

/-- A new code frame on top of the changed top frame (a call) keeps the timeout marks. -/
theorem markFrom_push {s s' : State} {f g G : Frame} {ws : List SFrame}
    (hfr : s.frames = .code f :: ws) (hfr' : s'.frames = .code G :: .code g :: ws)
    (hc : contFrames s' = contFrames s) (he : s'.expired = s.expired) : MarkFrom s s' :=
  markFrom_codes (pre := [.code G, .code g]) hfr hfr' (by simp [noTm]) hc he

/-- A call that puts a new timeout mark with a new id (`with_timeout`, U5a) between the old
top code frame and a new code frame keeps the old timeout marks. -/
theorem markFrom_mark {s s' : State} {f g G : Frame} {ws : List SFrame} {id : Nat} {h : HEnv}
    (hfr : s.frames = .code f :: ws) (hfr' : s'.frames = .code G :: .timeout id h :: .code g :: ws)
    (hid : s.nextId ≤ id) (hid' : id < s'.nextId)
    (hc : contFrames s' = contFrames s) (he : s'.expired = s.expired) : MarkFrom s s' := by
  have hin : ∀ w, w ∈ ws ++ contFrames s → w ∈ s.frames ++ contFrames s := fun w hw => by
    rw [hfr]; exact List.mem_cons_of_mem _ hw
  refine markFrom_of (fun x th hm => ?_) (fun x hx => .inl (he ▸ hx))
  rw [hfr', hc] at hm
  rcases mem_flatU.mp hm with hm | ⟨fs, ds, a, p, xs, hu, hm⟩
  · simp only [List.cons_append, List.mem_cons] at hm
    rcases hm with hm | hm | hm | hm
    · cases hm
    · cases hm; exact .inr ⟨hid, hid'⟩
    · cases hm
    · exact .inl (mem_flatU.mpr (.inl (hin _ hm)))
  · simp only [List.cons_append, List.mem_cons] at hu
    rcases hu with hu | hu | hu | hu
    · cases hu
    · cases hu
    · cases hu
    · exact .inl (mem_flatU.mpr (.inr ⟨fs, ds, a, p, xs, hin _ hu, hm⟩))

theorem othersKept_of_eq {s s' : State} (hh : s'.heap = s.heap) (hk : s'.kept = s.kept)
    (hl : s'.lins = s.lins) : OthersKept s s' :=
  fun _ _ _ _ _ _ => ⟨keeps_of_eq (by rw [hh]), by rw [hk], linKeepAt_of_eq hl,
    fun _ _ => keeps_of_eq (by rw [hh])⟩

theorem cellsFrom_refl (s : State) : CellsFrom s s :=
  fun w hw l _ ha => .inl ⟨w, hw, l, ha⟩

/-- The frames of the other tasks after a step. -/
theorem Others.step {s s' : State} (h : Others s) (hs : CellsFrom s s')
    (ht : taskFrames s' = taskFrames s) (hz : s.heap.size ≤ s'.heap.size) : Others s' := by
  intro w hw l a ha
  rw [ht] at hw
  obtain ⟨hlt, hno⟩ := h w hw l a ha
  refine ⟨Nat.lt_of_lt_of_le hlt hz, fun w' hw' l' hl' => ?_⟩
  rcases hs w' hw' l' a hl' with ⟨w0, hw0, l0, hl0⟩ | hge
  · exact hno w0 hw0 l0 hl0
  · exact absurd hlt (Nat.not_lt.mpr hge)

/-- The frames of the other tasks after a step that keeps their cells: a kept cell of
the heap stays a cell of the heap. -/
theorem Others.step' {s s' : State} (h : Others s) (hk : OthersKept s s') (hs : CellsFrom s s')
    (ht : taskFrames s' = taskFrames s) : Others s' := by
  intro w hw l a ha
  rw [ht] at hw
  obtain ⟨hlt, hno⟩ := h w hw l a ha
  have hlt' : a < s'.heap.size := by
    rcases (hk w hw (by rw [ht]; exact hw) l a ha).1 with e | ⟨-, -, w', -, -, e, -, -⟩
    · obtain ⟨x, hx⟩ : ∃ x, s.heap[a]? = some x := ⟨_, Array.getElem?_eq_getElem hlt⟩
      rw [hx] at e
      exact lt_of_getElem? e
    · exact lt_of_getElem? e
  refine ⟨hlt', fun w' hw' l' hl' => ?_⟩
  rcases hs w' hw' l' a hl' with ⟨w0, hw0, l0, hl0⟩ | hge
  · exact hno w0 hw0 l0 hl0
  · exact absurd hlt (Nat.not_lt.mpr hge)

/-- With no frame in a continuation, a cell is a cell of a frame of the stack or of
another task. -/
theorem IsCell.frT {s : State} {a : Addr} (h : IsCell s a) (hnc : contFrames s = []) :
    ∃ w ∈ s.frames ++ taskFrames s, ∃ l : LocalId, w.cellOf l = some a := by
  rcases h with ⟨w, hw, l, hl⟩ | ⟨w, hw, l, hl⟩
  · exact ⟨w, List.mem_append_left _ hw, l, hl⟩
  · rcases List.mem_append.mp hw with hw | hw
    · rw [hnc] at hw; cases hw
    · exact ⟨w, List.mem_append_right _ hw, l, hl⟩

/-- A cell of another task is no cell of a frame of the stack. -/
theorem Others.not_frame {s : State} (hO : Others s) {w : SFrame} (hw : w ∈ taskFrames s)
    {l : LocalId} {a : Addr} (ha : w.cellOf l = some a) {w' : SFrame} (hw' : w' ∈ s.frames)
    (l' : LocalId) : w'.cellOf l' ≠ some a :=
  (hO w hw l a ha).2 w' (List.mem_append_left _ hw') l'

theorem others_nil {s : State} (h : taskFrames s = []) : Others s := by
  intro w hw; rw [h] at hw; cases hw

/-- With no frame in a continuation, a parked cell is a cell of another task: an address
of the heap. -/
theorem lt_park {s : State} (hnc : contFrames s = []) (hO : Others s) {w : SFrame}
    (hw : w ∈ parkFrames s) {l : LocalId} {a : Addr} (ha : w.cellOf l = some a) :
    a < s.heap.size := by
  rcases List.mem_append.mp hw with hw | hw
  · rw [hnc] at hw; cases hw
  · exact (hO w hw l a ha).1

/-- A cell of another task is a cell of the state. -/
theorem isCell_task {s : State} {w : SFrame} (hw : w ∈ taskFrames s)
    {l : LocalId} {a : Addr} (ha : w.cellOf l = some a) : IsCell s a :=
  .inr ⟨w, List.mem_append_right _ hw, l, ha⟩

/-- The top frame changes with new cells or cells of the old top frame; the frames below
and the continuations stay. -/
theorem cellsFrom_top {s s' : State} {f g : Frame} {ws : List SFrame}
    (hfr : s.frames = .code f :: ws) (hfr' : s'.frames = .code g :: ws) (hnew : NewCells f g s)
    (hc : contFrames s' = contFrames s) : CellsFrom s s' := by
  intro w hw l a ha
  rw [hfr', hc] at hw
  rcases List.mem_append.mp hw with hw | hw
  · rcases List.mem_cons.mp hw with rfl | hw
    · rcases hnew l a ((cellOf_code g l a).mp ha) with ⟨l', hl', -⟩ | hge
      · exact .inl ⟨.code f, by rw [hfr]; exact List.mem_append_left _ (List.mem_cons_self ..), l',
          (cellOf_code f l' a).mpr hl'⟩
      · exact .inr hge
    · exact .inl ⟨w, by rw [hfr]; exact List.mem_append_left _ (List.mem_cons_of_mem _ hw), l, ha⟩
  · exact .inl ⟨w, List.mem_append_right _ hw, l, ha⟩

/-- A step of the top frame `f` with the footprint `Foot` keeps the cells of the other
tasks; a later change `s1` to `s'` keeps each old address. -/
theorem othersKept_of_footP {s s1 s' : State} {f : Frame} {ws : List SFrame} {O : Addr → Prop}
    (hfr : s.frames = .code f :: ws) (hO : Others s) (hOO : ∀ a, IsCell s a → ¬ O a)
    (hft : FootP f O s s1)
    (hold : ∀ a : Addr, a < s1.heap.size → (∃ w ∈ taskFrames s, ∃ l, w.cellOf l = some a) →
      s'.heap[a]? = s1.heap[a]? ∧ s'.kept.getD a false = s1.kept.getD a false)
    (hl : s'.lins = s1.lins) (hown : OwnInv s) (hOB : ∀ b, TaskBuf s b → ¬ O b)
    (holdB : ∀ b : Addr, b < s1.heap.size → TaskBuf s b → s'.heap[b]? = s1.heap[b]?) :
    OthersKept s s' := by
  intro w hw _ l a ha
  obtain ⟨hlt, hno⟩ := hO w hw l a ha
  have hnf : ∀ l' : LocalId, f.cells[l']? ≠ some (some a) := fun l' hl' =>
    hno (.code f) (by rw [hfr]; exact List.mem_append_left _ (List.mem_cons_self ..)) l'
      ((cellOf_code f l' a).mpr hl')
  have hnO : ¬ O a := hOO a (isCell_task hw ha)
  obtain ⟨k1, k2, -⟩ := hft.2.1 a hlt (fun l _ => hnf l) hnO
  obtain ⟨e1, e2⟩ := hold a (Nat.lt_of_lt_of_le hlt hft.1) ⟨w, hw, l, ha⟩
  refine ⟨keeps_trans k1 (keeps_of_eq e1), e2.trans k2, ?_, fun b hb => ?_⟩
  rotate_left
  · have hTB : TaskBuf s b := ⟨w, hw, l, a, ha, hb⟩
    obtain ⟨hnc, hblt, -⟩ := hown.out a b (isCell_task hw ha) hb
    obtain ⟨k3, -, -⟩ := hft.2.1 b hblt (fun l' _ hl' => hnc (isCell_top ⟨ws, hfr⟩ hl'))
      (hOB b hTB)
    exact keeps_trans k3 (keeps_of_eq (holdB b (Nat.lt_of_lt_of_le hblt hft.1) hTB))
  intro v hv n oa hn e
  rcases hft.2.2.2.2 n oa e with e' | hno'
  · rw [hl]; exact e'
  · exact absurd (by rw [cellId_some hv]; exact hn)
      (hno' w (List.mem_append_right _ (List.mem_append_right _ hw)) l a ha hlt (fun l _ => hnf l) hnO)

theorem othersKept_of_foot {s s1 s' : State} {f : Frame} {ws : List SFrame} {O : Addr → Prop}
    (hfr : s.frames = .code f :: ws) (hO : Others s) (hOO : ∀ a, IsCell s a → ¬ O a)
    (hft : Foot f O s s1)
    (hold : ∀ a : Addr, a < s1.heap.size → (∃ w ∈ taskFrames s, ∃ l, w.cellOf l = some a) →
      s'.heap[a]? = s1.heap[a]? ∧ s'.kept.getD a false = s1.kept.getD a false)
    (hl : s'.lins = s1.lins) (hown : OwnInv s) (hOB : ∀ b, TaskBuf s b → ¬ O b)
    (holdB : ∀ b : Addr, b < s1.heap.size → TaskBuf s b → s'.heap[b]? = s1.heap[b]?) :
    OthersKept s s' :=
  othersKept_of_footP hfr hO hOO hft.p hold hl hown hOB holdB

/-- No cell is a buffer of a cell. -/
theorem notBuf_of_own {s : State} (hown : OwnInv s) :
    ∀ a, IsCell s a → ¬ ∃ c : Addr, IsCellS s c ∧ a ∈ bufsAt s.heap c :=
  fun a ha ⟨c, hc, hm⟩ => (hown.out c a hc.isCell hm).1 ha

/-- A buffer of a cell of another task is no buffer of a cell of the running task
(stage C1). -/
theorem notTaskBuf_of_own {s : State} (hown : OwnInv s) (hO : Others s) :
    ∀ b, TaskBuf s b → ¬ ∃ c : Addr, IsCellS s c ∧ b ∈ bufsAt s.heap c := by
  rintro b ⟨w, hw, l, a, ha, hb⟩ ⟨c, hc, hbc⟩
  have hne : c ≠ a := by
    rintro rfl
    obtain ⟨-, hno⟩ := hO w hw l c ha
    rcases hc with ⟨w', hw', l', hl'⟩ | ⟨w', hw', l', hl'⟩
    · exact hno w' (List.mem_append_left _ hw') l' hl'
    · exact hno w' (List.mem_append_right _ hw') l' hl'
  exact hown.disj c a hc.isCell (isCell_task hw ha) hne b hbc hb

/-- A capture cell keeps its value and its flag over a step of the top frame whose
footprint is the cells of the frame and buffers of cells: a capture cell is neither
(M7 part 3). -/
theorem foot_captureP {s s' : State} {f : Frame} {ws : List SFrame} {O : Addr → Prop}
    (hown : OwnInv s) (hfr : s.frames = .code f :: ws)
    (hO : ∀ b, O b → s.capture.getD b false = false) (hft : FootP f O s s') :
    ∀ a : Addr, s.capture.getD a false = true →
      Keeps s s' a ∧ s'.capture.getD a false = true := by
  intro a hc
  have hlt := lt_of_capture hown hc
  have h := hft.2.1 a hlt (fun l _ hl => by
      have : IsCell s a := (.inl ⟨.code f, by rw [hfr]; exact List.mem_cons_self .., l,
        (cellOf_code f l a).mpr hl⟩)
      rw [hown.capC a this] at hc; cases hc)
    (fun hb => by rw [hO a hb] at hc; cases hc)
  exact ⟨h.1, h.2.2.trans hc⟩

/-- A `CalmP` step that keeps the capture cells keeps the facts of `BgKeep`. -/
theorem bgKeep_of_calmP {s s' : State}
    (hkc : ∀ a : Addr, s.capture.getD a false = true → Keeps s s' a ∧ s'.capture.getD a false = true)
    (hcm : CalmP s s') : BgKeep s s' :=
  ⟨hkc, Nat.le_of_eq hcm.conts.size.symm, hcm.nextId, fun _ _ h => h.keep hcm.conts, hcm.scopesLe,
    hcm.simsLe, hcm.conts.templEq, hcm.conts.kmineA⟩

theorem bgKeep_of_calm {s s' : State}
    (hkc : ∀ a : Addr, s.capture.getD a false = true → Keeps s s' a ∧ s'.capture.getD a false = true)
    (hcm : Calm s s') : BgKeep s s' := bgKeep_of_calmP hkc hcm.p

/-- A step with the footprint `FootP` keeps the facts of `BgKeep`. -/
theorem bgKeep_of_footP {s s' : State} {f : Frame} {ws : List SFrame} {O : Addr → Prop}
    (hown : OwnInv s) (hfr : s.frames = .code f :: ws)
    (hO : ∀ b, O b → s.capture.getD b false = false) (hft : FootP f O s s') : BgKeep s s' :=
  ⟨foot_captureP hown hfr hO hft, Nat.le_of_eq hft.2.2.2.1.conts.size.symm,
    hft.2.2.2.1.nextId, fun _ _ h => h.keep hft.2.2.2.1.conts, hft.2.2.2.1.scopesLe,
    hft.2.2.2.1.simsLe, hft.2.2.2.1.conts.templEq, hft.2.2.2.1.conts.kmineA⟩

theorem foot_capture {s s' : State} {f : Frame} {ws : List SFrame} {O : Addr → Prop}
    (hown : OwnInv s) (hfr : s.frames = .code f :: ws)
    (hO : ∀ b, O b → s.capture.getD b false = false) (hft : Foot f O s s') :
    ∀ a : Addr, s.capture.getD a false = true →
      Keeps s s' a ∧ s'.capture.getD a false = true :=
  foot_captureP hown hfr hO hft.p

/-- A frame at the entry block of a body with a `Vec` field is at the call of the entry
block (M7 part 5). Any other step is not at the entry block, or the body has no `Vec`
field. -/
theorem entry_lite {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} (hP : ProgFrag env tys B ann) {f : Frame} {bd : Body}
    {blk : Block} (hB : B f.body) (hb : env.prog.bodies[f.body]? = some bd)
    (hblk : bd.blocks[f.block]? = some blk) (hle : f.stmt ≤ blk.stmts.size)
    (hnc : f.stmt = blk.stmts.size → ∀ fn ty args dest caps n u d cb,
      blk.term.kind = .Call (.Fn fn ty) args dest caps n u → env.prog.fns[fn]? = some d →
      d.body = some cb → False) :
    f.block ≠ bd.entry ∨ ∀ (j : Nat) (e : VTy), envFieldB tys bd j ≠ some (.vec e) := by
  by_cases he : f.block = bd.entry
  · refine .inr fun j e hje => ?_
    obtain ⟨blk', hb', h0, fn, ty, args, dest, caps, n, u, d, cb, hk, hd, hdb⟩ :=
      hP.vecEntry _ _ hB hb j e hje
    rw [← he, hblk] at hb'
    cases hb'
    exact hnc (by omega) fn ty args dest caps n u d cb hk hd hdb
  · exact .inl he

/-- The frames below the top frame keep their invariants when the top frame `f` changes
to `g` in a change with the cells of `f` and their buffers as its footprint (M10: the
part of `stack_frame` that does not read the step). -/
theorem frame_keepP {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s s' : State} {f g : Frame} {ws : List SFrame}
    {bd : Body} (hfr : s.frames = .code f :: ws) (hfr' : s'.frames = .code g :: ws)
    (hown : OwnInv s) (hown' : OwnInv s') (hks : s'.kept.size ≤ s'.heap.size)
    (hc : Chain env tys B ann s f.body f.henv ws) (hd : List.Pairwise Disj s.frames)
    (hvw : ViewsOk tys bd s f ws) (hnew : NewCells f g s)
    (hgv : g.views = f.views ∧ g.henv = f.henv)
    (hft : FootP f (fun b => ∃ a : Addr, IsCellS s a ∧ b ∈ bufsAt s.heap a) s s')
    (hob : OthersHoldB s s' := by others_heapB) :
    Chain env tys B ann s' f.body g.henv ws ∧ List.Pairwise Disj s'.frames ∧
      ViewsOk tys bd s' g ws := by
  have _hcm : CalmP s s' := hft.2.2.2.1
  have hlt := chain_lt _ f.body hc
  have hdis : ∀ w ∈ ws, Disj (.code f) w := (List.pairwise_cons.mp (hfr ▸ hd)).1
  -- A cell of a frame below keeps its value or its shape.
  have hbelow : ∀ w ∈ ws, ∀ (l : LocalId) (a : Addr), w.cellOf l = some a →
      Keeps s s' a ∧ s'.kept.getD a false = s.kept.getD a false := by
    intro w hw l a ha
    have hca : IsCell s a := (.inl ⟨w, by rw [hfr]; exact List.mem_cons_of_mem _ hw, l, ha⟩)
    refine (fun h => ⟨h.1, h.2.1⟩) (hft.2.1 a (hlt w hw l a ha) ?_ ?_)
    · intro l' hnl hl'
      exact hdis w hw l' l a (ownCell_code hnl hl') ha
    · rintro ⟨a', ha', hm⟩
      exact (hown.out a' a ha'.isCell hm).1 hca
  have hcap := foot_captureP hown hfr (fun b ⟨a, ha, hm⟩ => hown.capB a b ha.isCell hm) hft
  refine ⟨?_, ?_, views_keep hvw hgv.1 hnew.raw (fun w hw y a hy => (hbelow w hw y a hy).1) hcap fun _ => hob⟩
  · rw [hgv.2]
    refine chain_keep (hob := hob) _ f.body f.henv hc hbelow hcap hks hown'
      (fun w hw => .inl (by rw [hfr']; exact List.mem_cons_of_mem _ hw))
      (fun w hw l a ha => linKeep_below hfr hft.2.2.2.2 rfl (List.mem_append_left _ hw) ha
        (hlt w hw l a ha)
        (fun l' hnl hl' => hdis w hw l' l a (ownCell_code hnl hl') ha) ?_)
    rintro ⟨a', ha', hm⟩
    exact (hown.out a' a ha'.isCell hm).1
      (.inl ⟨w, by rw [hfr]; exact List.mem_cons_of_mem _ hw, l, ha⟩)
  · rw [hfr']
    refine List.pairwise_cons.mpr ⟨?_, (List.pairwise_cons.mp (hfr ▸ hd)).2⟩
    intro w hw l₁ l₂ a h₁ h₂
    rcases hnew.own h₁ with ⟨l', hl'⟩ | hge
    · exact hdis w hw l' l₂ a hl' h₂
    · exact absurd (hlt w hw l₂ a h₂) (Nat.not_lt.mpr hge)

theorem frame_keep {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s s' : State} {f g : Frame} {ws : List SFrame}
    {bd : Body} (hfr : s.frames = .code f :: ws) (hfr' : s'.frames = .code g :: ws)
    (hown : OwnInv s) (hown' : OwnInv s') (hks : s'.kept.size ≤ s'.heap.size)
    (hc : Chain env tys B ann s f.body f.henv ws) (hd : List.Pairwise Disj s.frames)
    (hvw : ViewsOk tys bd s f ws) (hnew : NewCells f g s)
    (hgv : g.views = f.views ∧ g.henv = f.henv)
    (hft : Foot f (fun b => ∃ a : Addr, IsCellS s a ∧ b ∈ bufsAt s.heap a) s s')
    (hob : OthersHoldB s s' := by others_heapB) :
    Chain env tys B ann s' f.body g.henv ws ∧ List.Pairwise Disj s'.frames ∧
      ViewsOk tys bd s' g ws :=
  frame_keepP hfr hfr' hown hown' hks hc hd hvw hnew hgv hft.p hob

/-- The state after a step of the top frame that keeps it in its body, with the cells of
the frame and their buffers as its footprint, has the stack invariant (M10 part 3: the
post-state form of `stack_frame`). -/
theorem stack_framePost (env : Env) (tys : Tys) (B : BodyId → Prop)
    (ann : BodyId → CellAnn × CellAnn) (s : State) (f : Frame)
    (ws : List SFrame) (bd : Body) (hfr : s.frames = .code f :: ws) (hB : B f.body)
    (hb : env.prog.bodies[f.body]? = some bd) (hat : At env tys bd (ann f.body).1 (ann f.body).2 s f)
    (hch : f.chain = false) (hc : Chain env tys B ann s f.body f.henv ws)
    (hd : List.Pairwise Disj s.frames) (hvw : ViewsOk tys bd s f ws)
    (hpm : f.block ≠ bd.entry ∨ ∀ (j : Nat) (e : VTy), envFieldB tys bd j ≠ some (.vec e))
    (hid : ∀ p ∈ f.henv, p.2 < s.nextId) (hfo : f.owned = []) (hO : Others s)
    (hfe : ∀ (b : BlockId) (blk : Block), bd.blocks[b]? = some blk → bd.entry ∉ blk.term.kind.succs)
    (s' : State)
    (htk : ∀ g, s'.frames = .code g :: ws → g.body = f.body → Moved bd f g → TopKont env s' g ws)
    (hfl : (∀ blk, bd.blocks[f.block]? = some blk → f.stmt < blk.stmts.size) → s'.flow = s.flow)
    (hpost : (∃ g, At env tys bd (ann f.body).1 (ann f.body).2 s' g ∧ NewCells f g s ∧
        g.body = f.body ∧ g.chain = f.chain ∧ Moved bd f g) ∧
      FootP f (fun b => ∃ a : Addr, IsCellS s a ∧ b ∈ bufsAt s.heap a) s s') :
    ((StackInv0 env tys B ann s' ∧ CalmP s s') ∧ OthersStep s s') ∧ FlowPM env tys s s' := by
  obtain ⟨⟨g, hat', hnew, hgb, hgc, hgv⟩, hft⟩ := hpost
  have _hcm : CalmP s s' := hft.2.2.2.1
  have hOS : OthersStep s s' := by
    obtain ⟨xs0, hxs0⟩ := hat'.pos.choose_spec.choose_spec.choose_spec.2.2.2.2.2.top
    have htl0 := hft.2.2.1
    rw [hxs0, hfr] at htl0
    simp only [List.tail_cons] at htl0
    exact ⟨othersKept_of_footP hfr hO
      (notBuf_of_own hat.pos.choose_spec.choose_spec.choose_spec.2.2.2.2.2.own) hft
      (fun _ _ _ => ⟨rfl, rfl⟩) rfl hat.pos.choose_spec.choose_spec.choose_spec.2.2.2.2.2.own
      (notTaskBuf_of_own hat.pos.choose_spec.choose_spec.choose_spec.2.2.2.2.2.own hO)
      (fun _ _ _ => rfl), cellsFrom_top hfr (by rw [hxs0, htl0]) hnew _hcm.conts.frames,
      bgKeep_of_footP hat.pos.choose_spec.choose_spec.choose_spec.2.2.2.2.2.own hfr
        (fun b ⟨a, ha, hm⟩ => hat.pos.choose_spec.choose_spec.choose_spec.2.2.2.2.2.own.capB a b ha.isCell hm)
        hft, markFrom_top hfr (by rw [hxs0, htl0]) _hcm.conts.frames _hcm.expired⟩
  obtain ⟨xs, hxs⟩ := hat'.pos.choose_spec.choose_spec.choose_spec.2.2.2.2.2.top
  have htl := hft.2.2.1
  rw [hxs, hfr] at htl
  simp only [List.tail_cons] at htl
  subst htl
  have hpmS : g.block ≠ bd.entry ∨ ∀ (j : Nat) (e : VTy), envFieldB tys bd j ≠ some (.vec e) := by
    rcases hgv.2.2.2.1 with ⟨h', -⟩ | ⟨blk, hblk, hs, -⟩
    · rcases hpm with h | h
      · exact .inl (by rw [h']; exact h)
      · exact .inr h
    · exact .inl fun he => hfe _ _ hblk (he ▸ hs)
  -- A statement keeps the flow; a terminator comes to the start of a block.
  have hflow : FlowPM env tys s s' := by
    rcases hgv.2.2.2.1 with ⟨h', h''⟩ | ⟨-, -, -, h0⟩
    · refine .inl (hfl fun blk hblk => ?_)
      obtain ⟨blk', -, -, hblk', -, -, -, hle, -⟩ := hat'.pos
      rw [h', hblk] at hblk'; cases hblk'
      omega
    · exact .inr (preMoveS_top hxs (hgb ▸ hb) hpmS (noGuard_zero h0))
  refine ⟨⟨⟨?_, hft.2.2.2.1⟩, hOS⟩, hflow⟩
  obtain ⟨hc', hd', hvw'⟩ := frame_keepP hfr hxs hat.pos.choose_spec.choose_spec.choose_spec.2.2.2.2.2.own
    hat'.pos.choose_spec.choose_spec.choose_spec.2.2.2.2.2.own
    hat'.pos.choose_spec.choose_spec.choose_spec.2.2.2.2.2.ksz hc hd hvw hnew ⟨hgv.1, hgv.2.2.1⟩ hft
    (othersHoldB_of_view hat.pos.choose_spec.choose_spec.choose_spec.2.2.2.2.2.own hOS.1 _hcm.1 _hcm.conts.held)
  refine ⟨g, xs, bd, hxs, hgb ▸ hB, hgb ▸ hb, hgb ▸ hat', hgc ▸ hch, hgb ▸ hc', hd', hvw', ?_,
    fun p hp => Nat.lt_of_lt_of_le (hid p (hgv.2.2.1 ▸ hp)) _hcm.nextId, hgv.2.1.trans hfo,
    htk g hxs hgb hgv⟩
  exact hpmS.imp id entryLoose_noVec

/-- A step of the top frame that keeps it in its body, with the cells of the frame
and their buffers as its footprint, keeps the stack invariant. -/
theorem stack_frame (env : Env) (tys : Tys) (B : BodyId → Prop)
    (ann : BodyId → CellAnn × CellAnn) (s : State) (f : Frame)
    (ws : List SFrame) (bd : Body) (hfr : s.frames = .code f :: ws) (hB : B f.body)
    (hb : env.prog.bodies[f.body]? = some bd) (hat : At env tys bd (ann f.body).1 (ann f.body).2 s f)
    (hch : f.chain = false) (hc : Chain env tys B ann s f.body f.henv ws)
    (hd : List.Pairwise Disj s.frames) (hvw : ViewsOk tys bd s f ws)
    (hpm : f.block ≠ bd.entry ∨ ∀ (j : Nat) (e : VTy), envFieldB tys bd j ≠ some (.vec e))
    (hid : ∀ p ∈ f.henv, p.2 < s.nextId) (hfo : f.owned = []) (hO : Others s)
    (hfe : ∀ (b : BlockId) (blk : Block), bd.blocks[b]? = some blk → bd.entry ∉ blk.term.kind.succs)
    (hkt : KontTop env f ws)
    (hreg : (KontRule env.tys bd → (∃ k rest, ws = .clause k :: rest) → f.block ∉ resumeRegion bd) ∨
      ∀ P, Safe (step env) s P → Safe (step env) s fun _ s' => ∀ g, s'.frames = .code g :: ws →
        TopKont env s' g ws)
    (hfl : (∀ blk, bd.blocks[f.block]? = some blk → f.stmt < blk.stmts.size) →
      Safe (step env) s fun _ s' => s'.flow = s.flow)
    (hstep : Safe (step env) s fun _ s' =>
      (∃ g, At env tys bd (ann f.body).1 (ann f.body).2 s' g ∧ NewCells f g s ∧
        g.body = f.body ∧ g.chain = f.chain ∧ Moved bd f g) ∧
      FootP f (fun b => ∃ a : Addr, IsCellS s a ∧ b ∈ bufsAt s.heap a) s s') :
    Safe (step env) s fun _ s' => ((StackInv0 env tys B ann s' ∧ CalmP s s') ∧ OthersStep s s') ∧
      FlowPM env tys s s' :=
  have hfl' : Safe (step env) s fun _ s' =>
      (∀ blk, bd.blocks[f.block]? = some blk → f.stmt < blk.stmts.size) → s'.flow = s.flow := by
    by_cases h : ∀ blk, bd.blocks[f.block]? = some blk → f.stmt < blk.stmts.size
    · exact safe_mono _ s _ _ (hfl h) fun _ _ h' _ => h'
    · exact safe_mono _ s _ _ hstep fun _ _ _ h' => absurd h' h
  hreg.elim
    (fun hreg => safe_mono _ s _ _ (safe_and _ _ _ _ hstep hfl') fun _ s' ⟨h, h2⟩ =>
      stack_framePost env tys B ann s f ws bd hfr hB hb hat hch hc hd hvw hpm hid hfo hO hfe s'
        (fun _ _ hgb hm => topKont_moved hkt hb hgb hm hreg) h2 h)
    (fun hk => safe_mono _ s _ _ (safe_and _ _ _ _ (safe_and _ _ _ _ hstep hfl') (hk _ hstep))
      fun _ s' ⟨⟨h, h2⟩, h'⟩ =>
      stack_framePost env tys B ann s f ws bd hfr hB hb hat hch hc hd hvw hpm hid hfo hO hfe s'
        (fun g hg _ _ => h' g hg) h2 h)

/-- A step of the top frame inside its body keeps the stack invariant. -/
theorem stack_inner (env : Env) (tys : Tys) (B : BodyId → Prop)
    (ann : BodyId → CellAnn × CellAnn) (hP : ProgFrag env tys B ann) (s : State) (f : Frame)
    (ws : List SFrame) (bd : Body) (hfr : s.frames = .code f :: ws) (hB : B f.body)
    (hb : env.prog.bodies[f.body]? = some bd) (hat : At env tys bd (ann f.body).1 (ann f.body).2 s f)
    (hch : f.chain = false) (hc : Chain env tys B ann s f.body f.henv ws)
    (hd : List.Pairwise Disj s.frames) (hvw : ViewsOk tys bd s f ws)
    (hpm : f.block ≠ bd.entry ∨ ∀ (j : Nat) (e : VTy), envFieldB tys bd j ≠ some (.vec e))
    (hid : ∀ p ∈ f.henv, p.2 < s.nextId) (hfo : f.owned = [])
    (hnr : ∀ blk, bd.blocks[f.block]? = some blk → f.stmt = blk.stmts.size →
      blk.term.kind.leaves = false)
    (hnc : contFrames s = []) (hO : Others s) (hwb : ¬ AtWaitB env s)
    (hkt : KontTop env f ws)
    (hreg : (KontRule env.tys bd → (∃ k rest, ws = .clause k :: rest) → f.block ∉ resumeRegion bd) ∨
      ∀ P, Safe (step env) s P → Safe (step env) s fun _ s' => ∀ g, s'.frames = .code g :: ws →
        TopKont env s' g ws) :
    Safe (step env) s fun _ s' => ((StackInv0 env tys B ann s' ∧ CalmP s s') ∧ OthersStep s s') ∧
      FlowPM env tys s s' := by
  -- Each cell of the stack is an address of the heap.
  have hlt0 : ∀ a, IsCell s a → a < s.heap.size := by
    obtain ⟨_, _, ⟨_, _, _, _, _, _, _, _, hinv⟩, _⟩ := id hat
    rintro a (⟨w, hw, x, hx⟩ | ⟨w, hw, x, hx⟩)
    · rw [hfr] at hw
      rcases List.mem_cons.mp hw with rfl | hw'
      · exact addr_lt hinv ((cellOf_code f x a).mp hx)
      · exact chain_lt _ f.body hc w hw' x a hx
    · exact lt_park hnc hO hw hx
  -- The step may change the buffers of the cells of `f`: no cell of a frame below.
  have hvr : ViewRefs tys bd s f := ⟨fun l caps hl j hj k b ps hek hrf hb' => by
    rw [hfr]; exact hvw.refs l caps hl j hj k b ps hek hrf hb',
    fun b hb x hx => ForkHeld.ne_run hO (by rw [hfr]; exact List.mem_append_left _ (List.mem_cons_self ..))
      ((cellOf_code f x b).mpr hx) hb rfl⟩
  exact stack_frame env tys B ann s f ws bd hfr hB hb hat hch hc hd hvw hpm hid hfo hO
    (frag_unique hP f.body bd hB hb).1.entry hkt hreg
    (fun hk0 => safe_mono _ s _ _ (stmt_at (O := fun _ => True) env tys bd _ _ s f
      (frag_unique hP f.body bd hB hb).1 hat hvw.vals hvr (fun _ _ _ _ _ => trivial)
      (hP.clo f.body bd hB hb f.block) hlt0 hk0) fun _ _ h => h.2.2.2.2.1.2.1)
    (step_at env tys bd _ _ s f (frag_unique hP f.body bd hB hb).1 hat hvw.vals hvr hnr
      (fun l a h _ hb => ⟨a, (.inl ⟨_, by rw [hfr]; exact List.mem_cons_self .., l, (cellOf_code f l a).mpr h⟩), hb⟩)
      (hP.clo f.body bd hB hb f.block) hlt0 hwb)

/-- A continuation of `s'` is a continuation of `s` up to `ContSame`. -/
theorem ContsSame.back {s s' : State} (hc : ContsSame s s') {j : Nat} {r' : ContRec}
    (h : s'.conts[j]? = some r') : ∃ r, s.conts[j]? = some r ∧ ContSame r r' := by
  have hlt : j < s.conts.size := by rw [← hc.size]; exact lt_of_getElem? h
  obtain ⟨r'', hr'', hs⟩ := hc.2.1 j s.conts[j] (Array.getElem?_eq_getElem hlt)
  rw [h] at hr''; cases hr''
  exact ⟨_, Array.getElem?_eq_getElem hlt, hs⟩

/-- A record of the running task after a step with `ContsSame` is settled if the same
record before the step is settled (U5g.3). -/
theorem ContsSame.settled_back {s s' : State} (hc : ContsSame s s') {j : Nat} {r' : ContRec}
    (h : s'.conts[j]? = some r') (ho : r'.st ≠ .fresh ∨ r'.owner = s'.cur)
    (H : ∀ r, s.conts[j]? = some r → (r.st ≠ .fresh ∨ r.owner = s.cur) → Settled r) :
    Settled r' := by
  obtain ⟨r0, hr0, hs0⟩ := hc.back h
  exact Settled.keep (H r0 hr0 (hs0.rel_back ho hc.2.2.2)) hs0


theorem OwnedIds.cons {s : State} {ids : List Nat} {k : Nat} {r : ContRec}
    (hk : s.conts[k]? = some r) (ho : r.owner = s.cur) (h : OwnedIds s ids) :
    OwnedIds s (k :: ids) := fun j hj r' hr' => by
  rcases List.mem_cons.mp hj with rfl | hj
  · rw [hk] at hr'; cases hr'; exact ho
  · exact h j hj r' hr'

/-- A push of a record of the running task keeps `OwnedIds` (U5g.3). -/
theorem OwnedIds.push {s R : State} {ids : List Nat} {rec : ContRec} (h : OwnedIds s ids)
    (hc : R.conts = s.conts.push rec) (ho : rec.owner = R.cur) (hcur : R.cur = s.cur) :
    OwnedIds R ids := fun j hj r' hr' => by
  rw [hc, Array.getElem?_push] at hr'
  split at hr'
  · cases hr'; exact ho
  · rw [hcur]; exact h j hj r' hr'

theorem OwnedIds.keep {s s' : State} {ids : List Nat} (h : OwnedIds s ids) (hcs : ContsSame s s') :
    OwnedIds s' ids := fun j hj r' hr' => by
  obtain ⟨r, hr, hs⟩ := hcs.back hr'
  rw [hs.2.2.2, h j hj r hr]; exact hcs.2.2.2.symm

/-- The parked frame of `FreshInv` (a frame at a `perform`, or a frame that waits at the
mark of an interrupt, U5e, or at a child that failed, stage X4) has a frame invariant and the facts of a frame of `B`. -/
theorem parkedT_inv {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} {f0 : Frame} {fs : List SFrame} {vk : VTy}
    {X Y : Prop}
    (h : (Parked env tys B ann s f0 fs vk ∧ Y) ∨ (DropT env tys B s f0 fs ∧ X)) :
    B f0.body ∧ f0.owned = [] ∧ ∃ bd c i, env.prog.bodies[f0.body]? = some bd ∧
      FrameInv tys bd { s with frames := .code f0 :: fs } f0 c i := by
  rcases h with ⟨h, -⟩ | ⟨h, -⟩
  · obtain ⟨bd, _, _, _, _, _, _, _, _, _, hb, -, -, -, -, -, -, -, -, -, hinv⟩ := h.pos
    exact ⟨h.inB, h.owned, bd, _, _, hb, hinv⟩
  · obtain ⟨h1, h2, bd, c, i, hb, -, hinv⟩ := h
    exact ⟨h1, h2, bd, c, i, hb, hinv⟩

/-- The frames of `FreshInv` in `Disj` order are the frames below the clause frame and
the parked frames. -/
theorem fresh_rest_mem {ws fs C : List SFrame} {k : Nat} {g : Frame}
    (hws : ws = .clause k :: .code g :: fs) (w : SFrame) :
    w ∈ ws ++ C ↔ w ∈ SFrame.clause k :: (C ++ .code g :: fs) := by
  subst hws
  exact (List.Perm.cons _ List.perm_append_comm).mem_iff

/-- The parked frames and the frames below the clause frame are frames of the stack or
of the continuation (M9 step B.2). -/
theorem fresh_mem {ws fs Q C : List SFrame} {k i : Nat} {c : List Clause} {o : HEnv}
    {g f0 : Frame} (hws : ws = .clause k :: .code g :: fs)
    (hcf : C = .code f0 :: (Q ++ [.handle i c o])) :
    ∀ w ∈ SFrame.code f0 :: (Q ++ .handle i c o :: .code g :: fs), w ∈ ws ++ C := by
  intro w hw
  rw [hws, hcf]
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw ⊢
  rcases hw with h | (h | h | h | h)
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr h))
  · exact .inl (.inr (.inl h))
  · exact .inl (.inr (.inr h))

/-- The cells of the frames of `ChainF` are addresses of the heap (stage N). -/
theorem ChainF.lt {env : Env} {tys : Tys} {B : BodyId → Prop} {ann : BodyId → CellAnn × CellAnn}
    {s : State} {ws : List SFrame} {b : BodyId} {he : HEnv} (h : ChainF env tys B ann s b he ws) :
    ∀ w ∈ ws, ∀ (l : LocalId) (a : Addr), w.cellOf l = some a → a < s.heap.size := by
  rcases h with h | ⟨k, g, fs, rfl, hw, -, hhe, hc, -⟩
  · exact chain_lt ws b h
  intro w hw' l a ha
  rcases List.mem_cons.mp hw' with rfl | hw'
  · simp [SFrame.cellOf] at ha
  · exact chain_lt (.code g :: fs) b (he := he) ⟨hw, hhe, hc⟩ w hw' l a ha

/-- With no fresh record at its top mark, `ChainF` is `Chain` (stage N). -/
theorem ChainF.chain {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} {ws : List SFrame} {b : BodyId} {he : HEnv}
    (h : ChainF env tys B ann s b he ws)
    (hnf : ∀ k rest, ws = .clause k :: rest → FreshK s k → False) :
    Chain env tys B ann s b he ws := by
  rcases h with h | ⟨k, g, fs, rfl, -, hf, -⟩
  · exact h
  · exact (hnf k _ rfl hf).elim

/-- The clauses of a mark below the frames `Q` of `ChainF` are clauses of a handler of the
program (stage N). -/
theorem chainF_clauseBody {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} {b : BodyId} {h : HEnv} {Q : List SFrame}
    {i : Nat} {c : List Clause} {o : HEnv} {g : Frame} {fs : List SFrame}
    (hc : ChainF env tys B ann s b h (Q ++ .handle i c o :: .code g :: fs))
    (hQu : ∀ w ∈ Q, isUnwind w = false) : ∀ cl ∈ c, ClauseBody env cl.body := by
  have hM : ∀ (Q' : List SFrame) (b' : BodyId) (h' : HEnv), (∀ w ∈ Q', isUnwind w = false) →
      Chain env tys B ann s b' h' (Q' ++ .handle i c o :: .code g :: fs) →
      ∀ cl ∈ c, ClauseBody env cl.body := by
    intro Q' b' h' hu hch cl hcl
    obtain ⟨-, -, hid, hd, hh, -, ⟨g0, hcg0, -⟩, -⟩ :=
      chain_markAt Q'.length Q' b' h' (Nat.le_refl _) hu hch
    exact ⟨hid, hd, hh, cl.op, (mem_siteClauses (hcg0 ▸ hcl)).1⟩
  rcases hc with hc | ⟨j, g2, fs2, he, -, -, -, hc2, -⟩
  · exact hM Q b h hQu hc
  match Q, he with
  | [], he => cases (List.cons.inj he).1
  | [_], he => cases (List.cons.inj (List.cons.inj he).2).1
  | w :: w2 :: Q3, he =>
    have e2 := (List.cons.inj (List.cons.inj he).2)
    cases e2.1
    rw [← e2.2] at hc2
    exact hM Q3 _ _ (fun x hx => hQu x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))) hc2

/-- `rootFits_re` for `ChainF` (stage N). -/
theorem ChainF.rootFits_re {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s s' : State} {g : Frame} {ws : List SFrame}
    {he : HEnv} (hc : ChainF env tys B ann s g.body he ws)
    (hro : RootOf s' = RootOf s ∨ RootOf s' = lastBody (.code g :: ws))
    (h : RootFits s (botBody g.body ws)) : RootFits s' (botBody g.body ws) := by
  rcases hc with hc | ⟨k, g1, fs, rfl, hw, -, hhe, hc, -⟩
  · exact Weft.Safety.rootFits_re hc hro h
  refine Weft.Safety.rootFits_re (ws := .code g1 :: fs) ⟨hw, hhe, hc⟩ (hro.imp id fun e => ?_) h
  rw [e, show SFrame.code g :: .clause k :: .code g1 :: fs =
      [SFrame.code g, .clause k] ++ .code g1 :: fs from rfl, lastBody_suffix,
    show SFrame.code g :: .code g1 :: fs = [SFrame.code g] ++ .code g1 :: fs from rfl,
    lastBody_suffix]

/-- `rootFits_re` where the new state can also have no bottom body (U5g.3 part A4: the
record of a task whose stack is one unwinding). -/
theorem rootFits_re3 {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s s' : State} {g : Frame} {ws : List SFrame}
    {he : HEnv} (hc : Chain env tys B ann s g.body he ws)
    (hro : RootOf s' = RootOf s ∨ RootOf s' = lastBody (.code g :: ws) ∨ RootOf s' = none)
    (h : RootFits s (botBody g.body ws)) : RootFits s' (botBody g.body ws) := by
  rcases hro with e | e | e
  · exact rootFits_re hc (.inl e) h
  · exact rootFits_re hc (.inr e) h
  · intro x hx; rw [e] at hx; cases hx

theorem ChainF.rootFits_re3 {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s s' : State} {g : Frame} {ws : List SFrame}
    {he : HEnv} (hc : ChainF env tys B ann s g.body he ws)
    (hro : RootOf s' = RootOf s ∨ RootOf s' = lastBody (.code g :: ws) ∨ RootOf s' = none)
    (h : RootFits s (botBody g.body ws)) : RootFits s' (botBody g.body ws) := by
  rcases hro with e | e | e
  · exact hc.rootFits_re (.inl e) h
  · exact hc.rootFits_re (.inr e) h
  · intro x hx; rw [e] at hx; cases hx

/-- `ChainF` holds in a new state where the cells of its frames keep their values and the
fresh records stay fresh (`chain_keep`, stage N). -/
theorem ChainF.keep {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s s' : State} {ws : List SFrame} {b : BodyId} {he : HEnv}
    (h : ChainF env tys B ann s b he ws)
    (hh : ∀ w ∈ ws, ∀ (l : LocalId) (a : Addr), w.cellOf l = some a →
      Keeps s s' a ∧ s'.kept.getD a false = s.kept.getD a false)
    (hkc : ∀ a : Addr, s.capture.getD a false = true →
      Keeps s s' a ∧ s'.capture.getD a false = true)
    (hks : s'.kept.size ≤ s'.heap.size) (hown : OwnInv s')
    (hsub : ∀ w ∈ ws, w ∈ s'.frames ∨ w ∈ contFrames s')
    (hlk : ∀ w ∈ ws, ∀ (l : LocalId) (a : Addr), w.cellOf l = some a → LinKeepAt s s' a)
    (hct : s.conts.size ≤ s'.conts.size) (hnid : s.nextId ≤ s'.nextId)
    (hcs : ∀ j h, ClauseDone s j h → ClauseDone s' j h) (hsco : ScopesKeep s s')
    (hrf : RootFits s (botBody b ws) → RootFits s' (botBody b ws))
    (hsz : s.sims.size ≤ s'.sims.size)
    (hfk : ∀ k rest, ws = .clause k :: rest → FreshK s k → FreshK s' k)
    (hob : OthersHoldB s s' := by others_heapB) (hkm : KMineUp s s' := by kmine) :
    ChainF env tys B ann s' b he ws := by
  rcases h with h | ⟨k, g, fs, rfl, hw, hf, hhe, hc, hcb⟩
  · exact .inl (chain_keep (hob := hob) ws b he h hh hkc hks hown hsub hlk hct hnid hcs hsco hrf hsz)
  have hm : ∀ w ∈ SFrame.code g :: fs, w ∈ SFrame.clause k :: .code g :: fs :=
    fun w hw => List.mem_cons_of_mem _ hw
  obtain ⟨hw', -, hc'⟩ := chain_keep (hob := hob) (.code g :: fs) b he ⟨hw, hhe, hc⟩
    (fun w hw => hh w (hm w hw)) hkc hks hown (fun w hw => hsub w (hm w hw))
    (fun w hw => hlk w (hm w hw)) hct hnid hcs hsco hrf hsz
  exact .inr ⟨k, g, fs, rfl, hw', hfk k _ rfl hf, hhe, hc', hcb⟩

/-- The parts of `FreshInv` below the clause frame keep their invariants in a new state
where the cells of these frames keep their values (M9 step B.2). -/
theorem fresh_below {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s s' : State} {k : Nat} {r : ContRec} {f0 : Frame}
    {Q : List SFrame} {i : Nat} {c : List Clause} {o : HEnv} {g : Frame} {fs : List SFrame}
    {vk : VTy} {b : BodyId} {X : Prop} {ids : List Nat}
    (hwg : Waits env tys B ann s g fs b) (hcg : Chain env tys B ann s g.body g.henv fs)
    (hk : s.conts[k]? = some r) (hrst : r.st = .fresh)
    (hoth : ∀ (j : Nat) (r' : ContRec), j ≠ k → j ∉ ids → s.conts[j]? = some r' →
      (r'.st ≠ .fresh ∨ r'.owner = s.cur) → Settled r')
    (hpk : (Parked env tys B ann s f0 (Q ++ .handle i c o :: .code g :: fs) vk ∧
        ∀ p ∈ f0.henv, p.2 < s.nextId) ∨
      (DropT env tys B s f0 (Q ++ .handle i c o :: .code g :: fs) ∧ X))
    (hcq : ChainF env tys B ann s f0.body f0.henv (Q ++ .handle i c o :: .code g :: fs))
    (hh : ∀ w ∈ SFrame.code f0 :: (Q ++ .handle i c o :: .code g :: fs), ∀ (l : LocalId)
      (a : Addr), w.cellOf l = some a → Keeps s s' a ∧ s'.kept.getD a false = s.kept.getD a false)
    (hkc : ∀ a : Addr, s.capture.getD a false = true →
      Keeps s s' a ∧ s'.capture.getD a false = true)
    (hks : s'.kept.size ≤ s'.heap.size) (hown : OwnInv s')
    (hsub : ∀ w ∈ SFrame.code f0 :: (Q ++ .handle i c o :: .code g :: fs),
      w ∈ s'.frames ∨ w ∈ contFrames s')
    (hlk : ∀ w ∈ SFrame.code f0 :: (Q ++ .handle i c o :: .code g :: fs), ∀ (l : LocalId)
      (a : Addr), w.cellOf l = some a → LinKeepAt s s' a)
    (hcs : ContsSame s s') (hnid : s.nextId ≤ s'.nextId) (hsco : ScopesKeep s s')
    (hrt : RootOf s' = RootOf s ∨ RootOf s' = lastBody (.code g :: fs) ∨ RootOf s' = none)
    (hsz : s.sims.size ≤ s'.sims.size := by sims_le)
    (hob : OthersHoldB s s' := by others_heapB) :
    Waits env tys B ann s' g fs b ∧ Chain env tys B ann s' g.body g.henv fs ∧
    (∃ r', s'.conts[k]? = some r' ∧ r'.st = .fresh ∧ r'.multi = r.multi ∧
      r'.frames = r.frames) ∧
    (∀ (j : Nat) (r' : ContRec), j ≠ k → j ∉ ids → s'.conts[j]? = some r' →
      (r'.st ≠ .fresh ∨ r'.owner = s'.cur) → Settled r') ∧
    ((Parked env tys B ann s' f0 (Q ++ .handle i c o :: .code g :: fs) vk ∧
        ∀ p ∈ f0.henv, p.2 < s'.nextId) ∨
      (DropT env tys B s' f0 (Q ++ .handle i c o :: .code g :: fs) ∧ X)) ∧
    ChainF env tys B ann s' f0.body f0.henv (Q ++ .handle i c o :: .code g :: fs) := by
  have hct : s.conts.size ≤ s'.conts.size := Nat.le_of_eq hcs.size.symm
  have hgL : ∀ w ∈ SFrame.code g :: fs,
      w ∈ SFrame.code f0 :: (Q ++ .handle i c o :: .code g :: fs) := fun w hw =>
    List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ hw))
  have hfL : ∀ w ∈ fs, w ∈ SFrame.code f0 :: (Q ++ .handle i c o :: .code g :: fs) :=
    fun w hw => hgL w (List.mem_cons_of_mem _ hw)
  have hQL : ∀ w ∈ Q ++ .handle i c o :: .code g :: fs,
      w ∈ SFrame.code f0 :: (Q ++ .handle i c o :: .code g :: fs) := fun w hw =>
    List.mem_cons_of_mem _ hw
  obtain ⟨r', hk', hr1, hr2, hr3⟩ := hcs.2.1 k r hk
  refine ⟨waits_keep (hob := hob) g fs _ hwg (fun w hw => hh w (hgL w hw)) hkc hks hown
      (fun w hw => hsub w (hgL w hw)) (fun w hw => hlk w (hgL w hw)) hct hsco,
    chain_keep (hob := hob) fs g.body g.henv hcg (fun w hw => hh w (hfL w hw)) hkc hks hown
      (fun w hw => hsub w (hfL w hw)) (fun w hw => hlk w (hfL w hw)) hct hnid
      (fun _ _ h => h.keep hcs) hsco (rootFits_re3 hcg hrt),
    ⟨r', hk', ?_, hr2, hr1⟩, ?_,
    hpk.imp (fun ⟨hpk, hi⟩ => ⟨parked_keep (hob := hob) f0 _ vk hpk hh hkc hks hown hsub hlk hct hsco,
        fun p hp => Nat.lt_of_lt_of_le (hi p hp) hnid⟩)
      (fun ⟨hw0, hx⟩ => ⟨dropT_keep (hob := hob) f0 _ hw0 hh hkc hks hown hsub hlk hct hsco, hx⟩),
    hcq.keep (hob := hob) (fun w hw => hh w (hQL w hw)) hkc hks hown
      (fun w hw => hsub w (hQL w hw)) (fun w hw => hlk w (hQL w hw)) hct hnid
      (fun _ _ h => h.keep hcs) hsco (hcq.rootFits_re3 (hrt.imp id (Or.imp (fun e => by
        rw [e, show SFrame.code f0 :: (Q ++ .handle i c o :: .code g :: fs) =
          (SFrame.code f0 :: Q ++ [.handle i c o]) ++ (.code g :: fs) by simp, lastBody_suffix]) id)))
      hsz fun _ _ _ h => h.keep hcs⟩
  · rcases hr3 with e | ⟨hne, -⟩
    · rw [e, hrst]
    · exact absurd hrst hne
  · intro j r'' hj hji hjr ho
    exact hcs.settled_back hjr ho fun r0 => hoth j r0 hj hji


/-- The frames part of `fresh_below`, with facts on the records in place of
`ContsSame` (U5g.3). A step of another task keeps the frames of a task that sleeps with a
fresh continuation. -/
theorem fresh_belowG {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s s' : State} {f0 : Frame}
    {Q : List SFrame} {i : Nat} {c : List Clause} {o : HEnv} {g : Frame} {fs : List SFrame}
    {vk : VTy} {b : BodyId} {X : Prop}
    (hwg : Waits env tys B ann s g fs b) (hcg : Chain env tys B ann s g.body g.henv fs)
    (hpk : (Parked env tys B ann s f0 (Q ++ .handle i c o :: .code g :: fs) vk ∧
        ∀ p ∈ f0.henv, p.2 < s.nextId) ∨
      (DropT env tys B s f0 (Q ++ .handle i c o :: .code g :: fs) ∧ X))
    (hcq : Chain env tys B ann s f0.body f0.henv (Q ++ .handle i c o :: .code g :: fs))
    (hh : ∀ w ∈ SFrame.code f0 :: (Q ++ .handle i c o :: .code g :: fs), ∀ (l : LocalId)
      (a : Addr), w.cellOf l = some a → Keeps s s' a ∧ s'.kept.getD a false = s.kept.getD a false)
    (hkc : ∀ a : Addr, s.capture.getD a false = true →
      Keeps s s' a ∧ s'.capture.getD a false = true)
    (hks : s'.kept.size ≤ s'.heap.size) (hown : OwnInv s')
    (hsub : ∀ w ∈ SFrame.code f0 :: (Q ++ .handle i c o :: .code g :: fs),
      w ∈ s'.frames ∨ w ∈ contFrames s')
    (hlk : ∀ w ∈ SFrame.code f0 :: (Q ++ .handle i c o :: .code g :: fs), ∀ (l : LocalId)
      (a : Addr), w.cellOf l = some a → LinKeepAt s s' a)
    (hct : s.conts.size ≤ s'.conts.size)
    (hcd : ∀ j h, ClauseDone s j h → ClauseDone s' j h)
    (hfk : ∀ j, FreshK s j → FreshK s' j) (hkm : KMineUp s s')
    (hnid : s.nextId ≤ s'.nextId) (hsco : ScopesKeep s s')
    (hrt : RootOf s' = RootOf s ∨ RootOf s' = lastBody (.code g :: fs))
    (hsz : s.sims.size ≤ s'.sims.size)
    (hob : OthersHoldB s s') :
    Waits env tys B ann s' g fs b ∧ Chain env tys B ann s' g.body g.henv fs ∧
    ((Parked env tys B ann s' f0 (Q ++ .handle i c o :: .code g :: fs) vk ∧
        ∀ p ∈ f0.henv, p.2 < s'.nextId) ∨
      (DropT env tys B s' f0 (Q ++ .handle i c o :: .code g :: fs) ∧ X)) ∧
    Chain env tys B ann s' f0.body f0.henv (Q ++ .handle i c o :: .code g :: fs) := by
  have hgL : ∀ w ∈ SFrame.code g :: fs,
      w ∈ SFrame.code f0 :: (Q ++ .handle i c o :: .code g :: fs) := fun w hw =>
    List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ hw))
  have hfL : ∀ w ∈ fs, w ∈ SFrame.code f0 :: (Q ++ .handle i c o :: .code g :: fs) :=
    fun w hw => hgL w (List.mem_cons_of_mem _ hw)
  have hQL : ∀ w ∈ Q ++ .handle i c o :: .code g :: fs,
      w ∈ SFrame.code f0 :: (Q ++ .handle i c o :: .code g :: fs) := fun w hw =>
    List.mem_cons_of_mem _ hw
  refine ⟨waits_keep (hob := hob) (hkm := hkm) g fs _ hwg (fun w hw => hh w (hgL w hw)) hkc hks
      hown (fun w hw => hsub w (hgL w hw)) (fun w hw => hlk w (hgL w hw)) hct hsco,
    chain_keep (hob := hob) (hkm := hkm) fs g.body g.henv hcg (fun w hw => hh w (hfL w hw)) hkc hks
      hown (fun w hw => hsub w (hfL w hw)) (fun w hw => hlk w (hfL w hw)) hct hnid
      hcd hsco (rootFits_re hcg hrt),
    hpk.imp (fun ⟨hpk, hi⟩ => ⟨parked_keep (hob := hob) (hkm := hkm)
        (hfk := fun j _ _ h => hfk j h) f0 _ vk hpk hh hkc hks hown hsub hlk hct hsco,
        fun p hp => Nat.lt_of_lt_of_le (hi p hp) hnid⟩)
      (fun ⟨hw0, hx⟩ => ⟨dropT_keep (hob := hob) (hkm := hkm) f0 _ hw0 hh hkc hks hown hsub hlk
        hct hsco, hx⟩),
    chain_keep (hob := hob) (hkm := hkm) _ f0.body f0.henv hcq (fun w hw => hh w (hQL w hw)) hkc
      hks hown (fun w hw => hsub w (hQL w hw)) (fun w hw => hlk w (hQL w hw)) hct hnid
      hcd hsco (rootFits_re hcq (hrt.imp id fun e => by
        rw [e, show SFrame.code f0 :: (Q ++ .handle i c o :: .code g :: fs) =
          (SFrame.code f0 :: Q ++ [.handle i c o]) ++ (.code g :: fs) by simp, lastBody_suffix]))⟩

/-- `fresh_below` with `Chain` and with no nested records (stage N2). -/
theorem fresh_belowO {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s s' : State} {k : Nat} {r : ContRec} {f0 : Frame}
    {Q : List SFrame} {i : Nat} {c : List Clause} {o : HEnv} {g : Frame} {fs : List SFrame}
    {vk : VTy} {b : BodyId} {X : Prop}
    (hwg : Waits env tys B ann s g fs b) (hcg : Chain env tys B ann s g.body g.henv fs)
    (hk : s.conts[k]? = some r) (hrst : r.st = .fresh)
    (hoth : ∀ (j : Nat) (r' : ContRec), j ≠ k → s.conts[j]? = some r' →
      (r'.st ≠ .fresh ∨ r'.owner = s.cur) → Settled r')
    (hpk : (Parked env tys B ann s f0 (Q ++ .handle i c o :: .code g :: fs) vk ∧
        ∀ p ∈ f0.henv, p.2 < s.nextId) ∨
      (DropT env tys B s f0 (Q ++ .handle i c o :: .code g :: fs) ∧ X))
    (hcq : Chain env tys B ann s f0.body f0.henv (Q ++ .handle i c o :: .code g :: fs))
    (hh : ∀ w ∈ SFrame.code f0 :: (Q ++ .handle i c o :: .code g :: fs), ∀ (l : LocalId)
      (a : Addr), w.cellOf l = some a → Keeps s s' a ∧ s'.kept.getD a false = s.kept.getD a false)
    (hkc : ∀ a : Addr, s.capture.getD a false = true →
      Keeps s s' a ∧ s'.capture.getD a false = true)
    (hks : s'.kept.size ≤ s'.heap.size) (hown : OwnInv s')
    (hsub : ∀ w ∈ SFrame.code f0 :: (Q ++ .handle i c o :: .code g :: fs),
      w ∈ s'.frames ∨ w ∈ contFrames s')
    (hlk : ∀ w ∈ SFrame.code f0 :: (Q ++ .handle i c o :: .code g :: fs), ∀ (l : LocalId)
      (a : Addr), w.cellOf l = some a → LinKeepAt s s' a)
    (hcs : ContsSame s s') (hnid : s.nextId ≤ s'.nextId) (hsco : ScopesKeep s s')
    (hrt : RootOf s' = RootOf s ∨ RootOf s' = lastBody (.code g :: fs) ∨ RootOf s' = none)
    (hsz : s.sims.size ≤ s'.sims.size := by sims_le)
    (hob : OthersHoldB s s' := by others_heapB) :
    Waits env tys B ann s' g fs b ∧ Chain env tys B ann s' g.body g.henv fs ∧
    (∃ r', s'.conts[k]? = some r' ∧ r'.st = .fresh ∧ r'.multi = r.multi ∧
      r'.frames = r.frames) ∧
    (∀ (j : Nat) (r' : ContRec), j ≠ k → s'.conts[j]? = some r' →
      (r'.st ≠ .fresh ∨ r'.owner = s'.cur) → Settled r') ∧
    ((Parked env tys B ann s' f0 (Q ++ .handle i c o :: .code g :: fs) vk ∧
        ∀ p ∈ f0.henv, p.2 < s'.nextId) ∨
      (DropT env tys B s' f0 (Q ++ .handle i c o :: .code g :: fs) ∧ X)) ∧
    Chain env tys B ann s' f0.body f0.henv (Q ++ .handle i c o :: .code g :: fs) := by
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := fresh_below (hob := hob) (ids := []) hwg hcg hk hrst
    (fun j r' hj _ => hoth j r' hj) hpk (.inl hcq) hh hkc hks hown hsub hlk hcs hnid hsco hrt hsz
  have hQL : ∀ w ∈ Q ++ .handle i c o :: .code g :: fs,
      w ∈ SFrame.code f0 :: (Q ++ .handle i c o :: .code g :: fs) := fun w hw =>
    List.mem_cons_of_mem _ hw
  exact ⟨h1, h2, h3, fun j r' hj => h4 j r' hj List.not_mem_nil, h5,
    chain_keep (hob := hob) _ f0.body f0.henv hcq (fun w hw => hh w (hQL w hw)) hkc hks hown
      (fun w hw => hsub w (hQL w hw)) (fun w hw => hlk w (hQL w hw))
      (Nat.le_of_eq hcs.size.symm) hnid
      (fun _ _ h => h.keep hcs) hsco (rootFits_re3 hcq (hrt.imp id (Or.imp (fun e => by
        rw [e, show SFrame.code f0 :: (Q ++ .handle i c o :: .code g :: fs) =
          (SFrame.code f0 :: Q ++ [.handle i c o]) ++ (.code g :: fs) by simp, lastBody_suffix]) id)))⟩

/-- A list `Q ++ .handle i c o :: L` that starts with a clause mark has this mark at the
head of `Q` (stage N). -/
theorem head_of_handle {Q L rest : List SFrame} {i j : Nat} {c : List Clause} {o : HEnv}
    (h : Q ++ .handle i c o :: L = .clause j :: rest) : Q.head? = some (.clause j) := by
  cases Q with
  | nil => simp at h
  | cons w Q => simp only [List.cons_append, List.cons.injEq] at h; rw [h.1]; rfl

/-- Each nested record of `NestW` is fresh and not `multi` (stage N). -/
theorem NestW.multi {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} : (n : Nat) → {F N : List SFrame} →
    {ids : List Nat} → {below : List SFrame} → NestW env tys B ann n s F N ids below →
    ∀ j ∈ ids, ∀ r, s.conts[j]? = some r → r.multi = false ∧ r.st = .fresh
  | 0, _, _, _, _, ⟨_, hids⟩ => by subst hids; intro j hj; cases hj
  | n + 1, _, _, _, _, h => by
    rcases h with ⟨-, hids⟩ | ⟨f1, j, Q1, r, f0, Q0, i, c, o, N', ids', vk, bd, -, hk, hst, hm, -, -,
        hids, -, hW, -⟩
    · subst hids; intro j hj; cases hj
    intro j' hj' r' hr'
    rw [hids] at hj'
    rcases List.mem_cons.mp hj' with rfl | hj'
    · rw [hk] at hr'; cases hr'; exact ⟨hm, hst⟩
    · exact NestW.multi n hW j' hj' r' hr'


/-- The ids of nested records are records of the state (stage N). -/
theorem NestW.lt_size {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} : (n : Nat) → {F N : List SFrame} →
    {ids : List Nat} → {below : List SFrame} → NestW env tys B ann n s F N ids below →
    ∀ j ∈ ids, j < s.conts.size
  | 0, _, _, _, _, ⟨_, hids⟩ => by subst hids; intro j hj; cases hj
  | n + 1, _, _, _, _, h => by
    rcases h with ⟨-, hids⟩ | ⟨f1, j, Q1, r, f0, Q0, i, c, o, N', ids', vk, bd, -, hk, -, -, -, -,
        hids, -, hW, -⟩
    · subst hids; intro j hj; cases hj
    intro j' hj'
    rw [hids] at hj'
    rcases List.mem_cons.mp hj' with rfl | hj'
    · exact lt_of_getElem? hk
    · exact NestW.lt_size n hW j' hj'

/-- With no nested frames, `NestW` has no nested records (stage N). -/
theorem NestW.nil {env : Env} {tys : Tys} {B : BodyId → Prop} {ann : BodyId → CellAnn × CellAnn}
    {s : State} {n : Nat} {F : List SFrame} {ids : List Nat} {below : List SFrame}
    (h : NestW env tys B ann n s F [] ids below) : ids = [] := by
  cases n with
  | zero => exact h.2
  | succ n =>
    rcases h with ⟨-, h⟩ | ⟨f1, j, Q1, r, f0, Q0, i, c, o, N', ids', vk, bd, -, -, -, -, hrf, hN, -⟩
    · exact h
    · rw [hrf] at hN; simp at hN

/-- A record that is not the top fresh record and not a nested record is not fresh
(stage N). -/
theorem freshK_settled {s : State} {k j : Nat} {ids : List Nat}
    (hoth : ∀ (j : Nat) (r' : ContRec), j ≠ k → j ∉ ids → s.conts[j]? = some r' → (r'.st ≠ .fresh ∨ r'.owner = s.cur) → Settled r')
    (hne : j ≠ k) (hji : j ∉ ids) (hf : FreshK s j) : False := by
  obtain ⟨r, hr, hst, ho⟩ := hf
  exact (hoth j r hne hji hr (.inr ho)).1 hst

/-- `FreshInv` with no nested records (the form of `FreshInv` before stage N), and the
mark of the fresh record is not in the frames of the record and below the mark. -/
def FreshInvO (env : Env) (tys : Tys) (B : BodyId → Prop) (ann : BodyId → CellAnn × CellAnn)
    (s : State) : Prop :=
  ∃ (f : Frame) (ws : List SFrame) (bd : Body) (k : Nat) (r : ContRec) (f0 : Frame)
    (Q : List SFrame) (i : Nat) (c : List Clause) (o : HEnv) (g : Frame) (fs : List SFrame)
    (vk : VTy),
    s.frames = .code f :: ws ∧ ws = .clause k :: .code g :: fs ∧ B f.body ∧
    env.prog.bodies[f.body]? = some bd ∧ At env tys bd (ann f.body).1 (ann f.body).2 s f ∧
    f.chain = false ∧ ViewsOk tys bd s f ws ∧ PreMove tys bd s f ∧
    (∀ p ∈ f.henv, p.2 < s.nextId) ∧ f.owned = [] ∧
    List.Pairwise Disj (.code f :: .clause k :: (contFrames s ++ .code g :: fs)) ∧
    ((∃ P, P f.block ∧ PreRes env tys bd (ann f.body).2 vk P) ∨ RetAbort env tys B (ann f.body).2 bd) ∧
    Waits env tys B ann s g fs f.body ∧ f.henv = g.henv ∧
    Chain env tys B ann s g.body g.henv fs ∧
    s.conts[k]? = some r ∧ r.st = .fresh ∧
    (r.multi = false ∨ FreshMulti env tys ann f.body vk r.frames) ∧
    r.frames = .code f0 :: (Q ++ [.handle i c o]) ∧ contFrames s = r.frames ∧
    (∀ (j : Nat) (r' : ContRec), j ≠ k → s.conts[j]? = some r' →
      (r'.st ≠ .fresh ∨ r'.owner = s.cur) → Settled r') ∧
    ((Parked env tys B ann s f0 (Q ++ .handle i c o :: .code g :: fs) vk ∧
        ∀ p ∈ f0.henv, p.2 < s.nextId) ∨
      (DropT env tys B s f0 (Q ++ .handle i c o :: .code g :: fs) ∧ RetAbort env tys B (ann f.body).2 bd)) ∧
    Chain env tys B ann s f0.body f0.henv (Q ++ .handle i c o :: .code g :: fs) ∧
    (∃ cl ∈ c, cl.body = f.body) ∧ (∀ w ∈ Q, isUnwind w = false) ∧
    (LivePre bd f → KontCell bd s f k) ∧ (HasMulti env → RetT env bd ∨ KontCell bd s f k) ∧
    Q.head? ≠ some (.clause k) ∧ r.owner = s.cur

/-- A block of `PreRes` does not end with `Return`. -/
theorem preRes_not_return {env : Env} {tys : Tys} {bd : Body} {ia : CellAnn} {vk : VTy}
    {P : BlockId → Prop} {b : BlockId} {blk : Block} (h : PreRes env tys bd ia vk P) (hb : P b)
    (hblk : bd.blocks[b]? = some blk) (hkR : blk.term.kind = .Return) : False := by
  rcases h.1 b blk hb hblk with ⟨blk2, _, _, _, _, _, _, hblk2, -, hterm, -⟩ |
    ⟨-, ⟨_, hk', -⟩ | ⟨_, _, _, hk', -⟩ | ⟨⟨⟨_, _, _, _, _, _, _, _, hk', -⟩, -⟩, -⟩ |
      ⟨_, _, _, _, _, _, _, _, hk', -⟩ | ⟨_, _, _, _, _, _, hk', -⟩ |
      ⟨_, _, _, _, _, _, _, _, _, hk', -⟩⟩
  · rw [hblk] at hblk2; cases hblk2; rw [hkR] at hterm; cases hterm
  all_goals (rw [hkR] at hk'; cases hk')

/-- A block of `PreRes` that ends with a call of an item with a body is a block of
`CallFwd` (U5g.2). -/
theorem preRes_callFwd {env : Env} {tys : Tys} {bd : Body} {ia : CellAnn} {vk : VTy}
    {P : BlockId → Prop} {b : BlockId} {blk : Block} (h : PreRes env tys bd ia vk P) (hb : P b)
    (hblk : bd.blocks[b]? = some blk) {fn : FnId} {ty : Array TyId} {args : Array Operand}
    {dest : Place} {caps : CapArgs} {n : BlockId} {u : Option BlockId} {d : FnDecl}
    {cbi : BodyId} (hk : blk.term.kind = .Call (.Fn fn ty) args dest caps (some n) u)
    (hd : env.prog.fns[fn]? = some d) (hdb : d.body = some cbi) :
    PlainB env cbi ∧ b < n ∧ P n ∧ tskOf tys bd dest.local = false ∧ ¬ HasMulti env := by
  rcases h.1 b blk hb hblk with ⟨blk2, _, _, _, _, _, _, hblk2, -, hterm, -⟩ |
    ⟨-, ⟨_, hk', -⟩ | ⟨_, _, _, hk', -⟩ | ⟨⟨⟨_, _, _, _, _, _, _, _, hk', -⟩, -⟩, -⟩ |
      hSP | ⟨_, _, _, _, _, _, hk', -⟩ |
      ⟨fn', ty', args', dest', caps', n', u', d', cbi', hk', hd', hdb', hpl, hlt, hPn, htd, hnm⟩⟩
  · rw [hblk] at hblk2; cases hblk2; rw [hk] at hterm; cases hterm
  · rw [hk] at hk'; cases hk'
  · rw [hk] at hk'; cases hk'
  · rw [hk] at hk'; cases hk'
  · obtain ⟨fn', ty', args', dest', caps', n', u', d', hk', hd', hdb', -⟩ := hSP.sleepT
    rw [hk] at hk'; cases hk'
    rw [hd] at hd'; cases hd'
    rw [hdb] at hdb'; cases hdb'
  · rw [hk] at hk'; cases hk'
  · rw [hk] at hk'; cases hk'
    rw [hd] at hd'; cases hd'
    rw [hdb] at hdb'; cases hdb'
    exact ⟨hpl, hlt, hPn, htd, hnm⟩

/-- A `NestBody` body has a `resume` that is not in a cleanup block, so it is not
`RetT`. -/
theorem NestBody.not_retT {env : Env} {tys : Tys} {bd : Body} (h : NestBody env tys bd)
    (hr : RetT env bd) : False := by
  obtain ⟨⟨b, blk, ko, arg, dest, n, u, hblk, hcl, hk⟩, -⟩ := h
  rcases hr.1 b blk hblk hcl with e | ⟨⟨_, _, _, _, _, _, _, _, e, -⟩, -⟩ <;> rw [hk] at e <;>
    cases e

/-- A `NestBody` body is not `RetTS` (U5g.3 part B1). -/
theorem NestBody.not_retTS {env : Env} {tys : Tys} {bd : Body} {ia : CellAnn}
    (h : NestBody env tys bd) (hr : RetTS env tys bd ia) : False := by
  obtain ⟨⟨b, blk, ko, arg, dest, n, u, hblk, hcl, hk⟩, -⟩ := h
  rcases hr.not_call hblk hcl (fun _ _ _ _ _ _ e => by rw [hk] at e; cases e) with
    e | ⟨⟨_, _, _, _, _, _, _, _, e, -⟩, -⟩ <;> rw [hk] at e <;> cases e

/-- The records of the stack are nested (stage N): the frames of the fresh records are
not only the frames of the record of the top clause mark. -/
def Nested (s : State) : Prop :=
  ∃ (f : Frame) (k : Nat) (ws : List SFrame) (r : ContRec), s.frames = .code f :: .clause k :: ws ∧
    s.conts[k]? = some r ∧ contFrames s ≠ r.frames

/-- `FreshInv` with no nested records gives `FreshInvO` (`hN`: no record is nested). -/
theorem FreshInv.toO_of {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} (h : FreshInv env tys B ann s)
    (hN : ∀ (f : Frame) (bd : Body) (k : Nat) (r : ContRec) (ws : List SFrame) (N : List SFrame)
      (vk : VTy) (P : BlockId → Prop),
      s.frames = .code f :: .clause k :: ws → env.prog.bodies[f.body]? = some bd →
      s.conts[k]? = some r → contFrames s = N ++ r.frames → N ≠ [] → NestBody env tys bd →
      ¬ HasMulti env → P f.block → PreRes env tys bd (ann f.body).2 vk P → False) :
    FreshInvO env tys B ann s := by
  obtain ⟨f, ws, bd, k, r, f0, Q, i, c, o, g, fs, vk, N, ids, n, hfr, hws, hB, hb, hat, hch, hvw,
    hpm, hid, hfo, hd, hra, hwg, hhe, hcg, hk, hrst, hrm, hrf, hcf, hoth, hpk, hcq, hcl0, hQu, hkc,
    hmr, hNW, hnk, -, hnb, hown⟩ := h
  have hN0 : N = [] := by
    cases hN' : N with
    | nil => rfl
    | cons w N' =>
      have hne : N ≠ [] := by rw [hN']; exact List.cons_ne_nil _ _
      obtain ⟨-, hnb', -, hnm, -⟩ := hnb hne
      rcases hra with ⟨P, hPb, hPre⟩ | hRA
      · exact (hN f bd k r _ N vk P (by rw [hfr, hws]) hb hk hcf hne hnb' hnm hPb hPre).elim
      · exact (hnb'.not_retTS hRA.1).elim
  subst hN0
  rw [List.nil_append] at hcf
  have hids := hNW.nil
  subst hids
  refine ⟨f, ws, bd, k, r, f0, Q, i, c, o, g, fs, vk, hfr, hws, hB, hb, hat, hch, hvw, hpm, hid,
    hfo, hd, hra, hwg, hhe, hcg, hk, hrst, hrm, hrf, hcf, fun j r' hj => hoth j r' hj
    List.not_mem_nil, hpk, hcq.chain fun j rest e hf => freshK_settled hoth (fun e' => hnk (by
      rw [← e']; exact head_of_handle e)) List.not_mem_nil hf, hcl0, hQu, hkc, hmr, hnk, hown.1⟩

/-- `FreshInv.toO_of` when the top body is not a `NestBody` body of a program with no
`multi` operation. -/
theorem FreshInv.toO {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} (h : FreshInv env tys B ann s)
    (hx : ∀ f ws bd, s.frames = .code f :: ws → env.prog.bodies[f.body]? = some bd →
      NestBody env tys bd → ¬ HasMulti env → False) :
    FreshInvO env tys B ann s :=
  h.toO_of fun f bd _ _ _ _ _ _ hfr hb _ _ _ hnb hnm _ _ => hx f _ bd hfr hb hnb hnm

/-- `FreshInv.toO_of` when the top frame is at a `Return` (a clause returns while its
continuation is fresh only in `RetAbort`). -/
theorem FreshInv.toO_ret {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} (h : FreshInv env tys B ann s)
    (hR : ¬ ∀ f ws, s.frames = .code f :: ws → ∀ bd blk, env.prog.bodies[f.body]? = some bd →
      bd.blocks[f.block]? = some blk → blk.term.kind ≠ .Return) :
    FreshInvO env tys B ann s :=
  h.toO_of fun f bd _ _ _ _ _ _ hfr hb _ _ _ _ _ hPb hPre => hR fun f' ws' hfr' bd' blk hb' hblk e => by
    rw [hfr] at hfr'
    have e1 := (List.cons.inj hfr').1
    injection e1 with e1
    subst e1
    rw [hb] at hb'; cases hb'
    exact preRes_not_return hPre hPb hblk e

/-- `FreshInv.toO` at a call of `sleep`: a `NestBody` body calls no `sleep`. -/
theorem FreshInv.toO_sleep {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} (h : FreshInv env tys B ann s)
    (hsl : ∃ f ws bd blk, s.frames = .code f :: ws ∧ env.prog.bodies[f.body]? = some bd ∧
      bd.blocks[f.block]? = some blk ∧ SleepT env blk.term.kind) : FreshInvO env tys B ann s :=
  h.toO fun f ws bd hfr hb hnb _ => by
    obtain ⟨f', ws', bd', blk, hfr', hb', hblk, hsT⟩ := hsl
    rw [hfr] at hfr'
    have e1 := (List.cons.inj hfr').1
    injection e1 with e1
    subst e1
    rw [hb] at hb'; cases hb'
    exact hnb.2.1 _ blk hblk hsT

/-- `FreshInv.toO_of` when no record is nested (`Nested`). -/
theorem FreshInv.toO' {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} (h : FreshInv env tys B ann s)
    (hx : ¬ Nested s) : FreshInvO env tys B ann s :=
  h.toO_of fun f _ k r ws N _ _ hfr _ hk hcf hne _ _ _ _ => hx ⟨f, k, ws, r, hfr, hk, fun e => hne (by
    rw [e] at hcf
    have := congrArg List.length hcf
    simp only [List.length_append] at this
    exact List.eq_nil_of_length_eq_zero (by omega))⟩

/-- `FreshInvO` gives `FreshInv` with no nested records. -/
theorem FreshInvO.toN {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} (h : FreshInvO env tys B ann s) :
    FreshInv env tys B ann s := by
  obtain ⟨f, ws, bd, k, r, f0, Q, i, c, o, g, fs, vk, hfr, hws, hB, hb, hat, hch, hvw,
    hpm, hid, hfo, hd, hra, hwg, hhe, hcg, hk, hrst, hrm, hrf, hcf, hoth, hpk, hcq, hcl0, hQu, hkc,
    hmr, hnk, hown⟩ := h
  exact ⟨f, ws, bd, k, r, f0, Q, i, c, o, g, fs, vk, [], [], 0, hfr, hws, hB, hb, hat, hch, hvw,
    hpm, hid, hfo, hd, hra, hwg, hhe, hcg, hk, hrst, hrm, hrf, by rw [List.nil_append]; exact hcf,
    fun j r' hj _ => hoth j r' hj, hpk, .inl hcq, hcl0, hQu, hkc, hmr, ⟨rfl, rfl⟩, hnk,
    fun _ h => absurd h List.not_mem_nil, fun h => absurd rfl h, hown, OwnedIds.nil _⟩

/-- The cells of the frames of the nested records of `NestW` are addresses of the heap
(stage N). -/
theorem NestW.lt {env : Env} {tys : Tys} {B : BodyId → Prop} {ann : BodyId → CellAnn × CellAnn}
    {s : State} : (n : Nat) → {F N : List SFrame} → {ids : List Nat} → {below : List SFrame} →
    NestW env tys B ann n s F N ids below →
    ∀ w ∈ N, ∀ (l : LocalId) (a : Addr), w.cellOf l = some a → a < s.heap.size
  | 0, _, _, _, _, ⟨hN, _⟩ => by subst hN; intro w hw; cases hw
  | n + 1, _, _, _, _, h => by
    rcases h with ⟨hN, -⟩ | ⟨f1, j, Q1, r, f0, Q0, i, c, o, N', ids', vk, bd, -, -, -, -, hrf, hN,
        -, -, hW, -, -, -, hpk, -, hcq, -⟩
    · subst hN; intro w hw; cases hw
    intro w hw l a ha
    rw [hN] at hw
    rcases List.mem_append.mp hw with hw | hw
    · exact NestW.lt n hW w hw l a ha
    rw [hrf] at hw
    rcases List.mem_cons.mp hw with rfl | hw
    · obtain ⟨-, -, _, _, _, -, hinv0⟩ := parkedT_inv (X := False) (.inl ⟨hpk, trivial⟩)
      exact addr_lt hinv0 ((cellOf_code _ l a).mp ha)
    · refine hcq.lt w ?_ l a ha
      rcases List.mem_append.mp hw with hw | hw
      · exact List.mem_append_left _ hw
      · simp only [List.mem_singleton] at hw; subst hw
        exact List.mem_append_right _ List.mem_cons_self

/-- `NestW` holds in a new state where the cells of the frames of the nested records,
of `F` and of the frames below keep their values, and the records that are not fresh and
the nested records are the same (stage N). -/
theorem NestW.keepOn {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s s' : State} : (n : Nat) → {F N : List SFrame} →
    {ids : List Nat} → {below : List SFrame} →
    NestW env tys B ann n s F N ids below →
    (hh : ∀ w ∈ N ++ F ++ below, ∀ (l : LocalId) (a : Addr), w.cellOf l = some a →
      Keeps s s' a ∧ s'.kept.getD a false = s.kept.getD a false) →
    (hkc : ∀ a : Addr, s.capture.getD a false = true →
      Keeps s s' a ∧ s'.capture.getD a false = true) →
    (hks : s'.kept.size ≤ s'.heap.size) → (hown : OwnInv s') →
    (hsub : ∀ w ∈ N ++ F ++ below, w ∈ s'.frames ∨ w ∈ contFrames s') →
    (hlk : ∀ w ∈ N ++ F ++ below, ∀ (l : LocalId) (a : Addr), w.cellOf l = some a →
      LinKeepAt s s' a) →
    (hcs : ContsGrowOn s s' ids) → (hnid : s.nextId ≤ s'.nextId) → (hsco : ScopesKeep s s') →
    (hrt : RootOf s' = RootOf s ∨ ∀ A, RootOf s' = lastBody (A ++ below)) →
    (hsz : s.sims.size ≤ s'.sims.size) →
    (hob : OthersHoldB s s') → (hkm : KMineUp s s') →
    NestW env tys B ann n s' F N ids below
  | 0, _, _, _, _, h, _, _, _, _, _, _, _, _, _, _, _, _, _ => h
  | n + 1, F, N, ids, below, h, hh, hkc, hks, hown, hsub, hlk, hcs, hnid, hsco, hrt, hsz, hob, hkm => by
    rcases h with h | ⟨f1, j, Q1, r, f0, Q0, i, c, o, N', ids', vk, bd, hF, hk, hst, hm, hrf, hN,
        hids, hjn, hW, hb, hpre, hd, hpk, hid, hcq, hcl, hQu, hnk, hkn, hlt1, hhd⟩
    · exact .inl h
    have hjI : j ∈ ids := by rw [hids]; exact List.mem_cons_self
    obtain ⟨r', hk', hr1, hr2, hr3⟩ := hcs.2.1 j r hk (.inr hjI)
    have hst' : r'.st = .fresh := by
      rcases hr3 with e | ⟨hne, -⟩
      · rw [e, hst]
      · exact absurd hst hne
    subst hF
    -- The lists of the facts are parts of `N ++ F ++ below`.
    have hN0 : ∀ w ∈ r.frames, w ∈ N ++ (.code f1 :: .clause j :: Q1) ++ below := fun w hw => by
      rw [hN]; simp [hw]
    have hQ1 : ∀ w ∈ Q1 ++ below, w ∈ N ++ (.code f1 :: .clause j :: Q1) ++ below := fun w hw => by
      simp only [List.mem_append] at hw ⊢
      rcases hw with hw | hw
      · exact .inl (.inr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw)))
      · exact .inr hw
    have hNN : ∀ w ∈ N', w ∈ N ++ (.code f1 :: .clause j :: Q1) ++ below := fun w hw => by
      rw [hN]; simp [hw]
    have hL : ∀ w ∈ SFrame.code f0 :: (Q0 ++ .handle i c o :: (Q1 ++ below)),
        w ∈ N ++ (.code f1 :: .clause j :: Q1) ++ below := by
      intro w hw
      rcases List.mem_cons.mp hw with rfl | hw
      · exact hN0 _ (by rw [hrf]; exact List.mem_cons_self)
      rcases List.mem_append.mp hw with hw | hw
      · exact hN0 _ (by rw [hrf]; exact List.mem_cons_of_mem _ (List.mem_append_left _ hw))
      rcases List.mem_cons.mp hw with rfl | hw
      · exact hN0 _ (by rw [hrf]; simp)
      · exact hQ1 w hw
    have hct : s.conts.size ≤ s'.conts.size := hcs.1
    have hfk : ∀ j' rest, Q0 ++ .handle i c o :: (Q1 ++ below) = .clause j' :: rest →
        FreshK s j' → FreshK s' j' := fun j' _ e h => by
      rcases hhd j' (head_of_handle e) with hj' | ⟨r0, hr0, hst0⟩
      · exact h.keepOn (by rw [hids]; exact List.mem_cons_of_mem _ hj') hcs
      · obtain ⟨r1, hr1, hst1, -⟩ := h
        rw [hr0] at hr1; cases hr1
        exact absurd hst1 hst0
    have hhd' : ∀ x, Q0.head? = some (.clause x) → x ∈ ids' ∨
        ∃ r'', s'.conts[x]? = some r'' ∧ r''.st ≠ .fresh := fun x hx => by
      rcases hhd x hx with hx' | ⟨r0, hr0, hst0⟩
      · exact .inl hx'
      · obtain ⟨r1, hr1, -, -, hs1⟩ := hcs.2.1 x r0 hr0 (.inl hst0)
        refine .inr ⟨r1, hr1, ?_⟩
        rcases hs1 with e | ⟨-, e⟩
        · rw [e]; exact hst0
        · rw [e]; intro h; cases h
    refine .inr ⟨f1, j, Q1, r', f0, Q0, i, c, o, N', ids', vk, bd, rfl, hk', hst', by rw [hr2]; exact hm,
      by rw [hr1]; exact hrf, by rw [hr1]; exact hN, hids, hjn, ?_, hb, hpre,
      by rw [hr1]; exact hd,
      parked_keep (hob := hob) f0 _ vk hpk (fun w hw => hh w (hL w hw)) hkc hks hown (fun w hw => hsub w (hL w hw))
        (fun w hw => hlk w (hL w hw)) hct hsco hfk,
      fun p hp => Nat.lt_of_lt_of_le (hid p hp) hnid,
      hcq.keep (hob := hob) (fun w hw => hh w (hL w (List.mem_cons_of_mem _ hw))) hkc hks
        hown (fun w hw => hsub w (hL w (List.mem_cons_of_mem _ hw)))
        (fun w hw => hlk w (hL w (List.mem_cons_of_mem _ hw))) hct hnid (fun _ _ h => h.keepOn hcs)
        hsco (hcq.rootFits_re (hrt.imp id fun h => by
          rw [show SFrame.code f0 :: (Q0 ++ .handle i c o :: (Q1 ++ below)) =
            (SFrame.code f0 :: Q0 ++ .handle i c o :: Q1) ++ below by simp]
          exact h _)) hsz hfk,
      hcl, hQu, hnk, fun hne => ?_, hlt1, hhd'⟩
    · rw [hr1]
      have hM : ∀ w ∈ N' ++ r.frames ++ (Q1 ++ below),
          w ∈ N ++ (.code f1 :: .clause j :: Q1) ++ below := by
        intro w hw
        rcases List.mem_append.mp hw with hw | hw
        · rcases List.mem_append.mp hw with hw | hw
          · exact hNN w hw
          · exact hN0 w hw
        · exact hQ1 w hw
      exact NestW.keepOn n hW (fun w hw => hh w (hM w hw)) hkc hks hown (fun w hw => hsub w (hM w hw))
        (fun w hw => hlk w (hM w hw)) (hcs.mono fun x hx => by rw [hids]; exact List.mem_cons_of_mem _ hx)
        hnid hsco
        (hrt.imp id fun h A => by rw [← List.append_assoc]; exact h _) hsz hob hkm
    obtain ⟨⟨kl, t, a, hkl, hc, hv⟩, hnb⟩ := hkn hne
    have hmem : SFrame.code f1 ∈ N ++ (.code f1 :: .clause j :: Q1) ++ below := by simp
    exact ⟨⟨kl, t, a, hkl, hc, keeps_kont (hh _ hmem kl a ((cellOf_code f1 kl a).mpr hc)).1 hv⟩, hnb⟩

/-- `NestW.keepOn` with all the records of `s` (`ContsGrow`). -/
theorem NestW.keep {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s s' : State} (n : Nat) {F N : List SFrame}
    {ids : List Nat} {below : List SFrame}
    (h : NestW env tys B ann n s F N ids below)
    (hh : ∀ w ∈ N ++ F ++ below, ∀ (l : LocalId) (a : Addr), w.cellOf l = some a →
      Keeps s s' a ∧ s'.kept.getD a false = s.kept.getD a false)
    (hkc : ∀ a : Addr, s.capture.getD a false = true →
      Keeps s s' a ∧ s'.capture.getD a false = true)
    (hks : s'.kept.size ≤ s'.heap.size) (hown : OwnInv s')
    (hsub : ∀ w ∈ N ++ F ++ below, w ∈ s'.frames ∨ w ∈ contFrames s')
    (hlk : ∀ w ∈ N ++ F ++ below, ∀ (l : LocalId) (a : Addr), w.cellOf l = some a →
      LinKeepAt s s' a)
    (hcs : ContsGrow s s') (hnid : s.nextId ≤ s'.nextId) (hsco : ScopesKeep s s')
    (hrt : RootOf s' = RootOf s ∨ ∀ A, RootOf s' = lastBody (A ++ below))
    (hsz : s.sims.size ≤ s'.sims.size) (hob : OthersHoldB s s' := by others_heapB) :
    NestW env tys B ann n s' F N ids below :=
  NestW.keepOn n h hh hkc hks hown hsub hlk (hcs.on ids) hnid hsco hrt hsz hob hcs.kmine

/-- A step of a frame in block 0 after `Live` statements only gives `KontCell` to the
frame after it, if the frame is still after `Live` statements only (U5g.7 part 3). -/
theorem fresh_live_kont (env : Env) {P : Unit → State → Prop} (s : State) (f : Frame)
    (ws : List SFrame) (bd : Body) (blk : Block) (k : Nat) (hfr : s.frames = .code f :: ws)
    (hb : env.prog.bodies[f.body]? = some bd) (hblk : bd.blocks[f.block]? = some blk)
    (hk : f.stmt < blk.stmts.size) (hkc : LivePre bd f → KontCell bd s f k)
    (hsafe : Safe (step env) s P) :
    Safe (step env) s fun _ s' => ∀ g xs, s'.frames = .code g :: xs → g.block = f.block →
      g.stmt = f.stmt + 1 → LivePre bd g → KontCell bd s' g k := by
  have hiff : ∀ g : Frame, g.block = f.block → g.stmt = f.stmt + 1 →
      (LivePre bd g ↔ LivePre bd { f with stmt := f.stmt + 1 }) := by
    intro g hgb hgs
    unfold LivePre; rw [hgb, hgs]
  by_cases hLP : LivePre bd { f with stmt := f.stmt + 1 }
  · obtain ⟨l, hlv, hlk⟩ := hLP.2.2 blk hblk f.stmt hk (Nat.lt_succ_self _)
    have hLf : LivePre bd f := ⟨hLP.1, hLP.2.1, fun blk' hb' j hj hjs =>
      hLP.2.2 blk' hb' j hj (Nat.lt_succ_of_lt hjs)⟩
    obtain ⟨kl, t, a, hkl, hca, hva⟩ := hkc hLf
    have hlk' : l ≠ kl := fun e => hlk t (e ▸ hkl)
    have ht1 : TopIs (withTop s { f with stmt := f.stmt + 1 }) { f with stmt := f.stmt + 1 } :=
      topIs_withTop s f _ ⟨ws, hfr⟩
    unfold Safe at hsafe ⊢
    rw [run_step_code env s f ws bd blk hfr hb hblk] at hsafe ⊢
    simp only [hk, ↓reduceDIte, run_bind, run_setTop s f _ ⟨ws, hfr⟩] at hsafe ⊢
    rw [hlv] at hsafe ⊢
    by_cases hl : l < f.cells.size
    · rw [run_live env bd _ _ l ht1 hl]
      intro g xs hg _ _ _
      have hg' : g = { f with stmt := f.stmt + 1, cells := f.cells.set! l (some s.heap.size) } := by
        simp only [withTop, allocState, hfr, List.cons.injEq, SFrame.code.injEq] at hg
        exact hg.1.symm
      subst hg'
      have hal : a < s.heap.size := lt_of_getElem? hva
      refine ⟨kl, t, a, hkl, ?_, ?_⟩
      · simp only [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_ne hlk']
        exact hca
      · simp only [withTop, allocState, hfr]
        rw [Array.getElem?_push_lt hal, ← Array.getElem?_eq_getElem]; exact hva
    · exfalso
      have hub : StateT.run (ExceptT.run (execStmt env bd (.Live l)))
          (withTop s { f with stmt := f.stmt + 1 }) =
          (.error (.ub s!"no local _{l}"), allocState (withTop s { f with stmt := f.stmt + 1 }) .moved) := by
        show StateT.run (ExceptT.run (alloc .moved >>= fun a => setCell l (some a))) _ = _
        simp only [run_bind, run_alloc]
        unfold setCell
        simp only [run_bind, run_top _ _ (topIs_alloc _ _ _ ht1), hl, ↓reduceIte]
        rfl
      rw [hub] at hsafe
      exact hsafe
  · exact safe_mono _ _ _ _ hsafe fun _ s' _ g xs _ hgb hgs hl => absurd ((hiff g hgb hgs).mp hl) hLP

theorem frames_withTop {Y : State} {g0 g : Frame} {fs : List SFrame}
    (h : Y.frames = .code g0 :: fs) : (withTop Y g).frames = .code g :: fs := by
  simp [withTop, h]

theorem frames_dropState (h : Array (Option Val)) (t : State) (a : Addr) :
    (dropState h t a).frames = t.frames := by
  rw [dropState_eq]

/-- A statement of the resume region (`Live` or `Dead` of a local that is not the
continuation local) keeps `KontCell` (MM-d1). -/
theorem region_stmt_kont (env : Env) {tys : Tys} {bd : Body} {P : Unit → State → Prop}
    (s : State) (f : Frame) (ws : List SFrame) (blk : Block) (k : Nat) {c i : Cells}
    (hfr : s.frames = .code f :: ws) (hb : env.prog.bodies[f.body]? = some bd)
    (hblk : bd.blocks[f.block]? = some blk) (hk : f.stmt < blk.stmts.size)
    (hinv : FrameInv tys bd s f c i) (hRS : RegionStmt tys bd blk.stmts[f.stmt].kind)
    (hkc : KontCell bd s f k) (hsafe : Safe (step env) s P) :
    Safe (step env) s fun _ s' => ∀ g xs, s'.frames = .code g :: xs → g.body = f.body ∧
      (g.block = f.block ∨ g.block ∈ blk.term.kind.succs) ∧ KontCell bd s' g k := by
  obtain ⟨kl, t, a, hkl, hca, hva⟩ := hkc
  have hal : a < s.heap.size := lt_of_getElem? hva
  have ht1 : TopIs (withTop s { f with stmt := f.stmt + 1 }) { f with stmt := f.stmt + 1 } :=
    topIs_withTop s f _ ⟨ws, hfr⟩
  have h1 := inv_move (s' := withTop s { f with stmt := f.stmt + 1 }) hinv ht1 rfl rfl rfl
    (heap_withTop _ _) (kept_withTop _ _) (capture_withTop _ _) (tail_withTop' _ _)
  have hcellA : IsCell s a := .inl ⟨.code f, by rw [hfr]; exact List.mem_cons_self .., kl,
    (cellOf_code f kl a).mpr hca⟩
  -- The frame after a statement that changes only the cell of `l`.
  have hpost : ∀ (l : LocalId) (x : Option Addr) (s' : State) (g : Frame) (xs : List SFrame),
      l ≠ kl → s'.frames = .code g :: xs →
      s'.frames = .code { f with stmt := f.stmt + 1, cells := f.cells.set! l x } :: ws →
      s'.heap[a]? = s.heap[a]? → g.body = f.body ∧
        (g.block = f.block ∨ g.block ∈ blk.term.kind.succs) ∧ KontCell bd s' g k := by
    intro l x s' g xs hlk hg hfr' hh
    rw [hfr'] at hg
    have hg' : g = { f with stmt := f.stmt + 1, cells := f.cells.set! l x } := by
      simp only [List.cons.injEq, SFrame.code.injEq] at hg
      exact hg.1.symm
    subst hg'
    refine ⟨rfl, .inl rfl, kl, t, a, hkl, ?_, by rw [hh]; exact hva⟩
    simp only [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_ne hlk]
    exact hca
  unfold Safe at hsafe ⊢
  rw [run_step_code env s f ws bd blk hfr hb hblk] at hsafe ⊢
  simp only [hk, ↓reduceDIte, run_bind, run_setTop s f _ ⟨ws, hfr⟩] at hsafe ⊢
  generalize hst : blk.stmts[f.stmt].kind = st at hRS hsafe ⊢
  cases st with
  | Live l =>
    have hlk : l ≠ kl := hRS kl t hkl
    by_cases hl : l < f.cells.size
    · rw [run_live env bd _ _ l ht1 hl]
      intro g xs hg
      refine hpost l (some (withTop s { f with stmt := f.stmt + 1 }).heap.size) _ g xs hlk hg ?_ ?_
      · exact frames_withTop (g0 := { f with stmt := f.stmt + 1 }) (by simp [withTop, allocState, hfr])
      · simp only [withTop, allocState, hfr]
        rw [Array.getElem?_push_lt hal]
        exact (Array.getElem?_eq_getElem hal).symm
    · exfalso
      have hub : StateT.run (ExceptT.run (execStmt env bd (.Live l)))
          (withTop s { f with stmt := f.stmt + 1 }) =
          (.error (.ub s!"no local _{l}"), allocState (withTop s { f with stmt := f.stmt + 1 }) .moved) := by
        show StateT.run (ExceptT.run (alloc .moved >>= fun a => setCell l (some a))) _ = _
        simp only [run_bind, run_alloc]
        unfold setCell
        simp only [run_bind, run_top _ _ (topIs_alloc _ _ _ ht1), hl, ↓reduceIte]
        rfl
      rw [hub] at hsafe
      exact hsafe
  | Dead l =>
    have hlk : l ≠ kl := hRS.1 kl t hkl
    cases hfor : bd.foreign l with
    | true =>
      have e : StateT.run (ExceptT.run (execStmt env bd (.Dead l)))
          (withTop s { f with stmt := f.stmt + 1 }) = (.ok (), withTop s { f with stmt := f.stmt + 1 }) := by
        simp [execStmt, hfor]; rfl
      rw [e]
      intro g xs hg
      rw [show withTop s { f with stmt := f.stmt + 1 } = { s with frames := .code { f with stmt := f.stmt + 1 } :: ws }
        by simp [withTop, hfr]] at hg ⊢
      simp only [List.cons.injEq, SFrame.code.injEq] at hg
      rw [← hg.1]
      exact ⟨rfl, .inl rfl, kl, t, a, hkl, hca, hva⟩
    | false =>
      cases hcl : f.cells[l]? with
      | some x =>
        cases x with
        | some al =>
          have hpl : PlainLocal { f with stmt := f.stmt + 1 } l al :=
            let h := plain_of_inv hinv hcl; ⟨h.copyEnv, h.view, h.cell⟩
          have hne : al ≠ a := fun e => hlk (hinv.distinct l kl a (e ▸ hcl) hca)
          have hcellL : IsCell s al := .inl ⟨.code f, by rw [hfr]; exact List.mem_cons_self .., l,
            (cellOf_code f l al).mpr hcl⟩
          have hnb : a ∉ bufsAt s.heap al := fun hm => (hinv.own.out al a hcellL hm).1 hcellA
          obtain ⟨-, v, hv, -⟩ := hinv.live l al hcl
          cases hkp : s.kept.getD al false with
          | true =>
            rw [run_dead_kept env bd _ _ l al ht1 hpl hfor (by rw [kept_withTop]; exact hkp)]
            intro g xs hg
            exact hpost l none _ g xs hlk hg (frames_withTop (g0 := { f with stmt := f.stmt + 1 }) (by simp [withTop, hfr]))
              (by rw [heap_withTop, heap_withTop])
          | false =>
            by_cases htv : ∃ tk, v = .task tk
            · obtain ⟨tk, rfl⟩ := htv
              rw [run_dead_task env bd _ _ l al tk ht1 hpl hfor (by rw [kept_withTop]; exact hkp)
                (by rw [heap_withTop]; exact hv)]
              intro g xs hg
              refine hpost l none _ g xs hlk hg ?_ ?_
              · refine frames_withTop (fs := ws) (g0 := { f with stmt := f.stmt + 1 }) ?_
                show (dropState _ _ al).frames = _
                rw [frames_dropState]; simp [withTop, hfr]
              · rw [heap_withTop]
                show (dropState _ _ al).heap[a]? = _
                rw [heap_dropState _ _ _ _ hne.symm (by rw [heap_withTop]; exact hnb), heap_withTop]
            · rw [run_dead_drop env bd _ _ l al v ht1 hpl hfor (by rw [kept_withTop]; exact hkp)
                (by rw [heap_withTop]; exact hv) h1.own (fun tk e => htv ⟨tk, e⟩)]
              intro g xs hg
              refine hpost l none _ g xs hlk hg ?_ ?_
              · refine frames_withTop (fs := ws) (g0 := { f with stmt := f.stmt + 1 }) ?_
                rw [frames_dropState]; simp [withTop, hfr]
              · rw [heap_withTop, heap_dropState _ _ _ _ hne.symm (by rw [heap_withTop]; exact hnb),
                  heap_withTop]
        | none =>
          have e : StateT.run (ExceptT.run (execStmt env bd (.Dead l)))
              (withTop s { f with stmt := f.stmt + 1 }) = (.ok (), withTop s { f with stmt := f.stmt + 1 }) := by
            simp only [execStmt, hfor, Bool.false_eq_true, ↓reduceIte]
            unfold endCell
            simp only [run_bind, run_top _ _ ht1, hcl]; rfl
          rw [e]
          intro g xs hg
          rw [show withTop s { f with stmt := f.stmt + 1 } = { s with frames := .code { f with stmt := f.stmt + 1 } :: ws }
            by simp [withTop, hfr]] at hg ⊢
          simp only [List.cons.injEq, SFrame.code.injEq] at hg
          rw [← hg.1]
          exact ⟨rfl, .inl rfl, kl, t, a, hkl, hca, hva⟩
      | none =>
        have e : StateT.run (ExceptT.run (execStmt env bd (.Dead l)))
            (withTop s { f with stmt := f.stmt + 1 }) = (.ok (), withTop s { f with stmt := f.stmt + 1 }) := by
          simp only [execStmt, hfor, Bool.false_eq_true, ↓reduceIte]
          unfold endCell
          simp only [run_bind, run_top _ _ ht1, hcl]; rfl
        rw [e]
        intro g xs hg
        rw [show withTop s { f with stmt := f.stmt + 1 } = { s with frames := .code { f with stmt := f.stmt + 1 } :: ws }
          by simp [withTop, hfr]] at hg ⊢
        simp only [List.cons.injEq, SFrame.code.injEq] at hg
        rw [← hg.1]
        exact ⟨rfl, .inl rfl, kl, t, a, hkl, hca, hva⟩
  | _ => simp [RegionStmt] at hRS

/-- A `Goto` of the resume region keeps `KontCell` (MM-d1): the cells and the heap stay. -/
theorem region_goto_kont (env : Env) {bd : Body} (s : State) (f : Frame) (ws : List SFrame)
    (blk : Block) (b : BlockId) (k : Nat) (hfr : s.frames = .code f :: ws)
    (hb : env.prog.bodies[f.body]? = some bd) (hblk : bd.blocks[f.block]? = some blk)
    (hst : f.stmt = blk.stmts.size) (hkd : blk.term.kind = .Goto b) (hr : NoRegion env f.body)
    (hkc : KontCell bd s f k) :
    Safe (step env) s fun _ s' => ∀ g xs, s'.frames = .code g :: xs → g.body = f.body ∧
      (g.block = f.block ∨ g.block ∈ blk.term.kind.succs) ∧ KontCell bd s' g k := by
  refine (safe_congr _ _ s _ (run_step_code env s f ws bd blk hfr hb hblk)).mpr ?_
  simp only [show ¬ f.stmt < blk.stmts.size by omega, ↓reduceDIte, hkd]
  refine safe_mono _ s _ _ (goto_post env s f b ⟨ws, hfr⟩ hr) ?_
  rintro _ s' ⟨⟨fs', htop⟩, hh, -⟩ g xs hg
  rw [htop] at hg
  simp only [List.cons.injEq, SFrame.code.injEq] at hg
  rw [← hg.1]
  obtain ⟨kl, t, a, h1, h2, h3⟩ := hkc
  exact ⟨rfl, .inr (by simp [TermKind.succs, TermKind.normalSuccs]), kl, t, a, h1, h2,
    by rw [hh]; exact h3⟩

/-- A step of the top frame in its resume region keeps `TopKont` (MM-d1). -/
theorem region_topKont {env : Env} {s : State} {f : Frame} {ws : List SFrame} {bd : Body} {k : Nat}
    {rest : List SFrame} {blk : Block} (hws : ws = .clause k :: rest)
    (hb : env.prog.bodies[f.body]? = some bd) (hblk : bd.blocks[f.block]? = some blk)
    (hK : KontRule env.tys bd) (hF : f.block ∈ afterRegion bd)
    (h : Safe (step env) s fun _ s' => ∀ g xs, s'.frames = .code g :: xs → g.body = f.body ∧
      (g.block = f.block ∨ g.block ∈ blk.term.kind.succs) ∧ KontCell bd s' g k) :
    Safe (step env) s fun _ s' => ∀ g, s'.frames = .code g :: ws → TopKont env s' g ws := by
  refine safe_mono _ s _ _ h fun _ s' hk g hg => ⟨kontTop_clause hws, ?_⟩
  intro k' rest' hws' bd' hbd' _ _
  rw [hws] at hws'
  simp only [List.cons.injEq, SFrame.clause.injEq] at hws'
  obtain ⟨hgb, hgn, hkc⟩ := hk g ws hg
  rw [hgb, hb] at hbd'; cases hbd'
  refine ⟨?_, by rw [← hws'.1]; exact hkc⟩
  rcases hgn with e | e
  · rw [e]; exact hF
  · exact hK.fwd _ blk _ hblk e hF

theorem KontCell.isSome {bd : Body} {s : State} {f : Frame} {k : Nat} (h : KontCell bd s f k) :
    bd.kont.isSome = true := by
  obtain ⟨kl, t, a, hkl, -, -⟩ := h; rw [hkl]; rfl

theorem KontFresh.isSome {bd : Body} {s : State} {f : Frame} (h : KontFresh bd s f) :
    bd.kont.isSome = true := by
  obtain ⟨kl, t, a, hkl, -, -⟩ := h; rw [hkl]; rfl

/-- A fresh clause frame in a program with a `multi` operation is a frame of a body that
never resumes, or its block is `KStrict` (stage MM). -/
theorem fresh_strict {env : Env} {tys : Tys} {B : BodyId → Prop} {bd : Body} {ia : CellAnn}
    {vk : VTy} {f : Frame} {blk : Block}
    (hra : (∃ P, P f.block ∧ PreRes env tys bd ia vk P) ∨ RetAbort env tys B ia bd)
    (hblk : bd.blocks[f.block]? = some blk) (hm : HasMulti env) :
    RetT env bd ∨ KStrict tys bd blk := by
  rcases hra with ⟨P, hp, hpr⟩ | h
  · exact .inr (hpr.2 hm f.block blk hp hblk)
  · exact .inl (h.1.retT hm)

/-- A fresh clause frame in a program with a `multi` operation, at a block that does not
end with a `resume` or a call, is a frame of a body that never resumes (stage MM). -/
theorem fresh_ret {env : Env} {tys : Tys} {B : BodyId → Prop} {bd : Body} {ia : CellAnn}
    {vk : VTy} {f : Frame} {blk : Block}
    (hra : (∃ P, P f.block ∧ PreRes env tys bd ia vk P) ∨ RetAbort env tys B ia bd)
    (hblk : bd.blocks[f.block]? = some blk)
    (hnr : ∀ ko arg dest n u, blk.term.kind ≠ .Resume ko arg dest n u)
    (hnc : ∀ cal args dest caps n u, blk.term.kind ≠ .Call cal args dest caps n u) :
    HasMulti env → RetT env bd := by
  intro hm
  rcases fresh_strict hra hblk hm with h | ⟨-, ⟨ko, arg, dest, n, u, e⟩ | ⟨cal, args, dest, caps, n, u, e, -, -⟩⟩
  · exact h
  · exact absurd e (hnr ko arg dest n u)
  · exact absurd e (hnc cal args dest caps n u)

/-- A statement of a fresh clause frame in a program with a `multi` operation keeps the
fact that its body never resumes or the cell of its continuation local holds `k`
(stage MM). -/
theorem fresh_strict_kont (env : Env) {tys : Tys} {bd : Body} {P : Unit → State → Prop}
    (s : State) (f : Frame) (ws : List SFrame) (blk : Block) (k : Nat) {c i : Cells}
    (hfr : s.frames = .code f :: ws) (hb : env.prog.bodies[f.body]? = some bd)
    (hblk : bd.blocks[f.block]? = some blk) (hk : f.stmt < blk.stmts.size)
    (hinv : FrameInv tys bd s f c i)
    (hS : HasMulti env → RetT env bd ∨ KStrict tys bd blk)
    (hmr : HasMulti env → RetT env bd ∨ KontCell bd s f k) (hsafe : Safe (step env) s P) :
    Safe (step env) s fun _ s' => ∀ g xs, s'.frames = .code g :: xs →
      HasMulti env → RetT env bd ∨ KontCell bd s' g k := by
  by_cases hm : HasMulti env
  · rcases hmr hm with h | hkc
    · exact safe_mono _ _ _ _ hsafe fun _ _ _ _ _ _ _ => .inl h
    rcases hS hm with h | hst
    · exact safe_mono _ _ _ _ hsafe fun _ _ _ _ _ _ _ => .inl h
    exact safe_mono _ _ _ _ (region_stmt_kont env s f ws blk k hfr hb hblk hk hinv (hst.1 f.stmt hk)
      hkc hsafe) fun _ _ h g xs hg _ => .inr (h g xs hg).2.2
  · exact safe_mono _ _ _ _ hsafe fun _ _ _ _ _ _ h => absurd h hm

/-- A statement of a clause frame in the pre-region of a `NestBody` body keeps the
continuation cell of the frame (stage N). -/
theorem fresh_nest_kont (env : Env) {tys : Tys} {bd : Body} {P : Unit → State → Prop}
    (s : State) (f : Frame) (ws : List SFrame) (blk : Block) (k : Nat) {c i : Cells}
    (X : Prop) (hfr : s.frames = .code f :: ws) (hb : env.prog.bodies[f.body]? = some bd)
    (hblk : bd.blocks[f.block]? = some blk) (hk : f.stmt < blk.stmts.size)
    (hinv : FrameInv tys bd s f c i)
    (hN : X → KontCell bd s f k ∧ NestBody env tys bd ∧ f.block ∈ preRegion bd)
    (hsafe : Safe (step env) s P) :
    Safe (step env) s fun _ s' => ∀ g xs, s'.frames = .code g :: xs → X →
      KontCell bd s' g k := by
  by_cases hx : X
  · obtain ⟨hkc, hnb, hpr⟩ := hN hx
    exact safe_mono _ _ _ _ (region_stmt_kont env s f ws blk k hfr hb hblk hk hinv
      ((hnb.2.2.2 f.block blk hpr hblk).1 f.stmt hk) hkc hsafe)
      fun _ _ h g xs hg _ => (h g xs hg).2.2
  · exact safe_mono _ _ _ _ hsafe fun _ _ _ _ _ _ h => absurd h hx

/-- A statement of the clause frame while its continuation is fresh keeps `FreshInv`
(M9 step B.2). The step changes only the cells of the frame and their buffers, so the
frames below and the parked frames keep their invariants. -/
theorem stack_fresh_stmt (env : Env) (tys : Tys) (B : BodyId → Prop)
    (ann : BodyId → CellAnn × CellAnn) (hP : ProgFrag env tys B ann) (s : State)
    (hs : FreshInv env tys B ann s) (hO : Others s)
    (hk0 : ∀ f ws, s.frames = .code f :: ws → ∀ bd blk, env.prog.bodies[f.body]? = some bd →
      bd.blocks[f.block]? = some blk → f.stmt < blk.stmts.size) :
    Safe (step env) s fun _ s' => (FreshInv env tys B ann s' ∧ Calm s s') ∧ OthersStep s s' := by
  obtain ⟨f, ws, bd, k, r, f0, Q, i, c, o, g, fs, vk, N, ids, n, hfr, hws, hB, hb, hat, hch, hvw,
    hpm, hid, hfo, hd, hra, hwg, hhe, hcg, hk, hrst, hrm, hrf, hcf, hoth, hpk, hcq, hcl0, hQu, hkc,
    hmr, hW, hnk, hki, hnb, hkow⟩ := hs
  obtain ⟨-, -, ⟨blk, c0, i0, hblk, hc0, hi0, hcl, hle, hinv⟩, -⟩ := id hat
  have hb' := hat.body
  rw [hb] at hb'; cases hb'
  have hlt0' := hk0 f ws hfr bd blk hb hblk
  have hNlt := NestW.lt n hW
  -- The frames below the clause frame and the parked frames.
  have hLlt : ∀ w ∈ SFrame.code f0 :: (Q ++ .handle i c o :: .code g :: fs), ∀ (l : LocalId)
      (a : Addr), w.cellOf l = some a → a < s.heap.size := by
    intro w hw l a ha
    rcases List.mem_cons.mp hw with rfl | hw
    · obtain ⟨-, -, _, _, _, -, hinv0⟩ := parkedT_inv hpk
      exact addr_lt hinv0 ((cellOf_code _ l a).mp ha)
    · exact hcq.lt w hw l a ha
  have hWL : ∀ w ∈ ws ++ contFrames s,
      w = .clause k ∨ w ∈ N ∨ w ∈ SFrame.code f0 :: (Q ++ .handle i c o :: .code g :: fs) := by
    intro w hw
    rw [hws, hcf, hrf] at hw
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw ⊢
    rcases hw with (h | h | h) | h | (h | h | h)
    · exact .inl h
    · exact .inr (.inr (.inr (.inr (.inr (.inl h)))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr h)))))
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr (.inl h)))
    · exact .inr (.inr (.inr (.inr (.inl h))))
  have hLW : ∀ w ∈ SFrame.code f0 :: (Q ++ .handle i c o :: .code g :: fs), w ∈ ws ++ contFrames s :=
    fun w hw => by
      rcases List.mem_append.mp (fresh_mem (f0 := f0) (Q := Q) (i := i) (c := c) (o := o) hws hrf
        w hw) with h | h
      · exact List.mem_append_left _ h
      · rw [hcf]; exact List.mem_append_right _ (List.mem_append_right _ h)
  have hWlt : ∀ w ∈ ws ++ contFrames s, ∀ (l : LocalId) (a : Addr), w.cellOf l = some a →
      a < s.heap.size := by
    intro w hw l a ha
    rcases hWL w hw with rfl | hw' | hw'
    · simp [SFrame.cellOf] at ha
    · exact hNlt w hw' l a ha
    · exact hLlt w hw' l a ha
  have hcell : ∀ w ∈ ws ++ contFrames s, ∀ (l : LocalId) (a : Addr), w.cellOf l = some a →
      IsCell s a := by
    intro w hw l a ha
    rcases List.mem_append.mp hw with hw | hw
    · exact .inl ⟨w, by rw [hfr]; exact List.mem_cons_of_mem _ hw, l, ha⟩
    · exact .inr ⟨w, park_of_cont hw, l, ha⟩
  have hdis : ∀ w ∈ ws ++ contFrames s, Disj (.code f) w := fun w hw =>
    (List.pairwise_cons.mp hd).1 w ((fresh_rest_mem hws w).mp hw)
  have hlt0 : ∀ a, IsCell s a → a < s.heap.size := by
    rintro a (⟨w, hw, x, hx⟩ | ⟨w, hw, x, hx⟩)
    · rw [hfr] at hw
      rcases List.mem_cons.mp hw with rfl | hw'
      · exact addr_lt hinv ((cellOf_code f x a).mp hx)
      · exact hWlt w (List.mem_append_left _ hw') x a hx
    · rcases List.mem_append.mp hw with hw | hw
      · exact hWlt w (List.mem_append_right _ hw) x a hx
      · exact (hO w hw x a hx).1
  have hstep := stmt_at (O := fun b => ∃ a : Addr, IsCellS s a ∧ b ∈ bufsAt s.heap a) env tys bd
    _ _ s f (frag_unique hP f.body bd hB hb).1 hat hvw.vals
    ⟨fun l caps hl j hj k b ps hek hrf hb' => by
      rw [hfr]; exact hvw.refs l caps hl j hj k b ps hek hrf hb',
      fun b hb x hx => ForkHeld.ne_run hO (by rw [hfr]; exact List.mem_append_left _ (List.mem_cons_self ..))
        ((cellOf_code f x b).mpr hx) hb rfl⟩
    (fun l a h _ hb => ⟨a, (.inl ⟨_, by rw [hfr]; exact List.mem_cons_self .., l,
      (cellOf_code f l a).mpr h⟩), hb⟩)
    (hP.clo f.body bd hB hb f.block) hlt0 (fun blk' h' => by
      rw [hblk] at h'; cases h'; exact hlt0')
  have hkst := fresh_live_kont env s f ws bd blk k hfr hb hblk hlt0' hkc hstep
  have hkm := fresh_strict_kont env s f ws blk k hfr hb hblk hlt0' hinv
    (fun hm => fresh_strict hra hblk hm) hmr hstep
  have hkn := fresh_nest_kont env s f ws blk k (N ≠ []) hfr hb hblk hlt0' hinv
    (fun h => ⟨(hnb h).1, (hnb h).2.1, (hnb h).2.2.1⟩) hstep
  refine safe_mono _ s _ _ (safe_and _ _ _ _ (safe_and _ _ _ _ (safe_and _ _ _ _ hstep hkst) hkm)
    hkn) ?_
  rintro _ s' ⟨⟨⟨⟨⟨g', hat', hnew, hgb, hgc, hgv, hgbl, hgst⟩, hft⟩, hkS⟩, hkM⟩, hkN⟩
  have _hcm : Calm s s' := hft.2.2.2.1
  have hcs : ContsSame s s' := _hcm.conts
  have hcfe : contFrames s' = contFrames s := hcs.frames
  obtain ⟨-, -, ⟨blk1, c1, i1, hblk1, hc1, hi1, hcl1, hle1, hinv1⟩, -⟩ := id hat'
  obtain ⟨xs, hxs⟩ := hinv1.top
  have htl := hft.2.2.1
  rw [hxs, hfr] at htl
  simp only [List.tail_cons] at htl
  subst htl
  have hks : s'.kept.size ≤ s'.heap.size := hinv1.ksz
  have hown' := hinv1.own
  have hnotO : ∀ a, IsCell s a → ¬ ∃ a' : Addr, IsCellS s a' ∧ a ∈ bufsAt s.heap a' := by
    rintro a hca ⟨a', ha', hm⟩
    exact (hinv.own.out a' a ha'.isCell hm).1 hca
  have hOS : OthersStep s s' :=
    ⟨othersKept_of_foot hfr hO hnotO hft (fun _ _ _ => ⟨rfl, rfl⟩) rfl hinv.own
        (notTaskBuf_of_own hinv.own hO) (fun _ _ _ => rfl),
      cellsFrom_top hfr hxs hnew hcfe, bgKeep_of_footP hinv.own hfr
        (fun b ⟨a, ha, hm⟩ => hinv.own.capB a b ha.isCell hm) hft.p, markFrom_top hfr hxs hcfe _hcm.expired⟩
  suffices h0 : FreshInv env tys B ann s' from ⟨⟨h0, _hcm⟩, hOS⟩
  -- A cell of a frame below or of a parked frame keeps its value or its shape.
  have hbelow : ∀ w ∈ xs ++ contFrames s, ∀ (l : LocalId) (a : Addr), w.cellOf l = some a →
      Keeps s s' a ∧ s'.kept.getD a false = s.kept.getD a false := by
    intro w hw l a ha
    refine (fun h => ⟨h.1, h.2.1⟩) (hft.2.1 a (hWlt w hw l a ha) ?_
      (hnotO a (hcell w hw l a ha)))
    intro l' hnl hl'
    exact hdis w hw l' l a (ownCell_code hnl hl') ha
  have hcap := foot_capture hinv.own hfr
    (fun b ⟨a, ha, hm⟩ => hinv.own.capB a b ha.isCell hm) hft
  have hlk : ∀ w ∈ xs ++ contFrames s, ∀ (l : LocalId) (a : Addr), w.cellOf l = some a →
      LinKeepAt s s' a := fun w hw l a ha =>
    linKeep_below hfr hft.2.2.2.2 rfl hw ha (hWlt w hw l a ha)
      (fun l' hnl hl' => hdis w hw l' l a (ownCell_code hnl hl') ha)
      (hnotO a (hcell w hw l a ha))
  have hsubW : ∀ w ∈ xs ++ contFrames s, w ∈ s'.frames ∨ w ∈ contFrames s' := by
    intro w hw
    rcases List.mem_append.mp hw with hw | hw
    · exact .inl (by rw [hxs]; exact List.mem_cons_of_mem _ hw)
    · exact .inr (by rw [hcfe]; exact hw)
  obtain ⟨hwg', hcg', ⟨r', hk', hrst', hrm', hrf'⟩, hoth', hpk', hcq'⟩ :=
    fresh_below (hob := othersHoldB_of_view hinv.own hOS.1 _hcm.1)
      hwg hcg hk hrst hoth hpk hcq (fun w hw => hbelow w (hLW w hw)) hcap hks hown'
      (fun w hw => hsubW w (hLW w hw)) (fun w hw => hlk w (hLW w hw)) hcs _hcm.nextId _hcm.scopesLe
      (.inl _hcm.rootOf)
  have hNs : ∀ w ∈ N ++ r.frames ++ SFrame.code g :: fs, w ∈ xs ++ contFrames s := by
    intro w hw
    rcases List.mem_append.mp hw with hw | hw
    · rw [hcf]; exact List.mem_append_right _ hw
    · rw [hws]; exact List.mem_append_left _ (List.mem_cons_of_mem _ hw)
  have hW' := NestW.keep (hob := othersHoldB_of_view hinv.own hOS.1 _hcm.1)
    n hW (fun w hw => hbelow w (hNs w hw)) hcap hks hown'
    (fun w hw => hsubW w (hNs w hw)) (fun w hw => hlk w (hNs w hw)) hcs.grow _hcm.nextId
    _hcm.scopesLe (.inl _hcm.rootOf) _hcm.simsLe
  refine ⟨g', xs, bd, k, r', f0, Q, i, c, o, g, fs, vk, N, ids, n, hxs, hws, hgb ▸ hB, hgb ▸ hb,
    hgb ▸ hat', hgc ▸ hch,
    views_keep hvw hgv.1 hnew.raw (fun w hw y a hy => (hbelow w (List.mem_append_left _ hw) y a hy).1)
      hcap (fun _ => othersHoldB_of_view hinv.own hOS.1 _hcm.1), ?_, fun p hp => Nat.lt_of_lt_of_le (hid p (hgv.2.2.1 ▸ hp)) _hcm.nextId,
    hgv.2.1.trans hfo, ?_, hra.imp (fun ⟨P, hp, hpr⟩ => ⟨P, by rw [hgbl]; exact hp, by rw [hgb]; exact hpr⟩) (by rw [hgb]; exact id), hgb ▸ hwg', hgv.2.2.1.trans hhe, hcg', hk', hrst',
    (by rw [hrm', hrf']; first | exact hrm | (rw [hgb]; exact hrm) | (rw [← hgb]; exact hrm)), hrf'.trans hrf, hcfe.trans (hcf.trans (by rw [hrf'])), hoth', (by rw [hgb]; exact hpk'), hcq',
    hgb ▸ hcl0, hQu, fun hl => hkS g' xs hxs hgbl hgst hl, hkM g' xs hxs, by rw [hrf']; exact hW',
    hnk, hki, fun hne => ⟨hkN g' xs hxs hne, (hnb hne).2.1,
      by rw [hgbl]; exact (hnb hne).2.2.1, (hnb hne).2.2.2⟩, hcs.owner hk hk' hkow.1,
      hkow.2.keep hcs⟩
  · -- `PreMove`: the frame stays at the entry block, before the terminator.
    rcases entry_lite hP hB hb hblk hle (fun h => absurd h (Nat.ne_of_lt hlt0')) with h | h
    · exact .inl (by rw [hgbl]; exact h)
    · exact .inr (entryLoose_noVec h)
  · rw [hcfe]
    refine List.pairwise_cons.mpr ⟨?_, (List.pairwise_cons.mp hd).2⟩
    intro w hw l₁ l₂ a h₁ h₂
    have hw := (fresh_rest_mem hws w).mpr hw
    rcases hnew.own h₁ with ⟨l', hl'⟩ | hge
    · exact hdis w hw l' l₂ a hl' h₂
    · exact absurd (hWlt w hw l₂ a h₂) (Nat.not_lt.mpr hge)

/-- A task handle local has no cell in `entryC X` when the entry locals of `X` are entry
locals of `cb` and no entry local of `cb` is a task handle local (M10 part 3). -/
theorem entryC_noTsk {tys : Tys} {cb X : Body}
    (hsub : ∀ l ∈ X.entryLocals, l ∈ cb.entryLocals)
    (hte : ∀ l ∈ cb.entryLocals, l ≠ cb.ret → tskOf tys cb l = false) (l : LocalId)
    (hl : tskOf tys cb l = true) (hne : l ≠ cb.ret) : (entryC X).has l = false := by
  cases h : (entryC X).has l
  · rfl
  · rw [entryC, upClear_has, envClear_has] at h
    simp only [Bool.and_eq_true] at h
    have h1 := h.1.1
    unfold Body.entryCells at h1
    rcases has_foldl_set _ _ _ h1 with hm | hm
    · rw [hte l (hsub l hm) hne] at hl; cases hl
    · simp only [Cells.has, Array.getD_eq_getD_getElem?, Array.getElem?_replicate] at hm
      split at hm <;> simp at hm

/-- `entryC_noTsk` after a `live` of a local that is not a task handle local. -/
theorem entryCRun_noTsk {tys : Tys} {cb X : Body} {L : LocalId}
    (hsub : ∀ l ∈ X.entryLocals, l ∈ cb.entryLocals)
    (hte : ∀ l ∈ cb.entryLocals, l ≠ cb.ret → tskOf tys cb l = false) (hL : tskOf tys cb L = false)
    (l : LocalId) (hl : tskOf tys cb l = true) (hne : l ≠ cb.ret) :
    ((entryC X).run [.live L]).has l = false := by
  simp only [Cells.run, List.foldl, Cells.has_step]
  by_cases h : L = l ∧ l < (entryC X).size
  · rw [← h.1, hL] at hl; cases hl
  · simp only [h, ite_false]
    exact entryC_noTsk hsub hte l hl hne

theorem entryLocals_noCaps (cb : Body) : ∀ l ∈ (noCaps cb).entryLocals, l ∈ cb.entryLocals := by
  intro l hl
  simp [Body.entryLocals, noCaps] at hl ⊢
  rcases hl with h | h | h | h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inr (.inl h)))
  · exact .inr (.inr (.inr (.inr h)))

theorem entryLocals_noPars (cb : Body) : ∀ l ∈ (noPars cb).entryLocals, l ∈ cb.entryLocals := by
  intro l hl
  simp [Body.entryLocals, noPars] at hl ⊢
  rcases hl with h | h | h | h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr (.inl h)))
  · exact .inr (.inr (.inr (.inr h)))

theorem entryLocals_noKont (cb : Body) : ∀ l ∈ (noKont cb).entryLocals, l ∈ cb.entryLocals := by
  intro l hl
  simp [Body.entryLocals, noKont] at hl ⊢
  rcases hl with h | h | h | h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr (.inr h)))

/-- The state of a frame of the fragment at the entry of its body. -/
theorem at_entry (env : Env) (tys : Tys) (cb : Body) (ca ia : CellAnn) (s : State)
    (g : Frame) (hb : env.prog.bodies[g.body]? = some cb) (hr : NoRegion env g.body)
    (htys : env.tys = tys) (hfrag : Frag tys cb ca ia) (hblk : g.block = cb.entry) (hst : g.stmt = 0)
    (hcl : ∀ blk, cb.blocks[cb.entry]? = some blk → blk.cleanup = false)
    (hce : ∀ t, ca[cb.entry]? = some (some t) → ∀ l, t.has l = true → isEnvL cb l = false)
    (hie : ∀ t, ia[cb.entry]? = some (some t) → ∀ l, t.has l = true → isEnvL cb l = false)
    (hnu : ∀ l, upvarL cb l = false)
    (hinv : FrameInv tys cb s g (entryC cb) (entryI cb)) :
    At env tys cb ca ia s g := by
  obtain ⟨t, ht, hsub⟩ := hfrag.cells.2.1
  obtain ⟨t', ht', hsub'⟩ := hfrag.init.2.1
  have hlt : cb.entry < cb.blocks.size := hfrag.cells.1 ▸ lt_of_getElem? ht
  refine ⟨hb, hr, ⟨cb.blocks[cb.entry], t, t', ?_, ?_, ?_, hcl _ (Array.getElem?_eq_getElem hlt),
    ?_, ?_⟩, htys, noGuard_start hst⟩
  · rw [hblk]; exact Array.getElem?_eq_getElem hlt
  · rw [hblk]; exact ht
  · rw [hblk]; exact ht'
  · rw [hst]; exact Nat.zero_le _
  · rw [hst]
    simp only [stmtsOps, stmtsInit, List.take_zero, List.flatMap_nil]
    exact inv_sub hinv (sub_upClear (sub_envClear hsub (hce t ht)) fun l _ => hnu l)
      (sub_upClear (sub_envClear hsub' (hie t' ht')) fun l _ => hnu l)
      (hfrag.closed cb.entry t' ht') (fun l hk hc => by
        by_cases hne : l = cb.ret
        · subst hne; exact hfrag.tretE hk t ht
        · rw [entryC_noTsk (fun _ h => h) hfrag.tentry l hk hne] at hc; cases hc)

/-- The frame of a call at the entry of body `cb` has good views when the capture
cells `caps` hold values of the kinds of the environment fields of `cb`, and they are
cells of the frames below and not cells of the new frame. -/
theorem views_entry {tys : Tys} {cb : Body} {s : State} {b : BodyId} {h : HEnv}
    {P : Array (Option Addr) × State} {caps : Array Addr} {fs : List SFrame}
    (hsz : caps.size = envSizeB tys cb)
    (hval : ∀ (j : Nat) (hj : j < caps.size), ∃ e : EnvF,
      envFieldB tys cb j = some e ∧ FieldVal s caps[j] e)
    (hcell : ∀ a ∈ caps.toList, (∀ x : LocalId, (entryFrame b cb h P caps).cells[x]? ≠
      some (some a)) ∧ ((∃ w ∈ fs, ∃ y : LocalId, w.cellOf y = some a) ∨
        s.capture.getD a false = true))
    (hrefs : ∀ (j : Nat) (hj : j < caps.size) (k : EnvF) (a : Addr) (ps : List Nat),
      envFieldB tys cb j = some k → k.isRef = true →
      s.heap[caps[j]]? = some (some (.ref ⟨a, ps⟩)) →
      (∀ x : LocalId, (entryFrame b cb h P caps).cells[x]? ≠ some (some a)) ∧
        ∃ w ∈ fs, ∃ y : LocalId, w.cellOf y = some a) :
    ViewsOk tys cb s (entryFrame b cb h P caps) fs := by
  refine ⟨⟨fun l hl => envViews_has cb caps l hl, fun l c hl => envViews_keys cb caps l c hl,
    fun l c hl => ?_⟩, fun l c hl a ha => ?_,
    fun l c hl j hj k a ps hek hrf ha => ?_⟩
  · have e := envViews_caps cb caps l c hl
    subst e
    exact ⟨hsz, hval⟩
  · have e := envViews_caps cb caps l c hl
    subst e
    exact .inr (hcell _ (by simp))
  · have e := envViews_caps cb caps l c hl
    subst e
    exact hrefs j hj k a ps hek hrf ha

/-- A call of the fragment keeps the stack invariant: the callee frame is on top at
its entry, and the caller waits. -/
theorem stack_call (env : Env) (tys : Tys) (B : BodyId → Prop)
    (ann : BodyId → CellAnn × CellAnn) (hP : ProgFrag env tys B ann) (s : State) (f : Frame)
    (ws : List SFrame) (bd : Body) (hfr : s.frames = .code f :: ws) (hB : B f.body)
    (hb : env.prog.bodies[f.body]? = some bd) (hat : At env tys bd (ann f.body).1 (ann f.body).2 s f)
    (hch : f.chain = false) (hc : Chain env tys B ann s f.body f.henv ws)
    (hd : List.Pairwise Disj s.frames) (hvw : ViewsOk tys bd s f ws)
    (hpm : PreMove tys bd s f) (hid : ∀ p ∈ f.henv, p.2 < s.nextId) (hfo : f.owned = []) (htk : TopKont env s f ws)
    (blk : Block)
    (hblk : bd.blocks[f.block]? = some blk) (hend : f.stmt = blk.stmts.size)
    (fn : FnId) (ty : Array TyId) (args : Array Operand) (dest : Place) (caps : CapArgs)
    (n : Option BlockId) (u : Option BlockId)
    (hk : blk.term.kind = .Call (.Fn fn ty) args dest caps n u)
    (hnc : contFrames s = []) (hO : Others s)
    (hns : ∀ i0, (ann f.body).2[f.block]? = some (some i0) →
      ¬ SleepCall env tys bd (i0.run (stmtsInit blk blk.stmts.size)) fn args dest n)
    (hnt : ∀ i0, (ann f.body).2[f.block]? = some (some i0) →
      ¬ TimeoutCall env tys B bd (i0.run (stmtsInit blk blk.stmts.size)) fn args dest n)
    (hnsm : ∀ i0, (ann f.body).2[f.block]? = some (some i0) →
      ¬ SimCall env tys B bd (i0.run (stmtsInit blk blk.stmts.size)) fn args dest n)
    (hnav : ¬ AdvanceCall env fn args dest n) :
    Safe (step env) s fun _ s' => ((StackInv0 env tys B ann s' ∧ CalmP s s') ∧ OthersStep s s') ∧
      FlowPM env tys s s' := by
  have htys := hat.tyEq
  have hat1 := hat
  obtain ⟨-, -, ⟨blk', c0, i0, hblk', hc0, hi0, hcl, -, hinv⟩, -⟩ := hat
  rw [hblk] at hblk'; cases hblk'
  have hlt0 : ∀ a, IsCell s a → a < s.heap.size := by
    rintro a (⟨w, hw, x, hx⟩ | ⟨w, hw, x, hx⟩)
    · rw [hfr] at hw
      rcases List.mem_cons.mp hw with rfl | hw'
      · exact addr_lt hinv ((cellOf_code f x a).mp hx)
      · exact chain_lt _ f.body hc w hw' x a hx
    · exact lt_park hnc hO hw hx
  have hlite : (∃ d, env.prog.fns[fn]? = some d ∧ d.body = none) →
      f.block ≠ bd.entry ∨ ∀ (j : Nat) (e : VTy), envFieldB tys bd j ≠ some (.vec e) :=
    fun ⟨d0, hd0, hb0⟩ => entry_lite hP hB hb hblk (by omega)
      fun _ fn' ty' args' dest' caps' n' u' d' cb' hk' hd'' hdb'' => by
        rw [hk] at hk'; cases hk'; rw [hd0] at hd''; cases hd''; rw [hb0] at hdb''; cases hdb''
  obtain ⟨d, cb_id, cb, nn, rfl, hproj, hd', hdb, hBc, he, hty, hro, hz⟩ |
      (⟨d, nn, e, rfl, hproj, hargs, hd', hdb, hi, hx, hnm, he⟩ |
      ⟨d, nn, rfl, hproj, hd', hdb, hi, hx, hnm, hok⟩ | ⟨d, nn, rfl, hproj, hd', hdb, hi, hx, hnm, hok⟩ |
      hsl | ⟨d, nn, rfl, hproj, hd', hdb, hi, hx, hnm, hok⟩ |
      ⟨d, nn, rfl, hproj, hd', hdb, hi, hx, hnm, hok⟩ |
      ⟨d, nn, rfl, hproj, hd', hdb, hi, hx, hnm, hok⟩ |
      ⟨d, nn, rfl, hproj, hd', hdb, hi, hx, hnm, hok⟩) | htc :=
    hP.call f.body bd hB hb f.block blk c0 i0 hblk hc0 hi0 fn ty args dest caps n u hk
  rotate_right
  · exact htc.elim (fun h => absurd h (hnt i0 hi0)) fun h =>
      h.elim (fun h => absurd h (hnsm i0 hi0)) fun h => absurd h.1 hnav
  rotate_left
  · -- A call of `Vec.new`: one step of the frame.
    obtain ⟨l, pj⟩ := dest
    simp only at hproj
    subst hproj hargs
    have hfrag := (frag_unique hP f.body bd hB hb).1
    have hlt' : f.block < bd.blocks.size := lt_of_getElem? hblk
    have hbe : bd.blocks[f.block] = blk := by
      rw [Array.getElem?_eq_getElem hlt'] at hblk; exact Option.some.inj hblk
    have hug : UsesOnly blk.term.kind.useOps := by
      rw [hk]
      exact usesOnly_append (usesOnly_append (fun _ h => by cases h) (usesOnly_flatMap _))
        (usesOnly_place _)
    obtain ⟨-, hops, -, -⟩ := (hbe ▸ hfrag.cells.2.2 f.block hlt') c0 hc0
    rw [blockOpsE, opsOk_append, run_envOps, ← stmtsOps_all] at hops
    have hcl' : (c0.run (stmtsOps bd blk blk.stmts.size)).has l = true := by
      simp only [Bool.and_eq_true] at hops
      refine opsOk_uses bd _ _ (fun op ho => hug op (List.mem_filter.mp ho).1) hops.2 l
        (mem_envOps ?_ (hfrag.dests _ _ hblk _ _ _ _ _ _ hk))
      rw [hk]; simp [TermKind.useOps, Place.useOps]
    rw [hend] at hinv
    obtain ⟨b, hbc⟩ := hinv.cell l hcl'
    exact stack_frame env tys B ann s f ws bd hfr hB hb hat1 hch hc hd hvw (hlite ⟨d, hd', hdb⟩) hid hfo hO
      (frag_unique hP f.body bd hB hb).1.entry htk.1
      (.inl (notRegion_of_term htk hb hblk (by rw [hk]; simp [RegionTerm])))
      (fun h => absurd (h blk hblk) (by omega))
      (new_step env tys bd _ _ s f hfrag hat1 blk hblk hend fn ty l caps nn u hk d hd' hdb hi hx
        hnm e he hch hlt0 b hbc (hfrag.udests _ _ hblk _ (by rw [hk]; rfl)) fun l a h x hx =>
          ⟨a, (.inl ⟨_, by rw [hfr]; exact List.mem_cons_self .., l, (cellOf_code f l a).mpr h⟩), hx⟩)
  · -- A call of `Vec.push`: one step of the frame.
    obtain ⟨l, pj⟩ := dest
    simp only at hproj
    subst hproj
    have hfrag := (frag_unique hP f.body bd hB hb).1
    exact stack_frame env tys B ann s f ws bd hfr hB hb hat1 hch hc hd hvw (hlite ⟨d, hd', hdb⟩) hid hfo hO
      (frag_unique hP f.body bd hB hb).1.entry htk.1
      (.inl (notRegion_of_term htk hb hblk (by rw [hk]; simp [RegionTerm])))
      (fun h => absurd (h blk hblk) (by omega))
      (push_step env tys bd _ _ s f hfrag hat1 blk hblk hend fn ty args l caps nn u hk d hd' hdb hi
        hx hnm hch (fun i1 hi1 => by rw [hi0] at hi1; cases hi1; exact hok)
        fun a h x hx => ⟨a, h, hx⟩)
  · -- A call of `Vec.len`: one step of the frame.
    obtain ⟨l, pj⟩ := dest
    simp only at hproj
    subst hproj
    have hfrag := (frag_unique hP f.body bd hB hb).1
    exact stack_frame env tys B ann s f ws bd hfr hB hb hat1 hch hc hd hvw (hlite ⟨d, hd', hdb⟩) hid hfo hO
      (frag_unique hP f.body bd hB hb).1.entry htk.1
      (.inl (notRegion_of_term htk hb hblk (by rw [hk]; simp [RegionTerm])))
      (fun h => absurd (h blk hblk) (by omega))
      (len_step env tys bd _ _ s f hfrag hat1 blk hblk hend fn ty args l caps nn u hk d hd' hdb hi
        hx hnm hch fun i1 hi1 => by rw [hi0] at hi1; cases hi1; exact hok)
  · exact absurd hsl (hns i0 hi0)
  · -- A call of `Vec.clear`: one step of the frame (stage E3).
    obtain ⟨l, pj⟩ := dest
    simp only at hproj
    subst hproj
    have hfrag := (frag_unique hP f.body bd hB hb).1
    exact stack_frame env tys B ann s f ws bd hfr hB hb hat1 hch hc hd hvw (hlite ⟨d, hd', hdb⟩) hid hfo hO
      (frag_unique hP f.body bd hB hb).1.entry htk.1
      (.inl (notRegion_of_term htk hb hblk (by rw [hk]; simp [RegionTerm])))
      (fun h => absurd (h blk hblk) (by omega))
      (clear_step env tys bd _ _ s f hfrag hat1 blk hblk hend fn ty args l caps nn u hk d hd' hdb hi
        hx hnm hch (fun i1 hi1 => by rw [hi0] at hi1; cases hi1; exact hok)
        fun a h x hx => ⟨a, h, hx⟩)
  · -- A call of `Vec.par_any`: one step of the frame (stage PA).
    obtain ⟨l, pj⟩ := dest
    simp only at hproj
    subst hproj
    have hfrag := (frag_unique hP f.body bd hB hb).1
    exact stack_frame env tys B ann s f ws bd hfr hB hb hat1 hch hc hd hvw (hlite ⟨d, hd', hdb⟩) hid hfo hO
      (frag_unique hP f.body bd hB hb).1.entry htk.1
      (.inl (notRegion_of_term htk hb hblk (by rw [hk]; simp [RegionTerm])))
      (fun h => absurd (h blk hblk) (by omega))
      (any_step env tys bd _ _ s f hfrag hat1 blk hblk hend fn ty args l caps nn u hk d hd' hdb hi
        hx hnm hch (fun i1 hi1 => by rw [hi0] at hi1; cases hi1; exact hok)
        fun a h x hx => ⟨a, h, hx⟩)
  · -- A call of `Slice.par_item`: one step of the frame (stage C2).
    obtain ⟨l, pj⟩ := dest
    simp only at hproj
    subst hproj
    have hfrag := (frag_unique hP f.body bd hB hb).1
    exact stack_frame env tys B ann s f ws bd hfr hB hb hat1 hch hc hd hvw (hlite ⟨d, hd', hdb⟩) hid hfo hO
      (frag_unique hP f.body bd hB hb).1.entry htk.1
      (.inl (notRegion_of_term htk hb hblk (by rw [hk]; simp [RegionTerm])))
      (fun h => absurd (h blk hblk) (by omega))
      (item_step env tys bd _ _ s f hfrag hat1 blk hblk hend fn ty args l caps nn u hk d hd' hdb hi
        hx hnm hch (fun i1 hi1 => by rw [hi0] at hi1; cases hi1; exact hok))
  · -- A call of `Vec.append`: one step of the frame (stage AP).
    obtain ⟨l, pj⟩ := dest
    simp only at hproj
    subst hproj
    have hfrag := (frag_unique hP f.body bd hB hb).1
    exact stack_frame env tys B ann s f ws bd hfr hB hb hat1 hch hc hd hvw (hlite ⟨d, hd', hdb⟩) hid hfo hO
      (frag_unique hP f.body bd hB hb).1.entry htk.1
      (.inl (notRegion_of_term htk hb hblk (by rw [hk]; simp [RegionTerm])))
      (fun h => absurd (h blk hblk) (by omega))
      (append_step env tys bd _ _ s f hfrag hat1 blk hblk hend fn ty args l caps nn u hk d hd' hdb hi
        hx hnm hch (fun i1 hi1 => by rw [hi0] at hi1; cases hi1; exact hok)
        fun a h x hx => ⟨a, h, hx⟩)
  obtain ⟨l, pj⟩ := dest
  simp only at hproj
  subst hproj
  have hat0 : At env tys bd (ann f.body).1 (ann f.body).2 s f :=
    ⟨hb, (frag_unique hP f.body bd hB hb).2, ⟨blk, c0, i0, hblk, hc0, hi0, hcl, by omega, hinv⟩,
      htys, (noGuard_term hblk hend).guard _ _⟩
  -- The arguments: of the fragment, or the move of a `Vec` field at the entry (M7 part 5).
  obtain ⟨O0, hO1, hO2, hOT, hrd⟩ : ∃ O0 : Addr → Prop, (∀ a, IsCell s a → ¬ O0 a) ∧
      (∀ a, O0 a → s.capture.getD a false = false) ∧ (∀ b, TaskBuf s b → ¬ O0 b) ∧
      Safe (args.toList.mapM readOperand) s fun vs s1 =>
        FrameInv tys bd s1 f (c0.run (stmtsOps bd blk blk.stmts.size))
          ((i0.run (stmtsInit blk blk.stmts.size)).run (args.toList.flatMap Operand.initOps)) ∧
        Foot f O0 s s1 ∧ (parsOf cb).length = vs.length ∧
        (∀ x ∈ (parsOf cb).zip vs, ArgV tys cb s1 f.henv x.1 x.2) ∧ Loose s1 vs := by
    have hinv' := hinv
    rw [hend] at hinv'
    rcases hty with hty | ⟨hent, x, j, e, rest, l0, ls, hargs, hpars, hxe, hxi, hje, hl0, hty⟩
    · exact ⟨fun _ => False, fun _ _ h => h, fun _ h => h.elim, fun _ _ h => h,
        safe_mono _ s _ _ (mapM_read (O := fun _ => False) _ _ _ _ s [] hinv'
          (hvw.envArg fun _ _ _ _ h => h) hty (loose_nil s))
          fun vs s1 h => ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2.1, by simpa using h.2.2.2.2.2.1⟩⟩
    · obtain ⟨caps', hcaps⟩ := Option.ne_none_iff_exists'.mp (hvw.vals.has x hxe)
      obtain ⟨hcsz, -⟩ := hvw.vals.vals x caps' hcaps
      have hj : j < caps'.size := by rw [hcsz]; exact envFieldB_lt hje
      have hL : VecLoose s e caps'[j] := by
        rcases hpm with h | h
        · exact absurd hent h
        · exact h x caps' hcaps j hj e hje
      obtain ⟨b0, -, hnc, hcp, hnb, -⟩ := id hL
      refine ⟨(· = caps'[j]), fun a ha e => hnc (e ▸ ha), fun a e => e ▸ hcp,
        fun b ⟨w, hw, l, c, hc, hb⟩ e => hnb c (isCell_task hw hc) (e ▸ hb), ?_⟩
      rw [hargs, hpars]
      exact safe_mono _ s _ _ (entryArgs_read hinv' x caps' j e hcaps hj hL hxi rest l0 ls hl0 hty
        (hvw.envArg fun a v hv hfl ha => by
          obtain ⟨b1, hb1, -⟩ := id hL
          rw [ha, hb1] at hv; cases hv; cases hfl))
        fun vs s1 h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩
  refine safe_mono _ s _ _ (call_step (O := O0) env tys bd _ _ s f hat0 blk c0 i0 hblk hc0 hi0 hend fn ty
    args ⟨l, #[]⟩ caps nn u hk d cb_id cb hd' hdb he hrd hlt0) ?_
  rintro _ s' ⟨vs, s1, fs, hfs, hfr1, hinv1, hft, hs', hG, hfr', hsz, hold, hnew⟩
  rw [hfr] at hfs; cases hfs
  have _hcm : Calm s s' := Calm.trans (hs' ▸ calm_callState _ _ _ _ _ _ _ _) hft.2.2.2.1
  have hlt := chain_lt _ f.body hc
  have hs1 : s.heap.size ≤ s1.heap.size := hft.1
  have hks : s'.kept.size ≤ s'.heap.size := hG.ksz
  have hfl : ∀ (l' : LocalId) (a : Addr), f.cells[l']? = some (some a) → a < s1.heap.size :=
    fun l' a ha => addr_lt hinv1 ha
  have hd0 := hfr ▸ hd
  have hdf : ∀ w ∈ ws, Disj (.code f) w := (List.pairwise_cons.mp hd0).1
  -- A cell of a frame below keeps its value or its shape from `s` to `s'`.
  have hbelow : ∀ w ∈ ws, ∀ (l' : LocalId) (a : Addr), w.cellOf l' = some a →
      Keeps s s' a ∧ s'.kept.getD a false = s.kept.getD a false := by
    intro w hw l' a ha
    have hal := hlt w hw l' a ha
    have hnf : ∀ j : LocalId, j ∉ f.lent → f.cells[j]? ≠ some (some a) :=
      fun j hnj hj => hdf w hw j l' a (ownCell_code hnj hj) ha
    obtain ⟨hk1, hk2, -⟩ := hft.2.1 a hal hnf
      (hO1 a (.inl ⟨w, by rw [hfr]; exact List.mem_cons_of_mem _ hw, l', ha⟩))
    obtain ⟨hk3, hk4, -⟩ := hold a (Nat.lt_of_lt_of_le hal hs1)
    exact ⟨keeps_trans hk1 (keeps_of_eq hk3), hk4.trans hk2⟩
  -- A capture cell keeps its value and its flag.
  have hcapk : ∀ a : Addr, s.capture.getD a false = true →
      Keeps s s' a ∧ s'.capture.getD a false = true := by
    intro a hca
    obtain ⟨hk1, hc1⟩ := foot_capture hinv.own hfr hO2 hft a hca
    obtain ⟨hk3, -, hk5⟩ := hold a (Nat.lt_of_lt_of_le (lt_of_capture hinv.own hca) hs1)
    exact ⟨keeps_trans hk1 (keeps_of_eq hk3), hk5.trans hc1⟩
  generalize hGdef : entryFrame cb_id cb f.henv
    (argCells cb vs (withTop s1 { f with pending := some ⟨⟨l, #[]⟩, some nn⟩ })) = G at hG hfr' hnew
  have hGb : G.body = cb_id := by rw [← hGdef]; rfl
  have hOS : OthersStep s s' := by
    refine ⟨othersKept_of_foot hfr hO hO1 hft (fun a h _ => ⟨(hold a h).1, (hold a h).2.1⟩)
      (by rw [hs']; exact lins_callState _ _ _ _ _ _ _ _ _) hinv.own hOT (fun b h _ => (hold b h).1), ?_, bgKeep_of_calm hcapk _hcm,
      markFrom_push hfr hfr' _hcm.conts.frames _hcm.expired⟩
    intro w hw l' a ha
    rw [hfr', _hcm.conts.frames] at hw
    rcases List.mem_append.mp hw with hw | hw
    · rcases List.mem_cons.mp hw with rfl | hw
      · exact .inr (Nat.le_trans hs1 (hnew l' a ((cellOf_code G l' a).mp ha)))
      rcases List.mem_cons.mp hw with rfl | hw
      · exact .inl ⟨.code f, by rw [hfr]; exact List.mem_append_left _ (List.mem_cons_self ..), l',
          (cellOf_code f l' a).mpr ((cellOf_code _ l' a).mp ha)⟩
      · exact .inl ⟨w, by rw [hfr]; exact List.mem_append_left _ (List.mem_cons_of_mem _ hw), l',
          ha⟩
    · exact .inl ⟨w, List.mem_append_right _ hw, l', ha⟩
  suffices h0 : StackInv0 env tys B ann s' from ⟨⟨⟨h0, _hcm.p⟩, hOS⟩, .inl _hcm.2.1⟩
  refine ⟨G, .code { f with pending := some ⟨⟨l, #[]⟩, some nn⟩ } :: ws, cb, hfr', hGb ▸ hBc,
    hGb ▸ he.body, ?_, by rw [← hGdef]; rfl, ?_, ?_, ?_,
    .inr (fun l c hl j hj e he' => by
      rw [← hGdef] at hl
      have hc := envViews_caps _ _ _ _ hl
      subst hc
      exact absurd hj (by simp)),
    by rw [← hGdef]; exact fun p hp => Nat.lt_of_lt_of_le (hid p hp) _hcm.nextId,
    by rw [← hGdef]; rfl, topKont_of_ne (fun _ _ h => by simp at h)
      fun bd' hb' => by rw [hGb, he.body] at hb'; cases hb'; exact he.kont⟩
  · have hfc := (frag_unique hP cb_id cb hBc he.body).1
    exact at_entry env tys cb _ _ s' G (hGb ▸ he.body) (hGb ▸ he.reg) htys (hGb ▸ hfc)
      (by rw [← hGdef]; rfl) (by rw [← hGdef]; rfl) he.entry
      (hGb ▸ fun t ht => hP.envFree cb_id cb hBc he.body _ t (.inl ht))
      (hGb ▸ fun t ht => hP.envFree cb_id cb hBc he.body _ t (.inr ht)) he.noUp hG
  · refine ⟨⟨fun bd' hb' => ?_, hB, hfo, topKont_term (n := nn) htk hb hblk (by rw [hk]; simp [RegionTerm])
      (by rw [hk]; simp [TermKind.succs, TermKind.normalSuccs]) rfl rfl,
      edge_of hb hblk (hk ▸ .inl ⟨_, _, _, _, _, _, _, _, rfl, hd',
        .inl (hGb ▸ hdb)⟩),
        hP.erefWL hB hb hblk hc0 hi0 hcl (by rw [hk]; rfl) (by
          rw [hk]
          refine itemTerm_fn fun t px hargs => ?_
          rcases hty with hty | ⟨-, x, j, e, rest, l0, ls, hargs', -⟩
          · rw [hargs] at hty; exact .inr hty.noSref1
          · rw [hargs] at hargs'; cases hargs'; exact .inl rfl), bd, blk, c0, i0, args, l, nn, cb, hb,
      hblk, hc0, hi0, hcl, hend, .inl ⟨.Fn fn ty, caps, u, hk, .inl ⟨fn, ty, rfl,
        fun d' hd'' hnb => by rw [hd'] at hd''; cases hd''; rw [hdb] at hnb; cases hnb⟩,
        fun fn' ty' d' bb e hd'' hbb => by
          cases e; rw [hd'] at hd''; cases hd''; rw [hdb] at hbb; cases hbb; exact hGb⟩, rfl, hch,
      hGb ▸ he.body, hro, ?_⟩, by rw [← hGdef]; rfl, ?_⟩
    · rw [hb] at hb'; cases hb'
      exact views_keep hvw rfl (fun l' a h => .inl ⟨l', h⟩) (fun w hw y a hy => (hbelow w hw y a hy).1)
        hcapk fun _ => othersHoldB_of_view hinv.own hOS.1 _hcm.1
    · have hsc1 : ScopesKeep s1 s' := by
        rw [hs']; first
          | exact (calm_callState _ _ _ _ _ _ _ _ _).scopesLe
          | exact (calm_callState _ _ _ _ _ _ _ _).scopesLe
      have hkm1 : KMineUp s1 s' := by
        rw [hs']; first
          | exact (calm_callState _ _ _ _ _ _ _ _ _).conts.kmine
          | exact (calm_callState _ _ _ _ _ _ _ _).conts.kmine
      have h1 := inv_keep (s' := { s' with frames := .code f :: ws }) (hsc := hsc1) (hkm := hkm1)
        hinv1 ⟨ws, rfl⟩
        (fun l' a ha => ⟨keeps_of_eq (hold a (hfl l' a ha)).1, (hold a (hfl l' a ha)).2.1⟩) hks
        (by rw [hfr1])
        (fun w hw l' b hb => keeps_of_eq (hold b (Nat.lt_of_lt_of_le
          (hlt w (by rw [hfr1] at hw; exact hw) l' b hb) hs1)).1)
        (own_sub hG.own rfl rfl rfl fun a ⟨w, hw, l', hl⟩ => by
          rcases List.mem_cons.mp hw with rfl | hw
          · exact ⟨.code { f with pending := some ⟨⟨l, #[]⟩, some nn⟩ },
              by rw [hfr']; exact List.mem_cons_of_mem _ (List.mem_cons_self ..), l', hl⟩
          · exact ⟨w, by rw [hfr']; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw),
              l', hl⟩)
        (fun a hc => ⟨keeps_of_eq (hold a (lt_of_capture hinv1.own hc)).1, by
          show s'.capture.getD a false = true
          rw [(hold a (lt_of_capture hinv1.own hc)).2.2]; exact hc⟩)
        (fun _ _ _ => linKeepAt_of_eq (by show s'.lins = s1.lins; rw [hs']; exact lins_callState _ _ _ _ _ _ _ _ _))
        (by show s1.conts.size ≤ s'.conts.size; rw [hs']; exact Nat.le_of_eq (calm_callState _ _ _ _ _ _ _ _ _).conts.size.symm)
        (hbs := fun _ a y ha hy => (hold y (hinv1.own.out a y ha hy).2.1).1)
        (hot := fun _ b hb => ⟨by
          show ForkHeld s' b
          rw [hs']
          first
            | exact (calm_callState _ _ _ _ _ _ _ _ _).forkHeld b hb
            | exact (calm_callState _ _ _ _ _ _ _ _).forkHeld b hb,
          fun hlt => keeps_of_eq (hold b hlt).1⟩)
      exact inv_move h1 ⟨ws, rfl⟩ rfl rfl rfl rfl rfl rfl rfl
    · exact chain_keep (hob := othersHoldB_of_view hinv.own hOS.1 _hcm.1) _ f.body f.henv hc hbelow hcapk hks hG.own
        (fun w hw => .inl (by rw [hfr']; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw)))
        (fun w hw l' a ha => linKeep_below hfr hft.2.2.2.2 (by rw [hs']; exact lins_callState _ _ _ _ _ _ _ _ _)
          (List.mem_append_left _ hw) ha
          (hlt w hw l' a ha) (fun j hnj hj => hdf w hw j l' a (ownCell_code hnj hj) ha)
          (hO1 a (.inl ⟨w, by rw [hfr]; exact List.mem_cons_of_mem _ hw, l', ha⟩)))
  · rw [hfr']
    refine List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨?_, (List.pairwise_cons.mp hd0).2⟩⟩
    · intro w hw l₁ l₂ a h₁ h₂
      have hge := hnew l₁ a ((cellOf_code G l₁ a).mp (ownCell_cellOf h₁))
      rcases List.mem_cons.mp hw with rfl | hw
      · exact absurd (hfl l₂ a ((cellOf_code _ l₂ a).mp h₂)) (Nat.not_lt.mpr hge)
      · exact absurd (Nat.lt_of_lt_of_le (hlt w hw l₂ a h₂) hs1) (Nat.not_lt.mpr hge)
    · exact hdf
  · rw [← hGdef]
    exact views_entry (by simp [hz]) (fun j hj => absurd hj (by simp))
      (fun a ha => by simp at ha) (fun j hj => absurd hj (by simp))

/-- A call of the value of a function local (M7 part 1) keeps the stack invariant: the
local holds an item of a body of the fragment, whose frame is on top at its entry, and
the caller waits. -/
theorem stack_call_value (env : Env) (tys : Tys) (B : BodyId → Prop)
    (ann : BodyId → CellAnn × CellAnn) (hP : ProgFrag env tys B ann) (s : State) (f : Frame)
    (ws : List SFrame) (bd : Body) (hfr : s.frames = .code f :: ws) (hB : B f.body)
    (hb : env.prog.bodies[f.body]? = some bd) (hat : At env tys bd (ann f.body).1 (ann f.body).2 s f)
    (hch : f.chain = false) (hc : Chain env tys B ann s f.body f.henv ws)
    (hd : List.Pairwise Disj s.frames) (hvw : ViewsOk tys bd s f ws)
    (hid : ∀ p ∈ f.henv, p.2 < s.nextId) (hfo : f.owned = []) (htk : TopKont env s f ws) (blk : Block)
    (hblk : bd.blocks[f.block]? = some blk) (hend : f.stmt = blk.stmts.size)
    (x : LocalId) (args : Array Operand) (dest : Place) (caps : CapArgs)
    (n : Option BlockId) (u : Option BlockId)
    (hk : blk.term.kind = .Call (.Value (.Copy ⟨x, #[]⟩)) args dest caps n u)
    (hnc : contFrames s = []) (hO : Others s) :
    Safe (step env) s fun _ s' => ((StackInv0 env tys B ann s' ∧ CalmP s s') ∧ OthersStep s s') ∧
      FlowPM env tys s s' := by
  have htys := hat.tyEq
  have hat1 := hat
  obtain ⟨-, -, ⟨blk', c0, i0, hblk', hc0, hi0, hcl, -, hinv⟩, -⟩ := hat
  rw [hblk] at hblk'; cases hblk'
  have hlt0 : ∀ a, IsCell s a → a < s.heap.size := by
    rintro a (⟨w, hw, x, hx⟩ | ⟨w, hw, x, hx⟩)
    · rw [hfr] at hw
      rcases List.mem_cons.mp hw with rfl | hw'
      · exact addr_lt hinv ((cellOf_code f x a).mp hx)
      · exact chain_lt _ f.body hc w hw' x a hx
    · exact lt_park hnc hO hw hx
  obtain ⟨nn, rfl, hproj, hfx, hix, hmv, hsrc, hkv, htx⟩ :=
    hP.callv f.body bd hB hb f.block blk c0 i0 hblk hc0 hi0 x args dest caps n u hk
  have hinv2 := hinv
  rw [hend] at hinv2
  obtain ⟨a, v, ha, hv, hfv, hko⟩ := hinv2.fns x hix hfx
  obtain ⟨cb_id, cb, h', vcaps, hvc, hBc, he, ⟨src, hsm, hsb⟩, hty, hro, hvsz, hvj⟩ :
      ∃ cb_id cb h' vcaps, ValCall env f.henv v cb_id h' vcaps ∧
      B cb_id ∧ EntryOk env cb_id cb ∧
      (∃ src, src ∈ srcsOf tys bd x ∧ SrcBody env src cb_id) ∧
      ArgsTyped tys bd cb [] (i0.run (stmtsInit blk blk.stmts.size)) args.toList
        (parsOf cb) ∧ RetOk tys cb bd dest.local ∧ vcaps.size = envSizeB tys cb ∧
      ∀ (j : Nat) (hj : j < vcaps.size), (∃ (y : LocalId) (e : EnvF),
        f.cells[y]? = some (some vcaps[j]) ∧ (i0.run (stmtsInit blk blk.stmts.size)).has y = true ∧
        LocalFits tys bd y e ∧ envFieldB tys cb j = some e ∧ keptL bd y = true) ∨
        ∃ c : ClosureId, envFieldB tys cb j = envField tys c j ∧ vecEnv tys c = false ∧
          CapOk tys bd s f (i0.run (stmtsInit blk blk.stmts.size)) x c j vcaps[j] := by
    rcases hfv with ⟨fn, rfl, hm⟩ | ⟨c, cs, os, hc', rfl, hm⟩
    · obtain ⟨cb_id, cb, ⟨d, hd, hdb⟩, hBc, he, hty, hro, -, hz, -⟩ := hsrc _ hm
      exact ⟨cb_id, cb, f.henv, #[], .inl ⟨fn, d, rfl, hd, hdb, rfl, rfl⟩, hBc, he,
        ⟨_, hm, d, hd, hdb⟩, hty, hro,
        by simp [hz fn rfl], fun j hj => absurd hj (by simp)⟩
    · obtain ⟨cb_id, cb, ⟨d, hd, hdb⟩, hBc, he, hty, hro, hkc, -, hnvc⟩ := hsrc _ hm
      have hkind := hkc c rfl
      obtain ⟨hl, hj, hos, hhe⟩ := hko
      have := hos (hnvc c rfl)
      subst this
      refine ⟨cb_id, cb, hc', cs.toArray, .inr ⟨c, cs, d, rfl, hd, hdb, rfl, hhe⟩, hBc, he,
        ⟨_, hm, d, hd, hdb⟩, hty, hro,
        ?_, fun j hjl => ?_⟩
      · simp [envSizeB, hkind, hl]
      · rcases hj j (by simpa using hjl) with ⟨y, k, hcap, hya, hyi, hyk, hek⟩ | hC
        · exact .inl ⟨y, k, by simpa using hya, hyi, hyk, by simp [envFieldB, hkind, hek],
            keptL_of_capL hcap⟩
        · exact .inr ⟨c, by simp [envFieldB, hkind], hnvc c rfl, by simpa using hC⟩
  obtain ⟨l, pj⟩ := dest
  simp only at hproj
  subst hproj
  have hat0 : At env tys bd (ann f.body).1 (ann f.body).2 s f :=
    ⟨hb, (frag_unique hP f.body bd hB hb).2, ⟨blk, c0, i0, hblk, hc0, hi0, hcl, by omega, hinv⟩,
      htys, (noGuard_term hblk hend).guard _ _⟩
  refine safe_mono _ s _ _ (call_step_value (O := fun _ => False) env tys bd _ _ s f hat0 blk c0 i0
    hblk hc0 hi0 hend x args ⟨l, #[]⟩ caps nn u hk v ⟨a, ha, hv⟩ cb_id cb h' vcaps hvc he hty hlt0
    (hvw.envArg fun _ _ _ _ h => h)) ?_
  rintro _ s' ⟨vs, s1, fs, hfs, hfr1, hinv1, hft, hs', hG, hfr', hsz, hold, hnew⟩
  rw [hfr] at hfs; cases hfs
  have _hcm : Calm s s' := Calm.trans (hs' ▸ calm_callState _ _ _ _ _ _ _ _ vcaps) hft.2.2.2.1
  have hlt := chain_lt _ f.body hc
  have hs1 : s.heap.size ≤ s1.heap.size := hft.1
  have hks : s'.kept.size ≤ s'.heap.size := hG.ksz
  have hfl : ∀ (l' : LocalId) (a : Addr), f.cells[l']? = some (some a) → a < s1.heap.size :=
    fun l' a ha => addr_lt hinv1 ha
  have hd0 := hfr ▸ hd
  have hdf : ∀ w ∈ ws, Disj (.code f) w := (List.pairwise_cons.mp hd0).1
  -- A cell of a frame below keeps its value or its shape from `s` to `s'`.
  have hbelow : ∀ w ∈ ws, ∀ (l' : LocalId) (a : Addr), w.cellOf l' = some a →
      Keeps s s' a ∧ s'.kept.getD a false = s.kept.getD a false := by
    intro w hw l' a ha
    have hal := hlt w hw l' a ha
    have hnf : ∀ j : LocalId, j ∉ f.lent → f.cells[j]? ≠ some (some a) :=
      fun j hnj hj => hdf w hw j l' a (ownCell_code hnj hj) ha
    obtain ⟨hk1, hk2, -⟩ := hft.2.1 a hal hnf id
    obtain ⟨hk3, hk4, -⟩ := hold a (Nat.lt_of_lt_of_le hal hs1)
    exact ⟨keeps_trans hk1 (keeps_of_eq hk3), hk4.trans hk2⟩
  -- A capture cell keeps its value and its flag.
  have hcapk : ∀ a : Addr, s.capture.getD a false = true →
      Keeps s s' a ∧ s'.capture.getD a false = true := by
    intro a hca
    obtain ⟨hk1, hc1⟩ := foot_capture hinv.own hfr (fun _ h => h.elim) hft a hca
    obtain ⟨hk3, -, hk5⟩ := hold a (Nat.lt_of_lt_of_le (lt_of_capture hinv.own hca) hs1)
    exact ⟨keeps_trans hk1 (keeps_of_eq hk3), hk5.trans hc1⟩
  have hh' : h' = f.henv := by
    rcases hvc with ⟨-, -, -, -, -, e, -⟩ | ⟨-, -, -, -, -, -, -, e⟩ <;> exact e
  subst hh'
  generalize hGdef : entryFrame cb_id cb f.henv
    (argCells cb vs (withTop s1 { f with pending := some ⟨⟨l, #[]⟩, some nn⟩ })) vcaps = G at hG hfr' hnew
  have hGb : G.body = cb_id := by rw [← hGdef]; rfl
  have hOS : OthersStep s s' := by
    refine ⟨othersKept_of_foot hfr hO (fun _ _ h => h) hft (fun a h _ => ⟨(hold a h).1, (hold a h).2.1⟩)
      (by rw [hs']; exact lins_callState _ _ _ _ _ _ _ _ _) hinv.own (fun _ _ h => h)
      (fun b h _ => (hold b h).1), ?_, bgKeep_of_calm hcapk _hcm,
      markFrom_push hfr hfr' _hcm.conts.frames _hcm.expired⟩
    intro w hw l' a ha
    rw [hfr', _hcm.conts.frames] at hw
    rcases List.mem_append.mp hw with hw | hw
    · rcases List.mem_cons.mp hw with rfl | hw
      · exact .inr (Nat.le_trans hs1 (hnew l' a ((cellOf_code G l' a).mp ha)))
      rcases List.mem_cons.mp hw with rfl | hw
      · exact .inl ⟨.code f, by rw [hfr]; exact List.mem_append_left _ (List.mem_cons_self ..), l',
          (cellOf_code f l' a).mpr ((cellOf_code _ l' a).mp ha)⟩
      · exact .inl ⟨w, by rw [hfr]; exact List.mem_append_left _ (List.mem_cons_of_mem _ hw), l',
          ha⟩
    · exact .inl ⟨w, List.mem_append_right _ hw, l', ha⟩
  suffices h0 : StackInv0 env tys B ann s' from ⟨⟨⟨h0, _hcm.p⟩, hOS⟩, .inl _hcm.2.1⟩
  refine ⟨G, .code { f with pending := some ⟨⟨l, #[]⟩, some nn⟩ } :: ws, cb, hfr', hGb ▸ hBc,
    hGb ▸ he.body, ?_, by rw [← hGdef]; rfl, ?_, ?_, ?_,
    .inr (fun l c hl j hj e he' => by
      rw [← hGdef] at hl
      have hc := envViews_caps _ _ _ _ hl
      subst hc
      rcases hvj j hj with ⟨y, e', -, -, hyf, hef, -⟩ | ⟨c', hef, hnv, -⟩
      · rw [he'] at hef; cases hef; exact hyf.elim
      · rw [hef] at he'; rw [vecEnv_of_field he'] at hnv; cases hnv),
    by rw [← hGdef]; exact fun p hp => Nat.lt_of_lt_of_le (hid p hp) _hcm.nextId,
    by rw [← hGdef]; rfl, topKont_of_ne (fun _ _ h => by simp at h)
      fun bd' hb' => by rw [hGb, he.body] at hb'; cases hb'; exact he.kont⟩
  · have hfc := (frag_unique hP cb_id cb hBc he.body).1
    exact at_entry env tys cb _ _ s' G (hGb ▸ he.body) (hGb ▸ he.reg) htys (hGb ▸ hfc)
      (by rw [← hGdef]; rfl) (by rw [← hGdef]; rfl) he.entry
      (hGb ▸ fun t ht => hP.envFree cb_id cb hBc he.body _ t (.inl ht))
      (hGb ▸ fun t ht => hP.envFree cb_id cb hBc he.body _ t (.inr ht)) he.noUp hG
  · refine ⟨⟨fun bd' hb' => ?_, hB, hfo, topKont_term (n := nn) htk hb hblk (by rw [hk]; simp [RegionTerm])
      (by rw [hk]; simp [TermKind.succs, TermKind.normalSuccs]) rfl rfl,
      edge_of hb hblk (hk ▸ .inr (.inl
        ⟨_, _, _, _, _, _, _, rfl, hsm, hGb ▸ hsb⟩)),
        hP.erefWL hB hb hblk hc0 hi0 hcl (by rw [hk]; rfl) (by rw [hk]; rfl), bd, blk, c0, i0, args, l, nn, cb, hb, hblk, hc0, hi0,
      hcl, hend, .inl ⟨.Value (.Copy ⟨x, #[]⟩), caps, u, hk, .inr ⟨x, rfl⟩,
        fun _ _ _ _ e => by cases e⟩, rfl, hch,
      hGb ▸ he.body, hro, ?_⟩, by rw [← hGdef]; rfl, ?_⟩
    · rw [hb] at hb'; cases hb'
      exact views_keep hvw rfl (fun l' a h => .inl ⟨l', h⟩) (fun w hw y a hy => (hbelow w hw y a hy).1)
        hcapk fun _ => othersHoldB_of_view hinv.own hOS.1 _hcm.1
    · have hsc1 : ScopesKeep s1 s' := by
        rw [hs']; first
          | exact (calm_callState _ _ _ _ _ _ _ _ _).scopesLe
          | exact (calm_callState _ _ _ _ _ _ _ _).scopesLe
      have hkm1 : KMineUp s1 s' := by
        rw [hs']; first
          | exact (calm_callState _ _ _ _ _ _ _ _ _).conts.kmine
          | exact (calm_callState _ _ _ _ _ _ _ _).conts.kmine
      have h1 := inv_keep (s' := { s' with frames := .code f :: ws }) (hsc := hsc1) (hkm := hkm1)
        hinv1 ⟨ws, rfl⟩
        (fun l' a ha => ⟨keeps_of_eq (hold a (hfl l' a ha)).1, (hold a (hfl l' a ha)).2.1⟩) hks
        (by rw [hfr1])
        (fun w hw l' b hb => keeps_of_eq (hold b (Nat.lt_of_lt_of_le
          (hlt w (by rw [hfr1] at hw; exact hw) l' b hb) hs1)).1)
        (own_sub hG.own rfl rfl rfl fun a ⟨w, hw, l', hl⟩ => by
          rcases List.mem_cons.mp hw with rfl | hw
          · exact ⟨.code { f with pending := some ⟨⟨l, #[]⟩, some nn⟩ },
              by rw [hfr']; exact List.mem_cons_of_mem _ (List.mem_cons_self ..), l', hl⟩
          · exact ⟨w, by rw [hfr']; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw),
              l', hl⟩)
        (fun a hc => ⟨keeps_of_eq (hold a (lt_of_capture hinv1.own hc)).1, by
          show s'.capture.getD a false = true
          rw [(hold a (lt_of_capture hinv1.own hc)).2.2]; exact hc⟩)
        (fun _ _ _ => linKeepAt_of_eq (by show s'.lins = s1.lins; rw [hs']; exact lins_callState _ _ _ _ _ _ _ _ _))
        (by show s1.conts.size ≤ s'.conts.size; rw [hs']; exact Nat.le_of_eq (calm_callState _ _ _ _ _ _ _ _ _).conts.size.symm)
        (hbs := fun _ a y ha hy => (hold y (hinv1.own.out a y ha hy).2.1).1)
        (hot := fun _ b hb => ⟨by
          show ForkHeld s' b
          rw [hs']
          first
            | exact (calm_callState _ _ _ _ _ _ _ _ _).forkHeld b hb
            | exact (calm_callState _ _ _ _ _ _ _ _).forkHeld b hb,
          fun hlt => keeps_of_eq (hold b hlt).1⟩)
      exact inv_move h1 ⟨ws, rfl⟩ rfl rfl rfl rfl rfl rfl rfl
    · exact chain_keep (hob := othersHoldB_of_view hinv.own hOS.1 _hcm.1) _ f.body f.henv hc hbelow hcapk hks hG.own
        (fun w hw => .inl (by rw [hfr']; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw)))
        (fun w hw l' a ha => linKeep_below hfr hft.2.2.2.2 (by rw [hs']; exact lins_callState _ _ _ _ _ _ _ _ _)
          (List.mem_append_left _ hw) ha
          (hlt w hw l' a ha) (fun j hnj hj => hdf w hw j l' a (ownCell_code hnj hj) ha)
          (fun h => h))
  · rw [hfr']
    refine List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨?_, (List.pairwise_cons.mp hd0).2⟩⟩
    · intro w hw l₁ l₂ a h₁ h₂
      have hge := hnew l₁ a ((cellOf_code G l₁ a).mp (ownCell_cellOf h₁))
      rcases List.mem_cons.mp hw with rfl | hw
      · exact absurd (hfl l₂ a ((cellOf_code _ l₂ a).mp h₂)) (Nat.not_lt.mpr hge)
      · exact absurd (Nat.lt_of_lt_of_le (hlt w hw l₂ a h₂) hs1) (Nat.not_lt.mpr hge)
    · exact hdf
  · -- The callee frame has the capture cells of the closure as the views of its
    -- environment local: cells of the caller with values of the field kinds.
    have hcap : ∀ (j : Nat) (hj : j < vcaps.size), vcaps[j] < s1.heap.size ∧
        ∃ e : EnvF, envFieldB tys cb j = some e ∧ FieldVal s' vcaps[j] e ∧
          ∀ (b : Addr) (ps : List Nat), e.isRef = true →
            s'.heap[vcaps[j]]? = some (some (.ref ⟨b, ps⟩)) → b < s1.heap.size ∧
            ∃ w ∈ SFrame.code { f with pending := some ⟨⟨l, #[]⟩, some nn⟩ } :: ws,
              ∃ y : LocalId, w.cellOf y = some b := by
      intro j hj
      rcases hvj j hj with ⟨y, e, hya, hyi, hyf, hef, hkept⟩ | ⟨c, hef, hnvc, hK | hC | ⟨ev, hev⟩⟩
      rotate_right
      · rw [vecEnv_of_field hev] at hnvc; cases hnvc
      rotate_left
      · -- A cell that a frame below keeps (M7 part 4).
        obtain ⟨-, hwc, e, hfe, hnv, hns, hfv, hrf⟩ := hK
        rw [hfr] at hwc hrf
        simp only [List.tail_cons] at hwc hrf
        have hka : Keeps s s' vcaps[j] := by
          rcases hwc with ⟨⟨w, hw, y, hy⟩, -⟩ | hcf
          · exact (hbelow w hw y _ hy).1
          · exact (hcapk _ hcf).1
        obtain ⟨v0, hv0⟩ := hfv.has hnv
        have hal : vcaps[j] < s1.heap.size := Nat.lt_of_lt_of_le (lt_of_getElem? hv0) hs1
        refine ⟨hal, e, by rw [hef]; exact hfe, hfv.keepBy hns hka fun b ps hr hb => ?_,
          fun b ps hr hb => ?_⟩
        · obtain ⟨-, w, hw, y, hy⟩ := hrf b ps hr hb
          exact (hbelow w hw y b hy).1
        · obtain ⟨b', ps', w', hv', hw'⟩ := hfv.refVal hr
          have hb0 : s.heap[vcaps[j]]? = some (some (.ref ⟨b, ps⟩)) := by
            rw [← keeps_ref hka hv']; exact hb
          rw [hb0] at hv'; cases hv'
          obtain ⟨-, w, hw, y, hy⟩ := hrf b ps hr hb0
          exact ⟨Nat.lt_of_lt_of_le (lt_of_getElem? hw') hs1, w, List.mem_cons_of_mem _ hw, y, hy⟩
      · -- A `ByRef` capture cell: a reference to a `Vec` cell of the caller or below.
        obtain ⟨hcf, k, r, v0, hfk, hrk, hsub, -, hv0, hra⟩ := hC
        have hef : envFieldB tys cb j = some (.vref k) := by rw [hef]; exact hfk
        obtain ⟨-, b, ps0, -, rfl⟩ := vref_val hra
        have hal : vcaps[j] < s1.heap.size :=
          Nat.lt_of_lt_of_le (lt_of_capture hinv.own hcf) hs1
        have hv' : s'.heap[vcaps[j]]? = some (some (.ref ⟨b, ps0⟩)) := by
          rw [keeps_ref (hcapk _ hcf).1 hv0]; exact hv0
        rcases hra with ⟨k2, x', b', ps, hk2, hxt, hxe, hvb, hxc⟩ |
          ⟨k2, b', ps, hk2, hvb, hbu, -, g, hg, y', hgy⟩ <;> rw [hrk] at hk2 <;> cases hk2
        · cases hvb
          have hxi := htx x' (hsub x' hxt)
          obtain ⟨hxa, hau⟩ := vecIn_target hinv1 hxe (vrefOf_heavy hrk) hxi hxc
          have hbl : b < s1.heap.size := hau.lt
          refine ⟨hal, .vref k, hef, ⟨b, ps0, hv', hau.of_eq (hold _ hbl).1⟩,
            fun b2 ps2 _ hb2 => ?_⟩
          rw [hv'] at hb2
          cases hb2
          exact ⟨hbl, _, List.mem_cons_self .., x', (cellOf_code _ x' _).mpr hxa⟩
        · cases hvb
          rw [hfr] at hg
          have hbl : b < s1.heap.size := Nat.lt_of_lt_of_le hbu.lt hs1
          refine ⟨hal, .vref k, hef, ⟨b, ps0, hv', keeps_vecIn (hbelow g hg y' b hgy).1 hbu⟩,
            fun b2 ps2 _ hb2 => ?_⟩
          rw [hv'] at hb2
          cases hb2
          exact ⟨hbl, g, List.mem_cons_of_mem _ hg, y', hgy⟩
      have hyi1 := has_initOps y args.toList _ (fun y' hy' e => by
        subst e; rw [hmv y' hy'] at hkept; cases hkept) hyi
      have hal := addr_lt hinv1 hya
      cases e with
      | val k =>
        have hyk : kindOf tys bd y = some k := hyf
        obtain ⟨a', v', k', ha', hv', hk', hvk⟩ := hinv1.init y hyi1 (refKindOf_of_kind hyk)
          (vecOf_of_kind hyk) (vrefOf_of_kind hyk) (ownOf_of_kind hyk) (fnOf_of_kind hyk) (kontOf_of_kind hyk) (scpOf_of_kind hyk) (tskOf_of_kind hyk) (itrOf_of_kind hyk) (srefOf_of_kind hyk)
        rw [hya] at ha'; cases ha'
        rw [hyk] at hk'; cases hk'
        exact ⟨hal, .val k, hef, ⟨v', by rw [(hold _ hal).1]; exact hv', hvk⟩,
          fun _ _ e => by cases e⟩
      | ref k =>
        have hyk : refKindOf tys bd y = some k := hyf
        obtain ⟨a', v', ha', hv', hra⟩ := hinv1.refs y hyi1 (by simp [hyk])
        rw [hya] at ha'; cases ha'
        obtain ⟨k', b, ps, w, k0, hk', hvb, hw, hwk, hpk, hu, hx⟩ :=
          hra.cell (erefFreeL_spec (hP.erefAtL hB hb hblk hc0 hi0 hcl (by rw [hk]; rfl)
            (by rw [hk]; rfl)) hyi (by simp [hyk]) (irefL_kept hkept)) (irefL_kept hkept)
        rw [hyk] at hk'; cases hk'
        subst hvb
        have hbl : b < s1.heap.size := lt_of_getElem? hw
        refine ⟨hal, .ref k, hef, ⟨b, ps, w, by rw [(hold _ hal).1]; exact hv',
          by rw [(hold _ hbl).1]; exact hw, k0, hwk, hpk, hu⟩, fun b2 ps2 _ hb2 => ?_⟩
        rw [(hold _ hal).1, hv'] at hb2
        cases hb2
        refine ⟨hbl, ?_⟩
        rcases hx with ⟨x', -, hxb, -⟩ | ⟨-, g, hg, x', hgx⟩
        · exact ⟨_, List.mem_cons_self .., x', (cellOf_code _ x' _).mpr hxb⟩
        · rw [hfr1] at hg
          exact ⟨g, List.mem_cons_of_mem _ hg, x', hgx⟩
      | vref k =>
        have hyk : vrefOf tys bd y = some k := hyf
        obtain ⟨a', v', ha', hv', hra⟩ := hinv1.vrefs y hyi1 (by simp [hyk])
        rw [hya] at ha'; cases ha'
        rcases hra with ⟨k', x', b, ps, hk', hxt, hxe, rfl, hxc⟩ |
          ⟨k', b, ps, hk', rfl, hbu, -, g, hg, x', hgx⟩ <;> rw [hyk] at hk' <;> cases hk'
        rotate_left
        · have hbl : b < s1.heap.size := hbu.lt
          refine ⟨hal, .vref k, hef, ⟨b, ps, by rw [(hold _ hal).1]; exact hv',
            hbu.of_eq (hold _ hbl).1⟩, fun b2 ps2 _ hb2 => ?_⟩
          rw [(hold _ hal).1, hv'] at hb2
          cases hb2
          rw [hfr1] at hg
          exact ⟨hbl, g, List.mem_cons_of_mem _ hg, x', hgx⟩
        have hysz : y < (i0.run (stmtsInit blk blk.stmts.size)).size := by
          rw [← hinv2.fsz]; exact lt_of_getElem? hya
        have hxi := hkv y hkept (by simp [hyk]) hysz x' hxt
        obtain ⟨hxa, hau⟩ := vecIn_target hinv1 hxe (vrefOf_heavy hyk) hxi hxc
        have hbl : b < s1.heap.size := hau.lt
        refine ⟨hal, .vref k, hef, ⟨b, ps, by rw [(hold _ hal).1]; exact hv',
          hau.of_eq (hold _ hbl).1⟩, fun b2 ps2 _ hb2 => ?_⟩
        rw [(hold _ hal).1, hv'] at hb2
        cases hb2
        exact ⟨hbl, _, List.mem_cons_self .., x', (cellOf_code _ x' _).mpr hxa⟩
      | vec k => exact hyf.elim
      | sref k => exact hyf.elim
    rw [← hGdef]
    refine views_entry hvsz (fun j hj => ?_) (fun a' ha' => ?_) (fun j hj k b ps hek hrf hb => ?_)
    · obtain ⟨-, e, he, hfv, -⟩ := hcap j hj
      exact ⟨e, he, hfv⟩
    · obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp ha')
      have hnf : ∀ x' : LocalId, G.cells[x']? ≠ some (some vcaps[j]) := fun x' hx' => by
        have hge := hnew x' _ hx'
        exact absurd (hcap j hj).1 (Nat.not_lt.mpr hge)
      rw [hGdef]
      rcases hvj j hj with ⟨y, k, hya, -⟩ | ⟨c, -, hnvc, hK | hC | ⟨ev, hev⟩⟩
      rotate_right
      · rw [vecEnv_of_field hev] at hnvc; cases hnvc
      · exact ⟨hnf, .inl ⟨.code { f with pending := some ⟨⟨l, #[]⟩, some nn⟩ },
          List.mem_cons_self .., y, (cellOf_code _ y _).mpr hya⟩⟩
      · obtain ⟨-, hwc, -⟩ := hK
        rw [hfr] at hwc
        rcases hwc with ⟨⟨w, hw, y, hy⟩, -⟩ | hcf
        · exact ⟨hnf, .inl ⟨w, List.mem_cons_of_mem _ hw, y, hy⟩⟩
        · exact ⟨hnf, .inr (hcapk _ hcf).2⟩
      · exact ⟨hnf, .inr (hcapk _ hC.1).2⟩
    · obtain ⟨-, e, he, -, hr⟩ := hcap j hj
      rw [hek] at he
      cases he
      obtain ⟨hbl, hfs⟩ := hr b ps hrf hb
      refine ⟨fun x' hx' => ?_, hfs⟩
      have hge := hnew x' _ (by rw [← hGdef]; exact hx')
      exact absurd hbl (Nat.not_lt.mpr hge)

theorem mem_ownList {s : State} {bd : Body} {f : Frame} {x : Addr} (h : x ∈ ownList s bd f) :
    ∃ l : LocalId, f.cells[l]? = some (some x) := by
  simp only [ownList, List.mem_filterMap] at h
  obtain ⟨l, -, hl⟩ := h
  refine ⟨l, ?_⟩
  simp only [ownPred] at hl
  split at hl
  · cases hl
  · generalize hc : f.cells[l]? = c at hl
    rcases c with _ | _ | a'
    · cases hl
    · cases hl
    · have : a' = x := by
        revert hl
        cases (s.heap[a']? matches some (some _)) && !(s.kept.getD a' false) <;> simp
      subst this; rfl

/-- A cell that the end of a frame frees is the cell of a local that is not foreign. -/
theorem mem_ownList_fg {s : State} {bd : Body} {f : Frame} {x : Addr} (h : x ∈ ownList s bd f) :
    ∃ l : LocalId, bd.foreign l = false ∧ f.cells[l]? = some (some x) := by
  simp only [ownList, List.mem_filterMap] at h
  obtain ⟨l, -, hl⟩ := h
  refine ⟨l, ?_, ownPred_cell hl⟩
  simp only [ownPred] at hl
  split at hl
  · cases hl
  · rename_i hn; simpa using hn

theorem heap_size_foldl_free (xs : List Addr) (s : State) :
    (xs.foldl freeState s).heap.size = s.heap.size := by
  induction xs generalizing s with
  | nil => rfl
  | cons a xs ih => simp only [List.foldl_cons]; rw [ih]; simp [freeState]

/-- The facts of the terminator of a frame that waits (a call or a `handle`, M9). -/
theorem wterm_facts {env : Env} {b gb : BodyId} {k : TermKind} {args : Array Operand}
    {l : LocalId} {n : BlockId} (h : WTerm env b gb k args l n) :
    UsesOnly k.useOps ∧ CellOp.use l ∈ k.useOps ∧ n ∈ k.succs ∧ n ∈ k.normalSuccs ∧
    ∀ (ret : LocalId) (t : Cells), (t.run (k.initOps ret)).run (k.edgeOps n) =
      (t.run (args.toList.flatMap Operand.initOps)).run (setOps l) := by
  rcases h with ⟨callee, caps, u, rfl, hcal, -⟩ | ⟨hh, hd, u, rfl, -, -, rfl⟩ |
      ⟨kl, arg, u, hh, hd, rfl, rfl, -, -, -⟩ | ⟨sc, sd, u, rfl, -, -, rfl⟩
  · refine ⟨?_, by simp [TermKind.useOps, Place.useOps], by simp [TermKind.succs, TermKind.normalSuccs],
      by simp [TermKind.normalSuccs], fun ret t => ?_⟩
    · rcases hcal with ⟨fn, ty, rfl, -⟩ | ⟨x, rfl⟩
      · exact usesOnly_append (usesOnly_append (fun _ h => by cases h) (usesOnly_flatMap _))
          (usesOnly_place _)
      · exact usesOnly_append (usesOnly_append (usesOnly_place _) (usesOnly_flatMap _))
          (usesOnly_place _)
    · rcases hcal with ⟨fn, ty, rfl, -⟩ | ⟨x, rfl⟩ <;>
        simp [TermKind.initOps, operandsInit, TermKind.edgeOps, Place.writeOps, Cells.run,
          Operand.initOps, Place.readOps, Cells.step]
  · refine ⟨usesOnly_place _, by simp [TermKind.useOps, Place.useOps],
      by simp [TermKind.succs, TermKind.normalSuccs], by simp [TermKind.normalSuccs], fun ret t => ?_⟩
    simp [TermKind.initOps, TermKind.edgeOps, Place.writeOps, Cells.run]
  · refine ⟨usesOnly_append (usesOnly_append (usesOnly_place _) (usesOnly_operand _))
        (usesOnly_place _), by simp [TermKind.useOps, Place.useOps],
      by simp [TermKind.succs, TermKind.normalSuccs], by simp [TermKind.normalSuccs], fun ret t => ?_⟩
    simp only [TermKind.initOps, TermKind.edgeOps, Cells.run, List.foldl_append]
    rw [show List.foldl Cells.step t (Place.readOps ⟨kl, #[]⟩) = t from
      run_usesOnly t _ (usesOnly_readOps _)]
    simp [Place.writeOps]
  · refine ⟨usesOnly_place _, by simp [TermKind.useOps, Place.useOps],
      by simp [TermKind.succs, TermKind.normalSuccs], by simp [TermKind.normalSuccs], fun ret t => ?_⟩
    simp [TermKind.initOps, TermKind.edgeOps, Place.writeOps, Cells.run]


/-- A frame that waits and gets its result keeps `TopKont`, when each of its cells but the
cell of the result keeps its value (MM-d1). -/
theorem topKont_ret {env : Env} {s s' : State} {g g' : Frame} {fs : List SFrame} {bd : Body}
    {blk : Block} {l : LocalId} {n : BlockId}
    (htk : TopKont env s (waitTop g) fs) (hb : env.prog.bodies[g.body]? = some bd)
    (hblk : bd.blocks[g.block]? = some blk) (hdst : waitDest blk.term.kind = some l)
    (hpn : pendNext g = n)
    (hgb : g'.body = g.body) (hgn : g'.block = n) (hgc : g'.cells = g.cells)
    (hh : ∀ (y : LocalId) (x : Addr), y ≠ l → g.cells[y]? = some (some x) →
      s'.heap[x]? = s.heap[x]?) :
    TopKont env s' g' fs := by
  refine ⟨htk.1.body (g := g') hgb, ?_⟩
  intro k rest hfs bd' hbd' hK hr
  rw [hgb, hb] at hbd'; cases hbd'
  have hr0 : (waitTop g).block ∈ resumeRegion bd := by
    show pendNext g ∈ _; rw [hpn, ← hgn]; exact hr
  obtain ⟨hf, kl, t, x, h1, h2, h3⟩ := htk.2 k rest hfs bd hb hK hr0
  have hlk := hK.dest _ blk hblk l kl t hdst h1
  refine ⟨?_, kl, t, x, h1, hgc ▸ h2, by rw [hh kl x (Ne.symm hlk) h2]; exact h3⟩
  rw [hgn, ← hpn]; exact hf

/-- A `Return` of the top frame to the frame that waits below it keeps the stack
invariant: the caller gets the result in its destination local and goes on at the
next block. -/
theorem stack_return (env : Env) (tys : Tys) (B : BodyId → Prop)
    (ann : BodyId → CellAnn × CellAnn) (hP : ProgFrag env tys B ann) (s : State) (f g : Frame)
    (rest : List SFrame) (bd : Body) (ms : List SFrame) (hms : MarkList s ms)
    (hfr : s.frames = .code f :: (ms ++ .code g :: rest))
    (hB : B f.body) (hb : env.prog.bodies[f.body]? = some bd)
    (hat : At env tys bd (ann f.body).1 (ann f.body).2 s f)
    (hc : Waits env tys B ann s g rest f.body ∧ Chain env tys B ann s g.body g.henv rest)
    (hgid : ∀ p ∈ g.henv, p.2 < s.nextId)
    (hd : List.Pairwise Disj s.frames) (blk : Block)
    (hblk : bd.blocks[f.block]? = some blk) (hend : f.stmt = blk.stmts.size)
    (hk : blk.term.kind = .Return)
    (hnc : contFrames s = []) (hO : Others s) :
    Safe (step env) s fun _ s' =>
      ((StackInv0 env tys B ann s' ∧ CalmP (tmDelM ms s) s') ∧ OthersStep s s') ∧
      FlowPM env tys s s' := by
  have htys := hat.tyEq
  obtain ⟨-, -, ⟨blk', c0, i0, hblk', hc0, hi0, -, -, hinv⟩, -⟩ := hat
  rw [hblk] at hblk'; cases hblk'
  rw [hend] at hinv
  have hfrag := (frag_unique hP f.body bd hB hb).1
  have hlt : f.block < bd.blocks.size := lt_of_getElem? hblk
  have hbe : bd.blocks[f.block] = blk := by
    rw [Array.getElem?_eq_getElem hlt] at hblk; exact Option.some.inj hblk
  -- The result of the frame has a value.
  obtain ⟨-, hrd, -⟩ := (hbe ▸ hfrag.init.2.2 f.block hlt) i0 hi0
  rw [initBlockOpsE, readsOk_append, run_envOps, ← stmtsInit_all, hk] at hrd
  have hre : envOps bd (TermKind.initOps bd.ret .Return) = [.use bd.ret] := by
    simp [envOps, TermKind.initOps, hfrag.ret]
  rw [hre] at hrd
  have hret : (i0.run (stmtsInit blk blk.stmts.size)).has bd.ret = true := by
    simp only [Bool.and_eq_true] at hrd
    exact readsOk_uses _ [.use bd.ret] (fun o ho => by simp at ho; exact ⟨_, ho⟩) hrd.2 bd.ret
      (by simp)
  -- The caller.
  obtain ⟨⟨hvg, hBg, hwog, htkg, -, herg, bdg, blkg, c0g, i0g, args, l, n, cb, hbg, hblkg, hc0g,
    hi0g, hclg, hendg, hwt, hpg, hchg, he, hro, hinvg⟩, hcr⟩ := hc
  rw [he] at hb; cases hb
  obtain ⟨hug, hul, hn1, hn2, hedge⟩ := wterm_facts hwt
  -- The result: a value of the kind of the destination, or a `Vec`.
  obtain ⟨a, v, ha, hv, hV⟩ : ∃ (a : Addr) (v : Val), f.cells[bd.ret]? = some (some a) ∧
      s.heap[a]? = some (some v) ∧
      ((∃ k, kindOf tys bdg l = some k ∧ ValOk k v) ∨
        (∃ e b0, vecOf tys bdg l = some e ∧ v = .vec b0 (some e)) ∨
        (∃ k, linOf tys bdg l = some k ∧ ValOk k v ∧ LinLive s v) ∨
        (∃ t, tskOf tys bdg l = true ∧ v = .task t ∧ ResTS s t (tskShape tys bdg l)) ∨
        (∃ k, ownOf tys bdg l = some k ∧ ValOk k v ∧ linIdOf v = none)) := by
    rcases hro with ⟨k, hkcb, hkl⟩ | ⟨e, hecb, hel⟩ | ⟨k, hkcb, hkl⟩ | ⟨hkcb, hkl, hksh⟩ |
      ⟨k, hkcb, hkl, hnl⟩
    · obtain ⟨a, v, k', ha, hv, hkr, hvk⟩ := hinv.init _ hret (refKindOf_of_kind hkcb)
        (vecOf_of_kind hkcb) (vrefOf_of_kind hkcb) (ownOf_of_kind hkcb) (fnOf_of_kind hkcb) (kontOf_of_kind hkcb) (scpOf_of_kind hkcb) (tskOf_of_kind hkcb) (itrOf_of_kind hkcb) (srefOf_of_kind hkcb)
      rw [hkcb] at hkr; cases hkr
      exact ⟨a, v, ha, hv, Or.inl ⟨k, hkl, hvk⟩⟩
    · obtain ⟨a, b0, ha, hv⟩ := hinv.vecs _ hret (by rw [hecb]; rfl)
      exact ⟨a, _, ha, hv, Or.inr (Or.inl ⟨e, b0, hel, by rw [hecb]⟩)⟩
    · obtain ⟨a, v, ha, hv, hvk, hlv⟩ := hinv.owns _ k hret (linOf_own hkcb).1
      exact ⟨a, v, ha, hv, Or.inr (Or.inr (Or.inl ⟨k, hkl, hvk, hlv⟩))⟩
    · -- A task handle (step T).
      obtain ⟨a, t, ha, hv⟩ := hinv.tsks.1 _ hret hkcb
      exact ⟨a, _, ha, hv, Or.inr (Or.inr (Or.inr (Or.inl ⟨t, hkl, rfl, hksh ▸ hinv.tsks.res _ a t hkcb ha hv⟩)))⟩
    · -- A value of an owning shape (stage O3).
      obtain ⟨a, v, ha, hv, hvk, -⟩ := hinv.owns _ k hret hkcb
      exact ⟨a, v, ha, hv, Or.inr (Or.inr (Or.inr (Or.inr ⟨k, hkl, hvk,
        linIdOf_valOk_notLin (ownOf_spec hkcb).1 hnl hvk⟩)))⟩
  have hfragg := (frag_unique hP g.body bdg hBg hbg).1
  have hrg := (frag_unique hP g.body bdg hBg hbg).2
  have hltg : g.block < bdg.blocks.size := lt_of_getElem? hblkg
  have hbeg : bdg.blocks[g.block] = blkg := by
    rw [Array.getElem?_eq_getElem hltg] at hblkg; exact Option.some.inj hblkg
  -- The destination local of the caller has a cell.
  obtain ⟨-, hops, -, hsucc⟩ := (hbeg ▸ hfragg.cells.2.2 g.block hltg) c0g hc0g
  rw [blockOpsE, opsOk_append, run_envOps, ← stmtsOps_all] at hops
  have hcl : (c0g.run (stmtsOps bdg blkg blkg.stmts.size)).has l = true := by
    simp only [Bool.and_eq_true] at hops
    refine opsOk_uses bdg _ _ (fun op ho => hug op (List.mem_filter.mp ho).1) hops.2 l
      (mem_envOps hul ?_)
    rcases hwt with ⟨callee, caps, u, hkg, -⟩ | ⟨hh, hd, u, hkg, -⟩ | ⟨kl, arg, u, hh, hd, hkg, -⟩ |
      ⟨sc, sd, u, hkg, -⟩
    · exact hfragg.dests _ _ hblkg _ _ _ _ _ _ hkg
    · exact hfragg.hdests _ _ hblkg _ _ _ _ hkg
    · exact hfragg.rdests _ _ hblkg _ _ _ _ _ hkg
    · exact hfragg.sdests _ _ hblkg _ _ _ _ hkg
  obtain ⟨b, hbc⟩ := hinvg.cell l hcl
  obtain ⟨-, old, ho, hcvo⟩ := hinvg.live l b hbc
  have hulg : l ∉ g.lent := by
    refine hinvg.notLent ?_
    rcases hwt with ⟨callee, caps, u, hkg, -⟩ | ⟨hh, hd, u, hkg, -⟩ | ⟨kl, arg, u, hh, hd, hkg, -⟩ |
      ⟨sc, sd, u, hkg, -⟩ <;> exact hfragg.udests _ _ hblkg _ (by rw [hkg]; rfl)
  -- No cell of the callee is a cell of the caller or of a frame below it.
  have hsubm : ∀ w ∈ (SFrame.code g :: rest), w ∈ s.frames := fun w hw => by
    rw [hfr]; exact List.mem_cons_of_mem _ (List.mem_append_right ms hw)
  have hd0 : List.Pairwise Disj (SFrame.code f :: SFrame.code g :: rest) :=
    (hfr ▸ hd).sublist (List.Sublist.cons_cons _ (List.sublist_append_right ms _))
  have hdf : ∀ w ∈ (SFrame.code g :: rest), Disj (.code f) w := (List.pairwise_cons.mp hd0).1
  have hdg' : ∀ w ∈ rest, Disj (.code g) w :=
    (List.pairwise_cons.mp (List.pairwise_cons.mp hd0).2).1
  have hnf : ∀ (w : SFrame), w ∈ (SFrame.code g :: rest) → ∀ (l' : LocalId) (x : Addr),
      w.cellOf l' = some x → x ∉ ownList (storeCell s a .moved) bd f ∧ x ≠ a := by
    intro w hw l' x hx
    refine ⟨fun hm => ?_, fun he' => ?_⟩
    · obtain ⟨j, hjf, hj⟩ := mem_ownList_fg hm
      exact hdf w hw j l' x (ownCell_code (hinv.notLent (upvarL_of_foreign hjf)) hj) hx
    · subst he'; exact hdf w hw bd.ret l' x (ownCell_code (hinv.notLent hfrag.uret) ha) hx
  have hgb := hnf (.code g) (List.mem_cons_self ..) l b ((cellOf_code g l b).mpr hbc)
  -- The same for the frames of the other tasks.
  have hnfR : ∀ (w : SFrame), w ∈ (SFrame.code g :: rest) ++ taskFrames s → ∀ (l' : LocalId)
      (x : Addr), w.cellOf l' = some x → x ∉ ownList (storeCell s a .moved) bd f ∧ x ≠ a := by
    intro w hw l' x hx
    rcases List.mem_append.mp hw with hw | hw
    · exact hnf w hw l' x hx
    refine ⟨fun hm => ?_, fun he' => ?_⟩
    · obtain ⟨j, hj⟩ := mem_ownList hm
      exact hO.not_frame hw hx (by rw [hfr]; exact List.mem_cons_self ..) j
        ((cellOf_code f j x).mpr hj)
    · subst he'
      exact hO.not_frame hw hx (by rw [hfr]; exact List.mem_cons_self ..) bd.ret
        ((cellOf_code f _ x).mpr ha)
  -- The end of the callee drops its own cells: no cell of a frame below is one of
  -- them or one of their buffers.
  have hax : a < s.heap.size := addr_lt hinv ha
  have hca : IsCell s a := isCell_top hinv.top ha
  have ht1 : TopIs (storeCell s a .moved) f := topIs_storeCell s f a .moved hinv.top
  have hown1 : OwnInv (storeCell s a .moved) :=
    own_store_flat hinv.own hca hax flat_moved
  have hcl1 : ∀ x ∈ ownList (storeCell s a .moved) bd f, IsCell (storeCell s a .moved) x :=
    fun x hx => by obtain ⟨j, hj⟩ := mem_ownList hx; exact isCell_top ht1 hj
  have hnd1 : (ownList (storeCell s a .moved) bd f).Nodup := ownList_nodup hinv.distinct
  have hcb : ∀ x, IsCell (storeCell s a .moved) x → ∀ y ∈ ownList (storeCell s a .moved) bd f,
      x ∉ bufsAt (storeCell s a .moved).heap y :=
    fun x hx y hy hm => (hown1.out y x (hcl1 y hy) hm).1 hx
  have hcs : ∀ w ∈ (SFrame.code g :: rest), ∀ (l' : LocalId) (x : Addr), w.cellOf l' = some x →
      IsCell (storeCell s a .moved) x :=
    fun w hw l' x hx => .inl ⟨w, hsubm w hw, l', hx⟩
  have hcsR : ∀ w ∈ (SFrame.code g :: rest) ++ taskFrames s, ∀ (l' : LocalId) (x : Addr),
      w.cellOf l' = some x → IsCell (storeCell s a .moved) x := by
    intro w hw l' x hx
    rcases List.mem_append.mp hw with hw | hw
    · exact hcs w hw l' x hx
    · exact .inr ⟨w, List.mem_append_right _ hw, l', hx⟩
  obtain ⟨fs, hfs⟩ := hinv.top
  rw [hfr] at hfs; cases hfs
  -- The state after the pop, before the store of the result.
  let P := popState (storeCell s a .moved) bd f (.code g :: rest)
  have hPh : ∀ x : Addr, x ∉ ownList (storeCell s a .moved) bd f → x ≠ a →
      (∀ y ∈ ownList (storeCell s a .moved) bd f, x ∉ bufsAt (storeCell s a .moved).heap y) →
      P.heap[x]? = s.heap[x]? := by
    intro x hx hxa hxb
    show (endState (storeCell s a .moved) (ownList (storeCell s a .moved) bd f)).heap[x]? = _
    rw [heap_endState _ _ _ hx hxb]
    have hne : ¬ a = x := fun h => hxa h.symm
    simp only [storeCell, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds, hne,
      ↓reduceIte]
  -- An address that is not a callee cell, not `a`, and not a buffer of another
  -- callee cell keeps its value.
  have hPh' : ∀ x : Addr, x ∉ ownList (storeCell s a .moved) bd f → x ≠ a →
      (∀ y ∈ ownList (storeCell s a .moved) bd f, y ≠ a → x ∉ bufsAt s.heap y) →
      P.heap[x]? = s.heap[x]? := by
    intro x hx hxa hxb
    refine hPh x hx hxa fun y hy hm => ?_
    have hyc : IsCell s y := by obtain ⟨j, hj⟩ := mem_ownList hy; exact isCell_top ⟨_, hfr⟩ hj
    by_cases e : y = a
    · subst e
      have h0 : (storeCell s y .moved).heap[y]? = some (some .moved) := by
        rw [heap_storeCell s y y _ hax]; simp
      rw [bufsAt_some h0 (flat_tree _ flat_moved)] at hm
      cases hm
    · rw [bufsAt_store_other hinv.own hyc hca e] at hm
      exact hxb y hy e hm
  have hPk : P.kept = s.kept := by
    show (endState (storeCell s a .moved) (ownList (storeCell s a .moved) bd f)).kept = _
    rw [kept_endState]; rfl
  have hPc : P.capture = s.capture := by
    show (endState (storeCell s a .moved) (ownList (storeCell s a .moved) bd f)).capture = _
    rw [capture_endState]; rfl
  have hPs : P.heap.size = s.heap.size := by
    show (endState (storeCell s a .moved) (ownList (storeCell s a .moved) bd f)).heap.size = _
    rw [size_endState, storeCell_size]
  have hPf : P.frames = .code g :: rest := rfl
  have hncP : contFrames P = [] := by
    have e := endState_eq (storeCell s a .moved) (ownList (storeCell s a .moved) bd f)
    unfold contFrames at hnc ⊢
    show (endState (storeCell s a .moved) (ownList (storeCell s a .moved) bd f)).conts.toList.flatMap
      (freshFrT (endState (storeCell s a .moved) (ownList (storeCell s a .moved) bd f)).cur) = []
    rw [e]; exact hnc
  have htP : taskFrames P = taskFrames s := by
    show taskFrames (endState (storeCell s a .moved) (ownList (storeCell s a .moved) bd f)) = _
    rw [taskFrames_endState, taskFrames_storeCell]
  have frR : ∀ x, IsCell P x →
      ∃ w ∈ (SFrame.code g :: rest) ++ taskFrames s, ∃ l' : LocalId, w.cellOf l' = some x := by
    intro x hx
    have h := hx.frT hncP
    rwa [hPf, htP] at h
  have hPl : P.lins = s.lins := by
    show (endState (storeCell s a .moved) (ownList (storeCell s a .moved) bd f)).lins = _
    rw [lins_endState]; rfl
  have hPct : P.conts = s.conts := by
    show (endState (storeCell s a .moved) (ownList (storeCell s a .moved) bd f)).conts = _
    rw [endState_eq]; rfl
  have hPsc : P.scopes = s.scopes := by
    show (endState (storeCell s a .moved) (ownList (storeCell s a .moved) bd f)).scopes = _
    rw [endState_eq]; rfl
  have hPcur : P.cur = s.cur := by
    show (endState (storeCell s a .moved) (ownList (storeCell s a .moved) bd f)).cur = _
    rw [endState_eq]; rfl
  have hPtk : P.tasks = s.tasks := by
    show (endState (storeCell s a .moved) (ownList (storeCell s a .moved) bd f)).tasks = _
    rw [endState_eq]; rfl
  have hbP : b < P.heap.size := hPs ▸ addr_lt hinvg hbc
  -- The pop frees only cells of the callee: the buffers of the other cells stay.
  have hownP : OwnInv P := by
    refine own_change hown1 (fun x hx' => by
      obtain ⟨w, hw, l', hl'⟩ := frR _ hx'
      exact hcsR w hw l' x hl')
      (by rw [hPk]; rfl)
      (by show (endState (storeCell s a .moved) _).capture = _; rw [capture_endState])
      (by rw [hPs, storeCell_size]) (fun x hx => ?_) (by first | (apply linsUp_of_eq; rw [hPl]; done) | (apply linsUp_of_eq; rw [hPl]; rfl) | (rw [hPl]; exact Nat.le_refl _))
      (Nat.le_of_eq (by rw [hPct]; rfl))
    rcases heap_endState_ch _ _ x hx with h | ⟨y, hy, hm⟩
    · refine ⟨fun hx' => ?_, Or.inl (hcl1 x h)⟩
      obtain ⟨w, hw, l', hl'⟩ := frR _ hx'
      exact (hnfR w hw l' x hl').1 h
    · refine ⟨fun hx' => ?_, Or.inr ⟨y, hcl1 y hy, fun hy' => ?_, hm⟩⟩
      · obtain ⟨w, hw, l', hl'⟩ := frR _ hx'
        exact hcb x (hcsR w hw l' x hl') y hy hm
      · obtain ⟨w, hw, l', hl'⟩ := frR _ hy'
        exact (hnfR w hw l' y hl').1 hy
  have hcbP : IsCell P b := .inl ⟨.code g, List.mem_cons_self .., l, (cellOf_code g l b).mpr hbc⟩
  have ho2 : P.heap[b]? = some (some old) := by
    rw [hPh b hgb.1 (fun e => hgb.2 e)
      (hcb b (hcs _ (List.mem_cons_self ..) l b ((cellOf_code g l b).mpr hbc)))]
    exact ho
  refine (safe_congr _ _ s _ (run_step_code env s f _ bd blk hfr he hblk)).mpr ?_
  simp only [show ¬ f.stmt < blk.stmts.size by omega, ↓reduceDIte, hk]
  refine safe_mono _ s _ _ (return_drop env bd s f g rest a v l b old n ms hms hfr he ha hv hown1 hcl1
    hnd1 (ownList_noTask hinv a hax ha (hfrag.noTskAtRet hblk hc0 hk)) hchg hpg (plain_of_inv hinvg hbc) ho2 hownP hrg) ?_
  rintro _ s' ⟨htop, hheap, hkept, hcapt, htl, hli, hcm⟩
  have hcmC : ContsSame s s' := (tmDelM_conts ms s).trans hcm.conts
  have hcmS : ScopesKeep s s' := (tmDelM_scopes ms s).trans hcm.scopesLe
  have hcmN : s.nextId ≤ s'.nextId := tmDelM_nextId ms s ▸ hcm.nextId
  have hcmZ : s.sims.size ≤ s'.sims.size := by have := hcm.simsLe; rwa [tmDelM_sims] at this
  obtain ⟨xs, hxs⟩ := htop
  rw [hxs] at htl; simp only [List.tail_cons] at htl; subst htl
  have hfrP := freed_dropBufs P.heap P b
  have hsh : ∀ x : Addr, x ≠ b → IsCell P x → x ∉ ownList (storeCell s a .moved) bd f → x ≠ a →
      (∀ y ∈ ownList (storeCell s a .moved) bd f, x ∉ bufsAt (storeCell s a .moved).heap y) →
      s'.heap[x]? = s.heap[x]? := by
    intro x hxb hxc hx hxa hbx
    have hxB : x ∉ bufsAt P.heap b := fun hm => (hownP.out b x hcbP hm).1 hxc
    rw [hheap, storeCell_heap, hfrP.2.2 x]
    have hne : ¬ b = x := fun h => hxb h.symm
    simp only [hne, not_mem_dropAt hxB, ↓reduceIte]
    exact hPh x hx hxa hbx
  have hks : s'.kept.size ≤ s'.heap.size := by
    rw [hkept, hheap]
    show s.kept.size ≤ (storeCell (dropBufs P.heap P b) b v).heap.size
    rw [storeCell_size, hfrP.2.1]
    exact Nat.le_trans hinv.ksz (Nat.le_of_eq hPs.symm)
  -- The caller at its next block.
  obtain ⟨t, ht, hsub⟩ := hsucc n hn1
  obtain ⟨-, -, hisucc⟩ := (hbeg ▸ hfragg.init.2.2 g.block hltg) i0g hi0g
  obtain ⟨t', ht', -, hsub'⟩ := hisucc n hn1
  have hnl : n < bdg.blocks.size := hfragg.cells.1 ▸ lt_of_getElem? ht
  have hncl : bdg.blocks[n].cleanup = false := by
    obtain ⟨b', hb', hc'⟩ := (hfragg.blocks g.block blkg c0g i0g hblkg hc0g hi0g hclg).2.2.1 n
      hn2
    rw [Array.getElem?_eq_getElem hnl] at hb'; cases hb'; exact hc'
  rw [Body.blockOps, run_append, run_usesOnly _ _ hug, ← stmtsOps_all] at hsub
  rw [Body.initBlockOps, run_append, ← stmtsInit_all, hedge] at hsub'
  -- A cell of a parent task at its `fork` mark keeps its value and its buffers (stage C2).
  have hobP : OthersHoldB s P := by
    intro b hb
    refine ⟨hb.congr hPcur hPtk (.of_eq hPsc), fun _ => ?_⟩
    have hbc : IsCell s b := hb.isCell
    have hmf : SFrame.code f ∈ s.frames ++ contFrames s := by
      rw [hfr]; exact List.mem_append_left _ (List.mem_cons_self ..)
    have hyc : ∀ y ∈ ownList (storeCell s a .moved) bd f, IsCell s y := fun y hy => by
      obtain ⟨j, hj⟩ := mem_ownList hy; exact isCell_top ⟨_, hfr⟩ hj
    have hnb : b ∉ ownList (storeCell s a .moved) bd f := fun hm => by
      obtain ⟨j, hj⟩ := mem_ownList hm
      exact ForkHeld.ne_run hO hmf ((cellOf_code f j b).mpr hj) hb rfl
    have hba : b ≠ a := ForkHeld.ne_run hO hmf ((cellOf_code f _ a).mpr ha) hb
    have e1 : P.heap[b]? = s.heap[b]? :=
      hPh' b hnb hba fun y hy _ hm => (hinv.own.out y b (hyc y hy) hm).1 hbc
    refine ⟨keeps_of_eq e1, bufKeep_of_same hinv.own hbc e1 fun x hx => hPh' x ?_ ?_ ?_⟩
    · exact fun hm => (hinv.own.out b x hbc hx).1 (hyc x hm)
    · exact fun e => (hinv.own.out b x hbc hx).1 (e ▸ hca)
    · intro y hy _ hm
      exact hinv.own.disj b y hbc (hyc y hy) (fun e => hnb (e ▸ hy)) x hx hm
  have h1 : FrameInv tys bdg P g (c0g.run (stmtsOps bdg blkg blkg.stmts.size))
      ((i0g.run (stmtsInit blkg blkg.stmts.size)).run (args.toList.flatMap Operand.initOps)) := by
    refine inv_keepB (s' := P) (hsc := ScopesKeep.of_eq hPsc hPcur (.of_eq hPtk))
      (hbs := fun he => absurd he (erefFreeL_none (erefFreeL_mono
        (herg bdg blkg c0g i0g hbg hblkg hc0g hi0g) fun x hx => has_of_initOps _ _ x hx)))
      (hot := fun _ => hobP)
      hinvg ⟨xs, rfl⟩ ?_
      (by rw [hPk]; exact Nat.le_trans hinv.ksz (Nat.le_of_eq hPs.symm)) rfl ?_ hownP ?_
    rotate_left 2
    · -- A capture cell is not a cell, nor a buffer of a cell: it keeps its value.
      intro x hx
      have hnc : ¬ IsCell s x := fun h => by rw [hinv.own.capC x h] at hx; cases hx
      refine ⟨keeps_of_eq ?_, by rw [hPc]; exact hx⟩
      refine hPh' x (fun hm => hnc ?_) (fun e => hnc (e ▸ hca)) fun y hy _ hm => ?_
      · obtain ⟨j, hj⟩ := mem_ownList hm; exact isCell_top ⟨_, hfr⟩ hj
      · have hyc : IsCell s y := by
          obtain ⟨j, hj⟩ := mem_ownList hy; exact isCell_top ⟨_, hfr⟩ hj
        have h0 := hinv.own.capB y x hyc hm
        rw [hx] at h0; cases h0
    · intro l' x hx
      have := hnf (.code g) (List.mem_cons_self ..) l' x ((cellOf_code g l' x).mpr hx)
      exact ⟨keeps_of_eq (hPh x this.1 this.2
        (hcb x (hcs _ (List.mem_cons_self ..) l' x ((cellOf_code g l' x).mpr hx)))), by rw [hPk]⟩
    · intro w hw l' x hx
      have := hnf w (List.mem_cons_of_mem _ hw) l' x hx
      exact keeps_of_eq (hPh x this.1 this.2 (hcb x (hcs w (List.mem_cons_of_mem _ hw) l' x hx)))
  have hlsz : l < ((i0g.run (stmtsInit blkg blkg.stmts.size)).run
      (args.toList.flatMap Operand.initOps)).size := by
    rw [← hinvg.fsz]; exact lt_of_getElem? hbc
  have hit : itrFree tys bdg ((i0g.run (stmtsInit blkg blkg.stmts.size)).run
      (args.toList.flatMap Operand.initOps)) l = true :=
    itrFree_mono (hfragg.idests g.block blkg i0g hblkg hi0g l (wterm_termDest hwt))
      (has_of_initOps _ _)
  -- The store of the result to the caller's cell.
  have h2 : FrameInv tys bdg (storeCell (dropBufs P.heap P b) b v) g
      (c0g.run (stmtsOps bdg blkg blkg.stmts.size))
      (((i0g.run (stmtsInit blkg blkg.stmts.size)).run
        (args.toList.flatMap Operand.initOps)).run (setOps l)) := by
    rcases hV with ⟨k, hkl, hvk⟩ | ⟨e, b0, hel, rfl⟩ | ⟨k, hkl, hvk, hlv⟩ | ⟨t, htk, rfl, hrt⟩ |
      ⟨k, hkl, hvk, hwl⟩
    rotate_right 3
    · -- A linear struct (M8): the old value of the cell is data, so nothing is freed.
      obtain ⟨-, old', ho', hcv⟩ := h1.live l b hbc
      rw [ho2] at ho'; cases ho'
      have hown := (linOf_own hkl).1
      have hB : bufsAt P.heap b = [] :=
        bufsAt_some ho2 (flat_tree _ (hcv.flat' hkl))
      have hdrop : dropBufs P.heap P b = P := by simp [dropBufs, dropAt_nil hB]
      rw [hdrop]
      -- The id of the result was in the result cell `a` only, which the pop ended.
      refine storeOwn_inv h1 l b hbc k hown v hvk (flat_of_linOf hkl hvk) hlsz hit (fun m hm => ?_)
        (linLive_of_eq hPl hlv)
      have hma : cellId s.heap a = some m := by rw [cellId_some hv]; exact hm
      refine ⟨by rw [hPl]; exact hinv.own.lid a m hca hma, fun c hc _ hcm => ?_,
        (by rw [hPl]; exact hinv.own.lflag a m hca hma)⟩
      obtain ⟨w, hw, l', hl'⟩ := frR _ hc
      have hn := hnfR w hw l' c hl'
      have e : P.heap[c]? = s.heap[c]? := hPh c hn.1 hn.2 (hcb c (hcsR w hw l' c hl'))
      rw [cellId_congr e] at hcm
      exact hn.2 (hinv.own.luniq c a m (hcsR w hw l' c hl') hca hcm hma)
    · -- A task handle (step T): the old value of the cell is flat or a task handle, so
      -- nothing is freed.
      have hB : bufsAt P.heap b = [] := by
        rcases h1.tsks.3 l b old htk hbc ho2 with hf | ⟨t', rfl⟩
        · exact bufsAt_some ho2 (flat_tree _ hf)
        · exact bufsAt_task ho2
      have hdrop : dropBufs P.heap P b = P := by simp [dropBufs, dropAt_nil hB]
      rw [hdrop]
      exact store_tsk_inv h1 l b hbc htk hcl t hlsz
        (hrt.keep (ScopesKeep.of_eq hPsc hPcur (.of_eq hPtk)))
    · -- A value of an owning shape (stage O3): its buffers were the buffers of the
      -- result cell `a`.
      have hown0 := hinv.own
      rcases hown0.treeC a hca _ hv with ⟨bx, hbx⟩ | ⟨tk, htk⟩
      rotate_left
      · exact absurd htk (valOk_own_notTask hkl hvk tk)
      have hbA : bufsAt s.heap a = bx := bufsAt_some hv hbx
      have hout : ∀ y ∈ bx, ¬ IsCell s y ∧ y < s.heap.size ∧ s.kept.getD y false = false :=
        fun y hy => hown0.out a y hca (hbA ▸ hy)
      -- A buffer of `a` or of a cell of the caller (or below) keeps its value in `P`.
      have hkeep : ∀ x, ¬ IsCell s x → (x ∈ bx ∨ ∃ w ∈ (SFrame.code g :: xs) ++ taskFrames s, ∃ (l' : LocalId)
          (z : Addr), w.cellOf l' = some z ∧ x ∈ bufsAt s.heap z) → P.heap[x]? = s.heap[x]? := by
        intro x hxc hx
        refine hPh' x (fun hm => hxc ?_) (fun e => hxc (e ▸ hca)) fun y hy hya hm => ?_
        · obtain ⟨j, hj⟩ := mem_ownList hm; exact isCell_top ⟨_, hfr⟩ hj
        · have hyc : IsCell s y := by
            obtain ⟨j, hj⟩ := mem_ownList hy; exact isCell_top ⟨_, hfr⟩ hj
          rcases hx with hx | ⟨w, hw, l', z, hz, hxz⟩
          · exact hown0.disj a y hca hyc (Ne.symm hya) x (hbA ▸ hx) hm
          · have hzc : IsCell s z := (hcsR w hw l' z hz)
            have hzy : z ≠ y := fun e => (hnfR w hw l' z hz).1 (e ▸ hy)
            exact hown0.disj z y hzc hyc hzy x hxz hm
      have hx : treeBufs P.heap treeDepth v = some bx :=
        treeBufs_congr _ _ _ _ _ hbx fun y hy => hkeep y (hout y hy).1 (Or.inl hy)
      refine store_own_inv h1 l b hbc k hkl hlsz hit v hvk hwl bx hx (hbA ▸ hown0.nodup a hca) ?_ ?_
        (fun y hy => by rw [hPc]; exact hown0.capB a y hca (hbA ▸ hy))
        (fun y hy _ xs hxs => hown0.elemF hca (hbA ▸ hy) (hown0.tagsFlat hca hv hvk (ownOf_spec hkl).2.2.2)
          (by rw [hkeep y (hout y hy).1 (Or.inl hy)] at hxs; exact hxs))
      · -- No cell of `P` owns a buffer of `bx`.
        intro z hz y hy hm
        obtain ⟨w, hw, l', hl'⟩ := frR _ hz
        have hzc : IsCell s z := hcsR w hw l' z hl'
        have hza : z ≠ a := (hnfR w hw l' z hl').2
        have hzP : P.heap[z]? = s.heap[z]? :=
          hPh z (hnfR w hw l' z hl').1 hza (hcb z (hcsR w hw l' z hl'))
        have hBz : bufsAt P.heap z = bufsAt s.heap z := by
          unfold bufsAt
          rw [hzP]
          split
          · rename_i u hu
            rcases hown0.treeC z hzc u hu with ⟨cs, hcs'⟩ | ⟨tk, htk⟩
            rotate_left
            · subst htk; simp [treeBufs, treeDepth]
            rw [hcs', treeBufs_congr _ _ _ _ _ hcs' fun x hx => hkeep x
              (hown0.out z x hzc (bufsAt_some hu hcs' ▸ hx)).1
              (Or.inr ⟨w, hw, l', z, hl', bufsAt_some hu hcs' ▸ hx⟩)]
          · rfl
        rw [hBz] at hm
        exact hown0.disj a z hca hzc (Ne.symm hza) y (hbA ▸ hy) hm
      · intro y hy
        obtain ⟨o1, o2, o3⟩ := hout y hy
        refine ⟨fun hy' => ?_, hPs ▸ o2, by rw [hPk]; exact o3⟩
        obtain ⟨w, hw, l', hl'⟩ := frR _ hy'
        exact o1 (hcsR w hw l' y hl')
    · -- A value of a kind: the old value of the cell is flat, so nothing is freed.
      obtain ⟨-, old', ho', hcv⟩ := h1.live l b hbc
      rw [ho2] at ho'; cases ho'
      have hB : bufsAt P.heap b = [] :=
        bufsAt_some ho2 (flat_tree _ (hcv.flat (vecOf_of_kind hkl) (ownOf_of_kind hkl) (fnOf_of_kind hkl) (tskOf_of_kind hkl)))
      have hdrop : dropBufs P.heap P b = P := by simp [dropBufs, dropAt_nil hB]
      rw [hdrop]
      exact store_inv h1 l b hbc k hkl v hvk hlsz
    · -- A `Vec`: its buffers were the buffers of the result cell `a`.
      have hown0 := hinv.own
      rcases hown0.treeC a hca _ hv with ⟨bx, hbx⟩ | ⟨tk, htk⟩
      rotate_left
      · cases htk
      have hbA : bufsAt s.heap a = bx := bufsAt_some hv hbx
      have hout : ∀ y ∈ bx, ¬ IsCell s y ∧ y < s.heap.size ∧ s.kept.getD y false = false :=
        fun y hy => hown0.out a y hca (hbA ▸ hy)
      -- A buffer of `a` or of a cell of the caller (or below) keeps its value in `P`.
      have hkeep : ∀ x, ¬ IsCell s x → (x ∈ bx ∨ ∃ w ∈ (SFrame.code g :: xs) ++ taskFrames s, ∃ (l' : LocalId)
          (z : Addr), w.cellOf l' = some z ∧ x ∈ bufsAt s.heap z) → P.heap[x]? = s.heap[x]? := by
        intro x hxc hx
        refine hPh' x (fun hm => hxc ?_) (fun e => hxc (e ▸ hca)) fun y hy hya hm => ?_
        · obtain ⟨j, hj⟩ := mem_ownList hm; exact isCell_top ⟨_, hfr⟩ hj
        · have hyc : IsCell s y := by
            obtain ⟨j, hj⟩ := mem_ownList hy; exact isCell_top ⟨_, hfr⟩ hj
          rcases hx with hx | ⟨w, hw, l', z, hz, hxz⟩
          · exact hown0.disj a y hca hyc (Ne.symm hya) x (hbA ▸ hx) hm
          · have hzc : IsCell s z := (hcsR w hw l' z hz)
            have hzy : z ≠ y := fun e => (hnfR w hw l' z hz).1 (e ▸ hy)
            exact hown0.disj z y hzc hyc hzy x hxz hm
      have hx : treeBufs P.heap treeDepth (.vec b0 (some e)) = some bx :=
        treeBufs_congr _ _ _ _ _ hbx fun y hy => hkeep y (hout y hy).1 (Or.inl hy)
      refine store_vec_inv h1 l b hbc e hel hlsz hit b0 bx hx (hbA ▸ hown0.nodup a hca) ?_ ?_
        (fun y hy => by rw [hPc]; exact hown0.capB a y hca (hbA ▸ hy))
        (fun y hy _ xs hxs => hown0.elemF hca (hbA ▸ hy) (hown0.tagsFlat_vec hca hv (vecOf_flat hel))
          (by rw [hkeep y (hout y hy).1 (Or.inl hy)] at hxs; exact hxs))
      · -- No cell of `P` owns a buffer of `bx`.
        intro z hz y hy hm
        obtain ⟨w, hw, l', hl'⟩ := frR _ hz
        have hzc : IsCell s z := hcsR w hw l' z hl'
        have hza : z ≠ a := (hnfR w hw l' z hl').2
        have hzP : P.heap[z]? = s.heap[z]? :=
          hPh z (hnfR w hw l' z hl').1 hza (hcb z (hcsR w hw l' z hl'))
        have hBz : bufsAt P.heap z = bufsAt s.heap z := by
          unfold bufsAt
          rw [hzP]
          split
          · rename_i u hu
            rcases hown0.treeC z hzc u hu with ⟨cs, hcs'⟩ | ⟨tk, htk⟩
            rotate_left
            · subst htk; simp [treeBufs, treeDepth]
            rw [hcs', treeBufs_congr _ _ _ _ _ hcs' fun x hx => hkeep x
              (hown0.out z x hzc (bufsAt_some hu hcs' ▸ hx)).1
              (Or.inr ⟨w, hw, l', z, hl', bufsAt_some hu hcs' ▸ hx⟩)]
          · rfl
        rw [hBz] at hm
        exact hown0.disj a z hca hzc (Ne.symm hza) y (hbA ▸ hy) hm
      · intro y hy
        obtain ⟨o1, o2, o3⟩ := hout y hy
        refine ⟨fun hy' => ?_, hPs ▸ o2, by rw [hPk]; exact o3⟩
        obtain ⟨w, hw, l', hl'⟩ := frR _ hy'
        exact o1 (hcsR w hw l' y hl')
  have h3 := inv_move (s' := s')
    (g := { g with pending := none, chain := false, block := n, stmt := 0 })
    (hfh := fun _ x h => hcm.forkHeld x ((tmDelM_forkHeld ms s x).mpr
      ((forkHeld_dropBufs.mp (forkHeld_storeCell.mp h)).congr hPcur.symm hPtk.symm
        (.of_eq hPsc.symm))))
    h2 ⟨xs, hxs⟩ rfl rfl rfl hheap (by rw [hkept, ← hPk]; show _ = (dropBufs P.heap P b).kept; rw [hfrP.1])
    (by rw [hcapt, ← hPc]; show _ = (dropBufs P.heap P b).capture; rw [hfrP.1]) (by rw [hxs]; show _ = (dropBufs P.heap P b).frames.tail; rw [hfrP.1]; rfl)
    (by rw [hli, ← hPl]; show _ = (dropBufs P.heap P b).lins; rw [hfrP.1])
    (by
      refine ContsSame.trans (contsSame_of_eq ?_
        (by rw [taskFrames_storeCell, taskFrames_dropBufs, htP])
        (by simp [storeCell, cur_dropBufs, hPcur])) hcmC
      simp only [storeCell, conts_dropBufs]
      show s.conts = (endState (storeCell s a .moved) _).conts
      rw [endState_eq]; rfl)
    (hsc := ScopesKeep.trans (ScopesKeep.of_eq (by simp [storeCell, scopes_dropBufs, hPsc])
      (by simp [storeCell, cur_dropBufs, hPcur]) (.of_eq (by simp [storeCell, tasks_dropBufs, hPtk])))
      hcmS)
  have htc := hfragg.tedges g.block blkg c0g hblkg hc0g n hn1 t ht
  rw [Body.blockOps, run_append, run_usesOnly _ _ hug, ← stmtsOps_all] at htc
  have h4 := inv_sub h3 hsub hsub' (hfragg.closed n t' ht') htc
  -- A cell of a frame below the caller keeps its value.
  have hkx : ∀ w ∈ xs, ∀ (l' : LocalId) (x : Addr), w.cellOf l' = some x →
      Keeps s s' x ∧ s'.kept.getD x false = s.kept.getD x false := by
    intro w hw l' x hx
    have hn := hnf w (List.mem_cons_of_mem _ hw) l' x hx
    have hxb : x ≠ b := fun e => hdg' w hw l l' x (ownCell_code hulg (e ▸ hbc)) hx
    exact ⟨keeps_of_eq (hsh x hxb (.inl ⟨w, List.mem_cons_of_mem _ hw, l', hx⟩) hn.1 hn.2
      (hcb x (hcs w (List.mem_cons_of_mem _ hw) l' x hx))), by rw [hkept]⟩
  -- A capture cell keeps its value and its flag: it is not a cell, nor a buffer of a cell.
  have hkc : ∀ x : Addr, s.capture.getD x false = true →
      Keeps s s' x ∧ s'.capture.getD x false = true := by
    intro x hx
    have hnc : ¬ IsCell s x := fun h => by rw [hinv.own.capC x h] at hx; cases hx
    have hxb : x ≠ b := fun e =>
      hnc (e ▸ hcs _ (List.mem_cons_self ..) l b ((cellOf_code g l b).mpr hbc))
    have hxB : x ∉ bufsAt P.heap b := fun hm => by
      have h0 := hownP.capB b x hcbP hm
      rw [hPc, hx] at h0; cases h0
    refine ⟨keeps_of_eq ?_, by rw [hcapt]; exact hx⟩
    rw [hheap, storeCell_heap, hfrP.2.2 x]
    have hne : ¬ b = x := fun h => hxb h.symm
    simp only [hne, not_mem_dropAt hxB, ↓reduceIte]
    refine hPh' x (fun hm => hnc ?_) (fun e => hnc (e ▸ hca)) fun y hy _ hm => ?_
    · obtain ⟨j, hj⟩ := mem_ownList hm; exact isCell_top ⟨_, hfr⟩ hj
    · have hyc : IsCell s y := by
        obtain ⟨j, hj⟩ := mem_ownList hy; exact isCell_top ⟨_, hfr⟩ hj
      have h0 := hinv.own.capB y x hyc hm
      rw [hx] at h0; cases h0
  have hmf : MarkFrom s s' := by
    refine markFrom_sub (fun w hw => ?_) (fun x hx => ?_)
    · rw [hxs, hcmC.frames] at hw
      rcases List.mem_append.mp hw with hw | hw
      · rcases List.mem_cons.mp hw with rfl | hw
        · exact .inl rfl
        · refine .inr (List.mem_append_left _ ?_)
          rw [hfr]
          exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ hw))
      · exact .inr (List.mem_append_right _ hw)
    · by_cases hx' : x ∈ s'.expired
      · exact .inl hx'
      · refine .inr ?_
        obtain ⟨th, hth⟩ := tmDelM_exp ms s x hx (by rw [← hcm.expired]; exact hx')
        refine ⟨th, mem_flatU.mpr (.inl (List.mem_append_left _ ?_))⟩
        rw [hfr]
        exact List.mem_cons_of_mem _ (List.mem_append_left _ hth)
  have hOS : OthersStep s s' := by
    refine ⟨fun w hw _ l' x hx => ?_, fun w hw l' x hx => ?_, ⟨hkc, Nat.le_of_eq hcmC.1.symm, hcmN, fun _ _ h => h.keep hcmC, hcmS, hcmZ, hcmC.templEq, hcmC.kmineA⟩, hmf⟩
    · have hn := hnfR w (List.mem_append_right _ hw) l' x hx
      have hxb : x ≠ b := fun e => hO.not_frame hw hx (hsubm _ (List.mem_cons_self ..)) l
        ((cellOf_code g l x).mpr (e ▸ hbc))
      refine ⟨keeps_of_eq (hsh x hxb (.inr ⟨w, List.mem_append_right _ (htP ▸ hw), l', hx⟩) hn.1 hn.2
        (hcb x (hcsR w (List.mem_append_right _ hw) l' x hx))), by rw [hkept],
        linKeepAt_of_eq (by rw [hli, ← hPl]), fun y hy => ?_⟩
      -- A buffer of a cell of another task is not freed and not written.
      have hxc : IsCell s x := .inr ⟨w, List.mem_append_right _ hw, l', hx⟩
      have hxP : IsCell P x := .inr ⟨w, List.mem_append_right _ (htP ▸ hw), l', hx⟩
      have hkB : ∀ y', y' ∈ bufsAt s.heap x → P.heap[y']? = s.heap[y']? := by
        intro y' hy'
        have hnc := (hinv.own.out x y' hxc hy').1
        refine hPh' y' (fun hm => hnc ?_) (fun e => hnc (e ▸ hca)) fun z hz hza hm => ?_
        · obtain ⟨j, hj⟩ := mem_ownList hm; exact isCell_top ⟨_, hfr⟩ hj
        · have hzc : IsCell s z := by
            obtain ⟨j, hj⟩ := mem_ownList hz; exact isCell_top ⟨_, hfr⟩ hj
          exact hinv.own.disj x z hxc hzc (fun e => hn.1 (e ▸ hz)) y' hy' hm
      have hxs0 : P.heap[x]? = s.heap[x]? := hPh x hn.1 hn.2
        (hcb x (hcsR w (List.mem_append_right _ hw) l' x hx))
      have hBx : bufsAt P.heap x = bufsAt s.heap x := by
        unfold bufsAt
        rw [hxs0]
        split
        · rename_i u hu
          rcases hinv.own.treeC x hxc u hu with ⟨cs, hcs'⟩ | ⟨tk, htk⟩
          rotate_left
          · subst htk; simp [treeBufs, treeDepth]
          rw [hcs', treeBufs_congr _ _ _ _ _ hcs' fun y' hy' =>
            hkB y' (bufsAt_some hu hcs' ▸ hy')]
        · rfl
      have hyP : y ∈ bufsAt P.heap x := hBx ▸ hy
      have hyb : y ≠ b := fun e => (hownP.out x y hxP hyP).1 (e ▸ hcbP)
      have hyB : y ∉ bufsAt P.heap b := hownP.disj x b hxP hcbP hxb y hyP
      refine keeps_of_eq ?_
      rw [hheap, storeCell_heap, hfrP.2.2 y]
      have hne : ¬ b = y := fun h => hyb h.symm
      simp only [hne, not_mem_dropAt hyB, ↓reduceIte]
      exact hkB y hy
    · have hc' : contFrames s' = contFrames s := by rw [hcmC.frames]
      rw [hxs, hc'] at hw
      rcases List.mem_append.mp hw with hw | hw
      · rcases List.mem_cons.mp hw with rfl | hw
        · exact .inl ⟨.code g, List.mem_append_left _ (hsubm _ (List.mem_cons_self ..)), l',
            (cellOf_code g l' x).mpr ((cellOf_code _ l' x).mp hx)⟩
        · exact .inl ⟨w, List.mem_append_left _ (hsubm _ (List.mem_cons_of_mem _ hw)), l', hx⟩
      · exact .inl ⟨w, List.mem_append_right _ hw, l', hx⟩
  have hne : n ≠ bdg.entry := fun e => hfragg.entry _ _ hblkg (by
    show bdg.entry ∈ blkg.term.kind.succs
    rw [← e]; exact hn1)
  -- The caller in its resume region keeps its continuation cell: the result goes to
  -- another cell.
  have htk' : TopKont env s' { g with pending := none, chain := false, block := n, stmt := 0 } xs := by
    refine ⟨htkg.1.body rfl, ?_⟩
    intro k rest' hxs' bd' hbd' hK hr
    rw [hbg] at hbd'; cases hbd'
    have hr0 : (waitTop g).block ∈ resumeRegion bdg := by
      show pendNext g ∈ _; simp only [pendNext, hpg]; exact hr
    obtain ⟨hf, kl, t0, x, h1, h2, h3⟩ := htkg.2 k rest' hxs' bdg hbg hK hr0
    have hlk := region_wterm_dest hK hblkg hwt h1
    have hx := (cellOf_code g kl x).mpr h2
    have hn := hnf (.code g) (List.mem_cons_self ..) kl x hx
    have hxb : x ≠ b := fun e => hlk (hinvg.distinct l kl x (e ▸ hbc) h2)
    refine ⟨by simpa [waitTop, pendNext, hpg] using hf, kl, t0, x, h1, h2, ?_⟩
    rw [hsh x hxb (.inl ⟨.code g, List.mem_cons_self .., kl, hx⟩) hn.1 hn.2
      (hcb x (hcs (.code g) (List.mem_cons_self ..) kl x hx))]
    exact h3
  suffices h0 : StackInv0 env tys B ann s' from
    ⟨⟨⟨h0, hcm⟩, hOS⟩, .inr (preMoveS_top hxs hbg (.inl hne))⟩
  refine ⟨{ g with pending := none, chain := false, block := n, stmt := 0 }, xs, bdg, hxs, hBg,
    hbg, ⟨hbg, hrg, ⟨bdg.blocks[n], t, t', Array.getElem?_eq_getElem hnl, ht, ht', hncl,
      Nat.zero_le _, ?_⟩, htys, noGuard_start rfl⟩, rfl, ?_, ?_, ?_⟩
  · simp only [stmtsOps, stmtsInit, List.take_zero, List.flatMap_nil]
    exact h4
  · refine chain_keep (hob := othersHoldB_of_kept hinv.own hOS.1 (fun w hw => List.mem_append_left _ (by rw [otherTF_of_view hcm.1 hcm.conts.held, otherTF_tmDelM]; exact hw)) fun x h => hcm.forkHeld x ((tmDelM_forkHeld ms s x).mpr h)) xs g.body g.henv hcr hkx hkc hks h4.own
      (fun w hw => .inl (by rw [hxs]; exact List.mem_cons_of_mem _ hw)) (hsco := hcmS)
      (hrf := fun h => RootFits.of_eq h (hcm.rootOf.trans (tmDelM_rootOf ms s))) (hct := Nat.le_of_eq hcmC.1.symm) (hnid := hcmN)
      (hcs := fun _ _ h => h.keep hcmC) (hsz := hcmZ) (hkm := hcmC.kmine)
  · rw [hxs]
    exact List.pairwise_cons.mpr ⟨fun w hw => hdg' w hw,
      (List.pairwise_cons.mp (List.pairwise_cons.mp hd0).2).2⟩
  · refine ⟨views_keep (hvg bdg hbg) rfl (fun l' x hx => .inl ⟨l', hx⟩)
      (fun w hw y x hy => (hkx w hw y x hy).1) hkc (fun _ => othersHoldB_of_kept hinv.own hOS.1
        (fun w hw => List.mem_append_left _ (by rw [otherTF_of_view hcm.1 hcm.conts.held, otherTF_tmDelM]; exact hw))
        fun x h => hcm.forkHeld x ((tmDelM_forkHeld ms s x).mpr h)), .inl hne,
      fun p hp => Nat.lt_of_lt_of_le (hgid p hp) hcmN, hwog, htk'⟩

/-- The top frame returns through the clause mark of a continuation (stage MM): the
mark drops the record and its template. -/
def AtClauseRet (env : Env) (s : State) : Prop :=
  ∃ f k g rest bd blk, s.frames = .code f :: .clause k :: .code g :: rest ∧
    env.prog.bodies[f.body]? = some bd ∧ bd.blocks[f.block]? = some blk ∧
    f.stmt = blk.stmts.size ∧ blk.term.kind = .Return

/-- The top frame is the last frame and returns: the task ends (out of stage M5). -/
def LastReturn (env : Env) (s : State) : Prop :=
  ∃ f bd blk, s.frames = [.code f] ∧ env.prog.bodies[f.body]? = some bd ∧
    bd.blocks[f.block]? = some blk ∧ f.stmt = blk.stmts.size ∧ blk.term.kind = .Return

/-- `At` at the entry of body `cb` from a frame invariant with cells `C` and values `I`
that hold the cells and the values of the analyses at the entry. -/
theorem at_entryCI (env : Env) (tys : Tys) (cb : Body) (ca ia : CellAnn) (s : State)
    (g : Frame) (C I : Cells) (hb : env.prog.bodies[g.body]? = some cb) (hr : NoRegion env g.body)
    (htys : env.tys = tys) (hfrag : Frag tys cb ca ia) (hblk : g.block = cb.entry) (hst : g.stmt = 0)
    (hcl : ∀ blk, cb.blocks[cb.entry]? = some blk → blk.cleanup = false)
    (hC : ∀ t, Cells.Sub t cb.entryCells → Cells.Sub t C)
    (hI : ∀ t, Cells.Sub t cb.entryInit → Cells.Sub t I)
    (hCt : ∀ l, tskOf tys cb l = true → l ≠ cb.ret → C.has l = false)
    (hinv : FrameInv tys cb s g C I) :
    At env tys cb ca ia s g := by
  obtain ⟨t, ht, hsub⟩ := hfrag.cells.2.1
  obtain ⟨t', ht', hsub'⟩ := hfrag.init.2.1
  have hlt : cb.entry < cb.blocks.size := hfrag.cells.1 ▸ lt_of_getElem? ht
  refine ⟨hb, hr, ⟨cb.blocks[cb.entry], t, t', ?_, ?_, ?_, hcl _ (Array.getElem?_eq_getElem hlt),
    ?_, ?_⟩, htys, noGuard_start hst⟩
  · rw [hblk]; exact Array.getElem?_eq_getElem hlt
  · rw [hblk]; exact ht
  · rw [hblk]; exact ht'
  · rw [hst]; exact Nat.zero_le _
  · rw [hst]
    simp only [stmtsOps, stmtsInit, List.take_zero, List.flatMap_nil]
    exact inv_sub hinv (hC t hsub) (hI t' hsub') (hfrag.closed cb.entry t' ht')
      (fun l hk hc => by
        by_cases hne : l = cb.ret
        · subst hne; exact hfrag.tretE hk t ht
        · rw [hCt l hk hne] at hc; cases hc)

/-- A frame with no view and a body with no environment local has good views. -/
theorem viewsOk_nil {tys : Tys} {bd : Body} {s : State} {f : Frame} {fs : List SFrame}
    (hv : f.views = []) (he : ∀ l, isEnvL bd l = false) : ViewsOk tys bd s f fs := by
  refine ⟨⟨fun l hl => ?_, fun l c hl => ?_, fun l c hl => ?_⟩, fun l c hl => ?_, fun l c hl => ?_⟩
  · rw [he l] at hl; cases hl
  all_goals (rw [hv] at hl; cases hl)

/-- A `handle` (M9 part 1, step A) keeps the stack invariant: the frame waits under a
`handle` mark, and the frame of the handled body is on top at its entry. -/
theorem stack_handle (env : Env) (tys : Tys) (B : BodyId → Prop)
    (ann : BodyId → CellAnn × CellAnn) (hP : ProgFrag env tys B ann) (s : State) (f : Frame)
    (ws : List SFrame) (bd : Body) (hfr : s.frames = .code f :: ws) (hB : B f.body)
    (hb : env.prog.bodies[f.body]? = some bd) (hat : At env tys bd (ann f.body).1 (ann f.body).2 s f)
    (hch : f.chain = false) (hc : Chain env tys B ann s f.body f.henv ws)
    (hd : List.Pairwise Disj s.frames) (hvw : ViewsOk tys bd s f ws) (blk : Block)
    (hblk : bd.blocks[f.block]? = some blk) (hend : f.stmt = blk.stmts.size)
    (h : HandlerId) (dest : Place) (n : BlockId) (u : Option BlockId)
    (hk : blk.term.kind = .Handle h dest n u)
    (hnc : contFrames s = []) (hO : Others s) (hid : ∀ p ∈ f.henv, p.2 < s.nextId)
    (hfo : f.owned = []) (htk : TopKont env s f ws) :
    Safe (step env) s fun _ s' => ((StackInv0 env tys B ann s' ∧ CalmP s s') ∧ OthersStep s s') ∧
      FlowPM env tys s s' := by
  have htys := hat.tyEq
  obtain ⟨-, -, ⟨blk', c0, i0, hblk', hc0, hi0, hcl, -, hinv⟩, -⟩ := hat
  rw [hblk] at hblk'; cases hblk'
  rw [hend] at hinv
  have hlt0 : ∀ a, IsCell s a → a < s.heap.size := by
    rintro a (⟨w, hw, x, hx⟩ | ⟨w, hw, x, hx⟩)
    · rw [hfr] at hw
      rcases List.mem_cons.mp hw with rfl | hw'
      · exact addr_lt hinv ((cellOf_code f x a).mp hx)
      · exact chain_lt _ f.body hc w hw' x a hx
    · exact lt_park hnc hO hw hx
  obtain ⟨hd', cb, capL, hh, hproj, hBc, hok, hro, hus, hcls, -, hcret⟩ :=
    hP.handle f.body bd hB hb f.block blk c0 i0 hblk hc0 hi0 h dest n u hk
  have hlend : LendOk tys cb s f := lendOk_of_site hinv hvw.vals hus
  obtain ⟨l, pj⟩ := dest
  simp only at hproj
  subst hproj
  refine (safe_congr _ _ s _ (run_step_code env s f ws bd blk hfr hb hblk)).mpr ?_
  simp only [show ¬ f.stmt < blk.stmts.size by omega, ↓reduceDIte, hk]
  unfold Safe
  rw [run_handle env bd h ⟨l, #[]⟩ n u s f ws hd' cb capL hfr hh hok hlend.site
    fun p hp => (hcls p hp).imp fun _ hc => ⟨hc.1, (lendOk_of_site hinv hvw.vals hc.2).site⟩]
  dsimp only
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ :=
    handle_entry env tys s f ws ⟨l, #[]⟩ n hd' cb capL hfr hok hinv.ksz hinv.own hlt0 hlend
      (siteClauses env hd' f)
  have hcalm : Calm s (handleState s f ws ⟨l, #[]⟩ n hd' cb capL (siteClauses env hd' f)) :=
    calm_same (by simp [handleState, allocState, schedView]) (by simp [handleState, allocState])
      (by simp [handleState, allocState]) (by simp [handleState, allocState])
  generalize hR : handleState s f ws ⟨l, #[]⟩ n hd' cb capL (siteClauses env hd' f) = R at h1 h2 h3 h4 h6 hcalm
  generalize hG : hFrame hd'.handled cb ((hd'.effect, s.nextId) :: f.henv) capL s.heap.size f = G
    at h1 h2 h5
  have hGb : G.body = hd'.handled := by rw [← hG]; simp [hFrame, hFrame0]
  have hGh : G.henv = (hd'.effect, s.nextId) :: f.henv := by
    rw [← hG]; simp [hFrame, hFrame0]
  have hRn : R.nextId = s.nextId + 1 := by rw [← hR]; simp [handleState, allocState]
  have hOS : OthersStep s R := by
    refine ⟨fun w hw _ l' a ha => ?_, fun w hw l' a ha => ?_, bgKeep_of_calm (fun a hca => by
      obtain ⟨e1, -, e3⟩ := h4 a (lt_of_capture hinv.own hca)
      exact ⟨keeps_of_eq e1, by rw [e3]; exact hca⟩) hcalm,
      markFrom_push3 hfr h2 ⟨rfl, rfl, rfl⟩ hcalm.conts.frames hcalm.expired⟩
    · obtain ⟨e1, e2, -⟩ := h4 a (hO w hw l' a ha).1
      exact ⟨keeps_of_eq e1, e2, linKeepAt_of_eq h6, fun b hb =>
        keeps_of_eq (h4 b (hinv.own.out a b (isCell_task hw ha) hb).2.1).1⟩
    · rw [h2, hcalm.conts.frames] at hw
      rcases List.mem_append.mp hw with hw | hw
      · rcases List.mem_cons.mp hw with rfl | hw
        · rcases h5 l' a ((cellOf_code G l' a).mp ha) with ⟨-, hge⟩ | ⟨-, x, hx⟩
          · exact .inr hge
          · exact .inl ⟨.code f, by rw [hfr]; exact List.mem_append_left _ (List.mem_cons_self ..), x,
              (cellOf_code f x a).mpr hx⟩
        rcases List.mem_cons.mp hw with rfl | hw
        · simp [SFrame.cellOf] at ha
        rcases List.mem_cons.mp hw with rfl | hw
        · exact .inl ⟨.code f, by rw [hfr]; exact List.mem_append_left _ (List.mem_cons_self ..), l',
            (cellOf_code f l' a).mpr ((cellOf_code _ l' a).mp ha)⟩
        · exact .inl ⟨w, by rw [hfr]; exact List.mem_append_left _ (List.mem_cons_of_mem _ hw), l',
            ha⟩
      · exact .inl ⟨w, List.mem_append_right _ hw, l', ha⟩
  suffices h0 : StackInv0 env tys B ann R from ⟨⟨⟨h0, hcalm.p⟩, hOS⟩, .inl hcalm.2.1⟩
  let f1 : Frame := { f with pending := some ⟨⟨l, #[]⟩, some n⟩ }
  have hlt := chain_lt _ f.body hc
  have hks : R.kept.size ≤ R.heap.size := h1.ksz
  have hfl : ∀ (l' : LocalId) (a : Addr), f.cells[l']? = some (some a) → a < s.heap.size :=
    fun l' a ha => addr_lt hinv ha
  have hd0 := hfr ▸ hd
  have hdf : ∀ w ∈ ws, Disj (.code f) w := (List.pairwise_cons.mp hd0).1
  -- A cell of a frame below keeps its value.
  have hbelow : ∀ w ∈ ws, ∀ (l' : LocalId) (a : Addr), w.cellOf l' = some a →
      Keeps s R a ∧ R.kept.getD a false = s.kept.getD a false := by
    intro w hw l' a ha
    obtain ⟨e1, e2, -⟩ := h4 a (hlt w hw l' a ha)
    exact ⟨keeps_of_eq e1, e2⟩
  have hcapk : ∀ a : Addr, s.capture.getD a false = true →
      Keeps s R a ∧ R.capture.getD a false = true := by
    intro a hca
    obtain ⟨e1, -, e3⟩ := h4 a (lt_of_capture hinv.own hca)
    exact ⟨keeps_of_eq e1, by rw [e3]; exact hca⟩
  have hsub : ∀ w ∈ ws, w ∈ R.frames := fun w hw => by
    rw [h2]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw))
  have hGv : G.views = [] := by rw [← hG]; simp [hFrame, hFrame0]
  -- The frame that waits at the `handle` keeps its invariant.
  have hf1inv : FrameInv tys bd { R with frames := .code f1 :: ws } f1
      (c0.run (stmtsOps bd blk blk.stmts.size))
      ((i0.run (stmtsInit blk blk.stmts.size)).run ((#[] : Array Operand).toList.flatMap
        Operand.initOps)) := by
    have hf1mem : SFrame.code f1 ∈ R.frames := by
      rw [h2]
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
    have h1' := inv_keep (s' := { R with frames := .code f :: ws }) hinv ⟨ws, rfl⟩
      (fun l' a ha => by
        obtain ⟨e1, e2, -⟩ := h4 a (hfl l' a ha)
        exact ⟨keeps_of_eq e1, e2⟩) hks
      (by rw [hfr])
      (fun w hw l' b hb => keeps_of_eq (h4 b (hlt w (by rw [hfr] at hw; exact hw) l' b hb)).1)
      (own_sub h1.own rfl rfl rfl fun a ⟨w, hw, l', hl⟩ => by
        rcases List.mem_cons.mp hw with rfl | hw
        · exact ⟨.code f1, hf1mem, l', hl⟩
        · exact ⟨w, hsub w hw, l', hl⟩)
      (fun a hc => hcapk a hc)
      (fun _ _ _ => linKeepAt_of_eq h6)
      (hbs := fun he => absurd he
        (erefFree_none (hP.erefAt hB hb hblk hc0 hi0 hcl (by rw [hk]; rfl) (by rw [hk]; rfl) (by rw [hk]; rfl))))
      (hot := fun he => absurd he
        (erefFree_none (hP.erefAt hB hb hblk hc0 hi0 hcl (by rw [hk]; rfl) (by rw [hk]; rfl) (by rw [hk]; rfl))))
    have h1'' := inv_move h1' (s' := { R with frames := .code f1 :: ws }) (g := f1) ⟨ws, rfl⟩ rfl
      rfl rfl rfl rfl rfl rfl rfl
    exact h1''
  -- It waits for the handled body and for each clause body.
  have hWb : ∀ b', (b' = G.body ∨ ClauseOf hd' b') → Waits env tys B ann R f1 ws b' := by
    intro b' hb'
    obtain ⟨cb', hcb', hro'⟩ : ∃ cb', env.prog.bodies[b']? = some cb' ∧ RetOk tys cb' bd l := by
      rcases hb' with rfl | ⟨op, hop⟩
      · exact ⟨cb, hGb ▸ hok.body, hro⟩
      · obtain ⟨cbb, hcbb, -⟩ := hcls _ hop
        exact ⟨cbb, hcbb, hcret _ hop cbb hcbb⟩
    refine ⟨fun bd' hb' => ?_, hB, hfo, topKont_term (n := n) htk hb hblk (by rw [hk]; simp [RegionTerm])
      (by rw [hk]; simp [TermKind.succs, TermKind.normalSuccs]) rfl rfl,
      edge_of hb hblk (hk ▸ .inr (.inr (.inl
        ⟨h, hd', _, _, _, rfl, hh, hb'.imp (fun e => (e.trans hGb).symm) id⟩))),
      hP.erefWL hB hb hblk hc0 hi0 hcl (by rw [hk]; rfl) (by rw [hk]; rfl),
      bd, blk, c0, i0, #[], l, n, cb', hb, hblk, hc0, hi0, hcl, hend,
      .inr (.inl ⟨h, hd', u, hk, hh, hb'.imp (fun e => (e.trans hGb).symm) id, rfl⟩), rfl, hch, hcb', hro',
      hf1inv⟩
    rw [hb] at hb'; cases hb'
    exact views_keep hvw rfl (fun l' a h => .inl ⟨l', h⟩) (fun w hw y a hy => (hbelow w hw y a hy).1)
      hcapk fun _ => othersHoldB_of_view hinv.own hOS.1 hcalm.1
  -- The clauses of the mark have cells of the frame that waits.
  have hclsOk : ClausesOk env tys R hd' (siteClauses env hd' f) (.code f1 :: ws) := by
    refine ⟨f, rfl, fun p hp cbb hcbb => ?_, .code f1, List.mem_cons_self ..,
      fun x a hx => (cellOf_code f1 x a).mpr hx⟩
    obtain ⟨cbb', hcbb', hup⟩ := hcls p hp
    rw [hcbb] at hcbb'; cases hcbb'
    exact (lendOk_of_site hinv hvw.vals hup).keep
      fun x a hx => keeps_of_eq (h4 a (hfl x a hx)).1
  refine ⟨G, .handle s.nextId (siteClauses env hd' f) f.henv :: .code f1 :: ws, cb, h2, hGb ▸ hBc,
    hGb ▸ hok.body, ?_, by rw [← hG]; simp [hFrame, hFrame0], ⟨
      ⟨h, hd', hh, ⟨f.body, bd, f.block, blk, c0, i0, ⟨l, #[]⟩, n, u, hB, hb, hblk, hc0, hi0, hk⟩,
        hclsOk, hGh, rfl, by rw [hRn]; exact Nat.lt_succ_self _, hid, hGb.symm, hWb⟩, ?_⟩, ?_,
    viewsOk_nil hGv hok.isEnv,
    (.inr fun l' c hl' => by rw [hGv] at hl'; cases hl'),
    fun p hp => by
      rw [hGh] at hp; rw [hRn]
      rcases List.mem_cons.mp hp with rfl | hp
      · exact Nat.lt_succ_self _
      · exact Nat.lt_succ_of_lt (hid p hp),
    by rw [← hG]; simp [hFrame, hFrame0], topKont_of_ne (fun _ _ h => by simp at h)
      fun bd' hb' => by rw [hGb, hok.body] at hb'; cases hb'; exact hok.kont⟩
  · -- The frame of the handled body at its entry.
    have hfc := (frag_unique hP hd'.handled cb hBc hok.body).1
    exact at_entryCI env tys cb _ _ R G _ _ (hGb ▸ hok.body) (hGb ▸ hok.reg) htys (hGb ▸ hfc)
      (by rw [← hG]; simp [hFrame, hFrame0]) (by rw [← hG]; simp [hFrame, hFrame0]) hok.entry (fun t ht => sub_hEntryC hok ht)
      (fun t ht => sub_hEntryI hok ht) (fun l' hk' hne' => by
        rw [hEntryC, has_upOps cb _ (size_hEntryC0 cb capL)]
        cases hu : upOf cb l' with
        | some x =>
          obtain ⟨k, -, hk2⟩ := hus.kind l' x hu
          rw [tskOf_of_kind hk2] at hk'; cases hk'
        | none =>
          simp only [Option.isSome_none, Bool.false_or]
          rw [hEntryC0]; exact entryCRun_noTsk (entryLocals_noCaps cb) hfc.tentry
            (tskOf_of_kind hok.kind) l' hk' hne') h1
  · exact chain_keep (hob := othersHoldB_of_view hinv.own hOS.1 hcalm.1) _ f.body f.henv hc hbelow hcapk hks h1.own (fun w hw => .inl (hsub w hw))
      (fun _ _ _ _ _ => linKeepAt_of_eq h6)
  · -- No two frames have a cell in common.
    rw [h2]
    have hG5 : ∀ (l' : LocalId) (a : Addr), (SFrame.code G).ownCell l' = some a → s.heap.size ≤ a := by
      intro l' a ha
      obtain ⟨hn, hc⟩ := ownCell_code_inv ha
      rcases h5 l' a hc with ⟨-, hge⟩ | ⟨hm, -⟩
      · exact hge
      · exact absurd hm hn
    refine List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨?_,
      List.pairwise_cons.mpr ⟨?_, (List.pairwise_cons.mp hd0).2⟩⟩⟩
    · intro w hw l₁ l₂ a ha₁ ha₂
      have hge := hG5 l₁ a ha₁
      rcases List.mem_cons.mp hw with rfl | hw
      · simp [SFrame.cellOf] at ha₂
      rcases List.mem_cons.mp hw with rfl | hw
      · exact absurd (hfl l₂ a ((cellOf_code f1 l₂ a).mp ha₂)) (Nat.not_lt.mpr hge)
      · exact absurd (hlt w hw l₂ a ha₂) (Nat.not_lt.mpr hge)
    · intro w _ l₁ l₂ a ha₁ _
      simp [SFrame.ownCell] at ha₁
    · intro w hw l₁ l₂ a ha₁ ha₂
      exact hdf w hw l₁ l₂ a (ownCell_same rfl rfl ha₁) ha₂


/-- A `Scope` terminator of the top frame (M10 part 3, step 3c.2): no UB; the new stack
has the frame of the scope body on top of a `scope` mark, on the frame that waits. The
step makes a scope (`Steady` with a new scope) and keeps the continuations. -/
theorem stack_scope (env : Env) (tys : Tys) (B : BodyId → Prop)
    (ann : BodyId → CellAnn × CellAnn) (hP : ProgFrag env tys B ann) (s : State) (f : Frame)
    (ws : List SFrame) (bd : Body) (hfr : s.frames = .code f :: ws) (hB : B f.body)
    (hb : env.prog.bodies[f.body]? = some bd) (hat : At env tys bd (ann f.body).1 (ann f.body).2 s f)
    (hch : f.chain = false) (hc : Chain env tys B ann s f.body f.henv ws)
    (hd : List.Pairwise Disj s.frames) (hvw : ViewsOk tys bd s f ws) (blk : Block)
    (hblk : bd.blocks[f.block]? = some blk) (hend : f.stmt = blk.stmts.size)
    (sc : ScopeId) (dest : Place) (n : BlockId) (u : Option BlockId)
    (hk : blk.term.kind = .Scope sc dest n u)
    (hnc : contFrames s = []) (hO : Others s) (hid : ∀ p ∈ f.henv, p.2 < s.nextId)
    (hfo : f.owned = []) (htk : TopKont env s f ws) :
    Safe (step env) s fun _ s' =>
      (StackInv0 env tys B ann s' ∧ ContsSame s s' ∧ Steady s s' ∧ s'.flow = s.flow) ∧
        OthersStep s s' := by
  have htys := hat.tyEq
  obtain ⟨-, -, ⟨blk', c0, i0, hblk', hc0, hi0, hcl, -, hinv⟩, -⟩ := hat
  rw [hblk] at hblk'; cases hblk'
  rw [hend] at hinv
  have hlt0 : ∀ a, IsCell s a → a < s.heap.size := by
    rintro a (⟨w, hw, x, hx⟩ | ⟨w, hw, x, hx⟩)
    · rw [hfr] at hw
      rcases List.mem_cons.mp hw with rfl | hw'
      · exact addr_lt hinv ((cellOf_code f x a).mp hx)
      · exact chain_lt _ f.body hc w hw' x a hx
    · exact lt_park hnc hO hw hx
  obtain ⟨sd, cb, scL, hsd, hproj, hBc, hok, hro, hus⟩ :=
    hP.scope f.body bd hB hb f.block blk c0 i0 hblk hc0 hi0 sc dest n u hk
  have hlend : LendOk tys cb s f := lendOk_of_site hinv hvw.vals hus
  obtain ⟨l, pj⟩ := dest
  simp only at hproj
  subst hproj
  refine (safe_congr _ _ s _ (run_step_code env s f ws bd blk hfr hb hblk)).mpr ?_
  simp only [show ¬ f.stmt < blk.stmts.size by omega, ↓reduceDIte, hk]
  unfold Safe
  rw [run_scope (tys := tys) env bd sc ⟨l, #[]⟩ n u s f ws sd cb scL hfr hsd hok hlend.site]
  dsimp only
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ :=
    scope_entry env tys s f ws ⟨l, #[]⟩ n sd cb scL hfr hok hinv.ksz hinv.own hlt0 hlend
  have hRv : schedView (scopeState s f ws ⟨l, #[]⟩ n sd cb scL) =
      schedView { s with scopes := s.scopes.push { owner := s.cur, henv := f.henv } } := by
    simp [scopeState, allocState, schedView]
  have hRc : (scopeState s f ws ⟨l, #[]⟩ n sd cb scL).conts = s.conts := by
    simp [scopeState, allocState]
  have hRn : (scopeState s f ws ⟨l, #[]⟩ n sd cb scL).nextId = s.nextId := by
    simp [scopeState, allocState]
  have hRf : (scopeState s f ws ⟨l, #[]⟩ n sd cb scL).flow = s.flow := by
    simp [scopeState, allocState]
  have hRsc : (scopeState s f ws ⟨l, #[]⟩ n sd cb scL).scopes =
      s.scopes.push { owner := s.cur, henv := f.henv } := by
    simp [scopeState, allocState]
  have hRcur : (scopeState s f ws ⟨l, #[]⟩ n sd cb scL).cur = s.cur := by
    simp [scopeState, allocState]
  have hcs : ContsSame s (scopeState s f ws ⟨l, #[]⟩ n sd cb scL) :=
    contsSame_of_eq hRc (by
      have := taskFrames_of_view hRv (templFrames_of_conts hRc)
      rw [this]; rfl)
  have hRx : (scopeState s f ws ⟨l, #[]⟩ n sd cb scL).expired = s.expired := by
    simp [scopeState, allocState]
  have hRz : (scopeState s f ws ⟨l, #[]⟩ n sd cb scL).sims = s.sims := by
    simp [scopeState, allocState]
  generalize hR : scopeState s f ws ⟨l, #[]⟩ n sd cb scL = R at h1 h2 h3 h4 h6 hRv hRc hRn hRf hRsc hRcur hcs hRx hRz
  generalize hG : sFrame sd.body cb f.henv scL s.heap.size f = G at h1 h2 h5
  have hGb : G.body = sd.body := by rw [← hG]; simp
  have hGh : G.henv = f.henv := by rw [← hG]; simp
  have hsco : ScopesKeep s R := ScopesKeep.push hRsc hRcur (by
    have e := hRv; simp only [schedView, Prod.mk.injEq] at e; exact e.1)
  have hcapk : ∀ a : Addr, s.capture.getD a false = true →
      Keeps s R a ∧ R.capture.getD a false = true := by
    intro a hca
    obtain ⟨e1, -, e3⟩ := h4 a (lt_of_capture hinv.own hca)
    exact ⟨keeps_of_eq e1, by rw [e3]; exact hca⟩
  have hsteady : Steady s R :=
    .of_sc _ hRv (.push _ _ ⟨rfl, rfl⟩ rfl) (.inl hRf)
  have hOS : OthersStep s R := by
    refine ⟨fun w hw _ l' a ha => ?_, fun w hw l' a ha => ?_,
      ⟨hcapk, by rw [hRc]; exact Nat.le_refl _, by rw [hRn]; exact Nat.le_refl _,
        fun _ _ h => h.keep hcs, hsco, Nat.le_of_eq (by rw [hRz]), templEq_of_conts hRc,
        KMineAll.of_eq hRc⟩,
      markFrom_push3 hfr h2 ⟨rfl, rfl, rfl⟩ hcs.frames (congrArg (fun v => v.2.2.2.2.2.2.2.2) hRv)⟩
    · obtain ⟨e1, e2, -⟩ := h4 a (hO w hw l' a ha).1
      exact ⟨keeps_of_eq e1, e2, linKeepAt_of_eq h6, fun b hb =>
        keeps_of_eq (h4 b (hinv.own.out a b (isCell_task hw ha) hb).2.1).1⟩
    · rw [h2, hcs.frames] at hw
      rcases List.mem_append.mp hw with hw | hw
      · rcases List.mem_cons.mp hw with rfl | hw
        · rcases h5 l' a ((cellOf_code G l' a).mp ha) with ⟨-, hge⟩ | ⟨-, x, hx⟩
          · exact .inr hge
          · exact .inl ⟨.code f, by rw [hfr]; exact List.mem_append_left _ (List.mem_cons_self ..), x,
              (cellOf_code f x a).mpr hx⟩
        rcases List.mem_cons.mp hw with rfl | hw
        · simp [SFrame.cellOf] at ha
        rcases List.mem_cons.mp hw with rfl | hw
        · exact .inl ⟨.code f, by rw [hfr]; exact List.mem_append_left _ (List.mem_cons_self ..), l',
            (cellOf_code f l' a).mpr ((cellOf_code _ l' a).mp ha)⟩
        · exact .inl ⟨w, by rw [hfr]; exact List.mem_append_left _ (List.mem_cons_of_mem _ hw), l',
            ha⟩
      · exact .inl ⟨w, List.mem_append_right _ hw, l', ha⟩
  suffices h0 : StackInv0 env tys B ann R from ⟨⟨h0, hcs, hsteady, hRf⟩, hOS⟩
  let f1 : Frame := { f with pending := some ⟨⟨l, #[]⟩, some n⟩ }
  have hlt := chain_lt _ f.body hc
  have hks : R.kept.size ≤ R.heap.size := h1.ksz
  have hfl : ∀ (l' : LocalId) (a : Addr), f.cells[l']? = some (some a) → a < s.heap.size :=
    fun l' a ha => addr_lt hinv ha
  have hd0 := hfr ▸ hd
  have hdf : ∀ w ∈ ws, Disj (.code f) w := (List.pairwise_cons.mp hd0).1
  have hbelow : ∀ w ∈ ws, ∀ (l' : LocalId) (a : Addr), w.cellOf l' = some a →
      Keeps s R a ∧ R.kept.getD a false = s.kept.getD a false := by
    intro w hw l' a ha
    obtain ⟨e1, e2, -⟩ := h4 a (hlt w hw l' a ha)
    exact ⟨keeps_of_eq e1, e2⟩
  have hsub : ∀ w ∈ ws, w ∈ R.frames := fun w hw => by
    rw [h2]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw))
  have hGv : G.views = [] := by rw [← hG]; simp
  -- The frame that waits at the `Scope` keeps its invariant.
  have hf1inv : FrameInv tys bd { R with frames := .code f1 :: ws } f1
      (c0.run (stmtsOps bd blk blk.stmts.size))
      ((i0.run (stmtsInit blk blk.stmts.size)).run ((#[] : Array Operand).toList.flatMap
        Operand.initOps)) := by
    have hf1mem : SFrame.code f1 ∈ R.frames := by
      rw [h2]
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
    have h1' := inv_keep (s' := { R with frames := .code f :: ws }) hinv ⟨ws, rfl⟩
      (fun l' a ha => by
        obtain ⟨e1, e2, -⟩ := h4 a (hfl l' a ha)
        exact ⟨keeps_of_eq e1, e2⟩) hks
      (by rw [hfr])
      (fun w hw l' b hb => keeps_of_eq (h4 b (hlt w (by rw [hfr] at hw; exact hw) l' b hb)).1)
      (own_sub h1.own rfl rfl rfl fun a ⟨w, hw, l', hl⟩ => by
        rcases List.mem_cons.mp hw with rfl | hw
        · exact ⟨.code f1, hf1mem, l', hl⟩
        · exact ⟨w, hsub w hw, l', hl⟩)
      (fun a hc => hcapk a hc)
      (fun _ _ _ => linKeepAt_of_eq h6) (hct := by rw [hRc]; exact Nat.le_refl _) (hsc := hsco)
      (hbs := fun he => absurd he
        (erefFree_none (hP.erefAt hB hb hblk hc0 hi0 hcl (by rw [hk]; rfl) (by rw [hk]; rfl) (by rw [hk]; rfl))))
      (hot := fun he => absurd he
        (erefFree_none (hP.erefAt hB hb hblk hc0 hi0 hcl (by rw [hk]; rfl) (by rw [hk]; rfl) (by rw [hk]; rfl))))
    exact inv_move h1' (s' := { R with frames := .code f1 :: ws }) (g := f1) ⟨ws, rfl⟩ rfl
      rfl rfl rfl rfl rfl rfl rfl (hsc := ScopesKeep.of_eq rfl rfl)
  have hW : Waits env tys B ann R f1 ws G.body := by
    refine ⟨fun bd' hb' => ?_, hB, hfo, topKont_term (n := n) htk hb hblk (by rw [hk]; simp [RegionTerm])
      (by rw [hk]; simp [TermKind.succs, TermKind.normalSuccs]) rfl rfl,
      edge_of hb hblk (hk ▸ .inr (.inr (.inr (.inr
        ⟨sc, sd, _, _, _, rfl, hsd, hGb.symm⟩)))),
      hP.erefWL hB hb hblk hc0 hi0 hcl (by rw [hk]; rfl) (by rw [hk]; rfl),
      bd, blk, c0, i0, #[], l, n, cb, hb, hblk, hc0, hi0, hcl, hend,
      .inr (.inr (.inr ⟨sc, sd, u, hk, hsd, hGb.symm, rfl⟩)), rfl, hch, hGb ▸ hok.body, hro,
      hf1inv⟩
    rw [hb] at hb'; cases hb'
    exact views_keep hvw rfl (fun l' a h => .inl ⟨l', h⟩) (fun w hw y a hy => (hbelow w hw y a hy).1)
      hcapk fun _ => othersHoldB_of_kept hinv.own hOS.1
        (fun w hw => List.mem_append_left _ (by rw [otherTF_of_view hRv]; exact hw))
        fun b hb => schedView_forkHeld hRv b (hb.congr rfl rfl (.of_push rfl))
  refine ⟨G, .scope s.scopes.size :: .code f1 :: ws, cb, h2, hGb ▸ hBc,
    hGb ▸ hok.body, ?_, by rw [← hG]; simp,
    ⟨hW, ⟨⟨bd, blk, sc, ⟨l, #[]⟩, n, u, hb, hblk, hk⟩, ⟨_, by rw [hRsc]; exact Array.getElem?_push_size, hRcur.symm, rfl⟩⟩, hGh, ?_⟩, ?_,
    viewsOk_nil hGv hok.isEnv,
    (.inr fun l' c hl' => by rw [hGv] at hl'; cases hl'),
    fun p hp => by rw [hGh] at hp; rw [hRn]; exact hid p hp,
    by rw [← hG]; simp, topKont_of_ne (fun _ _ h => by simp at h)
      fun bd' hb' => by rw [hGb, hok.body] at hb'; cases hb'; exact hok.kont⟩
  · -- The frame of the scope body at its entry.
    have hfc := (frag_unique hP sd.body cb hBc hok.body).1
    exact at_entryCI env tys cb _ _ R G _ _ (hGb ▸ hok.body) (hGb ▸ hok.reg) htys (hGb ▸ hfc)
      (by rw [← hG]; simp) (by rw [← hG]; simp) hok.entry (fun t ht => sub_sEntryC hok ht)
      (fun t ht => sub_sEntryI hok ht) (fun l' hk' hne' => by
        rw [sEntryC, has_upOps cb _ (size_sEntryC0 cb scL)]
        cases hu : upOf cb l' with
        | some x =>
          obtain ⟨k, -, hk2⟩ := hus.kind l' x hu
          rw [tskOf_of_kind hk2] at hk'; cases hk'
        | none =>
          simp only [Option.isSome_none, Bool.false_or]
          rw [sEntryC0]; exact entryCRun_noTsk (entryLocals_noPars cb) hfc.tentry
            (tskOf_of_scp hok.kind) l' hk' hne') h1
  · exact chain_keep (hob := othersHoldB_of_kept hinv.own hOS.1
        (fun w hw => List.mem_append_left _ (by rw [otherTF_of_view hRv]; exact hw))
        fun b hb => schedView_forkHeld hRv b (hb.congr rfl rfl (.of_push rfl))) _ f.body f.henv hc hbelow hcapk hks h1.own (fun w hw => .inl (hsub w hw))
      (fun _ _ _ _ _ => linKeepAt_of_eq h6) (by first | (apply linsUp_of_eq; rw [hRc]; done) | (apply linsUp_of_eq; rw [hRc]; rfl) | (rw [hRc]; exact Nat.le_refl _))
      (by first | (apply linsUp_of_eq; rw [hRn]; done) | (apply linsUp_of_eq; rw [hRn]; rfl) | (rw [hRn]; exact Nat.le_refl _)) (fun _ _ h => h.keep hcs) hsco
      (fun h => h.of_eq (by have e := rootOf_of_view hRv; exact e))
  · -- No two frames have a cell in common.
    rw [h2]
    have hG5 : ∀ (l' : LocalId) (a : Addr), (SFrame.code G).ownCell l' = some a → s.heap.size ≤ a := by
      intro l' a ha
      obtain ⟨hn, hc⟩ := ownCell_code_inv ha
      rcases h5 l' a hc with ⟨-, hge⟩ | ⟨hm, -⟩
      · exact hge
      · exact absurd hm hn
    refine List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨?_,
      List.pairwise_cons.mpr ⟨?_, (List.pairwise_cons.mp hd0).2⟩⟩⟩
    · intro w hw l₁ l₂ a ha₁ ha₂
      have hge := hG5 l₁ a ha₁
      rcases List.mem_cons.mp hw with rfl | hw
      · simp [SFrame.cellOf] at ha₂
      rcases List.mem_cons.mp hw with rfl | hw
      · exact absurd (hfl l₂ a ((cellOf_code f1 l₂ a).mp ha₂)) (Nat.not_lt.mpr hge)
      · exact absurd (hlt w hw l₂ a ha₂) (Nat.not_lt.mpr hge)
    · intro w _ l₁ l₂ a ha₁ _
      simp [SFrame.ownCell] at ha₁
    · intro w hw l₁ l₂ a ha₁ ha₂
      exact hdf w hw l₁ l₂ a (ownCell_same rfl rfl ha₁) ha₂


theorem ScopesOk.of_view {env : Env} {tys : Tys} {B : BodyId → Prop} {s s' : State}
    (hv : schedView s' = schedView s) (h : ScopesOk env tys B s) : ScopesOk env tys B s' := by
  intro x sc e
  simp only [schedView, Prod.mk.injEq] at hv
  rw [hv.2.2.2.2.2.1] at e
  exact h x sc e

theorem ScopesOk.of_steady {env : Env} {tys : Tys} {B : BodyId → Prop} {s s' : State}
    (hv : Steady s s') (h : ScopesOk env tys B s) : ScopesOk env tys B s' :=
  ScopesUp.ok hv.view.2.2.2.2.2.2.2.2 h

/-- The goal of `checkInterrupt` at a `scope` frame: no scope has a failure (`h :
ScopesOk _`), so the frame gives no scope to unwind. -/
macro "scope_none " h:term : tactic =>
  `(tactic| (split <;> (try split) <;> first | rfl | (rename_i sc e; have hf := ($h _ sc e).1; simp [hf]) |
    (exfalso; simp_all)))

/-- Each frame is a code frame, a `handle` or `clause` mark, or a `scope` mark. -/
def AllCode (fs : List SFrame) : Prop :=
  ∀ w ∈ fs, (∃ g, w = .code g) ∨ (∃ i c o, w = .handle i c o) ∨ (∃ k, w = .clause k) ∨
    (∃ sid, w = .scope sid) ∨ (∃ id th, w = .timeout id th) ∨ (∃ si o, w = .sim si o) ∨
    ∃ sid ts h, w = .fork sid ts h

/-- Code frames and marks have no unwinding. -/
theorem AllCode.noU {fs : List SFrame} (hc : AllCode fs) : ∀ w ∈ fs, isUnwind w = false := by
  intro x hx
  rcases hc x hx with ⟨g, rfl⟩ | ⟨i, c, o, rfl⟩ | ⟨k, rfl⟩ | ⟨sid, rfl⟩ | ⟨id, th, rfl⟩ | ⟨si, so, rfl⟩ |
    ⟨sid, ts, h, rfl⟩ <;> rfl

/-- The frames below the top frame of a chain are marks and code frames, or the base
unwinding of an `on abort` function, right below the top frame (U5f.2b): the body of
that function waits at no terminator (`LeafB`). -/
theorem chain_code {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} (ws : List SFrame) (b : BodyId) (he : HEnv)
    (h : Chain env tys B ann s b he ws) :
    AllCode ws ∨ ∃ W ab af p k rest, ws = .unwind W ab af p k :: rest ∧ LeafB env b := by
  suffices H : ∀ n (ws : List SFrame) (b : BodyId) (he : HEnv), ws.length ≤ n →
      Chain env tys B ann s b he ws →
      AllCode ws ∨ ∃ W ab af p k rest, ws = .unwind W ab af p k :: rest ∧ LeafB env b from
    H _ ws b he (Nat.le_refl _) h
  intro n
  induction n with
  | zero =>
    intro ws b he hn _
    rw [List.length_eq_zero_iff.mp (Nat.le_zero.mp hn)]
    exact .inl fun _ h => absurd h (by simp)
  | succ n ih =>
    intro ws b he hn hc
    rcases chain_cases hc with rfl | ⟨g, fs, hw, hc', hcase⟩ | ⟨W, ab, af, p, k, rest, rfl, hB, -⟩
    · exact .inl fun _ h => absurd h (by simp)
    · have hfs : AllCode fs := by
        have hl : fs.length + 1 ≤ ws.length := by
          rcases hcase with ⟨rfl, -⟩ | ⟨_, _, _, rfl, -⟩ | ⟨_, rfl, -⟩ | ⟨_, rfl, -⟩ |
            ⟨_, _, rfl, -⟩ | ⟨_, _, rfl, -⟩ <;> simp
        rcases ih fs g.body g.henv (by omega) hc' with h | ⟨_, _, _, _, _, _, -, hl⟩
        · exact h
        · exact absurd hl fun hl => hw.not_leaf hl
      refine .inl fun w hw' => ?_
      rcases hcase with ⟨rfl, -⟩ | ⟨i, c, o, rfl, -⟩ | ⟨k, rfl, -⟩ | ⟨sid, rfl, -⟩ |
          ⟨id, th, rfl, -⟩ | ⟨si, o, rfl, -⟩ <;>
        simp only [List.mem_cons] at hw' <;>
        rcases hw' with rfl | hw' <;>
        first
        | exact .inl ⟨_, rfl⟩
        | exact .inr (.inl ⟨_, _, _, rfl⟩)
        | exact .inr (.inr (.inl ⟨_, rfl⟩))
        | exact .inr (.inr (.inr (.inl ⟨_, rfl⟩)))
        | exact .inr (.inr (.inr (.inr (.inl ⟨_, _, rfl⟩))))
        | exact .inr (.inr (.inr (.inr (.inr (.inl ⟨_, _, rfl⟩)))))
        | exact .inr (.inr (.inr (.inr (.inr (.inr ⟨_, _, _, rfl⟩)))))
        | exact hfs w hw'
        | (rcases hw' with rfl | hw'
           · exact .inl ⟨_, rfl⟩
           · exact hfs w hw')
    · exact .inr ⟨W, ab, af, p, k, rest, rfl, hB.2.2.2.2.2.2.2.2⟩

theorem FramesUS.code {env : Env} {s : State} {W : List SFrame} (h : FramesUS env s W) :
    AllCode W := fun w hw => by
  rcases h.each w hw with ⟨f, rfl, -⟩ | ⟨i, c, o, rfl⟩ | ⟨k, r, rfl, -⟩ | ⟨id, th, rfl⟩ |
    ⟨si, rfl, -⟩ | ⟨sid, sc, rfl, -⟩ | ⟨sid, ts, h, sc, rfl, -⟩
  · exact .inl ⟨f, rfl⟩
  · exact .inr (.inl ⟨i, c, o, rfl⟩)
  · exact .inr (.inr (.inl ⟨k, rfl⟩))
  · exact .inr (.inr (.inr (.inr (.inl ⟨id, th, rfl⟩))))
  · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨si, 0, rfl⟩)))))
  · exact .inr (.inr (.inr (.inl ⟨sid, rfl⟩)))
  · exact .inr (.inr (.inr (.inr (.inr (.inr ⟨sid, ts, h, rfl⟩)))))

/-- The frames below an unwinding (U5g.6a): code frames and marks, or a code frame on an
inner unwinding (of code frames and marks) on such frames again. -/
inductive CodeNest : List SFrame → Prop
  | flat {fs : List SFrame} : AllCode fs → CodeNest fs
  | nest {g : Frame} {W0 : List SFrame} {ab0 : List Val} {af0 : After} {p0 : Bool}
      {k0 : List Nat} {rest0 : List SFrame} :
      AllCode W0 → CodeNest rest0 → CodeNest (.code g :: .unwind W0 ab0 af0 p0 k0 :: rest0)

/-- The frames of each unwinding of `CodeNest` are code frames and marks. -/
theorem CodeNest.unw {fs : List SFrame} (h : CodeNest fs) :
    ∀ W ab af p k, SFrame.unwind W ab af p k ∈ fs → AllCode W := by
  induction h with
  | flat hc =>
    intro W ab af p k hw
    rcases hc _ hw with ⟨_, h⟩ | ⟨_, _, _, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ |
      ⟨_, _, _, h⟩ <;> cases h
  | nest hW0 _ ih =>
    intro W ab af p k hw
    rcases List.mem_cons.mp hw with h | hw
    · cases h
    rcases List.mem_cons.mp hw with h | hw
    · cases h; exact hW0
    · exact ih W ab af p k hw

/-- A frame of `CodeNest` that is no unwinding is a code frame or a mark. -/
theorem CodeNest.code {fs : List SFrame} (h : CodeNest fs) :
    ∀ w ∈ fs, isUnwind w = false → AllCode [w] := by
  induction h with
  | flat hc =>
    intro w hw _ x hx
    rw [List.mem_singleton.mp hx]; exact hc w hw
  | nest _ _ ih =>
    intro w hw hu x hx
    rw [List.mem_singleton.mp hx]
    rcases List.mem_cons.mp hw with rfl | hw
    · exact .inl ⟨_, rfl⟩
    rcases List.mem_cons.mp hw with rfl | hw
    · cases hu
    · exact ih w hw hu w (List.mem_singleton_self _)

theorem chain_unwind_code_n {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} {b : BodyId} (n : Nat) :
    ∀ {h : HEnv} {W : List SFrame} {ab : List Val} {af : After} {p : Bool} {k : List Nat}
      {rest : List SFrame}, rest.length < n →
      Chain env tys B ann s b h (.unwind W ab af p k :: rest) → AllCode W ∧ CodeNest rest := by
  induction n with
  | zero => intro _ _ _ _ _ _ _ hn; cases hn
  | succ n ih =>
    intro h W ab af p k rest hn hc
    obtain ⟨hB, hK⟩ := chain_unwind hc
    have hU := hB.2.2.2.2.2.1
    have hW : AllCode (W ++ unwList rest) := hU.code
    refine ⟨fun w hw => hW w (List.mem_append_left _ hw), ?_⟩
    rcases hK with ⟨hnu, _ | ⟨g, fs, rfl, ⟨b', hw0, -⟩, hc'⟩⟩ |
      ⟨g, fs, rfl, -, -, ⟨fs0, af0, rest0, rfl⟩, hc'⟩
    · rw [unwList_of_noU hnu] at hW
      exact .flat fun w hw => hW w (List.mem_append_right _ hw)
    · rcases chain_code fs g.body g.henv hc' with hfs | ⟨_, _, _, _, _, _, -, hl⟩
      · refine .flat fun w hw => ?_
        rcases List.mem_cons.mp hw with rfl | hw
        · exact .inl ⟨g, rfl⟩
        · exact hfs w hw
      · exact (hw0.not_leaf hl).elim
    · obtain ⟨hW0, hr0⟩ := ih (by simp at hn; omega) hc'
      exact .nest hW0 hr0

/-- The frames of a chain on an unwinding (U5f.2b, U5g.6a): the frames of the unwinding are
code frames and marks, and the frames below it have `CodeNest`. -/
theorem chain_unwind_code {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} {b : BodyId} {h : HEnv} {W : List SFrame}
    {ab : List Val} {af : After} {p : Bool} {k : List Nat} {rest : List SFrame}
    (hc : Chain env tys B ann s b h (.unwind W ab af p k :: rest)) :
    AllCode W ∧ CodeNest rest :=
  chain_unwind_code_n (rest.length + 1) (Nat.lt_succ_self _) hc

/-- The shape of a stack of an `on abort` function (U5f.2b, U5g.6a): its frame on its
unwinding, on frames of `CodeNest`. -/
def OnAbShape (env : Env) (fs : List SFrame) : Prop :=
  ∃ f W ab af p k rest, fs = .code f :: .unwind W ab af p k :: rest ∧ AllCode W ∧
    CodeNest rest ∧ LeafB env f.body

/-- The frames of a chain below a top frame `f`: code frames and marks, or the shape of
the stack of an `on abort` function. -/
theorem chain_code' {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} (f : Frame) (ws : List SFrame)
    (h : Chain env tys B ann s f.body f.henv ws) :
    AllCode (.code f :: ws) ∨ OnAbShape env (.code f :: ws) := by
  rcases chain_code ws f.body f.henv h with hc | ⟨W, ab, af, p, k, rest, rfl, hl⟩
  · refine .inl fun w hw => ?_
    rcases List.mem_cons.mp hw with rfl | hw
    · exact .inl ⟨f, rfl⟩
    · exact hc w hw
  · obtain ⟨hW, hr⟩ := chain_unwind_code h
    exact .inr ⟨f, W, ab, af, p, k, rest, rfl, hW, hr, hl⟩

/-- No frame of `fs`, and no frame of an unwinding in `fs`, is a `sim` mark (stage S, first
cut). -/
def NoSimD (fs : List SFrame) : Prop := ∀ w ∈ flatU fs, ∀ si o, w ≠ .sim si o

/-- A `sim` mark in the frames of `FramesUS` names a simulation of the state (stage X1). -/
theorem FramesUS.simLt {env : Env} {s : State} {W : List SFrame} (h : FramesUS env s W) :
    ∀ w ∈ W, ∀ si o, w = .sim si o → si < s.sims.size := by
  intro w hw si o e
  subst e
  rcases h.each _ hw with ⟨_, e, -⟩ | ⟨_, _, _, e⟩ | ⟨_, _, e, -⟩ | ⟨_, _, e⟩ | ⟨_, e, h⟩ |
    ⟨_, _, e, -⟩ | ⟨_, _, _, _, e, -⟩ <;> cases e
  exact h

/-- A frame of `rest`, or of an unwinding in `rest`, that is no unwinding is a frame of
`unwList rest`. -/
theorem mem_unwList_of_flat {rest : List SFrame} {w : SFrame} (hw : w ∈ flatU rest)
    (hu : isUnwind w = false) : w ∈ unwList rest := by
  unfold unwList
  rcases mem_flatU.mp hw with hw | ⟨fs, ds, a, p, xs, hx, hw⟩
  · refine List.mem_flatMap.mpr ⟨w, hw, ?_⟩
    cases w <;> simp_all [stripW, isUnwind]
  · exact List.mem_flatMap.mpr ⟨_, hx, hw⟩

theorem noSimD_cons {w : SFrame} {fs : List SFrame} (hw : ∀ si o, w ≠ .sim si o)
    (hu : isUnwind w = false) (h : NoSimD fs) : NoSimD (w :: fs) := by
  intro x hx si o e
  subst e
  rcases mem_flatU.mp hx with hx | ⟨fs', ds, a, p, xs, hu', hx'⟩
  · rcases List.mem_cons.mp hx with e | hx
    · exact hw si o e.symm
    · exact h _ (mem_flatU_self hx) si o rfl
  · rcases List.mem_cons.mp hu' with e | hu'
    · subst e; simp [isUnwind] at hu
    · exact h _ (mem_flatU.mpr (.inr ⟨_, _, _, _, _, hu', hx'⟩)) si o rfl

/-- Each `sim` mark of `fs`, also in an unwinding, names a simulation below `n`
(stage S). -/
def SimBD (n : Nat) (fs : List SFrame) : Prop :=
  ∀ w ∈ flatU fs, ∀ si o, w = .sim si o → si < n

theorem SimBD.of_noSim {n : Nat} {fs : List SFrame} (h : NoSimD fs) : SimBD n fs :=
  fun w hw si o e => absurd e (h w hw si o)

theorem SimBD.mono {n m : Nat} {fs : List SFrame} (h : SimBD n fs) (hle : n ≤ m) : SimBD m fs :=
  fun w hw si o e => Nat.lt_of_lt_of_le (h w hw si o e) hle

theorem simBD_cons {n : Nat} {w : SFrame} {fs : List SFrame}
    (hw : ∀ si o, w = .sim si o → si < n) (hu : isUnwind w = false) (h : SimBD n fs) :
    SimBD n (w :: fs) := by
  intro x hx si o e
  subst e
  rcases mem_flatU.mp hx with hx | ⟨fs', ds, a, p, xs, hu', hx'⟩
  · rcases List.mem_cons.mp hx with e | hx
    · exact hw si o e.symm
    · exact h _ (mem_flatU_self hx) si o rfl
  · rcases List.mem_cons.mp hu' with e | hu'
    · subst e; simp [isUnwind] at hu
    · exact h _ (mem_flatU.mpr (.inr ⟨_, _, _, _, _, hu', hx'⟩)) si o rfl

/-- Each `sim` mark of a chain names a simulation of the state (stage S). -/
theorem chain_simB {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} :
    ∀ (n : Nat) (ws : List SFrame) (b : BodyId) (he : HEnv), ws.length ≤ n →
      Chain env tys B ann s b he ws → SimBD s.sims.size ws := by
  intro n
  induction n with
  | zero =>
    intro ws b he hn _
    rw [List.length_eq_zero_iff.mp (Nat.le_zero.mp hn)]
    intro w hw; simp [flatU] at hw
  | succ n ih =>
    intro ws b he hn hc
    rcases chain_cases hc with rfl | ⟨g, fs, hw, hc', hcase⟩ | ⟨W, ab, af, p, k, rest, rfl, hB, -⟩
    · intro w hw; simp [flatU] at hw
    · have hlen : fs.length + 1 ≤ ws.length := by
        rcases hcase with ⟨rfl, -⟩ | ⟨_, _, _, rfl, -⟩ | ⟨_, rfl, -⟩ | ⟨_, rfl, -⟩ |
          ⟨_, _, rfl, -⟩ | ⟨_, _, rfl, -⟩ <;> simp
      have ihf := ih fs g.body g.henv (by omega) hc'
      rcases hcase with ⟨rfl, -⟩ | ⟨i, c, o, rfl, -⟩ | ⟨k, rfl, -⟩ | ⟨sid, rfl, -⟩ |
          ⟨id, th, rfl, -⟩ | ⟨si, o, rfl, hat, -, -, hsi⟩
      rotate_right
      · refine simBD_cons ?_ rfl (simBD_cons ?_ rfl ihf)
        · intro _ _ e; cases e; exact hsi
        · intro _ _ e; cases e
      · refine simBD_cons ?_ rfl ihf
        intro _ _ e; cases e
      all_goals
        refine simBD_cons ?_ rfl (simBD_cons ?_ rfl ihf) <;> intro _ _ e <;> cases e
    · intro w hw0 si o e
      subst e
      have hU := hB.2.2.2.2.2.1
      rcases mem_flatU.mp hw0 with hw0 | ⟨fs, ds, a, p', xs, hx, hw1⟩
      · rcases List.mem_cons.mp hw0 with e | hw0
        · cases e
        · exact hU.simLt _ (List.mem_append_right _
            (mem_unwList_of_flat (mem_flatU_self hw0) rfl)) si o rfl
      · rcases List.mem_cons.mp hx with e | hx
        · cases e
          exact hU.simLt _ (List.mem_append_left _ hw1) si o rfl
        · exact hU.simLt _ (List.mem_append_right _
            (mem_unwList_of_flat (mem_flatU.mpr (.inr ⟨fs, ds, a, p', xs, hx, hw1⟩)) rfl)) si o rfl

/-- The frames of a chain are no `sim` marks when the state has no simulation (stage S):
a `sim` mark of a chain names a simulation of the state. -/
theorem chain_noSim {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State}
    (hz : s.sims.size = 0) :
    ∀ (n : Nat) (ws : List SFrame) (b : BodyId) (he : HEnv), ws.length ≤ n →
      Chain env tys B ann s b he ws → NoSimD ws := by
  intro n
  induction n with
  | zero =>
    intro ws b he hn _
    rw [List.length_eq_zero_iff.mp (Nat.le_zero.mp hn)]
    intro w hw; simp [flatU] at hw
  | succ n ih =>
    intro ws b he hn hc
    rcases chain_cases hc with rfl | ⟨g, fs, hw, hc', hcase⟩ | ⟨W, ab, af, p, k, rest, rfl, hB, -⟩
    · intro w hw; simp [flatU] at hw
    · have hlen : fs.length + 1 ≤ ws.length := by
        rcases hcase with ⟨rfl, -⟩ | ⟨_, _, _, rfl, -⟩ | ⟨_, rfl, -⟩ | ⟨_, rfl, -⟩ |
          ⟨_, _, rfl, -⟩ | ⟨_, _, rfl, -⟩ <;> simp
      have ihf := ih fs g.body g.henv (by omega) hc'
      rcases hcase with ⟨rfl, -⟩ | ⟨i, c, o, rfl, -⟩ | ⟨k, rfl, -⟩ | ⟨sid, rfl, -⟩ |
          ⟨id, th, rfl, -⟩ | ⟨si, o, rfl, hat, -, -, hsi⟩
      rotate_right
      · omega
      · refine noSimD_cons ?_ rfl ihf
        intro _ _ e; cases e
      all_goals
        refine noSimD_cons ?_ rfl (noSimD_cons ?_ rfl ihf) <;> intro _ _ e <;> cases e
    · intro w hw0 si o e
      subst e
      have hU := hB.2.2.2.2.2.1
      rcases mem_flatU.mp hw0 with hw0 | ⟨fs, ds, a, p', xs, hx, hw1⟩
      · rcases List.mem_cons.mp hw0 with e | hw0
        · cases e
        · exact Nat.not_lt_zero _ (hz ▸ hU.simLt _ (List.mem_append_right _
            (mem_unwList_of_flat (mem_flatU_self hw0) rfl)) si o rfl)
      · rcases List.mem_cons.mp hx with e | hx
        · cases e
          exact Nat.not_lt_zero _ (hz ▸ hU.simLt _ (List.mem_append_left _ hw1) si o rfl)
        · exact Nat.not_lt_zero _ (hz ▸ hU.simLt _ (List.mem_append_right _
            (mem_unwList_of_flat (mem_flatU.mpr (.inr ⟨fs, ds, a, p', xs, hx, hw1⟩)) rfl)) si o rfl)

/-- The frames above the unwinding of a stack of code frames and marks, or of the frame of
an `on abort` function on its unwinding, are code frames and marks. -/
theorem live_shape {env : Env} {fs : List SFrame} (h : AllCode fs ∨ OnAbShape env fs) :
    AllCode (fs.takeWhile (fun f => !isUnwind f)) := by
  rcases h with h | ⟨f, W, ab, af, p, k, rest, rfl, hW, hr, -⟩
  · exact fun w hw => h w ((List.takeWhile_sublist _).subset hw)
  · intro w hw
    simp only [List.takeWhile, isUnwind, Bool.not_false, Bool.not_true, List.mem_cons,
      List.not_mem_nil, or_false] at hw
    subst hw; exact .inl ⟨f, rfl⟩

/-- A body with a terminator that is not of `OnAbT` is not `LeafB`. -/
theorem not_leaf_of_term {env : Env} {b : BodyId} {bd : Body} {j : Nat} {blk : Block}
    (hb : env.prog.bodies[b]? = some bd) (hblk : bd.blocks[j]? = some blk)
    (hk : ¬ OnAbT env bd blk.term.kind) : ¬ LeafB env b :=
  fun hl => hk ((hl bd hb).2 j blk hblk)

/-- The effect of a capability operand with a value is its effect from the types. -/
theorem capE_of_capAt {tys : Tys} {bd : Body} {i : Cells} {cap : CapOperand} {e : EffectId}
    (h : CapAt tys bd i cap e) : capE tys bd cap = some e := by
  rcases h with rfl | ⟨x, rfl, hk, -⟩ | ⟨x, j, rfl, hx, hk⟩
  · rfl
  · simp [capE, hk]
  · simp [capE, hx, hk]

/-- A `perform` of `Fail` is not a terminator of an `on abort` function (U5f.6a). -/
theorem not_onAbT_fail {env : Env} {tys : Tys} {bd : Body} {i : Cells} {cap : CapOperand}
    {op : OpIdx} {args : Array Operand} {dest : Place} {n : BlockId} {u : Option BlockId}
    {e : EffectId} {d : EffectDecl} (htys : env.tys = tys) (hcap : CapAt tys bd i cap e)
    (hd : env.tys.effects[e]? = some d) (hn : d.name = "Fail") :
    ¬ OnAbT env bd (.Perform cap op args dest n u) := by
  rintro (h | ⟨cap', _, _, _, _, _, e', d', e1, hce, hd', -, hn', -⟩ | ⟨_, _, _, _, _, _, _, _, e1, -⟩)
  · rcases h with h | h | h | ⟨_, h⟩ | ⟨_, _, _, h⟩ <;> cases h
  · injection e1 with e2; subst e2
    rw [htys, capE_of_capAt hcap] at hce; cases hce
    rw [hd] at hd'; cases hd'
    exact hn' hn
  · cases e1

/-- Below a top frame whose body is not `LeafB`, the chain is code frames and marks. -/
theorem chain_code_nl {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} {ws : List SFrame} {b : BodyId} {he : HEnv}
    (h : Chain env tys B ann s b he ws) (hnl : ¬ LeafB env b) : AllCode ws :=
  (chain_code ws b he h).resolve_right fun ⟨_, _, _, _, _, _, _, hl⟩ => hnl hl

/-- Below a top frame at a terminator that is not of `OnAbT`, the chain has no unwinding. -/
theorem chain_noU_of_term {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} {ws : List SFrame} {b : BodyId} {he : HEnv}
    {bd : Body} {j : Nat} {blk : Block} (h : Chain env tys B ann s b he ws)
    (hb : env.prog.bodies[b]? = some bd) (hblk : bd.blocks[j]? = some blk)
    (hk : ¬ OnAbT env bd blk.term.kind) : ∀ w ∈ ws, isUnwind w = false :=
  (chain_code_nl h (not_leaf_of_term hb hblk hk)).noU

/-! ### `resume` (M9 step B.2) -/

theorem run_derefVal_kont (k : Nat) (s : State) :
    StateT.run (ExceptT.run (derefVal (.kont k))) s = (.ok (.kont k), s) := rfl

theorem run_resume_term (env : Env) (bd : Body) (s : State) (f : Frame) (ws : List SFrame)
    (kl : LocalId) (arg : Operand) (dest : Place) (n : BlockId) (u : Option BlockId) (a : Addr)
    (k : Nat) (hfr : s.frames = .code f :: ws) (hpl : PlainLocal f kl a)
    (hv : s.heap[a]? = some (some (.kont k))) :
    StateT.run (ExceptT.run (execTerm env bd (.Resume ⟨kl, #[]⟩ arg dest n u))) s =
      StateT.run (ExceptT.run (readOperand arg >>= fun v => await dest (some n) >>= fun _ =>
        resume env k v)) s := by
  unfold execTerm
  simp only [run_bind, evalPlace, deepFuel_succ, run_evalPlace_local s f kl a 99999 ⟨ws, hfr⟩ hpl,
    run_load s a _ hv]
  simp only [run_derefVal_kont, run_bind]

/-- The state after a `resume` of a fresh `once` continuation `k` takes its frames back. -/
def resumeState (s : State) (k : Nat) (r : ContRec) : State :=
  { { s with conts := s.conts.set! k { r with st := .resumed, frames := [] } } with
    frames := r.frames ++ s.frames }

/-- A `resume` of a record of the running task keeps the held frames (U5g.3). -/
theorem heldFrames_resumeState {s : State} {k : Nat} {r : ContRec} (hk : s.conts[k]? = some r)
    (ho : r.owner = s.cur) : heldFrames (resumeState s k r) = heldFrames s := by
  unfold resumeState heldFrames
  have e := map_set_of (F := freshFrO s.cur) s.conts k { r with st := .resumed, frames := [] }
    fun x hx => by
      rw [hk] at hx; cases hx; unfold freshFrO; simp [ho]
  simp only [List.flatMap_def] at e ⊢
  rw [e]

/-- A `resume` of a fresh `once` continuation keeps the templates and the frames of the
other tasks. -/
theorem templFrames_resumeState {s : State} {k : Nat} {r : ContRec} (hk : s.conts[k]? = some r)
    (hst : r.st = .fresh) : templFrames (resumeState s k r) = templFrames s :=
  templFrames_eq_of_map (map_templFr_set _ _ _ fun x hx => by
    rw [hk] at hx; cases hx; unfold templFr; rw [hst]; rfl)

theorem templEq_resumeState {s : State} {k : Nat} {r : ContRec} (hk : s.conts[k]? = some r)
    (hst : r.st = .fresh) (ho : r.owner = s.cur) : TemplEq s (resumeState s k r) :=
  templEq_of_map (map_templR_set _ _ _ fun x hx => by
    rw [hk] at hx; cases hx; unfold templR; rw [hst]) (heldFrames_resumeState hk ho)

theorem taskFrames_resumeState {s : State} {k : Nat} {r : ContRec} (hk : s.conts[k]? = some r)
    (hst : r.st = .fresh) (ho : r.owner = s.cur) : taskFrames (resumeState s k r) = taskFrames s := by
  unfold resumeState
  rw [taskFrames_setFrames]
  exact taskFrames_conts_set hk (by unfold templFr; rw [hst]; rfl)
    (by unfold freshFrO; simp [ho])

theorem run_resume_fresh (env : Env) (s : State) (k : Nat) (r : ContRec) (v : Val)
    (hk : s.conts[k]? = some r) (hst : r.st = .fresh) (hm : r.multi = false) :
    StateT.run (ExceptT.run (resume env k v)) s =
      StateT.run (ExceptT.run (deliver env v)) (resumeState s k r) := by
  unfold resume
  simp only [run_bind, run_get, hk, hst, hm, Bool.false_eq_true, ↓reduceIte, run_modify, run_pure]
  simp only [resumeState, hm]

theorem safe_resume_done (env : Env) (s : State) (k : Nat) (r : ContRec) (v : Val)
    (Q : Unit → State → Prop)
    (hk : s.conts[k]? = some r) (hst : r.st ≠ .fresh) (hm : r.multi = false ∨ r.st = .dropped) :
    Safe (resume env k v) s Q := by
  unfold resume Safe
  cases h : r.st with
  | fresh => exact absurd h hst
  | dropped => simp [run_bind, run_get, hk, h, fault]; trivial
  | resumed =>
    have hm' : r.multi = false := hm.resolve_right (by rw [h]; exact fun e => by cases e)
    simp [run_bind, run_get, hk, h, hm', fault]; trivial

/-- With no expired timer, `lateTimeout` changes nothing (M9 step B.2, U5a). -/
theorem safe_lateTimeout (s : State) (hex : s.expired = []) :
    Safe lateTimeout s fun _ s' => s' = s := by
  unfold lateTimeout
  unfold Safe
  simp [run_bind, run_get, hex]
  rfl

theorem splitAt_congr {p : SFrame → Bool} (q : SFrame → Bool) (h : ∀ f, p f = q f)
    (l : List SFrame) : splitAt p l = splitAt q l := by
  have : p = q := funext h
  rw [this]

theorem splitAt_take (p q : SFrame → Bool) : ∀ (fs : List SFrame) (m : SFrame),
    m ∈ fs.takeWhile q → p m = true → ∃ pre w post, fs = pre ++ w :: post ∧ p w = true ∧
      (∀ x ∈ pre, q x = true) ∧ splitAt p fs = some (pre ++ [w], post)
  | [], m, hm, _ => by simp at hm
  | a :: l, m, hm, hp => by
    by_cases hq : q a = true
    · rw [List.takeWhile_cons_of_pos hq] at hm
      by_cases hpa : p a = true
      · exact ⟨[], a, l, rfl, hpa, by simp, by simp [splitAt, List.findIdx?_cons, hpa]⟩
      · rcases List.mem_cons.mp hm with rfl | hm
        · exact absurd hp hpa
        obtain ⟨pre, w, post, rfl, hw, hpre, hs⟩ := splitAt_take p q l m hm hp
        refine ⟨a :: pre, w, post, rfl, hw, ?_, ?_⟩
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact hq
          · exact hpre x hx
        · unfold splitAt at hs ⊢
          cases hi : (pre ++ w :: post).findIdx? p with
          | none => rw [hi] at hs; cases hs
          | some i =>
            rw [hi] at hs
            simp only [Option.some.injEq, Prod.mk.injEq] at hs
            simp only [List.findIdx?_cons, Bool.not_eq_true] at hpa ⊢
            simp [hpa, hi, List.take_succ_cons, List.drop_succ_cons, hs.1, hs.2]
    · rw [List.takeWhile_cons_of_neg hq] at hm
      simp at hm


theorem outerMark_none {p : SFrame → Bool} :
    ∀ {fs : List SFrame}, outerMark p fs = none → ∀ y ∈ fs.takeWhile (fun w => !isUnwind w), p y = false
  | [], _ => fun y hy => by simp at hy
  | x :: xs, h => by
    intro y hy
    unfold outerMark at h
    by_cases hu : isUnwind x = true
    · simp [hu] at hy
    simp only [hu, Bool.false_eq_true, ↓reduceIte] at h
    have hu' : isUnwind x = false := by simpa using hu
    rw [List.takeWhile_cons_of_pos (by simp [hu'])] at hy
    cases ho : outerMark p xs with
    | some t => rw [ho] at h; obtain ⟨_, _, _⟩ := t; cases h
    | none =>
      rw [ho] at h
      rcases List.mem_cons.mp hy with rfl | hy
      · by_cases hp : p y = true
        · simp [hp] at h
        · simpa using hp
      · exact outerMark_none ho y hy

theorem outerMark_some {p : SFrame → Bool} :
    ∀ {fs a b : List SFrame} {m : SFrame}, outerMark p fs = some (a, m, b) →
      fs = a ++ m :: b ∧ (∀ x ∈ a, isUnwind x = false) ∧ p m = true ∧
      ∀ y ∈ b.takeWhile (fun w => !isUnwind w), p y = false
  | [], _, _, _, h => by cases h
  | x :: xs, a, b, m, h => by
    unfold outerMark at h
    by_cases hu : isUnwind x = true
    · simp [hu] at h
    simp only [hu, Bool.false_eq_true, ↓reduceIte] at h
    have hu' : isUnwind x = false := by simpa using hu
    cases ho : outerMark p xs with
    | some t =>
      obtain ⟨a', m', b'⟩ := t
      rw [ho] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      obtain ⟨e, hpre, hpm, hb⟩ := outerMark_some ho
      refine ⟨by rw [e]; rfl, fun z hz => ?_, hpm, hb⟩
      rcases List.mem_cons.mp hz with rfl | hz
      · exact hu'
      · exact hpre z hz
    | none =>
      rw [ho] at h
      by_cases hp : p x = true
      · simp only [hp, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨rfl, fun z hz => by simp at hz, hp, outerMark_none ho⟩
      · simp [hp] at h

/-- `lateTimeout` fires (U5b): a live mark of the running task whose id expired starts an
unwinding of the frames up to it, then `fail("timeout")` with the handlers of the mark.
At a `checkInterrupt` it is the outermost such mark. A `resume` is no check (ADR 0010). -/
def LateFire (s s' : State) : Prop :=
  ∃ id h pre rest, s.frames = pre ++ .timeout id h :: rest ∧
    (∀ x ∈ pre, isUnwind x = false) ∧ id ∈ s.expired ∧
    s' = { s with expired := s.expired.filter (· != id),
                  frames := .unwind (pre ++ [.timeout id h]) [] (.fail "timeout" h) false [] :: rest }

/-- No live timeout mark of the stack has an expired id (U5b.2c). -/
def NoLate (s : State) : Prop :=
  ∀ x ∈ s.expired, ∀ th, SFrame.timeout x th ∉ s.frames.takeWhile (fun w => !isUnwind w)

/-- A scope of the task of `s` has a failure that the task did not see, and its mark is live
(stage X4): `checkInterrupt` starts an unwinding up to the mark. -/
def LiveFail (s : State) : Prop :=
  ∃ sid sc, (SFrame.scope sid ∈ s.frames.takeWhile (fun w => !isUnwind w) ∨
      ∃ ts h, SFrame.fork sid ts h ∈ s.frames.takeWhile (fun w => !isUnwind w)) ∧
    s.scopes[sid]? = some sc ∧ sc.failure ≠ none ∧ sc.propagated = false ∧ sc.owner = s.cur

/-- `LiveFail` in a state with the same frames whose scopes of the task stay. -/
theorem LiveFail.keep {s s' : State} (h : LiveFail s) (hf : s'.frames = s.frames)
    (hc : s'.cur = s.cur)
    (hs : ∀ (x : Nat) (sc : Weft.Sem.ScopeRec), s.scopes[x]? = some sc → sc.owner = s.cur →
      s'.scopes[x]? = some sc) : LiveFail s' := by
  obtain ⟨sid, sc, h1, h2, h3, h4, h5⟩ := h
  exact ⟨sid, sc, by rw [hf]; exact h1, hs sid sc h2 h5, h3, h4, h5.trans hc.symm⟩

/-- `NoLate` says that no mark of the live frames has an expired id. -/
theorem noLate_live {s : State} (h : NoLate s) {x : Nat} (hx : x ∈ s.expired)
    (hm : TmIn x (s.frames.takeWhile (fun w => !isUnwind w))) : False := by
  obtain ⟨th, hm⟩ := hm
  rw [flatU_of_noUnwind (fun w hw => by simpa using of_mem_takeWhile hw)] at hm
  exact h x hx th hm

/-- With no unwinding on the stack, `NoLate` says that no mark of the stack has an expired
id. -/
theorem noLate_absurd {s : State} (h : NoLate s) (hu : ∀ w ∈ s.frames, isUnwind w = false)
    {x : Nat} (hx : x ∈ s.expired) (hm : TmIn x s.frames) : False := by
  obtain ⟨th, hm⟩ := hm
  rw [flatU_of_noUnwind hu] at hm
  have e : ∀ fs : List SFrame, (∀ w ∈ fs, isUnwind w = false) →
      fs.takeWhile (fun w => !isUnwind w) = fs := by
    intro fs
    induction fs with
    | nil => intro _; rfl
    | cons a l ih =>
      intro h
      rw [List.takeWhile_cons_of_pos (by simp [h a (List.mem_cons_self ..)]),
        ih fun w hw => h w (List.mem_cons_of_mem _ hw)]
  have e := e s.frames hu
  exact h x hx th (by rw [e]; exact hm)

/-- `lateTimeout` has no UB: it changes nothing, or it fires (U5b). -/
theorem safe_lateTimeoutF (s : State) :
    Safe lateTimeout s fun r s' => (r = false ∧ s' = s ∧ NoLate s) ∨ (r = true ∧ LateFire s s') := by
  unfold lateTimeout
  unfold Safe
  by_cases he : s.expired.isEmpty = true
  · simp only [run_bind, run_get, he, ↓reduceIte, run_pure]
    refine .inl ⟨trivial, trivial, fun x hx => ?_⟩
    rw [List.isEmpty_iff.mp he] at hx; cases hx
  simp only [run_bind, run_get, he, Bool.false_eq_true, ↓reduceIte]
  cases ho : outerMark (fun f => match f with
      | SFrame.timeout x _ => s.expired.contains x
      | _ => false) s.frames with
  | none =>
    simp only [run_pure]
    refine .inl ⟨trivial, trivial, fun x hx th hm => ?_⟩
    have := outerMark_none ho _ hm
    simp at this
    exact this hx
  | some t =>
    obtain ⟨pre, m, rest⟩ := t
    obtain ⟨hfr, hpre, hpm, hb⟩ := outerMark_some ho
    cases m with
    | timeout id h =>
      simp only [run_bind, run_modify, run_pure]
      exact .inr ⟨trivial, id, h, pre, rest, hfr, hpre, List.elem_iff.mp hpm, rfl⟩
    | _ => simp at hpm

/-- An interrupt of the running task whose mark is `mk` (stage X4): a timeout mark whose id
expired, or the mark of a scope of the task with a failure that the task did not see. The
unwinding ends with `fail m` with the handlers `h`; the ids `xs` go from `expired`, and
`sc'` is the table of the scopes after the interrupt. -/
def IntAt (s : State) (mk : SFrame) (m : String) (h : HEnv) (xs : List Nat)
    (sc' : Array Weft.Sem.ScopeRec) : Prop :=
  (∃ id, mk = .timeout id h ∧ m = "timeout" ∧ id ∈ s.expired ∧ xs = [id] ∧ sc' = s.scopes) ∨
  ∃ sid sc, (mk = .scope sid ∨ ∃ ts h', mk = .fork sid ts h') ∧ s.scopes[sid]? = some sc ∧
    sc.failure = some m ∧
    sc.propagated = false ∧ sc.owner = s.cur ∧ sc.henv = h ∧ xs = [] ∧
    sc' = s.scopes.set! sid { sc with propagated := true }

/-- An interrupt fires (U5b, stage X4): the frames up to a live mark of the running task
start an unwinding, then `fail` with the handlers of the mark. -/
def IntFire (s s' : State) : Prop :=
  ∃ mk m h xs sc' pre rest, s.frames = pre ++ mk :: rest ∧ (∀ x ∈ pre, isUnwind x = false) ∧
    IntAt s mk m h xs sc' ∧
    s' = { s with expired := s.expired.filter (fun x => !xs.contains x), scopes := sc',
                  frames := .unwind (pre ++ [mk]) [] (.fail m h) false [] :: rest }

theorem filter_bne_eq (l : List Nat) (id : Nat) :
    l.filter (· != id) = l.filter fun x => ![id].contains x := by
  congr 1; funext x; by_cases hx : x = id <;> simp [hx]

theorem LateFire.int {s s' : State} (h : LateFire s s') : IntFire s s' := by
  obtain ⟨id, h, pre, rest, hfr, hpre, hid, rfl⟩ := h
  exact ⟨_, _, h, _, _, pre, rest, hfr, hpre, .inl ⟨id, rfl, rfl, hid, rfl, rfl⟩, by rw [filter_bne_eq]⟩

theorem IntAt.up {s : State} {mk : SFrame} {m : String} {h : HEnv} {xs : List Nat}
    {sc' : Array Weft.Sem.ScopeRec} (hi : IntAt s mk m h xs sc') : ScopesUp s.cur s.scopes sc' := by
  rcases hi with ⟨id, -, -, -, -, rfl⟩ | ⟨sid, sc, -, hsc, -, -, ho, -, -, rfl⟩
  · exact .refl _
  · exact .prop _ sid sc hsc ho

theorem IntAt.noU {s : State} {mk : SFrame} {m : String} {h : HEnv} {xs : List Nat}
    {sc' : Array Weft.Sem.ScopeRec} (hi : IntAt s mk m h xs sc') : isUnwind mk = false := by
  rcases hi with ⟨id, rfl, -⟩ | ⟨sid, sc, rfl | ⟨_, _, rfl⟩, -⟩ <;> rfl

theorem IntAt.noCell {s : State} {mk : SFrame} {m : String} {h : HEnv} {xs : List Nat}
    {sc' : Array Weft.Sem.ScopeRec} (hi : IntAt s mk m h xs sc') (l : LocalId) :
    mk.cellOf l = none := by
  rcases hi with ⟨id, rfl, -⟩ | ⟨sid, sc, rfl | ⟨_, _, rfl⟩, -⟩ <;> rfl

/-- With no scope that has a failure, an interrupt is a timeout (stage X4). -/
theorem IntFire.late {s s' : State} (h : IntFire s s')
    (hn : ∀ (sid : Nat) (sc : Weft.Sem.ScopeRec),
      (SFrame.scope sid ∈ s.frames ∨ ∃ ts h, SFrame.fork sid ts h ∈ s.frames) →
      s.scopes[sid]? = some sc → sc.failure = none) : LateFire s s' := by
  obtain ⟨mk, m, h, xs, sc', pre, rest, hfr, hpre, hi, rfl⟩ := h
  rcases hi with ⟨id, rfl, rfl, hid, rfl, rfl⟩ | ⟨sid, sc, hmk, hsc, hf, -⟩
  · exact ⟨id, h, pre, rest, hfr, hpre, hid, by rw [filter_bne_eq]⟩
  · have hin : mk ∈ s.frames := by rw [hfr]; exact List.mem_append_right _ (List.mem_cons_self ..)
    have hmem : SFrame.scope sid ∈ s.frames ∨ ∃ ts h, SFrame.fork sid ts h ∈ s.frames := by
      rcases hmk with rfl | ⟨ts, h', rfl⟩
      · exact .inl hin
      · exact .inr ⟨ts, h', hin⟩
    rw [hn sid sc hmem hsc] at hf
    cases hf

/-- A fire of an interrupt keeps the timeout marks: the mark and the frames above it go into
the new unwinding, and an id that goes from `expired` is the id of the mark (U5b.2b). -/
theorem IntFire.nextId {s s' : State} (h : IntFire s s') : s'.nextId = s.nextId := by
  obtain ⟨_, _, _, _, _, _, _, -, -, -, rfl⟩ := h; rfl

theorem markFrom_int {s s' : State} (h : IntFire s s') : MarkFrom s s' := by
  obtain ⟨mk, m, th, xs, sc', pre, rest, hfr, -, hi, rfl⟩ := h
  have hin : ∀ w, w ∈ pre ++ [mk] → w ∈ flatU (s.frames ++ contFrames s) := by
    intro w hw
    refine mem_flatU.mpr (.inl (List.mem_append_left _ ?_))
    rw [hfr]
    rcases List.mem_append.mp hw with hw | hw
    · exact List.mem_append_left _ hw
    · rw [List.mem_singleton.mp hw]; exact List.mem_append_right _ (List.mem_cons_self ..)
  have hrest : ∀ w, w ∈ rest → w ∈ s.frames ++ contFrames s := fun w hw =>
    List.mem_append_left _ (by rw [hfr]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hw))
  refine markFrom_flat (fun w hw => ?_) (fun x hx => ?_)
  · change w ∈ flatU ((SFrame.unwind (pre ++ [mk]) [] (.fail m th) false [] :: rest) ++
      contFrames s) at hw
    rcases mem_flatU.mp hw with hw | ⟨fs1, ds, a1, p1, xs1, hu, hm⟩
    · rcases List.mem_append.mp hw with hw | hw
      · rcases List.mem_cons.mp hw with rfl | hw
        · exact .inr (.inl rfl)
        · exact .inr (.inr (mem_flatU.mpr (.inl (hrest w hw))))
      · exact .inr (.inr (mem_flatU.mpr (.inl (List.mem_append_right _ hw))))
    · rcases List.mem_append.mp hu with hu | hu
      · rcases List.mem_cons.mp hu with hu | hu
        · simp only [SFrame.unwind.injEq] at hu
          rw [hu.1] at hm
          exact .inr (.inr (hin w hm))
        · exact .inr (.inr (mem_flatU.mpr (.inr ⟨fs1, ds, a1, p1, xs1, hrest _ hu, hm⟩)))
      · exact .inr (.inr (mem_flatU.mpr (.inr ⟨fs1, ds, a1, p1, xs1, List.mem_append_right _ hu, hm⟩)))
  · rcases hi with ⟨id, rfl, -, -, rfl, -⟩ | ⟨sid, sc, -, -, -, -, -, -, rfl, -⟩
    · by_cases e : x = id
      · subst e
        exact .inr ⟨th, hin _ (List.mem_append_right _ (List.mem_singleton_self _))⟩
      · exact .inl (List.mem_filter.mpr ⟨hx, by simp [e]⟩)
    · exact .inl (List.mem_filter.mpr ⟨hx, rfl⟩)

/-- A fire of an interrupt keeps the background facts. -/
theorem BgKeep.int {s0 s s' : State} (hb : BgKeep s0 s) (h : IntFire s s') : BgKeep s0 s' := by
  obtain ⟨mk, m, th, xs, sc', pre, rest, -, -, hi, rfl⟩ := h
  exact ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1,
    hb.2.2.2.2.1.trans (ScopesUp.keep hi.up rfl (.of_eq rfl)), hb.2.2.2.2.2⟩

theorem LateFire.nextId {s s' : State} (h : LateFire s s') : s'.nextId = s.nextId := h.int.nextId

/-- In a program with no `spawn` no scope has a failure, so an interrupt is a timeout. -/
theorem IntFire.late_noSpawn {env : Env} {tys : Tys} {B : BodyId → Prop} {s s' : State}
    (h : IntFire s s') (hso : ScopesOk env tys B s) (hn : NoSpawnE env) : LateFire s s' :=
  h.late fun sid sc _ hs => Classical.byContradiction fun hf => ((hso sid sc hs).1 hf).2.2 hn

theorem markFrom_late {s s' : State} (h : LateFire s s') : MarkFrom s s' := markFrom_int h.int

/-- `scopeFailUnwind` of a live scope mark fires (stage X4). -/
theorem safe_scopeFailUnwind (s : State) (sid : Nat) (sc : Weft.Sem.ScopeRec)
    (hm : SFrame.scope sid ∈ s.frames.takeWhile (fun w => !isUnwind w) ∨
      ∃ ts h, SFrame.fork sid ts h ∈ s.frames.takeWhile (fun w => !isUnwind w))
    (hc : AllCode (s.frames.takeWhile (fun w => !isUnwind w)))
    (hsc : s.scopes[sid]? = some sc) (hf : sc.failure.isSome = true) (hp : sc.propagated = false)
    (ho : sc.owner = s.cur) :
    Safe (scopeFailUnwind sid) s fun r s' => r = true ∧ IntFire s s' := by
  obtain ⟨m, hm'⟩ := Option.isSome_iff_exists.mp hf
  obtain ⟨mk0, hm0, hp0⟩ : ∃ mk0, mk0 ∈ s.frames.takeWhile (fun w => !isUnwind w) ∧
      (match mk0 with
        | .scope x | .fork x _ _ => x == sid
        | _ => false) = true := by
    rcases hm with hm | ⟨ts, h, hm⟩
    · exact ⟨_, hm, by simp⟩
    · exact ⟨_, hm, by simp⟩
  obtain ⟨pre, w, post, hfr, hw, hpre, hs⟩ := splitAt_take
    (fun f : SFrame => match f with
      | .scope x | .fork x _ _ => x == sid
      | _ => false) (fun w => !isUnwind w) s.frames mk0 hm0 hp0
  have hwl : w ∈ s.frames.takeWhile (fun w => !isUnwind w) := by
    have hnw : isUnwind w = false := by
      cases w <;> first | rfl | simp at hw
    rw [hfr, List.takeWhile_append_of_pos hpre, List.takeWhile_cons_of_pos (by simp [hnw])]
    simp
  have hwe : w = .scope sid ∨ ∃ ts h, w = .fork sid ts h := by
    rcases hc w hwl with
      ⟨g, rfl⟩ | ⟨i, c, o, rfl⟩ | ⟨k, rfl⟩ | ⟨x, rfl⟩ | ⟨id, th, rfl⟩ | ⟨si, so, rfl⟩ |
      ⟨x, ts, h, rfl⟩ <;> simp at hw
    · exact .inl (by rw [hw])
    · exact .inr ⟨ts, h, by rw [hw]⟩
  unfold scopeFailUnwind Safe
  simp only [run_bind, run_get]
  rw [show splitAt _ s.frames = _ from
    (splitAt_congr _ (fun f => by cases f <;> rfl) _).trans hs]
  simp only [hsc, hm', run_bind, run_get, run_modify, run_pure]
  refine ⟨trivial, w, m, sc.henv, [], _, pre, post, hfr, fun x hx => by simpa using hpre x hx,
    .inr ⟨sid, sc, hwe, hsc, hm', hp, ho, rfl, rfl, rfl⟩, ?_⟩
  simp [hm', filter_all_true]

/-- `checkInterrupt` of a task that is not cancelled, when the frames above the first
unwinding are code frames and marks (U5f.2b: also the frame of an `on abort` function on
its unwinding): no UB; it changes nothing, or a timeout fires (U5b), or the owner of a
scope sees a failure of a child (stage X4). -/
theorem safe_checkInterruptL (s : State) (t : Weft.Sem.Task) (ht : s.tasks[s.cur]? = some t)
    (hcn : t.cancel = true → s.frames.any isUnwind = true)
    (hc : AllCode (s.frames.takeWhile (fun w => !isUnwind w))) :
    Safe checkInterrupt s fun r s' => (r = false ∧ s' = s ∧ NoLate s ∧ ¬ LiveFail s) ∨ (r = true ∧ IntFire s s') := by
  have hdf : StateT.run (ExceptT.run (defers s.cur)) s = (.ok (s.frames.any isUnwind), s) := by
    unfold defers framesOf; simp only [run_bind, run_get, beq_self_eq_true, ↓reduceIte, run_pure]
  have hcn' : (t.cancel && !(s.frames.any isUnwind)) = false := by
    cases h : t.cancel
    · rfl
    · rw [hcn h]; rfl
  unfold checkInterrupt taskOf
  simp only [Safe, run_bind, run_get, ht, run_pure, hdf, hcn', Bool.false_eq_true,
    ↓reduceIte]
  have h := safe_lateTimeoutF s
  unfold Safe at h
  revert h
  cases e : StateT.run (ExceptT.run lateTimeout) s with
  | mk r s1 =>
    intro h
    cases r with
    | error x => cases x <;> simp_all
    | ok b =>
      rcases h with ⟨rfl, rfl, hnl⟩ | ⟨rfl, hl⟩
      · simp only [Bool.false_eq_true, ↓reduceIte, run_bind, run_get, beq_self_eq_true,
          run_pure, liveFrames, framesOf]
        cases hfd : List.findSome? (fun f => match f with
            | SFrame.scope x | .fork x _ _ =>
              match s1.scopes[x]? with
              | some sc => if !sc.propagated && sc.failure.isSome && sc.owner == s1.cur then some x else none
              | none => none
            | _ => none) (s1.frames.takeWhile (fun w => !isUnwind w)).reverse with
        | none =>
          refine .inl ⟨rfl, rfl, hnl, fun ⟨sid, sc, h1, h2, h3, h4, h5⟩ => ?_⟩
          rcases h1 with h1 | ⟨ts, h, h1⟩
          · have h := List.findSome?_eq_none_iff.mp hfd _ (List.mem_reverse.mpr h1)
            simp only [h2, h4, h5, Bool.not_false, Option.isSome_iff_ne_none.mpr h3, beq_self_eq_true,
              Bool.and_self, ↓reduceIte] at h
            cases h
          · have h := List.findSome?_eq_none_iff.mp hfd _ (List.mem_reverse.mpr h1)
            simp only [h2, h4, h5, Bool.not_false, Option.isSome_iff_ne_none.mpr h3, beq_self_eq_true,
              Bool.and_self, ↓reduceIte] at h
            cases h
        | some sid =>
          obtain ⟨w, hw, hws⟩ := List.exists_of_findSome?_eq_some hfd
          have hw := List.mem_reverse.mp hw
          rcases hc w hw with
            ⟨g, rfl⟩ | ⟨i, c, o, rfl⟩ | ⟨k, rfl⟩ | ⟨x, rfl⟩ | ⟨id, th, rfl⟩ | ⟨si, so, rfl⟩ |
            ⟨x, ts, h, rfl⟩
          case inr.inr.inr.inl =>
            dsimp only at hws
            split at hws
            · rename_i sc hsc
              split at hws
              · rename_i hcnd
                cases hws
                simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hcnd
                have hs := safe_scopeFailUnwind s1 sid sc (.inl hw) hc hsc hcnd.1.2 hcnd.1.1 hcnd.2
                refine safe_mono _ s1 _ _ hs fun _ _ h => .inr h
              · cases hws
            · cases hws
          case inr.inr.inr.inr.inr.inr =>
            dsimp only at hws
            split at hws
            · rename_i sc hsc
              split at hws
              · rename_i hcnd
                cases hws
                simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hcnd
                have hs := safe_scopeFailUnwind s1 sid sc (.inr ⟨ts, h, hw⟩) hc hsc hcnd.1.2
                  hcnd.1.1 hcnd.2
                refine safe_mono _ s1 _ _ hs fun _ _ h => .inr h
              · cases hws
            · cases hws
          all_goals cases hws
      · simp only [↓reduceIte, run_pure]
        exact .inr ⟨trivial, hl.int⟩

/-- `checkInterrupt` of a task that is not cancelled, with code frames and marks. -/
theorem safe_checkInterruptF (s : State) (t : Weft.Sem.Task) (ht : s.tasks[s.cur]? = some t)
    (hcn : t.cancel = false) (hc : AllCode s.frames) :
    Safe checkInterrupt s fun r s' => (r = false ∧ s' = s ∧ NoLate s ∧ ¬ LiveFail s) ∨ (r = true ∧ IntFire s s') :=
  safe_checkInterruptL s t ht (fun h => by rw [hcn] at h; cases h) (fun w hw => hc w ((List.takeWhile_sublist _).subset hw))

/-- Two frames with the same cells. -/
def SameCells (x y : SFrame) : Prop :=
  ∀ l : LocalId, x.cellOf l = y.cellOf l ∧ x.ownCell l = y.ownCell l

/-- Two lists of frames with the same cells, frame by frame. -/
inductive CellsEq : List SFrame → List SFrame → Prop
  | nil : CellsEq [] []
  | cons {x y : SFrame} {l₁ l₂ : List SFrame} : SameCells x y → CellsEq l₁ l₂ →
      CellsEq (x :: l₁) (y :: l₂)

theorem CellsEq.append {a b c d : List SFrame} (h1 : CellsEq a b) (h2 : CellsEq c d) :
    CellsEq (a ++ c) (b ++ d) := by
  induction h1 with
  | nil => exact h2
  | cons hxy _ ih => exact .cons hxy ih

theorem forall₂_mem {l₁ l₂ : List SFrame} (h : CellsEq l₁ l₂) :
    ∀ z' ∈ l₂, ∃ z ∈ l₁, SameCells z z' := by
  induction h with
  | nil => intro z hz; cases hz
  | cons hxy _ ih =>
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact ⟨_, List.mem_cons_self .., hxy⟩
    · obtain ⟨w, hw, hs⟩ := ih z hz
      exact ⟨w, List.mem_cons_of_mem _ hw, hs⟩

/-- Frames with the same cells keep `Disj` pairwise. -/
theorem pairwise_sameCells {l₁ l₂ : List SFrame} (h : CellsEq l₁ l₂)
    (hp : List.Pairwise Disj l₁) : List.Pairwise Disj l₂ := by
  induction h with
  | nil => exact List.Pairwise.nil
  | cons hxy hr ih =>
    obtain ⟨h1, h2⟩ := List.pairwise_cons.mp hp
    refine List.pairwise_cons.mpr ⟨fun z' hz' => ?_, ih h2⟩
    obtain ⟨z, hz, hs⟩ := forall₂_mem hr z' hz'
    intro l₁ l₂ a ha hb
    exact h1 z hz l₁ l₂ a (by rw [(hxy l₁).2]; exact ha) (by rw [(hs l₂).1]; exact hb)

theorem forall₂_sameCells_refl (l : List SFrame) : CellsEq l l := by
  induction l with
  | nil => exact .nil
  | cons x l ih => exact .cons (fun _ => ⟨rfl, rfl⟩) ih

/-- The facts of a `perform` whose result goes to a whole local `l` (M9 step B.2), as
`wterm_facts`. -/
theorem perform_facts {cap : CapOperand} {op : OpIdx} {args : Array Operand} {l : LocalId}
    {n : BlockId} {u : Option BlockId} :
    UsesOnly (TermKind.Perform cap op args ⟨l, #[]⟩ n u).useOps ∧
    CellOp.use l ∈ (TermKind.Perform cap op args ⟨l, #[]⟩ n u).useOps ∧
    n ∈ (TermKind.Perform cap op args ⟨l, #[]⟩ n u).succs ∧
    n ∈ (TermKind.Perform cap op args ⟨l, #[]⟩ n u).normalSuccs ∧
    ∀ (ret : LocalId) (t : Cells),
      (t.run ((TermKind.Perform cap op args ⟨l, #[]⟩ n u).initOps ret)).run
        ((TermKind.Perform cap op args ⟨l, #[]⟩ n u).edgeOps n) =
      (t.run ((TermKind.Perform cap op args ⟨l, #[]⟩ n u).initOps ret)).run (setOps l) := by
  refine ⟨usesOnly_append (usesOnly_append ?_ (usesOnly_flatMap _)) (usesOnly_place _),
    by simp [TermKind.useOps, Place.useOps], by simp [TermKind.succs, TermKind.normalSuccs],
    by simp [TermKind.normalSuccs], fun ret t => by simp [TermKind.edgeOps, Place.writeOps]⟩
  cases cap with
  | Local p => exact usesOnly_place _
  | Row _ => exact fun _ h => by cases h

/-- The facts of a `resume` of the fragment at the end of a block (M9 step B.2): the
continuation local holds a continuation, and the argument has a shape. -/
theorem resume_facts {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} (hP : ProgFrag env tys B ann) {s : State} {f : Frame}
    {bd : Body} {blk : Block} {c0 i0 : Cells} (hB : B f.body)
    (hb : env.prog.bodies[f.body]? = some bd) (hblk : bd.blocks[f.block]? = some blk)
    (hc0 : (ann f.body).1[f.block]? = some (some c0)) (hi0 : (ann f.body).2[f.block]? = some (some i0))
    (hcl : blk.cleanup = false)
    (hinv : FrameInv tys bd s f (c0.run (stmtsOps bd blk blk.stmts.size))
      (i0.run (stmtsInit blk blk.stmts.size)))
    {kont : Place} {arg : Operand} {dest : Place} {n : BlockId} {u : Option BlockId}
    (hkd : blk.term.kind = .Resume kont arg dest n u) :
    ∃ (a : Addr) (k : Nat) (vk : VTy), kont = ⟨kont.local, #[]⟩ ∧
      f.cells[kont.local]? = some (some a) ∧ s.heap[a]? = some (some (.kont k)) ∧
      k < s.conts.size ∧ KMine s k ∧
      opKindM tys bd (i0.run (stmtsInit blk blk.stmts.size)) arg = some vk := by
  have hbf := (frag_unique hP f.body bd hB hb).1.blocks f.block blk c0 i0 hblk hc0 hi0 hcl
  obtain ⟨kl, pk⟩ := kont
  have h : callFrag tys bd (i0.run (stmtsInit blk blk.stmts.size)) blk.term.kind = true := by
    rcases hbf.2.1 with h | h | h <;> rw [hkd] at h ⊢
    · cases h
    · exact h
    · simp [termFrag] at h
  rw [hkd] at h
  simp only [callFrag, Bool.and_eq_true, Array.isEmpty_iff, Option.isSome_iff_exists] at h
  obtain ⟨⟨⟨⟨hpk, hko⟩, hhas⟩, -⟩, vk, hvk⟩ := h
  subst hpk
  obtain ⟨a, k, ha, hv, hlt, hkm⟩ := hinv.konts kl hhas hko
  exact ⟨a, k, vk, rfl, ha, hv, hlt, hkm, hvk⟩

/-- The top frame is at a `resume` of a continuation whose record holds a template
(stage MM, step 4): the `resume` copies the template again. -/
def AtReResume (env : Env) (s : State) : Prop :=
  ∃ (f : Frame) (ws : List SFrame) (bd : Body) (blk : Block) (kont : Place) (arg : Operand)
    (dest : Place) (n : BlockId) (u : Option BlockId) (a : Addr) (k : Nat) (r : ContRec),
    s.frames = .code f :: ws ∧ env.prog.bodies[f.body]? = some bd ∧ bd.blocks[f.block]? = some blk ∧
    f.stmt = blk.stmts.size ∧ blk.term.kind = .Resume kont arg dest n u ∧
    f.cells[kont.local]? = some (some a) ∧ s.heap[a]? = some (some (.kont k)) ∧
    s.conts[k]? = some r ∧ templFr r ≠ []

/-- A `resume` with no fresh continuation (M9 step B.2): the continuation was resumed or
dropped, so the machine stops with a fault, not UB. -/
theorem stack_resume_done (env : Env) (tys : Tys) (B : BodyId → Prop)
    (ann : BodyId → CellAnn × CellAnn) (hP : ProgFrag env tys B ann) (s : State) (f : Frame)
    (ws : List SFrame) (bd : Body) (hfr : s.frames = .code f :: ws) (hB : B f.body)
    (hb : env.prog.bodies[f.body]? = some bd)
    (hat : At env tys bd (ann f.body).1 (ann f.body).2 s f) (hnf : NoFresh s)
    (blk : Block) (hblk : bd.blocks[f.block]? = some blk) (hst : f.stmt = blk.stmts.size)
    (kont : Place) (arg : Operand) (dest : Place) (n : BlockId) (u : Option BlockId)
    (hkd : blk.term.kind = .Resume kont arg dest n u)
    (hnrr : ¬ AtReResume env s) (Q : Unit → State → Prop) :
    Safe (step env) s Q := by
  obtain ⟨-, -, ⟨blk', c0, i0, hblk', hc0, hi0, hcl, -, hinv⟩, -⟩ := hat
  rw [hblk] at hblk'; cases hblk'
  rw [hst] at hinv
  obtain ⟨a, k, vk, hkont, ha, hv, hlt, hkmk, hvk⟩ :=
    resume_facts hP hB hb hblk hc0 hi0 hcl hinv hkd
  have hnt : ∀ r, s.conts[k]? = some r → templFr r = [] := fun r hr => by
    cases e : templFr r with
    | nil => rfl
    | cons w ws' =>
      exact absurd ⟨f, ws, bd, blk, kont, arg, dest, n, u, a, k, r, hfr, hb, hblk, hst, hkd, ha, hv,
        hr, by rw [e]; exact List.cons_ne_nil w ws'⟩ hnrr
  rw [hkont] at hkd
  refine (safe_congr _ _ s _ (run_step_code env s f ws bd blk hfr hb hblk)).mpr ?_
  simp only [show ¬ f.stmt < blk.stmts.size by omega, ↓reduceDIte, hkd]
  refine (safe_congr _ _ s _ (run_resume_term env bd s f ws kont.local arg dest n u a k hfr
    (plain_of_inv hinv ha) hv)).mpr ?_
  refine safe_bind _ _ s _ _ (opKindM_step (O := fun _ => True) hinv arg vk hvk) ?_
  rintro v s1 ⟨-, hinv1, hft⟩
  refine safe_bind _ _ s1 _ (fun _ s' => s' = withTop s1 { f with pending := some ⟨dest, some n⟩ })
    (by unfold await Safe; simp only [run_bind, run_top s1 f hinv1.top, run_setTop s1 f _ hinv1.top])
    ?_
  rintro _ s2 rfl
  have hcs : ContsSame s (withTop s1 { f with pending := some ⟨dest, some n⟩ }) :=
    hft.2.2.2.1.conts.eq_right (conts_withTop _ _)
  have hlt2 : k < (withTop s1 { f with pending := some ⟨dest, some n⟩ }).conts.size := by
    rw [hcs.size]; exact hlt
  obtain ⟨r0, hr0, e1, e2, e3⟩ := hcs.back (Array.getElem?_eq_getElem hlt2)
  have hS := Settled.keep (hnf k r0 hr0 (hkmk.rel hr0)) ⟨e1, e2, e3⟩
  refine safe_resume_done env _ k _ v _ (Array.getElem?_eq_getElem hlt2) hS.1 ?_
  cases hm : (withTop s1 { f with pending := some ⟨dest, some n⟩ }).conts[k].multi
  · exact .inl rfl
  · refine .inr ?_
    have hm0 : r0.multi = true := by rw [← e2, hm]
    have hd : r0.st = .dropped := by
      obtain ⟨hs0, h1 | ⟨-, h2 | h2⟩⟩ := hnf k r0 hr0 (hkmk.rel hr0)
      · rw [h1.1] at hm0; cases hm0
      · exact h2
      · refine absurd ?_ h2
        have e := (templFr_nil_iff r0).mp (hnt r0 hr0)
        rwa [templR_of_ne hs0] at e
    rcases e3 with e | ⟨-, e⟩
    · rw [e, hd]
    · exact e

theorem resumeState_conts (s : State) (k : Nat) (r : ContRec) (j : Nat) :
    (resumeState s k r).conts[j]? =
      if j = k ∧ k < s.conts.size then some { r with st := .resumed, frames := [] }
      else s.conts[j]? := by
  simp only [resumeState, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
  by_cases h1 : k = j
  · subst h1
    by_cases h2 : k < s.conts.size
    · simp [h2]
    · simp [h2]
  · have : ¬ j = k := fun e => h1 e.symm
    simp [h1, this]

/-- A `resume` makes no record fresh (U5g.3). -/
theorem kmineUp_resume (s : State) (k : Nat) (r : ContRec) : KMineUp s (resumeState s k r) := by
  intro j _ hm r' hr' hst
  rw [resumeState_conts] at hr'
  split at hr'
  · cases hr'; cases hst
  · exact hm r' hr' hst

/-- A `resume` makes no record fresh, for each task (U5g.3). -/
theorem kmineA_resume (s : State) (k : Nat) (r : ContRec)
    (hk : s.conts[k]? = some r := by assumption) (ho : r.owner = s.cur := by assumption)
    (hm : r.multi = false) :
    KMineAll s (resumeState s k r) := by
  refine ⟨?_, fun j r0 hr0 _ hne => ?_, fun hN j r0 hr0 hst => ?_⟩
  rotate_right
  · rw [resumeState_conts] at hr0
    split at hr0
    · cases hr0; exact settled_of_nil (by simp) rfl hm
    · exact hN j r0 hr0 hst
  · intro t j hm _ r' hr' hs'
    rw [resumeState_conts] at hr'
    split at hr'
    · cases hr'; cases hs'
    · exact hm (Array.getElem?_eq_some_iff.mp hr').1 r' hr' hs'
  · have hjk : ¬ (j = k ∧ k < s.conts.size) := fun ⟨e, _⟩ => by
      subst e; rw [hk] at hr0; cases hr0; exact hne ho
    rw [resumeState_conts]
    simp only [hjk, ↓reduceIte]
    exact hr0

/-- After a `resume` of a fresh `once` continuation, no continuation is fresh. -/
theorem noFresh_resume {s : State} {k : Nat} {r : ContRec} (hm : r.multi = false)
    (hoth : ∀ (j : Nat) (r' : ContRec), j ≠ k → s.conts[j]? = some r' →
      (r'.st ≠ .fresh ∨ r'.owner = s.cur) → Settled r') :
    NoFresh (resumeState s k r) := by
  intro j r' h ho
  rw [resumeState_conts] at h
  split at h
  · cases h
    exact settled_of_nil (fun e => by cases e) rfl hm
  · rename_i hn
    by_cases hj : j = k
    · subst hj
      have hlt : ¬ j < s.conts.size := fun hl => hn ⟨rfl, hl⟩
      rw [Array.getElem?_eq_none (Nat.le_of_not_lt hlt)] at h
      cases h
    · exact hoth j r' hj h ho

/-- A clause mark that is done stays done over a `resume` of another continuation. -/
theorem clauseDone_resume {s : State} {k j : Nat} {r : ContRec} {h0 : List SFrame → Prop}
    (hk : ∀ r0, s.conts[k]? = some r0 → r0.st = .fresh)
    (h : ClauseDone s j h0) : ClauseDone (resumeState s k r) j h0 := by
  by_cases e : j = k
  · subst e
    obtain ⟨r0, hr0, h1, -⟩ := h
    exact absurd (hk r0 hr0) h1
  · obtain ⟨r0, hr0, h1, h2⟩ := h
    refine ⟨r0, ?_, h1, h2⟩
    rw [resumeState_conts]
    simp [e, hr0]

/-- A `resume` of the fresh continuation at the end of the entry block of the clause
(M9 step B.2): the parked frames come back on top of the clause frame, which waits at the
`resume` for the handled body; the frame at the `perform` gets the value of the argument
and goes on at its next block. After it no continuation is fresh. -/
theorem stack_resume (env : Env) (tys : Tys) (B : BodyId → Prop)
    (ann : BodyId → CellAnn × CellAnn) (hP : ProgFrag env tys B ann) (s : State)
    (hs : FreshInv env tys B ann s) (hnn : ¬ Nested s) (hO : Others s) (hT : TemplsOk env tys B ann s)
    (hm1 : ∀ (k : Nat) (r : ContRec), s.conts[k]? = some r → r.st = .fresh → r.owner = s.cur →
      r.multi = false)
    (hk0 : ¬ ∀ f ws, s.frames = .code f :: ws → ∀ bd blk, env.prog.bodies[f.body]? = some bd →
      bd.blocks[f.block]? = some blk → f.stmt < blk.stmts.size)
    (hnr : ∀ f ws, s.frames = .code f :: ws → ∀ bd blk, env.prog.bodies[f.body]? = some bd →
      bd.blocks[f.block]? = some blk → blk.term.kind ≠ .Return)
    (hnrt : ∀ f ws, s.frames = .code f :: ws → ∀ bd blk, env.prog.bodies[f.body]? = some bd →
      bd.blocks[f.block]? = some blk → ¬ RootT env bd blk.term.kind)
    (hnj : ∀ f ws, s.frames = .code f :: ws → ∀ bd blk, env.prog.bodies[f.body]? = some bd →
      bd.blocks[f.block]? = some blk → ¬ IsJump blk.term.kind)
    (hns : ∀ f ws, s.frames = .code f :: ws → ∀ bd blk, env.prog.bodies[f.body]? = some bd →
      bd.blocks[f.block]? = some blk → ¬ SleepT env blk.term.kind)
    (hnu : ∀ f ws, s.frames = .code f :: ws → ∀ bd blk, env.prog.bodies[f.body]? = some bd →
      bd.blocks[f.block]? = some blk → ¬ UserCallT env blk.term.kind)
    (hnp : ∀ f ws, s.frames = .code f :: ws → ∀ bd blk, env.prog.bodies[f.body]? = some bd →
      bd.blocks[f.block]? = some blk → ∀ cap op args dest n u,
        blk.term.kind ≠ .Perform cap op args dest n u) :
    Safe (step env) s fun _ s' => ∃ s4,
      ((((StackInv0 env tys B ann s4 ∧ NoFresh s4) ∧ Steady s s4) ∧ OthersStep s s4) ∧
        PreMoveS env tys s4) ∧ (s' = s4 ∨ LateFire s4 s') := by
  obtain ⟨f, ws, bd, k, r, f0, Q, i, c, o, g, fs, vk, hfr, hws, hB, hb, hat, hch, hvw,
    hpm, hid, hfo, hd, hra, hwg, hhe, hcg, hk, hrst, -, hrf, hcf, hoth, hpk, hcq, hcl0x, hQux, hkcx,
    hmrx, hnk, hkow⟩ := hs.toO' hnn
  have hcl0 := And.intro hcl0x (And.intro hQux (And.intro hkcx hmrx))
  have hfkL : ∀ j rest, Q ++ .handle i c o :: .code g :: fs = .clause j :: rest →
      FreshK s j → False := fun j rest e ⟨r', hr', hst', ho'⟩ =>
    (hoth j r' (fun e' => hnk (by rw [← e']; exact head_of_handle e)) hr' (.inr ho')).1 hst'
  have hrm : r.multi = false := hm1 k r hk hrst hkow
  obtain ⟨-, -, ⟨blk, c0, i0, hblk, hc0, hi0, hcl, hle, hinv⟩, -⟩ := id hat
  have hb' := hat.body
  rw [hb] at hb'; cases hb'
  have hst : f.stmt = blk.stmts.size := by
    refine Nat.le_antisymm hle (Nat.not_lt.mp fun h => hk0 fun f' ws' hfr' bd' blk' hb' hblk' => ?_)
    rw [hfr] at hfr'
    have e := List.cons.inj hfr'
    injection e.1 with e1
    subst e1
    rw [hb] at hb'; cases hb'
    rw [hblk] at hblk'; cases hblk'
    exact h
  rw [hst] at hinv
  -- A clause that can not `resume` ends each block with `Return` or a root `perform`.
  have hnrA : ¬ RetAbort env tys B (ann f.body).2 bd := fun ⟨hrt, _⟩ => by
    rcases hrt.not_sleep hblk hcl (hns f ws hfr bd blk hb hblk) with hkR | hkR
    · exact hnr f ws hfr bd blk hb hblk hkR
    · exact hnrt f ws hfr bd blk hb hblk hkR.1
  obtain ⟨P, hPb, hPre⟩ := hra.resolve_right hnrA
  -- The block ends with the `resume`: it is not a jump and not a root `perform`.
  have hra : ResumeIn tys bd (ann f.body).2 vk f.block := by
    rcases hPre.1 f.block blk hPb hblk with h | ⟨-, ⟨n', hk', -⟩ | ⟨on, arms, o', hk', -⟩ | ⟨hR, -⟩ |
        hSP | ⟨cap, op, args, dest, n', u', hk', -⟩ | hCF⟩
    · exact h
    · exact absurd (.inl ⟨n', hk'⟩) (hnj f ws hfr bd blk hb hblk)
    · exact absurd (.inr ⟨on, arms, o', hk'⟩) (hnj f ws hfr bd blk hb hblk)
    · exact absurd hR.1 (hnrt f ws hfr bd blk hb hblk)
    · exact absurd hSP.sleepT (hns f ws hfr bd blk hb hblk)
    · exact absurd hk' (hnp f ws hfr bd blk hb hblk cap op args dest n' u')
    · exact absurd hCF.user (hnu f ws hfr bd blk hb hblk)
  -- A clause that can `resume` is not a clause of the `fail` of a timeout (U5e).
  obtain ⟨hpk, hid0⟩ := hpk.resolve_right fun ⟨_, h⟩ => hnrA h
  obtain ⟨blk2, i02, kl, arg, l, n, u, hblk2, hi02, hterm, hvk⟩ := hra
  rw [hblk] at hblk2; cases hblk2
  rw [hi0] at hi02; cases hi02
  obtain ⟨a, k', -, -, ha, hv, hlt, hkmk, -⟩ := resume_facts hP hB hb hblk hc0 hi0 hcl hinv hterm
  -- The frames below the clause frame and the parked frames.
  have hLW := fresh_mem (f0 := f0) (Q := Q) (i := i) (c := c) (o := o) hws (hcf.trans hrf)
  have hLlt : ∀ w ∈ SFrame.code f0 :: (Q ++ .handle i c o :: .code g :: fs), ∀ (l : LocalId)
      (a : Addr), w.cellOf l = some a → a < s.heap.size := by
    intro w hw l a ha
    rcases List.mem_cons.mp hw with rfl | hw
    · obtain ⟨-, -, _, _, _, -, hinv0⟩ := parkedT_inv (X := False) (.inl ⟨hpk, hid0⟩)
      exact addr_lt hinv0 ((cellOf_code _ l a).mp ha)
    · exact chain_lt _ f0.body hcq w hw l a ha
  have hWL : ∀ w ∈ ws ++ contFrames s,
      w = .clause k ∨ w ∈ SFrame.code f0 :: (Q ++ .handle i c o :: .code g :: fs) := by
    intro w hw
    rw [hws, hcf, hrf] at hw
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw ⊢
    rcases hw with (h | h | h) | (h | h | h)
    · exact .inl h
    · exact .inr (.inr (.inr (.inr (.inl h))))
    · exact .inr (.inr (.inr (.inr (.inr h))))
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr (.inl h)))
  have hWlt : ∀ w ∈ ws ++ contFrames s, ∀ (l : LocalId) (a : Addr), w.cellOf l = some a →
      a < s.heap.size := by
    intro w hw l a ha
    rcases hWL w hw with rfl | hw'
    · simp [SFrame.cellOf] at ha
    · exact hLlt w hw' l a ha
  have hcell : ∀ w ∈ ws ++ contFrames s, ∀ (l : LocalId) (a : Addr), w.cellOf l = some a →
      IsCell s a := by
    intro w hw l a ha
    rcases List.mem_append.mp hw with hw | hw
    · exact .inl ⟨w, by rw [hfr]; exact List.mem_cons_of_mem _ hw, l, ha⟩
    · exact .inr ⟨w, park_of_cont hw, l, ha⟩
  have hdis : ∀ w ∈ ws ++ contFrames s, Disj (.code f) w := fun w hw =>
    (List.pairwise_cons.mp hd).1 w ((fresh_rest_mem hws w).mp hw)
  have hlt0 : ∀ a, IsCell s a → a < s.heap.size := by
    rintro a (⟨w, hw, x, hx⟩ | ⟨w, hw, x, hx⟩)
    · rw [hfr] at hw
      rcases List.mem_cons.mp hw with rfl | hw'
      · exact addr_lt hinv ((cellOf_code f x a).mp hx)
      · exact hWlt w (List.mem_append_left _ hw') x a hx
    · rcases List.mem_append.mp hw with hw | hw
      · exact hWlt w (List.mem_append_right _ hw) x a hx
      · exact (hO w hw x a hx).1
  have hnotO : ∀ a, IsCell s a → ¬ ∃ a' : Addr, IsCellS s a' ∧ a ∈ bufsAt s.heap a' := by
    rintro a hca ⟨a', ha', hm⟩
    exact (hinv.own.out a' a ha'.isCell hm).1 hca
  -- The step: the continuation local, the argument, the wait, and the `resume`.
  refine (safe_congr _ _ s _ (run_step_code env s f ws bd blk hfr hb hblk)).mpr ?_
  simp only [show ¬ f.stmt < blk.stmts.size by omega, ↓reduceDIte, hterm]
  refine (safe_congr _ _ s _ (run_resume_term env bd s f ws kl arg ⟨l, #[]⟩ n u a k' hfr
    (plain_of_inv hinv ha) hv)).mpr ?_
  refine safe_bind _ _ s _ _ (safe_and _ _ _ _ (opKindM_step
    (O := fun b => ∃ a : Addr, IsCellS s a ∧ b ∈ bufsAt s.heap a) hinv arg vk hvk)
    (opKindM_keepCellIf hinv arg vk hvk kl a ha (KontRule env.tys bd)
      fun hK => by obtain ⟨_, _, hm⟩ := kont_of_resume hK hblk hterm; exact hm)) ?_
  rintro v s1 ⟨⟨hvv, hinv1, hft⟩, hka⟩
  refine safe_bind _ _ s1 _
    (fun _ s' => s' = withTop s1 { f with pending := some ⟨⟨l, #[]⟩, some n⟩ })
    (by unfold await Safe; simp only [run_bind, run_top s1 f hinv1.top, run_setTop s1 f _ hinv1.top])
    ?_
  rintro _ s2 rfl
  have _hcm1 : Calm s s1 := hft.2.2.2.1
  have hcs2 : ContsSame s (withTop s1 { f with pending := some ⟨⟨l, #[]⟩, some n⟩ }) :=
    _hcm1.conts.eq_right (conts_withTop _ _)
  have hlt2 : k' < (withTop s1 { f with pending := some ⟨⟨l, #[]⟩, some n⟩ }).conts.size := by
    rw [hcs2.size]; exact hlt
  by_cases hkk : k' = k
  rotate_left
  · -- Another continuation was resumed or dropped: a fault.
    obtain ⟨r0, hr0, e1, e2, e3⟩ := hcs2.back (Array.getElem?_eq_getElem hlt2)
    have hrel0 : r0.st ≠ .fresh ∨ r0.owner = s.cur := hkmk.rel hr0
    have hS := Settled.keep (hoth k' r0 hkk hr0 hrel0) ⟨e1, e2, e3⟩
    refine safe_resume_done env _ k' _ v _ (Array.getElem?_eq_getElem hlt2) hS.1 ?_
    cases hm : (withTop s1 { f with pending := some ⟨⟨l, #[]⟩, some n⟩ }).conts[k'].multi
    · exact .inl rfl
    · refine .inr ?_
      -- With a `multi` operation, the cell of the continuation local holds `k`
      -- (`KStrict`). Without one, no record holds a template.
      have hd : r0.st = .dropped := by
        by_cases hmu : HasMulti env
        · exfalso
          rcases hcl0.2.2.2 hmu with hrt | ⟨kl0, t0, a0, hk0', hc0', hv0⟩
          · rcases hrt.1 f.block blk hblk hcl with hkR | hkR
            · exact hnr f ws hfr bd blk hb hblk hkR
            · exact hnrt f ws hfr bd blk hb hblk hkR.1
          · obtain ⟨t1, ht1, -⟩ := kont_of_resume (hP.kontRule hB hb) hblk hterm
            rw [ht1] at hk0'; cases hk0'
            rw [ha] at hc0'; cases hc0'
            rw [hv] at hv0; cases hv0
            exact hkk rfl
        · exact hT.dropped hmu hr0 (hoth k' r0 hkk hr0 hrel0) (by rw [← e2, hm])
      rcases e3 with e | ⟨-, e⟩
      · rw [e, hd]
      · exact e
  subst hkk
  obtain ⟨r'', hk'', hr1, hr2, hr3, hr4⟩ := hcs2.2.1 k' r hk
  have hst'' : r''.st = .fresh := by
    rcases hr3 with e | ⟨hne, -⟩
    · rw [e, hrst]
    · exact absurd hrst hne
  have e := run_resume_fresh env _ k' r'' v hk'' hst'' (hr2.trans hrm)
  unfold Safe; rw [e]
  change Safe (deliver env v)
    (resumeState (withTop s1 { f with pending := some ⟨⟨l, #[]⟩, some n⟩ }) k' r'') _
  -- The state after the `resume`: the parked frames on top of the clause frame.
  have hs1f : s1.frames = .code f :: ws := by
    obtain ⟨xs, hxs⟩ := hinv1.top
    have htl := hft.2.2.1
    rw [hxs, hfr] at htl
    simp only [List.tail_cons] at htl
    rw [hxs, htl]
  have hw2 : withTop s1 { f with pending := some ⟨⟨l, #[]⟩, some n⟩ } =
      { s1 with frames := .code { f with pending := some ⟨⟨l, #[]⟩, some n⟩ } :: ws } := by
    unfold withTop; rw [hs1f]
  rw [hw2] at hk'' hcs2
  rw [hw2]
  have hcfe1 : contFrames s1 = contFrames s := _hcm1.conts.frames
  have hr''f : r''.frames = .code f0 :: (Q ++ [.handle i c o]) := hr1.trans hrf
  have hNF3 : NoFresh (resumeState
      { s1 with frames := .code { f with pending := some ⟨⟨l, #[]⟩, some n⟩ } :: ws } k' r'') := by
    refine noFresh_resume (hr2.trans hrm) fun j r0 hj hr0 hrl => ?_
    exact hcs2.settled_back hr0 hrl fun r1 hr1' => hoth j r1 hj hr1'
  generalize hf1 : ({ f with pending := some ⟨⟨l, #[]⟩, some n⟩ } : Frame) = f1 at hNF3 hk'' hcs2 ⊢
  have hf1c : f1.cells = f.cells := by rw [← hf1]
  have hf1v : f1.views = f.views := by rw [← hf1]
  have hf1e : f1.copyEnvs = f.copyEnvs := by rw [← hf1]
  have hf1h : f1.henv = f.henv := by rw [← hf1]
  have hf1b : f1.body = f.body := by rw [← hf1]
  have hf1l : f1.lent = f.lent := by rw [← hf1]
  generalize hS3 : resumeState { s1 with frames := .code f1 :: ws } k' r'' = s3 at hNF3 ⊢
  have h3heap : s3.heap = s1.heap := by rw [← hS3]; rfl
  have h3kept : s3.kept = s1.kept := by rw [← hS3]; rfl
  have h3cap : s3.capture = s1.capture := by rw [← hS3]; rfl
  have h3lins : s3.lins = s1.lins := by rw [← hS3]; rfl
  have h3nid : s3.nextId = s1.nextId := by rw [← hS3]; rfl
  have h3x : ∀ z ∈ s3.expired, z ∈ s.expired := by
    intro z hz
    have e : s3.expired = s1.expired := by rw [← hS3]; rfl
    rw [e, Calm.expired _hcm1] at hz; exact hz
  have h3sv : schedView s3 = schedView s1 := by rw [← hS3]; rfl
  have h3flow : s3.flow = s1.flow := by rw [← hS3]; rfl
  have h3fr : s3.frames = .code f0 :: (Q ++ .handle i c o :: .code f1 :: ws) := by
    rw [← hS3]; show r''.frames ++ _ = _; rw [hr''f]; simp
  have h3csz : s3.conts.size = s.conts.size := by
    rw [← hS3]; show (Array.set! _ _ _).size = _
    rw [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds]
    exact hcs2.size
  have h3cf : contFrames s3 = [] := hNF3.frames
  have h3t : taskFrames s3 = taskFrames s := by
    rw [← hS3, taskFrames_resumeState hk'' hst'' (by rw [hr4, hkow]; exact (hcs2.2.2.2).symm)]
    exact _hcm1.conts.2.2.1
  have h3held : heldFrames s3 = heldFrames s := by
    rw [← hS3, heldFrames_resumeState hk'' (by rw [hr4, hkow]; exact (hcs2.2.2.2).symm)]
    exact _hcm1.conts.held
  rw [hws] at h3fr
  -- The frames of `s3`, the cells of `s3`, and the frames of the old lists.
  have hK : ∀ a, Keeps s s1 a → Keeps s s3 a := fun a h => by
    unfold Keeps at h ⊢; rw [h3heap]; exact h
  have hL3 : ∀ w ∈ SFrame.code f0 :: (Q ++ .handle i c o :: .code g :: fs), w ∈ s3.frames := by
    intro w hw
    rw [h3fr]
    simp only [List.mem_cons, List.mem_append] at hw ⊢
    rcases hw with h | (h | h | h | h)
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr (.inr (.inr (.inl h)))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr h)))))
  have hown3 : OwnInv s3 := by
    refine own_cells hinv1.own h3heap h3kept h3cap (fun a ha => .inl ?_) (by first | (apply linsUp_of_eq; rw [h3lins]; done) | (apply linsUp_of_eq; rw [h3lins]; rfl) | (rw [h3lins]; exact Nat.le_refl _))
      (Nat.le_of_eq (by rw [h3csz]; exact _hcm1.conts.1))
    rcases ha with ⟨w, hw, x, hx⟩ | ⟨w, hw, x, hx⟩
    · rw [h3fr] at hw
      simp only [List.mem_cons, List.mem_append] at hw
      rcases hw with rfl | (h | rfl | rfl | rfl | h)
      · exact .inr ⟨_, park_of_cont (by rw [hcfe1, hcf, hrf]; exact List.mem_cons_self ..), x, hx⟩
      · exact .inr ⟨w, park_of_cont (by rw [hcfe1, hcf, hrf]; simp [h]), x, hx⟩
      · exact .inr ⟨_, park_of_cont (by rw [hcfe1, hcf, hrf]; simp), x, hx⟩
      · refine .inl ⟨.code f, by rw [hs1f]; exact List.mem_cons_self .., x, ?_⟩
        rw [cellOf_code] at hx ⊢; rw [← hf1c]; exact hx
      · exact .inl ⟨_, by rw [hs1f, hws]; simp, x, hx⟩
      · exact .inl ⟨w, by rw [hs1f, hws]; simp [h], x, hx⟩
    · rcases List.mem_append.mp hw with hw | hw
      · rw [h3cf] at hw; cases hw
      · exact .inr ⟨w, List.mem_append_right _ (by rw [_hcm1.conts.2.2.1, ← h3t]; exact hw), x, hx⟩
  have hks3 : s3.kept.size ≤ s3.heap.size := by rw [h3kept, h3heap]; exact hinv1.ksz
  have hct3 : s.conts.size ≤ s3.conts.size := Nat.le_of_eq h3csz.symm
  have hsc31 : ScopesKeep s1 s3 := by
    have e := h3sv; simp only [schedView, Prod.mk.injEq] at e
    first
      | exact ScopesKeep.of_eq e.2.2.2.2.2.1 e.2.1
      | exact ScopesKeep.of_eq e.2.2.2.2.2.1.symm e.2.1.symm
  have hsc3 : ScopesKeep s s3 := _hcm1.scopesLe.trans hsc31
  have hrt3 : RootOf s3 = RootOf s := by
    rw [← _hcm1.rootOf]
    first | exact rootOf_of_view h3sv | exact (rootOf_of_view h3sv).symm
  have hnid3 : s.nextId ≤ s3.nextId := by rw [h3nid]; exact _hcm1.nextId
  have hsz3 : s.sims.size ≤ s3.sims.size := by rw [sims_of_view h3sv]; exact _hcm1.simsLe
  have hcd3 : ∀ j h, ClauseDone s j h → ClauseDone s3 j h := by
    intro j h0 hj
    rw [← hS3]
    refine clauseDone_resume (fun r0 hr0 => ?_) (hj.keep hcs2)
    rw [hk''] at hr0; cases hr0
    exact hst''
  -- The cells of the old lists keep their values.
  have hbelow : ∀ w ∈ SFrame.code f0 :: (Q ++ .handle i c o :: .code g :: fs), ∀ (x : LocalId)
      (a : Addr), w.cellOf x = some a →
      Keeps s s3 a ∧ s3.kept.getD a false = s.kept.getD a false := by
    intro w hw x a ha
    have hw' := hLW w hw
    obtain ⟨h1, h2, -⟩ := hft.2.1 a (hWlt w hw' x a ha)
      (fun x' hnx hx' => hdis w hw' x' x a (ownCell_code hnx hx') ha)
      (hnotO a (hcell w hw' x a ha))
    exact ⟨hK a h1, by rw [h3kept]; exact h2⟩
  have hcap3 : ∀ a : Addr, s.capture.getD a false = true →
      Keeps s s3 a ∧ s3.capture.getD a false = true := by
    intro a ha
    obtain ⟨h1, h2⟩ := foot_capture hinv.own hfr (fun b ⟨a, ha, hm⟩ => hinv.own.capB a b ha.isCell hm)
      hft a ha
    exact ⟨hK a h1, by rw [h3cap]; exact h2⟩
  have hlk3 : ∀ w ∈ SFrame.code f0 :: (Q ++ .handle i c o :: .code g :: fs), ∀ (x : LocalId)
      (a : Addr), w.cellOf x = some a → LinKeepAt s s3 a := by
    intro w hw x a ha
    have hw' := hLW w hw
    exact linKeep_below hfr hft.2.2.2.2 h3lins hw' ha (hWlt w hw' x a ha)
      (fun x' hnx hx' => hdis w hw' x' x a (ownCell_code hnx hx') ha)
      (hnotO a (hcell w hw' x a ha))
  have hgL : ∀ w ∈ SFrame.code g :: fs,
      w ∈ SFrame.code f0 :: (Q ++ .handle i c o :: .code g :: fs) := fun w hw =>
    List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ hw))
  have hfL : ∀ w ∈ fs, w ∈ SFrame.code f0 :: (Q ++ .handle i c o :: .code g :: fs) :=
    fun w hw => hgL w (List.mem_cons_of_mem _ hw)
  have hQL : ∀ w ∈ Q ++ .handle i c o :: .code g :: fs,
      w ∈ SFrame.code f0 :: (Q ++ .handle i c o :: .code g :: fs) := fun w hw =>
    List.mem_cons_of_mem _ hw
  have hob3 : OthersHoldB s s3 := othersHoldB_of_view hinv.own
    (othersKept_of_foot hfr hO hnotO hft (fun _ _ _ => ⟨by rw [h3heap], by rw [h3kept]⟩) h3lins
      hinv.own (notTaskBuf_of_own hinv.own hO) (fun _ _ _ => by rw [h3heap]))
    (h3sv.trans _hcm1.1) h3held
  have hkm3 : KMineUp s s3 := by
    rw [← hS3]
    exact KMineUp.trans (s2 := { s1 with frames := .code f1 :: ws }) _hcm1.conts.kmine
      (kmineUp_resume _ _ _) (Nat.le_of_eq _hcm1.conts.size.symm)
  have hwg3 := waits_keep (hob := hob3) g fs _ hwg (fun w hw => hbelow w (hgL w hw)) hcap3 hks3 hown3
    (fun w hw => .inl (hL3 w (hgL w hw))) (fun w hw => hlk3 w (hgL w hw)) hct3 hsc3 (hkm := hkm3)
  have hcg3 := chain_keep (hob := hob3) fs g.body g.henv hcg (fun w hw => hbelow w (hfL w hw)) hcap3 hks3 hown3
    (fun w hw => .inl (hL3 w (hfL w hw))) (fun w hw => hlk3 w (hfL w hw)) hct3 hnid3 hcd3 hsc3
    (fun h => h.of_eq hrt3) (hkm := hkm3)
  have hpk3 := parked_keep (hob := hob3) f0 _ vk hpk hbelow hcap3 hks3 hown3 (fun w hw => .inl (hL3 w hw))
    hlk3 hct3 hsc3 (hfk := fun j rest e hf => (hfkL j rest e hf).elim) (hkm := hkm3)
  have hcq3 := chain_keep (hob := hob3) _ f0.body f0.henv hcq (fun w hw => hbelow w (hQL w hw)) hcap3 hks3
    hown3 (fun w hw => .inl (hL3 w (hQL w hw))) (fun w hw => hlk3 w (hQL w hw)) hct3 hnid3 hcd3 hsc3
    (fun h => h.of_eq hrt3) (hkm := hkm3)
  -- The clause frame waits at the `resume` for the handled body.
  have hk3 : s3.conts[k']? = some { r'' with st := .resumed, frames := [] } := by
    rw [← hS3, resumeState_conts]
    have hlt3 : k' < ({ s1 with frames := .code f1 :: ws } : State).conts.size :=
      lt_of_getElem? hk''
    simp [hlt3]
  have hcdk : ClauseDone s3 k' (TemplFor env tys ann f1.henv f1.body) :=
    ⟨{ r'' with st := .resumed, frames := [] }, hk3, by simp, .inl rfl⟩
  have hf1inv : FrameInv tys bd { s3 with frames := .code f1 :: .clause k' :: .code g :: fs } f1
      (c0.run (stmtsOps bd blk blk.stmts.size))
      ((i0.run (stmtsInit blk blk.stmts.size)).run (#[arg].toList.flatMap Operand.initOps)) := by
    have e : (#[arg].toList.flatMap Operand.initOps) = arg.initOps := by simp
    rw [e, ← hws]
    have h1 := inv_keepT (s' := { s3 with frames := .code f :: ws }) hinv1 ⟨ws, rfl⟩
      (fun _ _ _ => ⟨keeps_of_eq (by show s3.heap[_]? = _; rw [h3heap]),
        by show s3.kept.getD _ _ = _; rw [h3kept]⟩) hks3
      (.of_eq (by rw [hs1f])) (fun _ _ _ _ _ => keeps_of_eq (by show s3.heap[_]? = _; rw [h3heap]))
      (own_subC hown3 rfl rfl rfl fun a ⟨w, hw, x, hx⟩ => .inl (by
        rcases List.mem_cons.mp hw with rfl | hw
        · refine ⟨.code f1, by rw [h3fr]; simp, x, ?_⟩
          rw [cellOf_code] at hx ⊢; rw [hf1c]; exact hx
        · exact ⟨w, by rw [h3fr, ← hws]; simp [hw], x, hx⟩))
      (fun _ hc => ⟨keeps_of_eq (by show s3.heap[_]? = _; rw [h3heap]),
        by show s3.capture.getD _ _ = _; rw [h3cap]; exact hc⟩)
      (fun _ _ _ => linKeepAt_of_eq h3lins) (by rw [h3csz, ← _hcm1.conts.size]; exact Nat.le_refl _)
      hsc31 (fun _ _ _ _ _ => by show s3.heap[_]? = _; rw [h3heap])
      (hkm := by rw [← hS3]; exact kmineUp_resume { s1 with frames := .code f1 :: ws } k' r'')
      (hot := fun _ => othersHold_of_heap (fun b hb => schedView_forkHeld h3sv b hb)
        (fun _ _ => by show s3.heap[_]? = _; rw [h3heap]))
    exact inv_move (s' := { s3 with frames := .code f1 :: ws }) (g := f1) h1 ⟨ws, rfl⟩ hf1c hf1e
      hf1v rfl rfl rfl rfl rfl (contsSame_of_eq rfl rfl) hf1h
  have hW : ∀ b h W, MarkOk env tys B ann s3 h i c o g.henv b W (.code g :: fs) →
      MarkOk env tys B ann s3 h i c o f1.henv b
        (Waits env tys B ann s3 f1 (.clause k' :: .code g :: fs))
        (.code f1 :: .clause k' :: .code g :: fs) := by
    rintro b h W ⟨hid1, hd1, hh1, hsite, hcc, hh, ho, hlt1, hlt2, hhb, -⟩
    refine ⟨hid1, hd1, hh1, hsite, hcc.keep (fun _ _ _ _ _ => keeps_of_eq rfl)
      (fun w hw => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw)), hh,
      ho.trans (hf1h.trans hhe).symm, hlt1, hlt2, hhb,
      fun b' hb' => ?_⟩
    obtain ⟨b2, bd2, k2, blk2, c2, i2, dest2, n2, u2, hB2, hb2, hblk2, hc2, hi2, hterm2⟩ := hsite
    obtain ⟨hd2, cb, capL, hh2, -, -, hok, -, -, hcls, hres, -⟩ :=
      hP.handle b2 bd2 hB2 hb2 k2 blk2 c2 i2 hblk2 hc2 hi2 hid1 dest2 n2 u2 hterm2
    rw [hh1] at hh2; cases hh2
    obtain ⟨cl, hcl1, hclb⟩ := hcl0.1
    obtain ⟨g0, hcc, -⟩ := hcc
    rw [hcc] at hcl1
    have hmem := (mem_siteClauses hcl1).1
    rw [hclb] at hmem
    obtain ⟨-, hroH, hroC⟩ := hres _ hmem bd hb f.block blk hblk _ _ _ _ _ hterm
    obtain ⟨cb', hbody, hro⟩ : ∃ cb', env.prog.bodies[b']? = some cb' ∧ RetOk tys cb' bd l := by
      rcases hb' with rfl | ⟨op, hop⟩
      · exact ⟨cb, by rw [← hhb]; exact hok.body, hroH⟩
      · obtain ⟨cbb, hcbb, -⟩ := hcls _ hop
        exact ⟨cbb, hcbb, hroC _ hop cbb hcbb⟩
    refine ⟨fun bd' hb' => ?_, hf1b ▸ hB, by rw [← hf1]; exact hfo, ?_,
      edge_of (bd := bd) (blk := blk) (hf1b ▸ hb) (by rw [← hf1]; exact hblk) (by
        rw [hterm]; exact .inr (.inr (.inr (.inl
        ⟨_, _, _, _, _, hid1, hd1, rfl, hh1, hb'.imp (fun e => hhb.trans e.symm) id,
          ⟨cl.op, by rw [hf1b]; exact hmem⟩⟩)))),
      by rw [← hf1]; exact hP.erefWL hB hb hblk hc0 hi0 hcl (by rw [hterm]; rfl) (by rw [hterm]; rfl),
      bd, blk, c0, i0, #[arg], l, n, cb',
      hf1b ▸ hb,
      by rw [← hf1]; exact hblk, by rw [← hf1]; exact hc0, by rw [← hf1]; exact hi0, hcl, by rw [← hf1]; exact hst,
      .inr (.inr (.inl ⟨kl, arg, u, hid1, hd1, hterm, rfl, hh1,
        hb'.imp (fun e => hhb.trans e.symm) id,
        ⟨cl.op, by rw [hf1b]; exact hmem⟩⟩)), by rw [← hf1], by rw [← hf1]; exact hch, hbody, hro,
      by rw [← hf1] at hf1inv ⊢; exact hf1inv⟩
    rotate_left
    · -- The clause frame keeps its continuation in its cell.
      refine ⟨kontTop_clause rfl, ?_⟩
      intro k0 rest hws' bd' hbd' hK _
      cases hws'
      change env.prog.bodies[f1.body]? = _ at hbd'
      rw [hf1b, hb] at hbd'; cases hbd'
      obtain ⟨t, hkl, -⟩ := kont_of_resume hK hblk hterm
      have hpn : (waitTop f1).block = n := by rw [← hf1]; rfl
      refine ⟨hpn ▸ (hK.res _ blk hblk _ _ _ _ _ hterm).2, kl, t, a, hkl,
        by show f1.cells[kl]? = _; rw [hf1c]; exact ha, ?_⟩
      rw [h3heap, hka hK]; exact hv
    rw [hf1b, hb] at hb'; cases hb'
    rw [← hws]
    refine views_keep hvw hf1v (fun x a hx => .inl ⟨x, by rw [← hf1c]; exact hx⟩)
      (fun w hw y a hy => ?_) hcap3 (fun _ => othersHoldB_of_view hinv.own
        (othersKept_of_foot hfr hO hnotO hft (fun _ _ _ => ⟨by rw [h3heap], by rw [h3kept]⟩) h3lins
          hinv.own (notTaskBuf_of_own hinv.own hO) (fun _ _ _ => by rw [h3heap]))
        (h3sv.trans _hcm1.1) h3held)
    rw [hws] at hw
    rcases List.mem_cons.mp hw with rfl | hw
    · simp [SFrame.cellOf] at hy
    · exact (hbelow w (hgL w hw) y a hy).1
  have hcb1 : ClauseBody env f1.body := by
    obtain ⟨-, -, hid1, hd1, hh1, -, ⟨g0, hcc, -⟩, -⟩ :=
      chain_markAt Q.length Q f0.body f0.henv (Nat.le_refl _) hcl0.2.1 hcq3
    obtain ⟨cl, hcl1, hclb⟩ := hcl0.1
    rw [hcc] at hcl1
    exact ⟨hid1, hd1, hh1, cl.op, by rw [hf1b, ← hclb]; exact (mem_siteClauses hcl1).1⟩
  have hch3 : Chain env tys B ann s3 f0.body f0.henv
      (Q ++ .handle i c o :: .code f1 :: .clause k' :: .code g :: fs) :=
    chain_ins hown3 hW ⟨hf1b ▸ hwg3, hcdk, hf1h.trans hhe, hcg3, hcb1, lentV_nil hk3 rfl⟩ Q.length Q
      f0.body f0.henv (Nat.le_refl _) hcl0.2.1
      (fun w hw => .inl (by rw [h3fr]; exact List.mem_cons_of_mem _ hw)) hcq3
  -- The parked frame at the `perform`.
  obtain ⟨hvw0, hB0, hwo0, htk0, her0, bd0, blk0, c00, i00, cap, op, args, l0, n0, u0, hb0, hblk0, hc00, hi00,
    hcl00, hst0, hterm0, hpend0, hch0, hkl0, hinv0⟩ := hpk3
  have htys := hat.tyEq
  have hfrag0 := (frag_unique hP f0.body bd0 hB0 hb0).1
  have hrg := (frag_unique hP f0.body bd0 hB0 hb0).2
  have hltg : f0.block < bd0.blocks.size := lt_of_getElem? hblk0
  have hbeg : bd0.blocks[f0.block] = blk0 := by
    rw [Array.getElem?_eq_getElem hltg] at hblk0; exact Option.some.inj hblk0
  obtain ⟨hug, hul, hn1, hn2, hedge⟩ :=
    perform_facts (cap := cap) (op := op) (args := args) (l := l0) (n := n0) (u := u0)
  rw [← hterm0] at hug hul hn1 hn2 hedge
  obtain ⟨-, hops, -, hsucc⟩ := (hbeg ▸ hfrag0.cells.2.2 f0.block hltg) c00 hc00
  rw [blockOpsE, opsOk_append, run_envOps, ← stmtsOps_all] at hops
  have hcl : (c00.run (stmtsOps bd0 blk0 blk0.stmts.size)).has l0 = true := by
    simp only [Bool.and_eq_true] at hops
    exact opsOk_uses bd0 _ _ (fun op ho => hug op (List.mem_filter.mp ho).1) hops.2 l0
      (mem_envOps hul (hfrag0.pdests _ _ hblk0 _ _ _ _ _ _ hterm0))
  have h3tl : ∀ w ∈ Q ++ .handle i c o :: .code g :: fs, w ∈ s3.frames.tail := by
    intro w hw
    rw [h3fr]
    simp only [List.tail_cons, List.mem_append, List.mem_cons] at hw ⊢
    rcases hw with h | h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inr (.inr (.inl h))))
    · exact .inr (.inr (.inr (.inr (.inr h))))
  have h1 := inv_keepT (s' := s3) hinv0 ⟨_, h3fr⟩ (fun _ _ _ => ⟨keeps_of_eq rfl, rfl⟩) hks3
    (fun a ⟨w, hw, y, hy⟩ => ⟨w, h3tl w hw, y, hy⟩) (fun _ _ _ _ _ => keeps_of_eq rfl) hown3
    (fun _ hc => ⟨keeps_of_eq rfl, hc⟩) (fun _ _ _ => linKeepAt_of_eq rfl) (Nat.le_refl _) (hkm := KMineUp.of_eq rfl rfl)
  obtain ⟨b, hbc⟩ := h1.cell l0 hcl
  obtain ⟨-, old, ho, hcv⟩ := h1.live l0 b hbc
  have hB : bufsAt s3.heap b = [] :=
    bufsAt_some ho (flat_tree _ (hcv.flat (vecOf_of_kind hkl0) (ownOf_of_kind hkl0)
      (fnOf_of_kind hkl0) (tskOf_of_kind hkl0)))
  have hdrop : dropBufs s3.heap s3 b = s3 := by simp [dropBufs, dropAt_nil hB]
  -- No two frames of `s3` have a cell in common.
  have hd3 : List.Pairwise Disj s3.frames := by
    have hp1 : List.Pairwise Disj ([SFrame.code f1, .clause k'] ++ (contFrames s ++ .code g :: fs)) := by
      refine pairwise_sameCells (.cons (fun x => ⟨?_, ?_⟩) (forall₂_sameCells_refl _)) hd
      · simp only [SFrame.cellOf]; rw [hf1c]
      · simp only [SFrame.ownCell]; rw [hf1c, hf1l]
    have hA : OwnedIn (SFrame.code f1 :: ws) := by
      refine ownedIn_of_lentIn _ ⟨⟨fun g' e => ?_, fun _ _ _ _ _ e => by cases e⟩, ?_⟩
      · cases e; intro l hl; rw [hf1l] at hl; rw [hf1c]; exact lentIn_head hinv hfr l hl
      · rw [hws]
        exact lentIn_mark (fun _ e => by cases e) (fun _ _ _ _ _ e => by cases e)
          (lentIn_code (waits_lentIn hwg) (chain_lentIn _ fs _ _ (Nat.le_refl _) hcg))
    rw [hws] at hA
    have hp2 := pairwise_swap3 hp1 hA
    rw [← hS3]
    show List.Pairwise Disj (r''.frames ++ _)
    rw [hr1, ← hcf, hws]
    exact hp2
  rw [h3fr] at hd3
  have hdf0 := (List.pairwise_cons.mp hd3).1
  have hmem3 : ∀ w ∈ Q ++ .handle i c o :: .code g :: fs,
      w ∈ Q ++ .handle i c o :: .code f1 :: .clause k' :: .code g :: fs := fun w hw => by
    have h := h3tl w hw; rw [h3fr] at h; exact h
  -- The parked frame at its next block.
  obtain ⟨t, ht, hsub⟩ := hsucc n0 hn1
  obtain ⟨-, -, hisucc⟩ := (hbeg ▸ hfrag0.init.2.2 f0.block hltg) i00 hi00
  obtain ⟨t', ht', -, hsub'⟩ := hisucc n0 hn1
  have hnl : n0 < bd0.blocks.size := hfrag0.cells.1 ▸ lt_of_getElem? ht
  have hncl : bd0.blocks[n0].cleanup = false := by
    obtain ⟨b', hb', hc'⟩ := (hfrag0.blocks f0.block blk0 c00 i00 hblk0 hc00 hi00 hcl00).2.2.1 n0
      hn2
    rw [Array.getElem?_eq_getElem hnl] at hb'; cases hb'; exact hc'
  rw [Body.blockOps, run_append, run_usesOnly _ _ hug, ← stmtsOps_all] at hsub
  rw [Body.initBlockOps, run_append, ← stmtsInit_all, hedge] at hsub'
  have hlsz : l0 < ((i00.run (stmtsInit blk0 blk0.stmts.size)).run
      (blk0.term.kind.initOps bd0.ret)).size := by
    rw [← h1.fsz]; exact lt_of_getElem? hbc
  have h2 := store_inv h1 l0 b hbc vk hkl0 v hvv hlsz
  have hbs : b < s3.heap.size := addr_lt h1 hbc
  -- The value goes to the parked frame.
  refine safe_mono _ s3 _ _ (deliver_dropN env s3 f0 _ v l0 b old n0 h3fr hch0 hpend0
    (plain_of_inv h1 hbc) ho hown3 hrg (hcv.notTask (tskOf_of_kind hkl0))) ?_
  rintro _ s4 ⟨htop, hheap, hkept, hcapt, htl, hli, hcm, -⟩
  rw [hdrop] at hheap
  obtain ⟨xs, hxs⟩ := htop
  rw [hxs] at htl; simp only [List.tail_cons] at htl; subst htl
  -- A `resume` is no check (ADR 0010): a deadline holds at the next check of the task.
  refine ⟨s4, ?_, .inl rfl⟩
  have h3 := inv_move (s' := s4)
    (g := { f0 with pending := none, chain := false, block := n0, stmt := 0 })
    h2 ⟨_, hxs⟩ rfl rfl rfl hheap hkept hcapt (by rw [hxs]; show _ = s3.frames.tail; rw [h3fr]; rfl)
    hli hcm.conts rfl
  have htc := hfrag0.tedges f0.block blk0 c00 hblk0 hc00 n0 hn1 t ht
  rw [Body.blockOps, run_append, run_usesOnly _ _ hug, ← stmtsOps_all] at htc
  have h4 := inv_sub h3 hsub hsub' (hfrag0.closed n0 t' ht') htc
  -- A cell of a frame below the parked frame keeps its value.
  have hkx : ∀ w ∈ Q ++ .handle i c o :: .code f1 :: .clause k' :: .code g :: fs, ∀ (y : LocalId)
      (x : Addr), w.cellOf y = some x →
      Keeps s3 s4 x ∧ s4.kept.getD x false = s3.kept.getD x false := by
    intro w hw y x hx
    have hxb : b ≠ x := fun e => hdf0 w hw l0 y x
      (ownCell_code (h1.notLent (hfrag0.udests _ _ hblk0 _ (by rw [hterm0]; rfl))) (e ▸ hbc)) hx
    refine ⟨keeps_of_eq ?_, by rw [hkept]⟩
    rw [hheap, storeCell_heap]
    simp [hxb]
  have hkc4 : ∀ a : Addr, s3.capture.getD a false = true →
      Keeps s3 s4 a ∧ s4.capture.getD a false = true := by
    intro a ha
    have hcb : IsCell s3 b := .inl ⟨.code f0, by rw [h3fr]; exact List.mem_cons_self ..,
      l0, (cellOf_code f0 l0 b).mpr hbc⟩
    have hxb : b ≠ a := fun e => by rw [← e, hown3.capC b hcb] at ha; cases ha
    refine ⟨keeps_of_eq ?_, by rw [hcapt]; exact ha⟩
    rw [hheap, storeCell_heap]
    simp [hxb]
  have hmf : MarkFrom s s4 := by
    have hIn : ∀ w ∈ ws ++ contFrames s, w ∈ s.frames ++ contFrames s := fun w hw => by
      rw [hfr]
      rcases List.mem_append.mp hw with hw | hw
      · exact List.mem_append_left _ (List.mem_cons_of_mem _ hw)
      · exact List.mem_append_right _ hw
    refine markFrom_sub (fun w hw => ?_) (fun x hx => .inl ?_)
    · have hc4 : contFrames s4 = [] := by rw [hcm.conts.frames]; exact h3cf
      rw [hxs, hc4, List.append_nil] at hw
      rcases List.mem_cons.mp hw with rfl | hw
      · exact .inl rfl
      simp only [List.mem_append, List.mem_cons] at hw
      rcases hw with h | rfl | rfl | rfl | rfl | h
      · exact .inr (hIn _ (hLW _ (List.mem_cons_of_mem _ (List.mem_append_left _ h))))
      all_goals first | exact .inl rfl | exact .inr (hIn _ (hLW _ (by simp [h])))
    · have e : s4.expired = s.expired := congrArg (fun v => v.2.2.2.2.2.2.2.2) (hcm.1.trans (h3sv.trans _hcm1.1))
      rw [e]; exact hx
  have hOS : OthersStep s s4 := by
    have hbcS : IsCell s b := .inr ⟨.code f0, List.mem_append_left _ (by rw [hcf, hrf]; exact List.mem_cons_self ..), l0,
      (cellOf_code f0 l0 b).mpr hbc⟩
    refine ⟨othersKept_of_foot hfr hO hnotO hft (fun a _ ⟨w, hw, y, hy⟩ => ?_) (by rw [hli, h3lins])
      hinv.own (notTaskBuf_of_own hinv.own hO) (fun y _ ⟨w, hw, x, a', hx, hy⟩ => by
        have hyb : ¬ b = y := fun e =>
          (hinv.own.out a' y (.inr ⟨w, List.mem_append_right _ hw, x, hx⟩) hy).1 (e ▸ hbcS)
        rw [hheap, storeCell_heap]; simp [hyb, h3heap]),
      fun w hw y a hy => ?_, ⟨fun a ha => ?_, Nat.le_trans hct3 (Nat.le_of_eq hcm.conts.size.symm),
      Nat.le_trans hnid3 hcm.nextId, fun j h0 hj => (hcd3 j h0 hj).keep hcm.conts,
      hsc3.trans hcm.scopesLe, Nat.le_trans hsz3 hcm.simsLe,
      (_hcm1.conts.templEq.trans (by
        rw [← hS3]
        exact templEq_resumeState hk'' hst'' (by rw [hr4, hkow]; exact (hcs2.2.2.2).symm))).trans
        hcm.conts.templEq,
      ((_hcm1.conts.kmineA.trans (s2 := { s1 with frames := .code f1 :: ws })
        (by rw [← hS3]; exact kmineA_resume _ _ _ hk'' (by rw [hr4, hkow]; exact (hcs2.2.2.2).symm) (hr2.trans hrm))
        (Nat.le_of_eq _hcm1.conts.size.symm) _hcm1.conts.2.2.2).trans
        hcm.conts.kmineA hct3 (by rw [← hS3]; exact _hcm1.conts.2.2.2))⟩,
      hmf⟩

    · have hba : b ≠ a := fun e => (hO w hw y a hy).2 (.code f0)
        (List.mem_append_right _ (by rw [hcf, hrf]; exact List.mem_cons_self ..)) l0
        ((cellOf_code f0 l0 a).mpr (e ▸ hbc))
      refine ⟨?_, by rw [hkept, h3kept]⟩
      rw [hheap, storeCell_heap]
      simp [hba, h3heap]
    · have hIn : ∀ w ∈ ws ++ contFrames s, w ∈ s.frames ++ contFrames s := fun w hw => by
        rw [hfr]
        rcases List.mem_append.mp hw with hw | hw
        · exact List.mem_append_left _ (List.mem_cons_of_mem _ hw)
        · exact List.mem_append_right _ hw
      have hc4 : contFrames s4 = [] := by rw [hcm.conts.frames]; exact h3cf
      rw [hxs, hc4, List.append_nil] at hw
      rcases List.mem_cons.mp hw with rfl | hw
      · exact .inl ⟨.code f0, hIn _ (hLW _ (List.mem_cons_self ..)), y,
          (cellOf_code f0 y a).mpr ((cellOf_code _ y a).mp hy)⟩
      simp only [List.mem_append, List.mem_cons] at hw
      rcases hw with h | rfl | rfl | rfl | rfl | h
      · exact .inl ⟨w, hIn _ (hLW _ (List.mem_cons_of_mem _ (List.mem_append_left _ h))), y, hy⟩
      · simp [SFrame.cellOf] at hy
      · exact .inl ⟨.code f, by rw [hfr]; exact List.mem_append_left _ (List.mem_cons_self ..), y,
          (cellOf_code f y a).mpr (hf1c ▸ (cellOf_code f1 y a).mp hy)⟩
      · simp [SFrame.cellOf] at hy
      · exact .inl ⟨.code g, hIn _ (hLW _ (by simp)), y, hy⟩
      · exact .inl ⟨w, hIn _ (hLW _ (by simp [h])), y, hy⟩
    · obtain ⟨h1, h2⟩ := hcap3 a ha
      obtain ⟨h3, h4⟩ := hkc4 a h2
      exact ⟨keeps_trans h1 h3, h4⟩
  have hne0 : n0 ≠ bd0.entry := fun e => hfrag0.entry _ _ hblk0 (by
    show bd0.entry ∈ blk0.term.kind.succs
    rw [← e]; exact hn1)
  refine ⟨⟨?_, hOS⟩, preMoveS_top hxs hb0 (.inl hne0)⟩
  refine ⟨⟨⟨{ f0 with pending := none, chain := false, block := n0, stmt := 0 },
    Q ++ .handle i c o :: .code f1 :: .clause k' :: .code g :: fs, bd0, hxs, hB0, hb0,
    ⟨hb0, hrg, ⟨bd0.blocks[n0], t, t', Array.getElem?_eq_getElem hnl, ht, ht', hncl,
      Nat.zero_le _, ?_⟩, htys, noGuard_start rfl⟩, rfl, ?_, ?_, ?_, ?_, ?_, hwo0,
      topKont_head (topKont_ret (hNF3.topKont htk0) hb0 hblk0 (by rw [hterm0]; rfl) (by simp [pendNext, hpend0])
        rfl rfl rfl fun y x hy hx => by
          have hxb : x ≠ b := fun e => hy (h1.distinct y l0 x hx (e ▸ hbc))
          rw [hheap, storeCell_heap]
          simp [Ne.symm hxb]) (by cases Q <;> rfl)⟩,
      hNF3.keep hcm.conts⟩, ?_⟩
  · simp only [stmtsOps, stmtsInit, List.take_zero, List.flatMap_nil]
    exact h4
  · exact chain_keep (hob := othersHoldB_store' hown3
        (.inl ⟨_, by rw [h3fr]; exact List.mem_cons_self .., l0, (cellOf_code f0 l0 b).mpr hbc⟩)
        (fun _ hb' => (schedView_forkHeld (h3sv.trans _hcm1.1).symm _ hb').ne_run hO
          (by
            have h := hLW _ (List.mem_cons_self ..)
            rw [hfr]
            rcases List.mem_append.mp h with h | h
            · exact List.mem_append_left _ (List.mem_cons_of_mem _ h)
            · exact List.mem_append_right _ h) ((cellOf_code f0 l0 b).mpr hbc))
        (fun x hx => by rw [hheap, storeCell_heap]; simp [Ne.symm hx]) (by fork_held))
      _ f0.body f0.henv hch3 hkx hkc4 h4.ksz h4.own
      (fun w hw => .inl (by rw [hxs]; exact List.mem_cons_of_mem _ hw))
      (fun _ _ _ _ _ => linKeepAt_of_eq hli) (Nat.le_of_eq hcm.conts.size.symm) hcm.nextId
      (fun _ _ h => h.keep hcm.conts) (hkm := hcm.conts.kmine)
  · rw [hxs]
    exact List.pairwise_cons.mpr ⟨fun w hw => hdf0 w hw, (List.pairwise_cons.mp hd3).2⟩
  · exact views_keep (viewsOk_mono (hvw0 bd0 hb0) hmem3) rfl (fun x a hx => .inl ⟨x, hx⟩)
      (fun w hw y a hy => (hkx w hw y a hy).1) hkc4 fun _ => othersHoldB_store' hown3
        (.inl ⟨_, by rw [h3fr]; exact List.mem_cons_self .., l0, (cellOf_code f0 l0 b).mpr hbc⟩)
        (fun _ hb' => (schedView_forkHeld (h3sv.trans _hcm1.1).symm _ hb').ne_run hO
          (by
            have h := hLW _ (List.mem_cons_self ..)
            rw [hfr]
            rcases List.mem_append.mp h with h | h
            · exact List.mem_append_left _ (List.mem_cons_of_mem _ h)
            · exact List.mem_append_right _ h) ((cellOf_code f0 l0 b).mpr hbc))
        (fun x hx => by rw [hheap, storeCell_heap]; simp [Ne.symm hx]) (by fork_held)
  · exact .inl hne0
  · intro p hp
    have e1 := hid0 p hp
    have e2 := _hcm1.nextId
    have e3 := hcm.nextId
    rw [h3nid] at e3
    omega
  · refine .of_sc s.scopes (by rw [hcm.1, h3sv, _hcm1.1]) (.refl _) ?_
    rcases hcm.2.1 with e | e
    · rw [e, h3flow]; exact .inl _hcm1.2.1
    · exact .inr e

/-- The facts of a step that gives a value to the parked frame `f0` on top of the frames
`W` (stage MM): the step changes only one cell of `f0`, the records stay the same, and
`f0` goes on at its next block. -/
def DelivOut (f0 : Frame) (W : List SFrame) (s3 s4 : State) : Prop :=
  CalmP s3 s4 ∧ s4.kept = s3.kept ∧ s4.capture = s3.capture ∧ s4.lins = s3.lins ∧
    s4.heap.size = s3.heap.size ∧
    (∃ f0' : Frame, s4.frames = .code f0' :: W ∧ f0'.cells = f0.cells) ∧
    ∃ (l0 : LocalId) (b : Addr), (SFrame.code f0).ownCell l0 = some b ∧
      ∀ x, x ≠ b → s4.heap[x]? = s3.heap[x]?

/-- The value of a `resume` goes to the parked frame `f0` on top of the stack (stage MM,
the end of `stack_resume` for any stack): the stack gets `StackInv0`. -/
theorem deliver_parked (env : Env) (tys : Tys) (B : BodyId → Prop)
    (ann : BodyId → CellAnn × CellAnn) (hP : ProgFrag env tys B ann) (s3 : State)
    (f0 : Frame) (W W0 : List SFrame) (vk : VTy) (v : Val)
    (h3fr : s3.frames = .code f0 :: W) (hpk3 : Parked env tys B ann s3 f0 W0 vk)
    (hmem3 : ∀ w ∈ W0, w ∈ W) (hhd : W.head? = W0.head?)
    (hch3 : Chain env tys B ann s3 f0.body f0.henv W)
    (hd3 : List.Pairwise Disj s3.frames) (hown3 : OwnInv s3)
    (hks3 : s3.kept.size ≤ s3.heap.size) (hvv : ValOk vk v)
    (hid0 : ∀ p ∈ f0.henv, p.2 < s3.nextId) (hNF3 : NoFresh s3) (htys : env.tys = tys)
    (hnb : ∀ b', ForkHeld s3 b' → ∀ (l : LocalId) (b : Addr), f0.cells[l]? = some (some b) →
      l ∉ f0.lent → b' ≠ b) :
    Safe (deliver env v) s3 fun _ s' =>
      ∃ s4, ((StackInv0 env tys B ann s4 ∧ NoFresh s4) ∧ PreMoveS env tys s4 ∧
        DelivOut f0 W s3 s4) ∧ (s' = s4 ∨ LateFire s4 s') := by
  obtain ⟨hvw0, hB0, hwo0, htk0, her0, bd0, blk0, c00, i00, cap, op, args, l0, n0, u0, hb0, hblk0, hc00, hi00,
    hcl00, hst0, hterm0, hpend0, hch0, hkl0, hinv0⟩ := hpk3
  have hfrag0 := (frag_unique hP f0.body bd0 hB0 hb0).1
  have hrg := (frag_unique hP f0.body bd0 hB0 hb0).2
  have hltg : f0.block < bd0.blocks.size := lt_of_getElem? hblk0
  have hbeg : bd0.blocks[f0.block] = blk0 := by
    rw [Array.getElem?_eq_getElem hltg] at hblk0; exact Option.some.inj hblk0
  obtain ⟨hug, hul, hn1, hn2, hedge⟩ :=
    perform_facts (cap := cap) (op := op) (args := args) (l := l0) (n := n0) (u := u0)
  rw [← hterm0] at hug hul hn1 hn2 hedge
  obtain ⟨-, hops, -, hsucc⟩ := (hbeg ▸ hfrag0.cells.2.2 f0.block hltg) c00 hc00
  rw [blockOpsE, opsOk_append, run_envOps, ← stmtsOps_all] at hops
  have hcl : (c00.run (stmtsOps bd0 blk0 blk0.stmts.size)).has l0 = true := by
    simp only [Bool.and_eq_true] at hops
    exact opsOk_uses bd0 _ _ (fun op ho => hug op (List.mem_filter.mp ho).1) hops.2 l0
      (mem_envOps hul (hfrag0.pdests _ _ hblk0 _ _ _ _ _ _ hterm0))
  have h3tl : ∀ w ∈ W0, w ∈ s3.frames.tail := by
    intro w hw; rw [h3fr]; exact hmem3 w hw
  have h1 := inv_keepT (s' := s3) hinv0 ⟨_, h3fr⟩ (fun _ _ _ => ⟨keeps_of_eq rfl, rfl⟩) hks3
    (fun a ⟨w, hw, y, hy⟩ => ⟨w, h3tl w hw, y, hy⟩) (fun _ _ _ _ _ => keeps_of_eq rfl) hown3
    (fun _ hc => ⟨keeps_of_eq rfl, hc⟩) (fun _ _ _ => linKeepAt_of_eq rfl) (Nat.le_refl _)
  obtain ⟨b, hbc⟩ := h1.cell l0 hcl
  obtain ⟨-, old, ho, hcv⟩ := h1.live l0 b hbc
  have hB : bufsAt s3.heap b = [] :=
    bufsAt_some ho (flat_tree _ (hcv.flat (vecOf_of_kind hkl0) (ownOf_of_kind hkl0)
      (fnOf_of_kind hkl0) (tskOf_of_kind hkl0)))
  have hdrop : dropBufs s3.heap s3 b = s3 := by simp [dropBufs, dropAt_nil hB]
  rw [h3fr] at hd3
  have hdf0 := (List.pairwise_cons.mp hd3).1
  -- The parked frame at its next block.
  obtain ⟨t, ht, hsub⟩ := hsucc n0 hn1
  obtain ⟨-, -, hisucc⟩ := (hbeg ▸ hfrag0.init.2.2 f0.block hltg) i00 hi00
  obtain ⟨t', ht', -, hsub'⟩ := hisucc n0 hn1
  have hnl : n0 < bd0.blocks.size := hfrag0.cells.1 ▸ lt_of_getElem? ht
  have hncl : bd0.blocks[n0].cleanup = false := by
    obtain ⟨b', hb', hc'⟩ := (hfrag0.blocks f0.block blk0 c00 i00 hblk0 hc00 hi00 hcl00).2.2.1 n0
      hn2
    rw [Array.getElem?_eq_getElem hnl] at hb'; cases hb'; exact hc'
  rw [Body.blockOps, run_append, run_usesOnly _ _ hug, ← stmtsOps_all] at hsub
  rw [Body.initBlockOps, run_append, ← stmtsInit_all, hedge] at hsub'
  have hlsz : l0 < ((i00.run (stmtsInit blk0 blk0.stmts.size)).run
      (blk0.term.kind.initOps bd0.ret)).size := by
    rw [← h1.fsz]; exact lt_of_getElem? hbc
  have h2 := store_inv h1 l0 b hbc vk hkl0 v hvv hlsz
  -- The value goes to the parked frame.
  refine safe_mono _ s3 _ _ (deliver_dropN env s3 f0 _ v l0 b old n0 h3fr hch0 hpend0
    (plain_of_inv h1 hbc) ho hown3 hrg (hcv.notTask (tskOf_of_kind hkl0))) ?_
  rintro _ s4 ⟨htop, hheap, hkept, hcapt, htl, hli, hcm, -⟩
  rw [hdrop] at hheap
  obtain ⟨xs, hxs⟩ := htop
  rw [hxs] at htl; simp only [List.tail_cons] at htl; rw [htl] at hxs
  -- A `resume` is no check (ADR 0010): a deadline holds at the next check of the task.
  refine ⟨s4, ?_, .inl rfl⟩
  have h3 := inv_move (s' := s4)
    (g := { f0 with pending := none, chain := false, block := n0, stmt := 0 })
    h2 ⟨_, hxs⟩ rfl rfl rfl hheap hkept hcapt (by rw [hxs]; show _ = s3.frames.tail; rw [h3fr]; rfl)
    hli hcm.conts rfl
  have htc := hfrag0.tedges f0.block blk0 c00 hblk0 hc00 n0 hn1 t ht
  rw [Body.blockOps, run_append, run_usesOnly _ _ hug, ← stmtsOps_all] at htc
  have h4 := inv_sub h3 hsub hsub' (hfrag0.closed n0 t' ht') htc
  -- A cell of a frame below the parked frame keeps its value.
  have hkx : ∀ w ∈ W, ∀ (y : LocalId) (x : Addr), w.cellOf y = some x →
      Keeps s3 s4 x ∧ s4.kept.getD x false = s3.kept.getD x false := by
    intro w hw y x hx
    have hxb : b ≠ x := fun e => hdf0 w hw l0 y x
      (ownCell_code (h1.notLent (hfrag0.udests _ _ hblk0 _ (by rw [hterm0]; rfl))) (e ▸ hbc)) hx
    refine ⟨keeps_of_eq ?_, by rw [hkept]⟩
    rw [hheap, storeCell_heap]
    simp [hxb]
  have hkc4 : ∀ a : Addr, s3.capture.getD a false = true →
      Keeps s3 s4 a ∧ s4.capture.getD a false = true := by
    intro a ha
    have hcb : IsCell s3 b := .inl ⟨.code f0, by rw [h3fr]; exact List.mem_cons_self ..,
      l0, (cellOf_code f0 l0 b).mpr hbc⟩
    have hxb : b ≠ a := fun e => by rw [← e, hown3.capC b hcb] at ha; cases ha
    refine ⟨keeps_of_eq ?_, by rw [hcapt]; exact ha⟩
    rw [hheap, storeCell_heap]
    simp [hxb]
  have hne0 : n0 ≠ bd0.entry := fun e => hfrag0.entry _ _ hblk0 (by
    show bd0.entry ∈ blk0.term.kind.succs
    rw [← e]; exact hn1)
  have hbs : b < s3.heap.size := addr_lt h1 hbc
  refine ⟨⟨⟨{ f0 with pending := none, chain := false, block := n0, stmt := 0 },
    W, bd0, hxs, hB0, hb0,
    ⟨hb0, hrg, ⟨bd0.blocks[n0], t, t', Array.getElem?_eq_getElem hnl, ht, ht', hncl,
      Nat.zero_le _, ?_⟩, htys, noGuard_start rfl⟩, rfl, ?_, ?_, ?_, ?_, ?_, hwo0,
      topKont_head (topKont_ret (hNF3.topKont htk0) hb0 hblk0 (by rw [hterm0]; rfl) (by simp [pendNext, hpend0])
        rfl rfl rfl fun y x hy hx => by
          have hxb : x ≠ b := fun e => hy (h1.distinct y l0 x hx (e ▸ hbc))
          rw [hheap, storeCell_heap]
          simp [Ne.symm hxb]) ?_⟩,
      hNF3.keep hcm.conts⟩, preMoveS_top hxs hb0 (.inl hne0),
      hcm, hkept, hcapt, hli, by rw [hheap]; simp [storeCell], ⟨_, hxs, rfl⟩, l0, b,
      ownCell_code (h1.notLent (hfrag0.udests _ _ hblk0 _ (by rw [hterm0]; rfl))) hbc,
      fun x hx => by rw [hheap, storeCell_heap]; simp [Ne.symm hx]⟩
  · simp only [stmtsOps, stmtsInit, List.take_zero, List.flatMap_nil]
    exact h4
  · exact chain_keep (hob := othersHoldB_store' hown3 (.inl ⟨_, by rw [h3fr]; exact List.mem_cons_self .., l0, (cellOf_code f0 l0 b).mpr hbc⟩)
        (fun b' hb' => hnb b' hb' l0 b hbc (h1.notLent (hfrag0.udests _ _ hblk0 _ (by rw [hterm0]; rfl)))) (fun x hx => by rw [hheap, storeCell_heap]; simp [Ne.symm hx]) (by fork_held)) _ f0.body f0.henv hch3 hkx hkc4 h4.ksz h4.own
      (fun w hw => .inl (by rw [hxs]; exact List.mem_cons_of_mem _ hw))
      (fun _ _ _ _ _ => linKeepAt_of_eq hli) (Nat.le_of_eq hcm.conts.size.symm) hcm.2.2.2
      (fun _ _ h => h.keep hcm.conts)
  · rw [hxs]
    exact List.pairwise_cons.mpr ⟨fun w hw => hdf0 w hw, (List.pairwise_cons.mp hd3).2⟩
  · exact views_keep (viewsOk_mono (hvw0 bd0 hb0) hmem3) rfl (fun x a hx => .inl ⟨x, hx⟩)
      (fun w hw y a hy => (hkx w hw y a hy).1) hkc4 fun _ => othersHoldB_store' hown3 (.inl ⟨_, by rw [h3fr]; exact List.mem_cons_self .., l0, (cellOf_code f0 l0 b).mpr hbc⟩)
        (fun b' hb' => hnb b' hb' l0 b hbc (h1.notLent (hfrag0.udests _ _ hblk0 _ (by rw [hterm0]; rfl))))
        (fun x hx => by rw [hheap, storeCell_heap]; simp [Ne.symm hx]) (by fork_held)
  · exact .inl hne0
  · exact fun p hp => Nat.lt_of_lt_of_le (hid0 p hp) hcm.2.2.2
  · exact hhd

/-- The facts of a `Fork` with a whole destination local (stage FK), as `perform_facts`. -/
theorem fork_facts {sites : Array SpawnId} {branches : Array Operand} {l : LocalId}
    {n : BlockId} {u : Option BlockId} :
    UsesOnly (TermKind.Fork sites branches ⟨l, #[]⟩ n u).useOps ∧
    CellOp.use l ∈ (TermKind.Fork sites branches ⟨l, #[]⟩ n u).useOps ∧
    n ∈ (TermKind.Fork sites branches ⟨l, #[]⟩ n u).succs ∧
    n ∈ (TermKind.Fork sites branches ⟨l, #[]⟩ n u).normalSuccs ∧
    ∀ (ret : LocalId) (t : Cells),
      (t.run ((TermKind.Fork sites branches ⟨l, #[]⟩ n u).initOps ret)).run
        ((TermKind.Fork sites branches ⟨l, #[]⟩ n u).edgeOps n) =
      (t.run ((TermKind.Fork sites branches ⟨l, #[]⟩ n u).initOps ret)).run (setOps l) :=
  ⟨usesOnly_append (usesOnly_flatMap _) (usesOnly_place _),
    by simp [TermKind.useOps, Place.useOps], by simp [TermKind.succs, TermKind.normalSuccs],
    by simp [TermKind.normalSuccs], fun ret t => by simp [TermKind.edgeOps, Place.writeOps]⟩

/-- A tuple of units fits a tuple shape of units of the same length (stage FK). -/
theorem valOks_units : ∀ (ks : List VTy) (ts : List Nat), ts.length = ks.length →
    (∀ k ∈ ks, k = .unit) → ValOks ks (ts.map fun _ => .unit)
  | [], [], _, _ => trivial
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | k :: ks, _ :: ts, h, hu => by
    rw [hu k (List.mem_cons_self ..)]
    exact ⟨trivial, valOks_units ks ts (by simpa using h) fun k hk => hu k (List.mem_cons_of_mem _ hk)⟩

/-- The tuple of the unit results of the tasks of a `Fork` goes to the frame `f0` that
waits at the `Fork` (stage FK, as `deliver_parked`): the stack gets `StackInv0`. -/
theorem deliver_fork (env : Env) (tys : Tys) (B : BodyId → Prop)
    (ann : BodyId → CellAnn × CellAnn) (hP : ProgFrag env tys B ann) (s3 : State)
    (f0 : Frame) (W : List SFrame) (sid : Nat) (ts : List Nat)
    (h3fr : s3.frames = .code f0 :: W) (hpk3 : ForkWaits env tys B ann s3 f0 W sid ts)
    (hch3 : Chain env tys B ann s3 f0.body f0.henv W)
    (hd3 : List.Pairwise Disj s3.frames) (hown3 : OwnInv s3)
    (hks3 : s3.kept.size ≤ s3.heap.size)
    (hid0 : ∀ p ∈ f0.henv, p.2 < s3.nextId) (hNF3 : NoFresh s3) (htys : env.tys = tys)
    (hnb : ∀ b', ForkHeld s3 b' → ∀ (l : LocalId) (b : Addr), f0.cells[l]? = some (some b) →
      l ∉ f0.lent → b' ≠ b) :
    Safe (deliver env (.tuple (ts.map fun _ => .unit))) s3 fun _ s' =>
      ∃ s4, ((StackInv0 env tys B ann s4 ∧ NoFresh s4) ∧ PreMoveS env tys s4 ∧
        DelivOut f0 W s3 s4) ∧ s' = s4 := by
  obtain ⟨hvw0, hB0, hwo0, htk0, her0, bd0, blk0, c00, i00, sites, branches, l0, n0, u0, ks, hb0, hblk0, hc00,
    hi00, hcl00, hst0, hterm0, hpend0, hch0, hkl0, hFT, hinv0'⟩ := hpk3
  have hmem3 : ∀ w ∈ W, w ∈ W := fun w hw => hw
  have hhd : W.head? = W.head? := rfl
  have hvv : ValOk (.tuple ks) (.tuple (ts.map fun _ => .unit)) :=
    valOks_units ks ts hFT.1 hFT.2.1
  have hinv0 : FrameInv tys bd0 { s3 with frames := .code f0 :: W } f0
      (c00.run (stmtsOps bd0 blk0 blk0.stmts.size))
      ((i00.run (stmtsInit blk0 blk0.stmts.size)).run (blk0.term.kind.initOps bd0.ret)) := by
    rw [hterm0]; exact hinv0'
  have hel : isEnvL bd0 l0 = false := by
    have hbf := (frag_unique hP f0.body bd0 hB0 hb0).1.blocks f0.block blk0 c00 i00 hblk0 hc00 hi00 hcl00
    have hcf : callFrag tys bd0 (i00.run (stmtsInit blk0 blk0.stmts.size)) blk0.term.kind = true := by
      rcases hbf.2.1 with h | h | h
      · rw [hterm0] at h; cases h
      · exact h
      · rw [hterm0] at h; simp [termFrag] at h
    rw [hterm0] at hcf
    obtain ⟨-, -, -, -, -, he⟩ := forkFrag_sound (callFrag_fork hcf)
    exact he
  have hfrag0 := (frag_unique hP f0.body bd0 hB0 hb0).1
  have hrg := (frag_unique hP f0.body bd0 hB0 hb0).2
  have hltg : f0.block < bd0.blocks.size := lt_of_getElem? hblk0
  have hbeg : bd0.blocks[f0.block] = blk0 := by
    rw [Array.getElem?_eq_getElem hltg] at hblk0; exact Option.some.inj hblk0
  obtain ⟨hug, hul, hn1, hn2, hedge⟩ :=
    fork_facts (sites := sites) (branches := branches) (l := l0) (n := n0) (u := u0)
  rw [← hterm0] at hug hul hn1 hn2 hedge
  obtain ⟨-, hops, -, hsucc⟩ := (hbeg ▸ hfrag0.cells.2.2 f0.block hltg) c00 hc00
  rw [blockOpsE, opsOk_append, run_envOps, ← stmtsOps_all] at hops
  have hcl : (c00.run (stmtsOps bd0 blk0 blk0.stmts.size)).has l0 = true := by
    simp only [Bool.and_eq_true] at hops
    exact opsOk_uses bd0 _ _ (fun op ho => hug op (List.mem_filter.mp ho).1) hops.2 l0
      (mem_envOps hul hel)
  have h3tl : ∀ w ∈ W, w ∈ s3.frames.tail := by
    intro w hw; rw [h3fr]; exact hmem3 w hw
  have h1 := inv_keepT (s' := s3) hinv0 ⟨_, h3fr⟩ (fun _ _ _ => ⟨keeps_of_eq rfl, rfl⟩) hks3
    (fun a ⟨w, hw, y, hy⟩ => ⟨w, h3tl w hw, y, hy⟩) (fun _ _ _ _ _ => keeps_of_eq rfl) hown3
    (fun _ hc => ⟨keeps_of_eq rfl, hc⟩) (fun _ _ _ => linKeepAt_of_eq rfl) (Nat.le_refl _)
  obtain ⟨b, hbc⟩ := h1.cell l0 hcl
  obtain ⟨-, old, ho, hcv⟩ := h1.live l0 b hbc
  have hB : bufsAt s3.heap b = [] :=
    bufsAt_some ho (flat_tree _ (hcv.flat (vecOf_of_kind hkl0) (ownOf_of_kind hkl0)
      (fnOf_of_kind hkl0) (tskOf_of_kind hkl0)))
  have hdrop : dropBufs s3.heap s3 b = s3 := by simp [dropBufs, dropAt_nil hB]
  rw [h3fr] at hd3
  have hdf0 := (List.pairwise_cons.mp hd3).1
  -- The parked frame at its next block.
  obtain ⟨t, ht, hsub⟩ := hsucc n0 hn1
  obtain ⟨-, -, hisucc⟩ := (hbeg ▸ hfrag0.init.2.2 f0.block hltg) i00 hi00
  obtain ⟨t', ht', -, hsub'⟩ := hisucc n0 hn1
  have hnl : n0 < bd0.blocks.size := hfrag0.cells.1 ▸ lt_of_getElem? ht
  have hncl : bd0.blocks[n0].cleanup = false := by
    obtain ⟨b', hb', hc'⟩ := (hfrag0.blocks f0.block blk0 c00 i00 hblk0 hc00 hi00 hcl00).2.2.1 n0
      hn2
    rw [Array.getElem?_eq_getElem hnl] at hb'; cases hb'; exact hc'
  rw [Body.blockOps, run_append, run_usesOnly _ _ hug, ← stmtsOps_all] at hsub
  rw [Body.initBlockOps, run_append, ← stmtsInit_all, hedge] at hsub'
  have hlsz : l0 < ((i00.run (stmtsInit blk0 blk0.stmts.size)).run
      (blk0.term.kind.initOps bd0.ret)).size := by
    rw [← h1.fsz]; exact lt_of_getElem? hbc
  have h2 := store_inv h1 l0 b hbc (.tuple ks) hkl0 _ hvv hlsz
  -- The value goes to the parked frame.
  refine safe_mono _ s3 _ _ (deliver_dropN env s3 f0 _ (.tuple (ts.map fun _ => .unit)) l0 b old n0 h3fr hch0 hpend0
    (plain_of_inv h1 hbc) ho hown3 hrg (hcv.notTask (tskOf_of_kind hkl0))) ?_
  rintro _ s4 ⟨htop, hheap, hkept, hcapt, htl, hli, hcm, -⟩
  rw [hdrop] at hheap
  obtain ⟨xs, hxs⟩ := htop
  rw [hxs] at htl; simp only [List.tail_cons] at htl; rw [htl] at hxs
  -- A `resume` is no check (ADR 0010): a deadline holds at the next check of the task.
  refine ⟨s4, ?_, rfl⟩
  have h3 := inv_move (s' := s4)
    (g := { f0 with pending := none, chain := false, block := n0, stmt := 0 })
    h2 ⟨_, hxs⟩ rfl rfl rfl hheap hkept hcapt (by rw [hxs]; show _ = s3.frames.tail; rw [h3fr]; rfl)
    hli hcm.conts rfl
  have htc := hfrag0.tedges f0.block blk0 c00 hblk0 hc00 n0 hn1 t ht
  rw [Body.blockOps, run_append, run_usesOnly _ _ hug, ← stmtsOps_all] at htc
  have h4 := inv_sub h3 hsub hsub' (hfrag0.closed n0 t' ht') htc
  -- A cell of a frame below the parked frame keeps its value.
  have hkx : ∀ w ∈ W, ∀ (y : LocalId) (x : Addr), w.cellOf y = some x →
      Keeps s3 s4 x ∧ s4.kept.getD x false = s3.kept.getD x false := by
    intro w hw y x hx
    have hxb : b ≠ x := fun e => hdf0 w hw l0 y x
      (ownCell_code (h1.notLent (hfrag0.udests _ _ hblk0 _ (by rw [hterm0]; rfl))) (e ▸ hbc)) hx
    refine ⟨keeps_of_eq ?_, by rw [hkept]⟩
    rw [hheap, storeCell_heap]
    simp [hxb]
  have hkc4 : ∀ a : Addr, s3.capture.getD a false = true →
      Keeps s3 s4 a ∧ s4.capture.getD a false = true := by
    intro a ha
    have hcb : IsCell s3 b := .inl ⟨.code f0, by rw [h3fr]; exact List.mem_cons_self ..,
      l0, (cellOf_code f0 l0 b).mpr hbc⟩
    have hxb : b ≠ a := fun e => by rw [← e, hown3.capC b hcb] at ha; cases ha
    refine ⟨keeps_of_eq ?_, by rw [hcapt]; exact ha⟩
    rw [hheap, storeCell_heap]
    simp [hxb]
  have hne0 : n0 ≠ bd0.entry := fun e => hfrag0.entry _ _ hblk0 (by
    show bd0.entry ∈ blk0.term.kind.succs
    rw [← e]; exact hn1)
  have hbs : b < s3.heap.size := addr_lt h1 hbc
  refine ⟨⟨⟨{ f0 with pending := none, chain := false, block := n0, stmt := 0 },
    W, bd0, hxs, hB0, hb0,
    ⟨hb0, hrg, ⟨bd0.blocks[n0], t, t', Array.getElem?_eq_getElem hnl, ht, ht', hncl,
      Nat.zero_le _, ?_⟩, htys, noGuard_start rfl⟩, rfl, ?_, ?_, ?_, ?_, ?_, hwo0,
      topKont_head (topKont_ret htk0 hb0 hblk0 (by rw [hterm0]; rfl) (by simp [pendNext, hpend0])
        rfl rfl rfl fun y x hy hx => by
          have hxb : x ≠ b := fun e => hy (h1.distinct y l0 x hx (e ▸ hbc))
          rw [hheap, storeCell_heap]
          simp [Ne.symm hxb]) ?_⟩,
      hNF3.keep hcm.conts⟩, preMoveS_top hxs hb0 (.inl hne0),
      hcm, hkept, hcapt, hli, by rw [hheap]; simp [storeCell], ⟨_, hxs, rfl⟩, l0, b,
      ownCell_code (h1.notLent (hfrag0.udests _ _ hblk0 _ (by rw [hterm0]; rfl))) hbc,
      fun x hx => by rw [hheap, storeCell_heap]; simp [Ne.symm hx]⟩
  · simp only [stmtsOps, stmtsInit, List.take_zero, List.flatMap_nil]
    exact h4
  · exact chain_keep (hob := othersHoldB_store' hown3 (.inl ⟨_, by rw [h3fr]; exact List.mem_cons_self .., l0, (cellOf_code f0 l0 b).mpr hbc⟩)
        (fun b' hb' => hnb b' hb' l0 b hbc (h1.notLent (hfrag0.udests _ _ hblk0 _ (by rw [hterm0]; rfl)))) (fun x hx => by rw [hheap, storeCell_heap]; simp [Ne.symm hx]) (by fork_held)) _ f0.body f0.henv hch3 hkx hkc4 h4.ksz h4.own
      (fun w hw => .inl (by rw [hxs]; exact List.mem_cons_of_mem _ hw))
      (fun _ _ _ _ _ => linKeepAt_of_eq hli) (Nat.le_of_eq hcm.conts.size.symm) hcm.2.2.2
      (fun _ _ h => h.keep hcm.conts)
  · rw [hxs]
    exact List.pairwise_cons.mpr ⟨fun w hw => hdf0 w hw, (List.pairwise_cons.mp hd3).2⟩
  · exact views_keep (viewsOk_mono (hvw0 bd0 hb0) hmem3) rfl (fun x a hx => .inl ⟨x, hx⟩)
      (fun w hw y a hy => (hkx w hw y a hy).1) hkc4 fun _ => othersHoldB_store' hown3 (.inl ⟨_, by rw [h3fr]; exact List.mem_cons_self .., l0, (cellOf_code f0 l0 b).mpr hbc⟩)
        (fun b' hb' => hnb b' hb' l0 b hbc (h1.notLent (hfrag0.udests _ _ hblk0 _ (by rw [hterm0]; rfl))))
        (fun x hx => by rw [hheap, storeCell_heap]; simp [Ne.symm hx]) (by fork_held)
  · exact .inl hne0
  · exact fun p hp => Nat.lt_of_lt_of_le (hid0 p hp) hcm.2.2.2
  · exact hhd

/-- The top frame is at the end of a block whose terminator calls `sleep` (`SleepCall`,
M10 part 1). -/
def AtSleep (env : Env) (tys : Tys) (ann : BodyId → CellAnn × CellAnn) (s : State) : Prop :=
  ∃ f ws bd blk fn ty args dest caps n u i0, s.frames = .code f :: ws ∧
    env.prog.bodies[f.body]? = some bd ∧ bd.blocks[f.block]? = some blk ∧
    f.stmt = blk.stmts.size ∧ blk.term.kind = .Call (.Fn fn ty) args dest caps n u ∧
    (ann f.body).2[f.block]? = some (some i0) ∧
    SleepCall env tys bd (i0.run (stmtsInit blk blk.stmts.size)) fn args dest n

/-- The top frame ends its block with a call of `sleep` (U5g.7 part 2). -/
def AtSleepT (env : Env) (s : State) : Prop :=
  ∃ f ws bd blk, s.frames = .code f :: ws ∧ env.prog.bodies[f.body]? = some bd ∧
    bd.blocks[f.block]? = some blk ∧ SleepT env blk.term.kind

/-- The top frame is at a call of `with_timeout` (U5d). -/
def AtTimeoutC (env : Env) (tys : Tys) (B : BodyId → Prop) (ann : BodyId → CellAnn × CellAnn)
    (s : State) : Prop :=
  ∃ f ws bd blk fn ty args dest caps n u i0, s.frames = .code f :: ws ∧
    env.prog.bodies[f.body]? = some bd ∧ bd.blocks[f.block]? = some blk ∧
    f.stmt = blk.stmts.size ∧ blk.term.kind = .Call (.Fn fn ty) args dest caps n u ∧
    (ann f.body).2[f.block]? = some (some i0) ∧
    TimeoutCall env tys B bd (i0.run (stmtsInit blk blk.stmts.size)) fn args dest n

/-- The top frame is at a call of `sim.run` (stage S). -/
def AtSimC (env : Env) (tys : Tys) (B : BodyId → Prop) (ann : BodyId → CellAnn × CellAnn)
    (s : State) : Prop :=
  ∃ f ws bd blk fn ty args dest caps n u i0, s.frames = .code f :: ws ∧
    env.prog.bodies[f.body]? = some bd ∧ bd.blocks[f.block]? = some blk ∧
    f.stmt = blk.stmts.size ∧ blk.term.kind = .Call (.Fn fn ty) args dest caps n u ∧
    (ann f.body).2[f.block]? = some (some i0) ∧
    SimCall env tys B bd (i0.run (stmtsInit blk blk.stmts.size)) fn args dest n

/-- The top frame is at the `perform` that ends its block (M9 step B.2). -/
def AtPerform (env : Env) (s : State) : Prop :=
  ∃ f ws bd blk cap op args dest n u, s.frames = .code f :: ws ∧
    env.prog.bodies[f.body]? = some bd ∧ bd.blocks[f.block]? = some blk ∧
    f.stmt = blk.stmts.size ∧ blk.term.kind = .Perform cap op args dest n u

/-- The top frame is at the end of a block whose terminator is an `assert` (stage A). -/
def AtAssert (env : Env) (s : State) : Prop :=
  ∃ f ws bd blk o n u, s.frames = .code f :: ws ∧
    env.prog.bodies[f.body]? = some bd ∧ bd.blocks[f.block]? = some blk ∧
    f.stmt = blk.stmts.size ∧ blk.term.kind = .Assert o n u

/-- The top frame is at the end of a block whose terminator is a `Scope` (M10 part 3). -/
def AtScopeT (env : Env) (s : State) : Prop :=
  ∃ f ws bd blk sc dest n u, s.frames = .code f :: ws ∧
    env.prog.bodies[f.body]? = some bd ∧ bd.blocks[f.block]? = some blk ∧
    f.stmt = blk.stmts.size ∧ blk.term.kind = .Scope sc dest n u

/-- The top frame is at a `Return` to a `with_timeout` mark (M10, U5): the step pops the
mark and removes its timer. -/
def AtTimeoutRet (env : Env) (s : State) : Prop :=
  ∃ f id th g fs bd blk, s.frames = .code f :: .timeout id th :: .code g :: fs ∧
    env.prog.bodies[f.body]? = some bd ∧ bd.blocks[f.block]? = some blk ∧
    f.stmt = blk.stmts.size ∧ blk.term.kind = .Return

/-- The top frame is an `on abort` function at a `return`, on its unwinding (U5f.3). -/
def AtOnAbRet (env : Env) (s : State) : Prop :=
  ∃ f W ab af p k rest bd blk, s.frames = .code f :: .unwind W ab af p k :: rest ∧
    env.prog.bodies[f.body]? = some bd ∧ bd.blocks[f.block]? = some blk ∧
    f.stmt = blk.stmts.size ∧ blk.term.kind = .Return

/-- The top frame is at the end of a block whose terminator is a `spawn` (M10 part 3). -/
def AtSpawn (env : Env) (s : State) : Prop :=
  ∃ f ws bd blk site sc task dest n, s.frames = .code f :: ws ∧
    env.prog.bodies[f.body]? = some bd ∧ bd.blocks[f.block]? = some blk ∧
    f.stmt = blk.stmts.size ∧ blk.term.kind = .Spawn site sc task dest n

/-- A program with a `spawn` at the top frame is no program with no `spawn`. -/
theorem AtSpawn.not_noSpawn {env : Env} {s : State} (h : AtSpawn env s) : ¬ NoSpawnE env := by
  obtain ⟨f, ws, bd, blk, site, sc, task, dest, n, -, hb, hblk, -, hk⟩ := h
  exact fun hn => (hn f.body bd hb).1 f.block blk site sc task dest n hblk hk

/-- The top frame is at the end of a block whose terminator is a `Fork` (stage FK). -/
def AtFork (env : Env) (s : State) : Prop :=
  ∃ f ws bd blk sites branches dest n u, s.frames = .code f :: ws ∧
    env.prog.bodies[f.body]? = some bd ∧ bd.blocks[f.block]? = some blk ∧
    f.stmt = blk.stmts.size ∧ blk.term.kind = .Fork sites branches dest n u

/-- A program with a `fork` at the top frame is no program with no `spawn`. -/
theorem AtFork.not_noSpawn {env : Env} {s : State} (h : AtFork env s) : ¬ NoSpawnE env := by
  obtain ⟨f, ws, bd, blk, sites, brs, dest, n, u, -, hb, hblk, -, hk⟩ := h
  exact fun hn => (hn f.body bd hb).2 f.block blk sites brs dest n u hblk hk

/-- The top frame is at the end of a block whose terminator is a `join` (M10 part 3, step
3f). -/
def AtJoin (env : Env) (s : State) : Prop :=
  ∃ f ws bd blk task dest n u, s.frames = .code f :: ws ∧
    env.prog.bodies[f.body]? = some bd ∧ bd.blocks[f.block]? = some blk ∧
    f.stmt = blk.stmts.size ∧ blk.term.kind = .Join task dest n u

/-- The top frame is at the end of a block whose terminator is a call of
`sim.clock.advance` (stage V). -/
def AtAdvance (env : Env) (s : State) : Prop :=
  ∃ f ws bd blk fn ty args dest caps n u, s.frames = .code f :: ws ∧
    env.prog.bodies[f.body]? = some bd ∧ bd.blocks[f.block]? = some blk ∧
    f.stmt = blk.stmts.size ∧ blk.term.kind = .Call (.Fn fn ty) args dest caps n u ∧
    AdvanceCall env fn args dest n

/-- The top frame is at a terminator that changes the task records or the timers of other
tasks: a `spawn`, a `join` or a call of `sim.clock.advance`. The scheduler runs these
steps (`RunQ.lean`), not `stack_step`. -/
def AtTask (env : Env) (s : State) : Prop :=
  AtSpawn env s ∨ AtJoin env s ∨ AtAdvance env s ∨ AtFork env s

/-- No body of `B` has a `spawn`, a `join` or a call of `with_timeout` (the scheduler with
one task, `Run.lean`: it has no timeout timers). -/
def NoSpawn (env : Env) (B : BodyId → Prop) : Prop :=
  ∀ b bd, B b → env.prog.bodies[b]? = some bd → ∀ (k : BlockId) (blk : Block),
    bd.blocks[k]? = some blk → (∀ site sc task dest n, blk.term.kind ≠ .Spawn site sc task dest n) ∧
      (∀ task dest n u, blk.term.kind ≠ .Join task dest n u) ∧
      (∀ fn ty args dest caps n u d, blk.term.kind = .Call (.Fn fn ty) args dest caps n u →
        env.prog.fns[fn]? = some d → d.intrinsic ≠ some .WithTimeout ∧ d.intrinsic ≠ some .SimRun ∧
          d.name ≠ "advance") ∧
      ∀ sites branches dest n u, blk.term.kind ≠ .Fork sites branches dest n u

theorem NoSpawn.not_at {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} (h : NoSpawn env B)
    (h0 : StackInv0 env tys B ann s) : ¬ AtTask env s := by
  rintro (⟨f, ws, bd, blk, site, sc, task, dest, n, hfr, hb, hblk, -, hk⟩ |
    ⟨f, ws, bd, blk, task, dest, n, u, hfr, hb, hblk, -, hk⟩ |
    ⟨f, ws, bd, blk, fn, ty, args, dest, caps, n, u, hfr, hb, hblk, -, hk, d, -, -, -, -, hd, -, -, -,
      hnm, -⟩ | ⟨f, ws, bd, blk, sites, branches, dest, n, u, hfr, hb, hblk, -, hk⟩)
  · obtain ⟨f', ws', bd', hfr', hB, hb', -⟩ := h0
    rw [hfr] at hfr'; cases hfr'
    exact (h f.body bd hB hb f.block blk hblk).1 site sc task dest n hk
  · obtain ⟨f', ws', bd', hfr', hB, hb', -⟩ := h0
    rw [hfr] at hfr'; cases hfr'
    exact (h f.body bd hB hb f.block blk hblk).2.1 task dest n u hk
  · obtain ⟨f', ws', bd', hfr', hB, hb', -⟩ := h0
    rw [hfr] at hfr'; cases hfr'
    exact (h f.body bd hB hb f.block blk hblk).2.2.1 fn ty args dest caps n u d hk hd |>.2.2 hnm
  · obtain ⟨f', ws', bd', hfr', hB, hb', -⟩ := h0
    rw [hfr] at hfr'; cases hfr'
    exact (h f.body bd hB hb f.block blk hblk).2.2.2 sites branches dest n u hk

theorem NoSpawn.not_timeout {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} (h : NoSpawn env B)
    (h0 : StackInv0 env tys B ann s) : ¬ AtTimeoutC env tys B ann s := by
  rintro ⟨f, ws, bd, blk, fn, ty, args, dest, caps, n, u, i0, hfr, hb, hblk, -, hk, -,
    ⟨d, _, _, _, _, _, -, -, -, hd, -, hi, -⟩⟩
  obtain ⟨f', ws', bd', hfr', hB, hb', -⟩ := h0
  rw [hfr] at hfr'; cases hfr'
  exact (h f.body bd hB hb f.block blk hblk).2.2.1 fn ty args dest caps n u d hk hd |>.1 hi

theorem NoSpawn.not_sim {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} (h : NoSpawn env B)
    (h0 : StackInv0 env tys B ann s) : ¬ AtSimC env tys B ann s := by
  rintro ⟨f, ws, bd, blk, fn, ty, args, dest, caps, n, u, i0, hfr, hb, hblk, -, hk, -,
    ⟨d, _, _, _, _, _, -, -, -, hd, -, hi, -⟩⟩
  obtain ⟨f', ws', bd', hfr', hB, hb', -⟩ := h0
  rw [hfr] at hfr'; cases hfr'
  exact (h f.body bd hB hb f.block blk hblk).2.2.1 fn ty args dest caps n u d hk hd |>.2.1 hi

/-- The top frame is out of its resume region, or a step keeps `TopKont` (MM-d1). -/
theorem region_or {env : Env} {tys : Tys} {B : BodyId → Prop} {ann : BodyId → CellAnn × CellAnn}
    (hP : ProgFrag env tys B ann) {s : State} {f : Frame} {ws : List SFrame} {bd : Body}
    {blk : Block} {c i : Cells} (hfr : s.frames = .code f :: ws) (hB : B f.body)
    (hb : env.prog.bodies[f.body]? = some bd) (hblk : bd.blocks[f.block]? = some blk)
    (hinv : FrameInv tys bd s f c i) (hle : f.stmt ≤ blk.stmts.size) (htk : TopKont env s f ws)
    (hnres : f.stmt = blk.stmts.size → ∀ kont arg dest n u,
      blk.term.kind ≠ .Resume kont arg dest n u) :
    (KontRule env.tys bd → (∃ k rest, ws = .clause k :: rest) → f.block ∉ resumeRegion bd) ∨
      ∀ P, Safe (step env) s P → Safe (step env) s fun _ s' => ∀ g, s'.frames = .code g :: ws →
        TopKont env s' g ws := by
  by_cases hin : ∃ k rest, ws = .clause k :: rest ∧ f.block ∈ resumeRegion bd
  · obtain ⟨k, rest, hws, hr⟩ := hin
    have hK := hP.kontRule hB hb
    obtain ⟨hF, hkc⟩ := htk.2 k rest hws bd hb hK hr
    obtain ⟨-, hRT, hRS⟩ := hK.inR f.block blk hr hF hblk
    refine .inr fun P hS => region_topKont hws hb hblk hK hF ?_
    by_cases hlt : f.stmt < blk.stmts.size
    · exact region_stmt_kont env s f ws blk k hfr hb hblk hlt hinv (hP.tyEq ▸ hRS f.stmt hlt) hkc hS
    · have hst : f.stmt = blk.stmts.size := by omega
      have hnr := hnres hst
      cases hkd : blk.term.kind with
      | Goto b =>
        have h := region_goto_kont env s f ws blk b k hfr hb hblk hst hkd
          (frag_unique hP f.body bd hB hb).2 hkc
        rw [hkd] at h
        exact h
      | Resume kont arg dest n u => exact absurd hkd (hnr kont arg dest n u)
      | _ => rw [hkd] at hRT; exact absurd hRT id
  · exact .inl fun _ ⟨k, rest, hws⟩ hr => hin ⟨k, rest, hws, hr⟩

/-- The condition of an `assert` of the fragment (stage A) is a bool. -/
theorem assert_kind {tys : Tys} {bd : Body} {c0 i0 : Cells} {blk : Block} {o : Operand}
    {n : BlockId} {u : Option BlockId} (hbf : BlockFrag tys bd c0 i0 blk)
    (hk : blk.term.kind = .Assert o n u) :
    opKindM tys bd (i0.run (stmtsInit blk blk.stmts.size)) o = some .bool := by
  rcases hbf.2.1 with h | h | h <;> rw [hk] at h
  · cases h
  · simpa [callFrag] using h
  · simp [termFrag] at h

/-- A step of a frame of the fragment at an `assert` whose condition reads `true` (stage
A): the frame goes on at the next block, as for a `goto`. -/
theorem assert_true_step {O : Addr → Prop} (env : Env) (tys : Tys) (bd : Body) (ca ia : CellAnn)
    (s : State) (f : Frame) (hfrag : Frag tys bd ca ia) (hat : At env tys bd ca ia s f)
    (blk : Block) (hblk : bd.blocks[f.block]? = some blk) (hend : f.stmt = blk.stmts.size)
    (o : Operand) (n : BlockId) (u : Option BlockId) (hk : blk.term.kind = .Assert o n u)
    (hT : Safe (readOperand o) s fun v _ => v = .bool true) :
    Safe (step env) s fun _ s' =>
      (∃ g, At env tys bd ca ia s' g ∧ NewCells f g s ∧ g.body = f.body ∧ g.chain = f.chain ∧
        Moved bd f g) ∧ FootP f O s s' := by
  obtain ⟨hb, hr, ⟨blk', c0, i0, hblk', hc0, hi0, hcl, -, hinv⟩, htys⟩ := hat
  rw [hblk] at hblk'; cases hblk'
  rw [hend] at hinv
  obtain ⟨fs, hfr⟩ := hinv.top
  have hbf := hfrag.blocks f.block blk c0 i0 hblk hc0 hi0 hcl
  have hko := assert_kind hbf hk
  refine (safe_congr _ _ s _ (run_step_code env s f fs bd blk hfr hb hblk)).mpr ?_
  simp only [show ¬ f.stmt < blk.stmts.size by omega, ↓reduceDIte, hk]
  refine (safe_congr _ (readOperand o >>= fun v => derefVal v >>= fun w => match w with
    | .bool true => goto env n
    | .bool false => abortTask (.failed "the condition is false")
    | _ => ub "an assert of a value that is not a bool") s _ rfl).mpr ?_
  refine safe_bind _ _ s _ _ (safe_and _ _ _ _ (opKindM_step (O := O) hinv o .bool hko) hT) ?_
  rintro v s1 ⟨⟨-, hinv1, hf1⟩, rfl⟩
  refine safe_bind _ _ s1 _ (fun w s' => w = .bool true ∧ s' = s1) (by
    unfold Safe derefVal; rw [deepFuel_succ]; unfold derefVal.go
    exact ⟨rfl, rfl⟩) ?_
  rintro w s2 ⟨hw, hs2⟩
  rw [hw, hs2]
  have hu : UsesOnly blk.term.kind.useOps := by
    rw [hk]; exact usesOnly_operand o
  have hinv' : FrameInv tys bd s1 f (c0.run (bd.blockOps blk))
      ((i0.run (bd.initBlockOps blk)).run (blk.term.kind.edgeOps n)) := by
    rw [Body.blockOps, Body.initBlockOps, run_append, run_append,
      run_usesOnly _ _ hu, ← stmtsOps_all, ← stmtsInit_all, hk]
    simpa [TermKind.initOps, TermKind.edgeOps, Cells.run] using hinv1
  have hns : n ∈ blk.term.kind.normalSuccs := by rw [hk]; simp [TermKind.normalSuccs]
  refine safe_mono _ s1 _ _ (goto_at (O := O) env tys bd ca ia s1 f hfrag hb hr htys blk c0 i0 hblk
    hc0 hi0 n (List.mem_append_left _ hns) (fun blk' h' => by
      obtain ⟨b', hb', hc'⟩ := hbf.2.2.1 n hns
      rw [h'] at hb'; cases hb'; exact hc') hinv') ?_
  rintro _ s' ⟨⟨g, hg, hn, hgb, hgc⟩, hf⟩
  exact ⟨⟨g, hg, fun l a h => (hn l a h).imp id (Nat.le_trans hf1.1), hgb, hgc⟩,
    footP_trans hf1 hf⟩

/-- A step of a stack of frames of the fragment with no continuation (`stack_step`), not at
a `perform` not at a `Scope` and not at a `spawn`. -/
theorem stack_step0 (env : Env) (tys : Tys) (B : BodyId → Prop)
    (ann : BodyId → CellAnn × CellAnn) (hP : ProgFrag env tys B ann) (s : State)
    (hs : StackInv0 env tys B ann s) (hnf : NoFresh s) (hl : ¬ LastReturn env s)
    (hnp : ¬ AtPerform env s) (hns : ¬ AtSleep env tys ann s) (hnsc : ¬ AtScopeT env s)
    (hO : Others s) (_hT : TemplsOk env tys B ann s) (hwb : ¬ AtWaitB env s) (hnsp : ¬ AtTask env s)
    (hnt : ¬ AtTimeoutC env tys B ann s) (hntr : ¬ AtTimeoutRet env s)
    (hnor : ¬ AtOnAbRet env s) (hnsm : ¬ AtSimC env tys B ann s) (hncr : ¬ AtClauseRet env s)
    (hnrr : ¬ AtReResume env s) (hnas : ¬ AtAssert env s)
    (hsw : ∃ t : Weft.Sem.Task, s.tasks[s.cur]? = some t ∧ t.simWorker = 0) :
    Safe (step env) s fun _ s' => ((StackInv0 env tys B ann s' ∧ CalmP s s') ∧ OthersStep s s') ∧
      FlowPM env tys s s' := by
  have hnc := hnf.frames
  obtain ⟨f, ws, bd, hfr, hB, hb, hat, hch, hc, hd, hvw, hpm, hid, hfo, htk⟩ := hs
  obtain ⟨blk, c0, i0, hblk, hc0, hi0, hcl, hle, hinv0⟩ := hat.pos
  have hb' := hat.body
  rw [hb] at hb'; cases hb'
  by_cases hst : f.stmt = blk.stmts.size
  · have hbf := (frag_unique hP f.body bd hB hb).1.blocks f.block blk c0 i0 hblk hc0 hi0 hcl
    cases hkd : blk.term.kind with
    | Return =>
      rcases chain_cases hc with rfl | ⟨g, rest, hw, hc', ⟨rfl, hhe⟩ | ⟨i, c, o, rfl, hm⟩ |
          ⟨k, rfl, hcd, hhe, -⟩ | ⟨sid, rfl, -, hhe⟩ | ⟨tid, th, rfl, hto, -, -⟩ |
          ⟨si, so, rfl, -, hhe, hso, -⟩⟩ | ⟨W, ab, af, p, k, rest, rfl, -⟩
      rotate_right
      · exact absurd ⟨f, W, ab, af, p, k, rest, bd, blk, hfr, hb, hblk, hst, hkd⟩ hnor
      rotate_right
      · -- A `Return` through a `sim` mark (stage S): the task keeps its worker 0.
        subst hso
        exact (stack_return env tys B ann hP s f g rest bd [.sim si 0]
          (.inr (.inr (.inr (.inr (.inr ⟨si, rfl, hsw⟩))))) hfr hB hb hat ⟨hw, hc'⟩
          (fun p hp => hid p (hhe ▸ hp)) hd blk hblk hst hkd hnc hO)
      rotate_right
      · exact absurd ⟨f, tid, th, g, rest, bd, blk, hfr, hb, hblk, hst, hkd⟩ hntr
      · exact absurd ⟨f, bd, blk, hfr, hb, hblk, hst, hkd⟩ hl
      · exact (stack_return env tys B ann hP s f g rest bd [] (.inl rfl) hfr hB hb hat
          ⟨hw, hc'⟩ (fun p hp => hid p (hhe ▸ hp)) hd blk hblk hst hkd hnc hO)
      · obtain ⟨-, -, -, -, -, -, hog, hi, hlt, -⟩ := hm
        exact (stack_return env tys B ann hP s f g rest bd [.handle i c o]
          (.inr (.inl ⟨i, c, o, rfl⟩)) hfr hB hb hat ⟨hw, hc'⟩
          (fun p hp => Nat.lt_trans (hlt p (hog ▸ hp)) hi) hd blk hblk hst hkd hnc hO)
      · exact absurd ⟨f, k, g, rest, bd, blk, hfr, hb, hblk, hst, hkd⟩ hncr
      · exact (stack_return env tys B ann hP s f g rest bd [.scope sid]
          (.inr (.inr (.inr (.inl ⟨sid, rfl⟩)))) hfr hB hb hat ⟨hw, hc'⟩ (fun p hp => hid p (hhe ▸ hp))
          hd blk hblk hst hkd hnc hO)
    | Call callee args dest caps n u =>
      cases callee with
      | Fn fn ty =>
        exact (stack_call env tys B ann hP s f ws bd hfr hB hb hat hch hc hd hvw hpm hid
          hfo htk blk hblk hst fn ty args dest caps n u hkd hnc hO fun i0' hi0' hsc =>
            hns ⟨f, ws, bd, blk, fn, ty, args, dest, caps, n, u, i0', hfr, hb, hblk, hst, hkd, hi0', hsc⟩)
          (fun i0' hi0' htc =>
            hnt ⟨f, ws, bd, blk, fn, ty, args, dest, caps, n, u, i0', hfr, hb, hblk, hst, hkd, hi0', htc⟩)
          (fun i0' hi0' hsm =>
            hnsm ⟨f, ws, bd, blk, fn, ty, args, dest, caps, n, u, i0', hfr, hb, hblk, hst, hkd, hi0', hsm⟩)
          fun hav => hnsp (.inr (.inr (.inl ⟨f, ws, bd, blk, fn, ty, args, dest, caps, n, u, hfr, hb, hblk,
            hst, hkd, hav⟩)))
      | Value o =>
        match o, hkd with
        | .Copy ⟨x, px⟩, hkd =>
          have hpx : px = #[] := by
            rcases hbf.2.1 with h | h | h <;> rw [hkd] at h
            · cases h
            · cases n with
              | none => simp [callFrag] at h
              | some _ =>
                simp only [callFrag, Bool.and_eq_true, Array.isEmpty_iff] at h
                exact h.1.1.1.1.1
            · simp [termFrag] at h
          subst hpx
          exact (stack_call_value env tys B ann hP s f ws bd hfr hB hb hat hch hc hd hvw
            hid hfo htk blk hblk hst x args dest caps n u hkd hnc hO)
        | .Move _, hkd =>
          exfalso
          rcases hbf.2.1 with h | h | h <;> rw [hkd] at h <;> simp [callFrag, termFrag] at h
        | .Const _, hkd =>
          exfalso
          rcases hbf.2.1 with h | h | h <;> rw [hkd] at h <;> simp [callFrag, termFrag] at h
    | Handle h dest n u =>
      exact (stack_handle env tys B ann hP s f ws bd hfr hB hb hat hch hc hd hvw blk
        hblk hst h dest n u hkd hnc hO hid hfo htk)
    | Resume kont arg dest n u =>
      exact stack_resume_done env tys B ann hP s f ws bd hfr hB hb hat hnf blk hblk hst kont arg
        dest n u hkd hnrr _
    | Perform cap op args dest n u =>
      exact absurd ⟨f, ws, bd, blk, cap, op, args, dest, n, u, hfr, hb, hblk, hst, hkd⟩ hnp
    | Scope sc dest n u =>
      exact absurd ⟨f, ws, bd, blk, sc, dest, n, u, hfr, hb, hblk, hst, hkd⟩ hnsc
    | Spawn site sc task dest n =>
      exact absurd (.inl ⟨f, ws, bd, blk, site, sc, task, dest, n, hfr, hb, hblk, hst, hkd⟩) hnsp
    | Join task dest n u =>
      exact absurd (.inr (.inl ⟨f, ws, bd, blk, task, dest, n, u, hfr, hb, hblk, hst, hkd⟩)) hnsp
    | Assert o n u =>
      exact absurd ⟨f, ws, bd, blk, o, n, u, hfr, hb, hblk, hst, hkd⟩ hnas
    | Fork sites branches dest n u =>
      exact absurd (.inr (.inr (.inr ⟨f, ws, bd, blk, sites, branches, dest, n, u, hfr, hb, hblk, hst,
        hkd⟩))) hnsp
    | _ =>
      refine (stack_inner env tys B ann hP s f ws bd hfr hB hb hat hch hc hd hvw
        (entry_lite hP hB hb hblk hle fun _ _ _ _ _ _ _ _ _ _ hk' => by
          rw [hkd] at hk'; cases hk') hid hfo ?_ hnc hO hwb htk.1
        (region_or hP hfr hB hb hblk hinv0 hle htk fun _ _ _ _ _ _ he => by
          rw [hkd] at he; cases he))
      intro blk' hblk' _
      rw [hblk] at hblk'; cases hblk'
      rw [hkd]; rfl
  · refine (stack_inner env tys B ann hP s f ws bd hfr hB hb hat hch hc hd hvw
      (entry_lite hP hB hb hblk hle fun h => absurd h hst) hid hfo ?_ hnc hO hwb htk.1
      (region_or hP hfr hB hb hblk hinv0 hle htk fun h => absurd h hst))
    intro blk' hblk' he
    rw [hblk] at hblk'; cases hblk'
    exact absurd he hst

end Weft.Safety
