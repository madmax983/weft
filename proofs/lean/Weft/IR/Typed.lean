/-
The value typing of the IR (Track M, stage M4, part 1): `docs/ir.md` 2.3 and the
rules V8 and V9 of section 4.

A type with its type arguments is a closure `STy`: a `TyId` of the table and the
types of the parameters of the definition that holds it. So a field of a generic
struct gets its type with no new entry in the table (the Rust verifier gives
`Unknown` there). Two closures are equal if they unfold to the same shape
(`STy.eqF`).

The checks of a body:

* V8 (`placeTy`): each projection of each place fits the type: `Deref` of a
  reference, a `Box`, an `Rc` or an extern type that allows it; `Field` in range;
  `Variant` of an enum, then `Field` of the variant; `Index` with a `usize` local on
  an array, a slice, a `Vec` or an extern buffer; `Elems` of one of those; `Split` of
  a slice. (The rule that a `Switch` on the discriminant chose the variant is not in
  this part.)
* V9 (`operandOk`): `Copy` only of plain data, `Move` only of other data, except a
  whole temporary or upvar local; no `Move` through a reference.
* Value typing (`assignOk`): the destination of `Assign(p, Use o)` has the type of
  `o`, of `Ref q` a reference to the type of `q`, of a tuple or struct aggregate the
  type of the aggregate with a field of the type of each operand.

A place below the environment of a closure (`Env`, `Upvar`, `CopyEnv` locals) has a
type that this part does not compute (`PTy.env`); the checks skip it.
-/
import Weft.IR.Syntax

namespace Weft.IR

/-- A type of the table with the types of the parameters of its definition. -/
inductive STy where
  | mk (t : TyId) (env : List STy)
  deriving Repr, Inhabited

/-- The type of a place: a value, the payload of a variant, or a part below a
closure environment (not computed). -/
inductive PTy where
  | ty (t : STy)
  | variant (t : STy) (v : VariantIdx)
  /-- A part below a closure environment, or a slice type that the table does not
  hold: not computed. -/
  | env
  deriving Repr, Inhabited

section
variable (tys : Tys)

/-- Unfolds the parameters: the type that `s` stands for, and its form. -/
def STy.unfold : Nat → STy → Option (Ty × List STy)
  | 0, _ => none
  | n + 1, .mk t env =>
    match tys.tys[t]? with
    | some (.Param i) =>
      match env[i]? with
      | some s => STy.unfold n s
      | none => some (.Param i, [])
    | some ty => some (ty, env)
    | none => none

/-- The shapes of two types are the same (`fuel` bounds the depth). -/
def STy.eqF : Nat → STy → STy → Bool
  | 0, _, _ => false
  | n + 1, a, b =>
    match STy.unfold tys 64 a, STy.unfold tys 64 b with
    | some (ta, ea), some (tb, eb) =>
      let sub (x y : TyId) := STy.eqF n (.mk x ea) (.mk y eb)
      let subs (xs ys : Array TyId) :=
        xs.size == ys.size && (xs.toList.zip ys.toList).all fun (x, y) => sub x y
      match ta, tb with
      | .Unit, .Unit | .Bool, .Bool | .Never, .Never | .Scope, .Scope => true
      | .Int i, .Int j => i == j
      | .Param i, .Param j => i == j
      | .Tuple xs, .Tuple ys => subs xs ys
      | .Array x k, .Array y m => k == m && sub x y
      | .Slice x, .Slice y | .Ref x, .Ref y | .Iter x, .Iter y => sub x y
      | .Adt a xs, .Adt b ys => a == b && subs xs ys
      | .Cap e, .Cap f => e == f
      | .Cont x1 x2, .Cont y1 y2 => sub x1 y1 && sub x2 y2
      -- The row of a function type is not part of the value typing: a function
      -- value with a smaller row fits, and the effect rules check rows.
      | .Fn f, .Fn g => subs f.params g.params && sub f.ret g.ret
      | _, _ => false
    | _, _ => false

/-- A value of type `s` is not plain data (`TyTable::not_copy`). A function type
and a continuation type are not decided here (`none`). -/
def STy.notCopy : Nat → STy → Option Bool
  | 0, _ => none
  | n + 1, s =>
    match STy.unfold tys 64 s with
    | none => none
    | some (ty, env) =>
      let sub (x : TyId) := STy.notCopy n (.mk x env)
      match ty with
      | .Adt a args =>
        match tys.adts[a]? with
        | none => none
        | some d =>
          match d.props[5]? with
          | none => none
          | some row =>
            if row.always then some true
            else
              row.params.toList.foldl (fun acc j =>
                match acc, args[j]? with
                | some true, _ => some true
                | some false, some x => sub x
                | some false, none => some false
                | none, _ => none) (some false)
      | .Tuple ts =>
        ts.toList.foldl (fun acc x =>
          match acc with
          | some true => some true
          | some false => sub x
          | none => none) (some false)
      | .Array .. | .Slice _ | .Iter _ | .Param _ => some true
      | .Fn _ | .Cont .. => none
      | _ => some false

end

/-- The kind of a definition: its `lang` and the extern form. -/
def adtLang (tys : Tys) (a : AdtId) : Option Lang := (tys.adts[a]?).bind (·.lang)

def adtExtern (tys : Tys) (a : AdtId) : Option (Option Bool × Option ExternDeref) :=
  match (tys.adts[a]?).map (·.kind) with
  | some (AdtKind.Extern e d) => some (e, d)
  | _ => none

/-- The type of slice `[x]`, as a closure: the table may have no entry for it, so
the closure names an element and a marker. A slice closure is `.mk t env` with
`tys.tys[t] = Slice _`; when the table has `Slice x` it is used. -/
def sliceOf (tys : Tys) (x : TyId) (env : List STy) : Option STy :=
  match (List.range tys.tys.size).find? (fun i => tys.tys[i]? == some (.Slice x)) with
  | some i => some (.mk i env)
  | none => none

/-- The type after projection `pr` of a place of type `pt` (V8). -/
def project (tys : Tys) (bd : Body) (pt : PTy) (pr : Proj) : Option PTy :=
  match pt with
  | .env => some .env
  | .variant s v =>
    match pr, STy.unfold tys 64 s with
    | .Field f, some (.Adt a args, env) =>
      match (tys.adts[a]?).map (·.kind) with
      | some (AdtKind.Enum vs) =>
        let argEnv := args.toList.map fun x => STy.mk x env
        (vs[v]?.bind fun vd => vd.fields[f]?).map fun ft => .ty (.mk ft argEnv)
      | _ => none
    | _, _ => none
  | .ty s =>
    match STy.unfold tys 64 s with
    | none => none
    | some (ty, env) =>
      let arg0 (args : Array TyId) : Option PTy := args[0]?.map fun x => .ty (.mk x env)
      match pr, ty with
      | .Deref .Ref, .Ref x => some (.ty (.mk x env))
      | .Deref k, .Adt a args =>
        let ok := adtLang tys a != some .Ptr &&
          match k, adtLang tys a, adtExtern tys a with
          | .Box, some .Box, _ | .Rc, some .Rc, _ => true
          | .Box, _, some (_, some .Stable) | .Ref, _, some (_, some .Stable) => true
          | .Box, _, some (_, some .Unstable) => true
          | .Rc, _, some (_, some .Group) => true
          | _, _, _ => false
        if ok then arg0 args else none
      | .Field f, .Tuple ts => ts[f]?.map fun x => .ty (.mk x env)
      | .Field f, .Adt a args =>
        match (tys.adts[a]?).map (·.kind) with
        | some (AdtKind.Struct fs) =>
          let argEnv := args.toList.map fun x => STy.mk x env
          fs[f]?.map fun fd => .ty (.mk fd.ty argEnv)
        | _ => none
      | .Variant v, .Adt a _ =>
        match (tys.adts[a]?).map (·.kind) with
        | some (AdtKind.Enum vs) =>
          if v < vs.size then some (.variant s v) else none
        | _ => none
      | .Index l, ty =>
        let usize := match (bd.locals[l]?).map (·.ty) with
          | some t => tys.tys[t]? == some (.Int .Usize)
          | none => false
        if !usize then none else
        match ty with
        | .Array x _ | .Slice x => some (.ty (.mk x env))
        | .Adt a args =>
          if adtLang tys a == some .Vec || ((adtExtern tys a).bind (·.1)).isSome then arg0 args
          else none
        | _ => none
      | .Elems, .Array x _ | .Elems, .Slice x =>
        some ((sliceOf tys x env).map PTy.ty |>.getD .env)
      | .Elems, .Adt a args =>
        if adtLang tys a == some .Vec || ((adtExtern tys a).bind (·.1)).isSome then
          some ((args[0]?.bind fun x => sliceOf tys x env).map PTy.ty |>.getD .env)
        else none
      | .Split .., .Slice _ => some (.ty s)
      | _, _ => none

/-- The type of a local as a place. -/
def localPTy (bd : Body) (l : LocalId) : Option PTy :=
  match bd.locals[l]? with
  | some d =>
    match d.kind with
    | .Env | .Upvar _ | .CopyEnv _ => some .env
    | _ => some (.ty (.mk d.ty []))
  | none => none

/-- The type of a place, or `none` if a projection does not fit (V8). -/
def placeTy (tys : Tys) (bd : Body) (p : Place) : Option PTy :=
  p.proj.toList.foldl (fun acc pr => acc.bind fun pt => project tys bd pt pr) (localPTy bd p.local)

/-- The type of a constant: `some (some s)` a type, `some none` a type that is
not checked (a function item), `none` a constant with no type in the table. -/
def constTy (tys : Tys) : Const → Option STy
  | .Unit => (tys.tys.toList.findIdx? (· == .Unit)).map (STy.mk · [])
  | .Bool _ => (tys.tys.toList.findIdx? (· == .Bool)).map (STy.mk · [])
  | .Int _ i => (tys.tys.toList.findIdx? (· == .Int i)).map (STy.mk · [])
  | .Str _ =>
    (tys.tys.toList.findIdx? fun t => match t with
      | .Adt a _ => adtLang tys a == some .String
      | _ => false).map (STy.mk · [])
  | .Duration _ =>
    (tys.tys.toList.findIdx? fun t => match t with
      | .Adt a _ => adtLang tys a == some .Duration
      | _ => false).map (STy.mk · [])
  | .Fn .. => none

/-- V9 for one operand. -/
def operandOk (tys : Tys) (bd : Body) : Operand → Bool
  -- A constant has its type in the table; only a function item is not checked.
  | .Const (.Fn ..) => true
  | .Const c => (constTy tys c).isSome
  | .Copy p =>
    if p.proj.isEmpty then (bd.locals[p.local]?).all (·.props.copy)
    else
      match placeTy tys bd p with
      | some (.ty s) => STy.notCopy tys 64 s != some true
      | some _ => true
      -- A projection that does not fit its type (V8): the read has UB.
      | none => false
  | .Move p =>
    if p.proj.contains (.Deref .Ref) then false
    else
      let wholeOk := p.proj.isEmpty &&
        match (bd.locals[p.local]?).map (·.kind) with
        | some (LocalKind.Temp _) | some (LocalKind.Upvar _) => true
        | _ => false
      if wholeOk then true
      else if p.proj.isEmpty then (bd.locals[p.local]?).all (!·.props.copy)
      else
        match placeTy tys bd p with
        | some (.ty s) => STy.notCopy tys 64 s != some false
        | some _ => true
        | none => false

/-! ## Value typing -/


/-- One step of `derefVal` on a value of type `s`: the type below a reference, a box
or an `Rc`, or `none` if `s` is not one of them. -/
def STy.derefStep (tys : Tys) (s : STy) : Option STy :=
  match STy.unfold tys 64 s with
  | some (.Ref x, env) => some (.mk x env)
  | some (.Adt a args, env) =>
    match adtLang tys a, args[0]? with
    | some .Box, some x | some .Rc, some x => some (.mk x env)
    | _, _ => none
  | _ => none

/-- The type below the references, boxes and `Rc`s of type `s`: the type of the
value that `derefVal` gives. It is `none` if more than `fuel` layers are below `s`:
the check then does not know the type of the value. -/
def STy.derefTy (tys : Tys) : Nat → STy → Option STy
  | 0, s => if (STy.derefStep tys s).isSome then none else some s
  | n + 1, s =>
    match STy.derefStep tys s with
    | some t => STy.derefTy tys n t
    | none => some s

/-- The type of an operand, or `none` if it is not computed. -/
def operandTy (tys : Tys) (bd : Body) : Operand → Option STy
  | .Copy p | .Move p =>
    match placeTy tys bd p with
    | some (.ty s) => some s
    | _ => none
  | .Const c => constTy tys c

/-- The place has type `s`, or one of the two types is not computed. -/
def fitsTy (tys : Tys) (pt : Option PTy) (s : Option STy) : Bool :=
  match pt, s with
  | some (.ty a), some b => STy.eqF tys 32 a b
  | _, _ => true

/-- The value typing of `Assign(p, rv)`. -/
def assignOk (tys : Tys) (bd : Body) (p : Place) (rv : Rvalue) : Bool :=
  let dest := placeTy tys bd p
  match rv with
  | .Use o => fitsTy tys dest (operandTy tys bd o)
  | .Ref q =>
    match dest, placeTy tys bd q with
    | some (.ty d), some (.ty s) =>
      match STy.unfold tys 64 d with
      | some (.Ref x, env) => STy.eqF tys 32 (.mk x env) s
      | some _ => false
      | none => true
    -- A projection of the source that does not fit (V8): `evalPlace` has UB.
    | _, none => false
    | _, _ => true
  | .Aggregate .Tuple ops =>
    match dest with
    | some (.ty d) =>
      match STy.unfold tys 64 d with
      | some (.Tuple ts, env) =>
        ts.size == ops.size && (ts.toList.zip ops.toList).all fun (t, o) =>
          fitsTy tys (some (.ty (.mk t env))) (operandTy tys bd o)
      | some _ => false
      | none => true
    | _ => true
  | .Aggregate (.Struct t) ops =>
    let agg := STy.mk t []
    let destOk := fitsTy tys dest (some agg)
    destOk &&
      match STy.unfold tys 64 agg with
      | some (.Adt a args, env) =>
        match (tys.adts[a]?).map (·.kind) with
        | some (AdtKind.Struct fs) =>
          let argEnv := args.toList.map fun x => STy.mk x env
          -- Each field has an operand. A place field gets its value in place
          -- (`Uninit`, `docs/ir.md` 5.2): its operand is `()`.
          ops.size == fs.size && (fs.toList.zip ops.toList).all fun (fd, o) =>
            fd.place || fitsTy tys (some (.ty (.mk fd.ty argEnv))) (operandTy tys bd o)
        | _ => false
      -- A type that is not an ADT: `adtOf` has UB.
      | some _ => false
      | none => true
  | .Aggregate (.Variant t v) ops =>
    let agg := STy.mk t []
    fitsTy tys dest (some agg) &&
      match STy.unfold tys 64 agg with
      | some (.Adt a args, env) =>
        match (tys.adts[a]?).map (·.kind) with
        | some (AdtKind.Enum vs) =>
          match vs[v]? with
          | some vd =>
            let argEnv := args.toList.map fun x => STy.mk x env
            vd.fields.size == ops.size && (vd.fields.toList.zip ops.toList).all fun (ft, o) =>
              fitsTy tys (some (.ty (.mk ft argEnv))) (operandTy tys bd o)
          | none => false
        | _ => false
      | some _ => false
      | none => true
  | .Binary op _ a b =>
    -- An operand of type `!` is in code that does not run (it fits each type).
    let never (x : Option STy) : Option STy := match x with
      | some t => if (STy.unfold tys 64 t).map (·.1) == some .Never then none else some t
      | none => none
    -- The machine reads an operand through its references, boxes and `Rc`s
    -- (`derefVal`): the operator works on the types below them.
    let da := (operandTy tys bd a).map (STy.derefTy tys 16)
    let db := (operandTy tys bd b).map (STy.derefTy tys 16)
    -- Too many layers below an operand: its type is not known, so the operation
    -- is not typed.
    let deep (x : Option (Option STy)) : Bool := match x with
      | some none => true
      | _ => false
    let ta := never da.join
    let tb := never db.join
    let same := match ta, tb with
      | some x, some y => STy.eqF tys 32 x y
      | _, _ => true
    -- A comparison gives a bool: the table must hold the bool type.
    let isCmp := match op with
      | .Add | .Sub | .Mul | .Div | .Rem => false
      | _ => true
    -- An arithmetic operator gives a value of the type below the references.
    let res := if isCmp then constTy tys (.Bool true) else ta
    !deep da && !deep db && same && (!isCmp || (constTy tys (.Bool true)).isSome) &&
      fitsTy tys dest res
  | .Unary .Neg _ a =>
    -- The machine negates an integer only (`ub` on any other value).
    let isInt := match operandTy tys bd a with
      | some t => match (STy.unfold tys 64 t).map (·.1) with
        | some (Ty.Int _) | some Ty.Never => true
        | _ => false
      | none => true
    isInt && fitsTy tys dest (operandTy tys bd a)
  | .Unary .Not _ a =>
    -- The machine negates a bool only: the table must hold the bool type.
    let b := constTy tys (.Bool true)
    b.isSome && fitsTy tys dest b && fitsTy tys (operandTy tys bd a |>.map PTy.ty) b
  | _ => true


/-- The value typing of a call of a function item: each argument has the type of
its parameter, and the destination the result type, with the type arguments of
the call. A call of a function value is not checked here. -/
def callOk (tys : Tys) (prog : Program) (bd : Body) (callee : Callee) (args : Array Operand)
    (dest : Place) : Bool :=
  match callee with
  | .Fn f targs =>
    match prog.fns[f]? with
    | none => false
    | some d =>
      let env := targs.toList.map fun x => STy.mk x []
      -- The destination fits its projections (V8): the return stores there.
      (placeTy tys bd dest).isSome && d.params.size == args.size &&
        (d.params.toList.zip args.toList).all (fun (t, o) =>
          fitsTy tys (some (.ty (.mk t env))) (operandTy tys bd o)) &&
        fitsTy tys (placeTy tys bd dest) (some (.mk d.ret env))
  | .Value _ => true

/-- The value typing of a `perform`: each argument has the type of its parameter
and the destination the result type of the operation. -/
def performOk (tys : Tys) (bd : Body) (cap : CapOperand) (op : OpIdx) (args : Array Operand)
    (dest : Place) : Bool :=
  -- `some (some e)`: the effect; `some none`: not computed; `none`: the capability
  -- place does not fit (V8) or is not a capability.
  let eff : Option (Option EffectId) := match cap with
    | .Row e => some (some e)
    | .Local p =>
      match placeTy tys bd p with
      | some (.ty s) =>
        match STy.unfold tys 64 s with
        | some (.Cap e, _) => some (some e)
        | some _ => none
        | none => some none
      | some _ => some none
      | none => none
  (placeTy tys bd dest).isSome &&
  match eff with
  | none => false
  | some none => true
  | some (some e) =>
    match (tys.effects[e]?).bind (·.ops[op]?) with
    | none => false
    | some od =>
      od.params.size == args.size &&
        (od.params.toList.zip args.toList).all (fun (t, o) =>
          fitsTy tys (some (.ty (.mk t []))) (operandTy tys bd o)) &&
        fitsTy tys (placeTy tys bd dest) (some (.mk od.ret []))

/-- The places and operands of a statement, for V8 and V9. -/
def stmtOperands : StmtKind → List Operand
  | .Assign _ rv =>
    match rv with
    | .Use o | .Unary _ _ o => [o]
    | .Binary _ _ a b => [a, b]
    | .Aggregate _ os | .Concat os => os.toList
    | .Iter (.Range a b) => [a, b]
    | _ => []
  | .Bounds _ o => [o]
  | .Print os => os.toList
  | _ => []

def termOperands : TermKind → List Operand
  | .Switch on _ _ => [on]
  | .Call callee args _ _ _ _ =>
    (match callee with | .Value o => [o] | _ => []) ++ args.toList
  | .Perform _ _ args _ _ _ => args.toList
  | .Resume _ a _ _ _ => [a]
  | .Spawn _ s t _ _ => [s, t]
  | .Join t _ _ _ | .Detach t _ => [t]
  | .Fork _ bs _ _ _ => bs.toList
  | .Assert c _ _ => [c]
  | _ => []

/-- The first operand of `os` that breaks V9, as a message. -/
def operandsBroken (tys : Tys) (bd : Body) (i : Nat) (os : List Operand) : Option String :=
  os.findSome? fun o => if operandOk tys bd o then none else some s!"bb{i}: V9 operand {repr o}"

/-- The first typing rule that statement `st` of block `i` breaks. -/
def stmtBroken (tys : Tys) (bd : Body) (i : Nat) (st : Stmt) : Option String :=
  match operandsBroken tys bd i (stmtOperands st.kind) with
  | some r => some r
  | none =>
    match st.kind with
    | .Assign p rv =>
      if (placeTy tys bd p).isNone then some s!"bb{i}: V8 place {repr p}"
      else if !assignOk tys bd p rv then some s!"bb{i}: typing of {repr st.kind}"
      else none
    | _ => none

/-- The first typing rule that terminator kind `k` of block `i` breaks. -/
def termBroken (tys : Tys) (prog : Program) (bd : Body) (i : Nat) (k : TermKind) :
    Option String :=
  match operandsBroken tys bd i (termOperands k) with
  | some r => some r
  | none =>
    match k with
    | .Call callee args dest _ _ _ =>
      if !callOk tys prog bd callee args dest then some s!"bb{i}: typing of a call" else none
    | .Perform cap op args dest _ _ =>
      if !performOk tys bd cap op args dest then some s!"bb{i}: typing of a perform" else none
    | _ => none

/-- The first typing rule that block `blk` (number `i`) breaks. -/
def blockBroken (tys : Tys) (prog : Program) (bd : Body) (i : Nat) (blk : Block) :
    Option String :=
  match blk.stmts.toList.findSome? (stmtBroken tys bd i) with
  | some r => some r
  | none => termBroken tys prog bd i blk.term.kind

/-- The first typing rule that body `bd` breaks: V9 for an operand, V8 for an
assigned place, the value typing of an assignment, a call or a perform. -/
def typedBroken (tys : Tys) (prog : Program) (bd : Body) : Option String :=
  (List.range bd.blocks.size).findSome? fun i =>
    match bd.blocks[i]? with
    | some blk => blockBroken tys prog bd i blk
    | none => none

/-! ## The typing judgement

`BodyTyped` states the typing rules as a proposition. `typedBroken_iff` shows that
the check finds no broken rule exactly when the judgement holds. -/

/-- Statement `st` is typed: its operands satisfy V9; an assignment has a place
with a type (V8) and a value that fits the place. -/
def StmtTyped (tys : Tys) (bd : Body) (st : Stmt) : Prop :=
  (∀ o ∈ stmtOperands st.kind, operandOk tys bd o = true) ∧
  ∀ p rv, st.kind = .Assign p rv → (placeTy tys bd p).isSome ∧ assignOk tys bd p rv = true

/-- Terminator kind `k` is typed: its operands satisfy V9; a call and a perform
fit their callee or operation. -/
def TermTyped (tys : Tys) (prog : Program) (bd : Body) (k : TermKind) : Prop :=
  (∀ o ∈ termOperands k, operandOk tys bd o = true) ∧
  (∀ callee args dest a b c, k = .Call callee args dest a b c →
    callOk tys prog bd callee args dest = true) ∧
  (∀ cap op args dest a b, k = .Perform cap op args dest a b →
    performOk tys bd cap op args dest = true)

/-- Each statement and the terminator of each block of `bd` are typed. -/
def BodyTyped (tys : Tys) (prog : Program) (bd : Body) : Prop :=
  ∀ blk ∈ bd.blocks.toList,
    (∀ st ∈ blk.stmts.toList, StmtTyped tys bd st) ∧ TermTyped tys prog bd blk.term.kind

theorem operandsBroken_none (tys : Tys) (bd : Body) (i : Nat) (os : List Operand) :
    operandsBroken tys bd i os = none ↔ ∀ o ∈ os, operandOk tys bd o = true := by
  unfold operandsBroken
  rw [List.findSome?_eq_none_iff]
  refine forall_congr' fun o => imp_congr_right fun _ => ?_
  cases operandOk tys bd o <;> simp

theorem stmtBroken_none (tys : Tys) (bd : Body) (i : Nat) (st : Stmt) :
    stmtBroken tys bd i st = none ↔ StmtTyped tys bd st := by
  unfold stmtBroken StmtTyped
  rw [← operandsBroken_none tys bd i]
  cases h : operandsBroken tys bd i (stmtOperands st.kind) with
  | some r => simp
  | none =>
    simp only [true_and]
    cases hk : st.kind with
    | Assign p rv =>
      simp only [StmtKind.Assign.injEq]
      constructor
      · intro hb p' rv' ⟨hp, hr⟩
        subst hp; subst hr
        cases hpt : placeTy tys bd p <;> cases ha : assignOk tys bd p rv <;> simp_all
      · intro hall
        have := hall p rv ⟨rfl, rfl⟩
        cases hpt : placeTy tys bd p <;> simp_all
    | _ => simp

theorem termBroken_none (tys : Tys) (prog : Program) (bd : Body) (i : Nat) (k : TermKind) :
    termBroken tys prog bd i k = none ↔ TermTyped tys prog bd k := by
  unfold termBroken TermTyped
  rw [← operandsBroken_none tys bd i]
  cases h : operandsBroken tys bd i (termOperands k) with
  | some r => simp
  | none =>
    simp only [true_and]
    cases k with
    | Call callee args dest a b c =>
      cases hc : callOk tys prog bd callee args dest
      · simp_all
      · simp only [TermKind.Call.injEq, reduceCtorEq, false_imp_iff, implies_true, and_true,
          hc, Bool.not_true, Bool.false_eq_true, ite_false, true_iff]
        rintro _ _ _ _ _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact hc
    | Perform cap op args dest a b =>
      cases hc : performOk tys bd cap op args dest
      · simp_all
      · simp only [TermKind.Perform.injEq, reduceCtorEq, false_imp_iff, implies_true,
          true_and, hc, Bool.not_true, Bool.false_eq_true, ite_false, true_iff]
        rintro _ _ _ _ _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact hc
    | _ => simp

theorem blockBroken_none (tys : Tys) (prog : Program) (bd : Body) (i : Nat) (blk : Block) :
    blockBroken tys prog bd i blk = none ↔
      (∀ st ∈ blk.stmts.toList, StmtTyped tys bd st) ∧ TermTyped tys prog bd blk.term.kind := by
  unfold blockBroken
  have hs : blk.stmts.toList.findSome? (stmtBroken tys bd i) = none ↔
      ∀ st ∈ blk.stmts.toList, StmtTyped tys bd st := by
    rw [List.findSome?_eq_none_iff]
    exact forall_congr' fun st => imp_congr_right fun _ => stmtBroken_none tys bd i st
  rw [← hs, ← termBroken_none tys prog bd i]
  cases blk.stmts.toList.findSome? (stmtBroken tys bd i) <;> simp

/-- The check `typedBroken` finds no broken rule exactly when the body is typed. -/
theorem typedBroken_iff (tys : Tys) (prog : Program) (bd : Body) :
    typedBroken tys prog bd = none ↔ BodyTyped tys prog bd := by
  unfold typedBroken BodyTyped
  rw [List.findSome?_eq_none_iff]
  constructor
  · intro h blk hb
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
    have hi' : i < bd.blocks.size := by simpa using hi
    have := h i (List.mem_range.mpr hi')
    rw [Array.getElem?_eq_getElem hi'] at this
    simpa [blockBroken_none] using this
  · intro h i _
    cases hb : bd.blocks[i]? with
    | none => rfl
    | some blk =>
      simp only
      rw [blockBroken_none]
      exact h blk (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hb))

/-! ## Mutations -/

/-- A type of the table that differs from `t`: `Bool`, or the unit type if `t` is
`Bool`. -/
def otherTy (tys : Tys) (t : TyId) : Option TyId :=
  let find (x : Ty) := tys.tys.toList.findIdx? (· == x)
  if tys.tys[t]? == some .Bool then find .Unit else find .Bool

/-- Bodies that break the value typing: for each assignment of a whole local from
an operand or an aggregate whose type the check computes, the local gets another
type. `typedBroken` must reject each one. -/
def typedMutants (tys : Tys) (prog : Program) (bd : Body) : List (String × Body) := Id.run do
  let mut out : List (String × Body) := []
  for blk in bd.blocks do
    for st in blk.stmts do
      if let .Assign p rv := st.kind then
        if !p.proj.isEmpty then continue
        let known := match rv with
          | .Use o => (operandTy tys bd o).isSome
          | .Aggregate (.Struct _) _ | .Aggregate (.Variant ..) _ | .Aggregate .Tuple _ => true
          | .Binary _ _ a b | .Iter (.Range a b) =>
            (operandTy tys bd a).isSome && (operandTy tys bd b).isSome &&
              !(rv matches .Iter ..)
          | .Unary _ _ a => (operandTy tys bd a).isSome
          | .Ref q =>
            match placeTy tys bd q with
            | some (.ty _) => true
            | _ => false
          | _ => false
        if !known then continue
        let some d := bd.locals[p.local]? | continue
        match d.kind with
        | .Env | .Upvar _ | .CopyEnv _ => continue
        | _ => pure ()
        let some t' := otherTy tys d.ty | continue
        let bd' := { bd with locals := bd.locals.set! p.local { d with ty := t' } }
        -- Only a change that the unchanged body accepts tests the check.
        if (typedBroken tys prog bd).isNone then out := out ++ [(toString (repr st.kind), bd')]
  return out

end Weft.IR
