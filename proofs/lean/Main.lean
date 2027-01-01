/-
`weftir`: the command line tool of Track M.

  weftir read FILE...     read each JSON file of `weft ir --json`; check that the
                          reader keeps each field (a round trip) and that each body
                          keeps the rules of `Weft.IR.Wf` (V1 to V7, V10, V17)
  weftir mutate FILE...   change each program in small ways that break a rule, and
                          check that `Weft.IR.Wf` rejects each change
  weftir run FILE [--seed N] [--workers N] [--quantum N]
                          run `main` on the Lean machine (`Weft.Sem.Machine`); print
                          the lines that it prints, then one status line on
                          standard error: `status: ok`, `status: fault MSG`,
                          `status: ub MSG`, `status: unsupported WHAT` or
                          `status: fuel`. The options set the scheduler, as for
                          `weft run` (defaults: seed 0, 1 worker, quantum 1000
                          steps).
  weftir init FILE...     check `Weft.IR.Init` on each body of the fragment (no
                          partial move): each read finds a value
  weftir frag FILE...     count the bodies of the fragment of stage M5 (the scalar
                          fragment and the program fragment)
  weftir why FILE...      for each body out of the scalar fragment, the first
                          statement or terminator that the check refuses; print
                          how many bodies each reason has
  weftir refs FILE...     run the invalidation check of M6 part 1 on each body with
                          a reference local (`Weft.Safety.invalOk`)
  weftir factsof FILE...  read each output of `weft facts --frame` and check
                          `Weft.Facts.FactsOf` on each component: print each missing
                          requirement, and how many facts the check needs (their loss
                          is found)
  weftir spec FILE...     read each output of `weft facts --model`, run the Lean
                          Datalog evaluator (`Weft.Spec.Datalog`) with the rules of
                          `Weft.Spec.Gen` on the facts of each body, and compare
                          each derived relation with the model of the spec runner
-/
import Weft

open Weft.IR

def readOne (path : String) : IO Bool := do
  let text ← IO.FS.readFile path
  match Json.roundTrip text with
  | .ok d =>
    let p := d.program
    let broken := (List.range p.bodies.size).filterMap fun b =>
      match p.bodies[b]? with
      | some bd => (bodyBroken p bd).map (fun r => s!"body b{b}: {r}")
      | none => none
    match broken with
    | [] =>
      IO.println s!"{path}: ok, {p.bodies.size} bodies, {Json.blockCount p} blocks, wf"
      return true
    | r :: _ =>
      IO.eprintln s!"{path}: error: a broken rule: {r}"
      return false
  | .error e =>
    IO.eprintln s!"{path}: error: {e}"
    return false

def mutateOne (path : String) : IO (Nat × Bool) := do
  let text ← IO.FS.readFile path
  match Json.parseDoc text with
  | .ok d =>
    let (applied, missed) := Mutate.run d.program
    if missed.isEmpty then return (applied, true)
    IO.eprintln s!"{path}: error: the check accepts the mutations {missed}"
    return (applied, false)
  | .error e =>
    IO.eprintln s!"{path}: error: {e}"
    return (0, false)

/-- Compares the Lean model with the spec runner on each body of a file. Returns
the number of bodies and the number that differ. -/
def specOne (path : String) : IO (Nat × Nat) := do
  let text ← IO.FS.readFile path
  match Weft.Spec.readBlocks text with
  | .error e =>
    IO.eprintln s!"{path}: error: {e}"
    return (0, 1)
  | .ok blocks =>
    let mut bad := 0
    for b in blocks do
      match Weft.Spec.compareBody Weft.Spec.Gen.spec b with
      | .ok [] => pure ()
      | .ok diffs =>
        bad := bad + 1
        IO.eprintln s!"{path}: `{b.name}`: the models differ"
        for d in diffs do IO.eprintln s!"  {d}"
      | .error e =>
        bad := bad + 1
        IO.eprintln s!"{path}: error: {e}"
    return (blocks.size, bad)

/-- The typing rules of each body of a file (`Weft.IR.Typed`). Returns the number
of bodies and the number that break a rule. -/
def typedOne (path : String) : IO (Nat × Nat × Nat) := do
  let text ← IO.FS.readFile path
  match Json.parseDoc text with
  | .error e =>
    IO.eprintln s!"{path}: error: {e}"
    return (0, 1, 0)
  | .ok d =>
    let mut bad := 0
    let mut muts := 0
    for b in [0:d.program.bodies.size] do
      let some bd := d.program.bodies[b]? | continue
      if let some r := typedBroken d.tys d.program bd then
        bad := bad + 1
        IO.eprintln s!"{path}: body b{b}: {r}"
      -- Each mutant must break a rule: else the check misses a wrong type.
      for (what, m) in typedMutants d.tys d.program bd do
        muts := muts + 1
        if (typedBroken d.tys d.program m).isNone then
          bad := bad + 1
          IO.eprintln s!"{path}: body b{b}: a mutant with a wrong local type passes: {what}"
    return (d.program.bodies.size, bad, muts)

/-- A body of the fragment of the init analysis: no move and no `Drop` of a part of
a local (a partial move). -/
def initFragment (bd : Body) : Bool :=
  let partOp : Operand → Bool := fun | .Move p => !p.proj.isEmpty | _ => false
  let ops : StmtKind → List Operand := fun
    | .Assign _ rv => match rv with
      | .Use o | .Unary _ _ o => [o]
      | .Binary _ _ a b | .Iter (.Range a b) => [a, b]
      | .Aggregate _ os | .Concat os => os.toList
      | _ => []
    | .Print os => os.toList
    | .Bounds _ o => [o]
    | _ => []
  bd.blocks.all fun blk =>
    blk.stmts.all (fun st => !(ops st.kind).any partOp &&
      match st.kind with | .Drop p => p.proj.isEmpty | _ => true) &&
    !(match blk.term.kind with
      | .Call _ args .. | .Perform _ _ args .. | .Fork _ args .. => args.any partOp
      | .Switch o .. | .Assert o .. | .Resume _ o .. | .Join o .. | .Detach o _ => partOp o
      | _ => false)

/-- The init check (`Weft.IR.Init`) of each body of the fragment of a file. Returns the
bodies, the bodies of the fragment, and the bodies that fail. -/
def initOne (path : String) : IO (Nat × Nat × Nat) := do
  let text ← IO.FS.readFile path
  match Json.parseDoc text with
  | .error e => IO.eprintln s!"{path}: error: {e}"; return (0, 0, 1)
  | .ok d =>
    let mut frag := 0
    let mut bad := 0
    for b in [0:d.program.bodies.size] do
      let some bd := d.program.bodies[b]? | continue
      if !initFragment bd then continue
      frag := frag + 1
      if !initOk bd then
        bad := bad + 1
        IO.eprintln s!"{path}: body b{b}: a read of a local with no value"
    return (d.program.bodies.size, frag, bad)

/-- Remove from `bs` each body that `Weft.Safety.bodyProgB` refuses for the set `bs`, until
no body goes. -/
def shrinkSet (env : Weft.Sem.Env) (bs0 : List Nat) : List Nat := Id.run do
  let mut bs := bs0
  for _ in [0:env.prog.bodies.size + 1] do
    let next := bs.filter (Weft.Safety.bodyProgB env env.tys bs)
    if next.length == bs.length then break
    bs := next
  return bs

/-- A large set of bodies that `Weft.Safety.progFragB` accepts. Start with the bodies of
the scalar fragment, then remove each body with a call that the check refuses, until no
body goes. The check of a body reads the set: `allAbortB` asks each body of the set to
abort, and `innerOkB` asks the same of the whole set. Thus a smaller set can accept a body
that a larger set refuses. So, for some rounds, start again from the bodies of the scalar
fragment that the last set accepts, and keep the largest set that the check accepts. -/
def progSet (env : Weft.Sem.Env) : List Nat := Id.run do
  let n := env.prog.bodies.size
  let all := (List.range n).filter fun b => match env.prog.bodies[b]? with
    | some bd => Weft.Safety.bodyFrag env.tys bd && Weft.Safety.noRegionB env b
    | none => false
  let mut bs := shrinkSet env all
  let mut best := bs
  for _ in [0:8] do
    let cs := shrinkSet env (all.filter (Weft.Safety.bodyProgB env env.tys bs))
    if cs.length > best.length && Weft.Safety.progFragB env env.tys cs then best := cs
    if cs == bs then break
    bs := cs
  return best

/-- The bodies of one file in the fragment of stage M5. Returns the bodies, the
bodies that `Weft.Safety.bodyFrag` accepts (where `step_at` holds), the bodies of
the program fragment (`Weft.Safety.progFragB`, where `stack_step` holds), and the
bodies of the program fragment with a call. -/
def fragOne (path : String) : IO (Nat × Nat × Nat × Nat) := do
  let text ← IO.FS.readFile path
  match Json.parseDoc text with
  | .error e => IO.eprintln s!"{path}: error: {e}"; return (0, 0, 0, 0)
  | .ok d =>
    let env0 : Weft.Sem.Env := { prog := d.program, tys := d.tys }
    let tys := Weft.Safety.withPars env0 d.tys
    let n := (d.program.bodies.toList.filter (Weft.Safety.bodyFrag tys)).length
    let env : Weft.Sem.Env := { prog := d.program, tys := tys }
    let bs := progSet env
    if !Weft.Safety.progFragB env tys bs then
      IO.eprintln s!"{path}: error: the check refuses the set of bodies it computed"
      return (d.program.bodies.size, n, 0, 0)
    let hasCall (bd : Weft.IR.Body) : Bool :=
      bd.blocks.any fun blk => (blk.term.kind matches .Call ..)
    let calls := bs.filter fun b => (d.program.bodies[b]?.map hasCall).getD false
    if (← IO.getEnv "WEFTIR_SET").isSome then IO.eprintln s!"{path}: progset {bs}"
    return (d.program.bodies.size, n, bs.length, calls.length)

/-- The name of the first projection of a place, or `local`. -/
def projName (p : Place) : String :=
  match (p.proj[0]? : Option Proj) with
  | none => "local"
  | some (.Deref _) => "deref"
  | some (.Field _) => "field"
  | some (.Variant _) => "variant"
  | some (.Index _) => "index"
  | some .Elems => "elems"
  | some (.Split _ _) => "split"

/-- The names of all projections of a place, joined by dots, or `local`. -/
def projChain (p : Place) : String :=
  if p.proj.isEmpty then "local" else
  ".".intercalate (p.proj.toList.map fun
    | .Deref _ => "deref" | .Field _ => "field" | .Variant _ => "variant"
    | .Index _ => "index" | .Elems => "elems" | .Split _ _ => "split")

def operandName : Operand → String
  | .Copy p => s!"copy {projName p}"
  | .Move p => s!"move {projName p}"
  | .Const _ => "const"

def rvalueName : Rvalue → String
  | .Use o => s!"use ({operandName o})"
  | .Ref p => s!"ref {projChain p}"
  | .Binary .. => "binary"
  | .Unary .. => "unary"
  | .Aggregate k _ => match k with
    | .Tuple => "tuple" | .Array => "array" | .Vec => "vec" | .Struct _ => "struct"
    | .Variant .. => "variant" | .Closure _ => "closure"
  | .Len _ => "len"
  | .Discriminant _ => "discriminant"
  | .ClosureIs .. => "closure-is"
  | .Concat _ => "concat"
  | .Iter _ => "iter"

def stmtName : StmtKind → String
  | .Assign p rv => if p.proj.isEmpty then s!"assign {rvalueName rv}" else s!"assign to {projName p}"
  | .Live _ => "live" | .Dead _ => "dead" | .Drop _ => "drop" | .Consume _ => "consume"
  | .Uninit _ => "uninit" | .Bounds .. => "bounds" | .Mention _ => "mention"
  | .Print _ => "print" | .UnwindValue .. => "unwind-value" | .UnwindKont _ => "unwind-kont"

def termName : TermKind → String
  | .Goto _ => "goto" | .Switch .. => "switch" | .Return => "return"
  | .UnwindExit => "unwind-exit" | .Unreachable => "unreachable"
  | .Call (.Fn _ _) _ _ _ none _ => "call fn with no next"
  | .Call (.Fn _ _) .. => "call fn (arg or dest)"
  | .Call (.Value _) .. => "call value"
  | .Perform .. => "perform" | .Resume .. => "resume" | .Handle .. => "handle"
  | .Scope .. => "scope" | .ScopeWait .. => "scope-wait" | .Spawn .. => "spawn"
  | .Join .. => "join" | .Detach .. => "detach" | .Fork .. => "fork"
  | _ => "other term"

/-- The outer form of the type of local `l`. -/
def tyName (tys : Tys) (bd : Body) (l : LocalId) : String :=
  match bd.locals[l]? with
  | none => "?"
  | some d => match tys.tys[d.ty]? with
    | none => "?"
    | some t => match t with
      | .Unit => "unit" | .Bool => "bool" | .Never => "never" | .Int _ => "int"
      | .Tuple _ => "tuple" | .Array .. => "array" | .Slice _ => "slice" | .Ref _ => "ref"
      | .Adt a _ => match tys.adts[a]? with
        | some ad => match ad.lang with
          | some lg => s!"{repr lg}"
          | none => if ad.linear then "linear adt" else "adt"
        | none => "adt?"
      | .Fn _ => "fn" | .Param _ => "param" | .Scope => "scope" | .Cap _ => "cap"
      | .Cont .. => "cont" | .Iter _ => "iter"

/-- The name of a type id. -/
def tyIdName (tys : Tys) (t : TyId) : String :=
  match tys.tys[t]? with
  | none => "?"
  | some t => match t with
    | .Unit => "unit" | .Bool => "bool" | .Never => "never" | .Int _ => "int"
    | .Tuple _ => "tuple" | .Array .. => "array" | .Slice _ => "slice" | .Ref _ => "ref"
    | .Adt a _ => match tys.adts[a]? with
      | some ad => match ad.lang with
        | some lg => s!"{repr lg}"
        | none => if ad.linear then "linear adt" else "adt"
      | none => "adt?"
    | .Fn _ => "fn" | .Param _ => "param" | .Scope => "scope" | .Cap _ => "cap"
    | .Cont .. => "cont" | .Iter _ => "iter"

/-- Why a local of an ADT type has no shape (`vtyOf`): a place field, a linear enum, or
the type of the first field with no shape. -/
def adtWhy (tys : Tys) (bd : Body) (l : LocalId) : String :=
  match bd.locals[l]? with
  | none => ""
  | some d =>
    match Weft.Safety.vtyOf tys 16 (.mk d.ty []) with
    | some k => s!" (not flat: {(repr k).pretty}, own {(Weft.Safety.ownOf tys bd l).isSome})"
    | none =>
    match tys.tys[d.ty]? with
    | some (.Adt a args) => match tys.adts[a]? with
      | some ad => match ad.kind with
        | .Struct fs =>
          if fs.any (·.place) then " (place field)" else
          match fs.toList.find? (fun fd =>
              (Weft.Safety.vtyOf tys 16 (.mk fd.ty (args.toList.map fun x => .mk x []))).isNone) with
          | some fd => s!" (struct field {tyIdName tys fd.ty})"
          | none => if args.isEmpty then " (struct ?)" else " (generic struct)"
        | .Enum vs =>
          if ad.linear then " (linear enum)" else
          match (vs.toList.flatMap fun v => v.fields.toList).find? (fun t =>
              (Weft.Safety.vtyOf tys 16 (.mk t (args.toList.map fun x => .mk x []))).isNone) with
          | some t => s!" (enum field {tyIdName tys t})"
          | none => if args.isEmpty then " (enum ?)" else " (generic enum)"
        | _ => " (extern)"
      | none => ""
    | _ => ""

/-- Why `Weft.Safety.bodyFrag` refuses a body: each statement and terminator that it
refuses, in order. -/
def whyBody (tys : Tys) (bd : Body) : List String := Id.run do
  let ca : CellAnn := cellFix bd
  let ia : CellAnn := initFix bd
  if !cellsOkB bd ca then return ["cell analysis"]
  if !initOkB bd ia then return ["init analysis"]
  let mut out : Array String := #[]
  for b in List.range bd.blocks.size do
    match bd.blocks[b]?, ca[b]?, ia[b]? with
    | some blk, some (some (c0 : Cells)), some (some (i0 : Cells)) =>
      if blk.cleanup then continue
      for k in List.finRange blk.stmts.size do
        let st := blk.stmts[k].kind
        if !Weft.Safety.stmtFrag tys bd (c0.run (Weft.Safety.stmtsOps bd blk k))
              (i0.run (Weft.Safety.stmtsInit blk k)) st &&
            !Weft.Safety.ixFrag tys bd (Weft.Safety.guardsAt blk k)
              (c0.run (Weft.Safety.stmtsOps bd blk k)) (i0.run (Weft.Safety.stmtsInit blk k)) st then
          let i := i0.run (Weft.Safety.stmtsInit blk k)
          let extra := match st with
            | .Assign p (.Binary op _ x y) =>
              let kx := Weft.Safety.opKindM tys bd i x
              let ky := Weft.Safety.opKindM tys bd (i.run x.initOps) y
              s!" {repr op}: {operandName x} {(repr kx).pretty} {operandName y} {(repr ky).pretty} into {tyName tys bd p.local}"
            | .Assign p (.Aggregate (.Struct _) _) => s!" into {tyName tys bd p.local}"
            | .Assign _ (.Concat ops) =>
              match ops.toList.find? (fun o => !Weft.Safety.showOk tys bd i o) with
              | some o =>
                let base := match o with
                  | .Copy q | .Move q => s!" (base of type {tyName tys bd q.local}, {(repr (Weft.Safety.opKind tys bd i o)).pretty})"
                  | _ => ""
                s!": {operandName o}{base}"
              | none => ""
            | .Assign p (.Aggregate (.Closure c) ops) =>
              if !Weft.Safety.fnOf tys bd p.local then " (dest not fn)"
              else if ops.size != Weft.Safety.envSize tys c then " (env size)"
              else Id.run do
                for j in List.range ops.size do
                  match ops[j]? with
                  | some (.Copy ⟨x, px⟩) =>
                    if !px.isEmpty then return s!" (copy {j}: field)"
                    if !i.has x then return s!" (copy {j}: no value)"
                    if !Weft.Safety.capL bd c x then return s!" (copy {j}: not kept)"
                    if Weft.Safety.upvarL bd x then return s!" (copy {j}: upvar {(repr (Weft.Safety.envField tys c j)).pretty})"
                    if !(match Weft.Safety.envField tys c j with
                      | some (.val k) => Weft.Safety.kindOf tys bd x == some k
                      | some (.ref k) => Weft.Safety.refKindOf tys bd x == some k
                      | some (.vref e) => Weft.Safety.vrefOf tys bd x == some e
                      | _ => false) then
                      return s!" (copy {j}: kind {(repr (Weft.Safety.envField tys c j)).pretty} of {tyName tys bd x})"
                  | some (.Move ⟨r, _⟩) =>
                    if Weft.Safety.upvarL bd r then return s!" (move {j}: upvar)"
                    if !(match Weft.Safety.envField tys c j with
                      | some (.vref _) | some (.vec _) => true
                      | _ => false) then
                      return s!" (move {j}: kind {(repr (Weft.Safety.envField tys c j)).pretty} of {tyName tys bd r})"
                  | _ => return s!" (op {j}: const)"
                return " (other)"
            | .Assign p (.Use o) =>
              s!" {(repr (Weft.Safety.opKindM tys bd i o)).pretty} into {tyName tys bd p.local} {(repr (Weft.Safety.kindOf tys bd p.local)).pretty} cell {c0.run (Weft.Safety.stmtsOps bd blk k) |>.has p.local}"
            | .Print ops => match ops.toList.find? (fun o => !Weft.Safety.showOkV tys bd i o) with
              | some o => s!" {operandName o}" ++ (match o with
                | .Copy q | .Move q => s!" of type {tyName tys bd q.local}"
                | _ => "")
              | none => ""
            | .Assign p (.Ref q) =>
              s!" {(repr q.proj).pretty} dst {tyName tys bd p.local} rk {(repr (Weft.Safety.refKindOf tys bd p.local)).pretty} vr {(repr (Weft.Safety.vrefOf tys bd p.local)).pretty} src {tyName tys bd q.local} k {(repr (Weft.Safety.kindOf tys bd q.local)).pretty} has {i.has q.local} tgt {((Weft.Safety.targets tys bd).getD p.local []).contains q.local}"
            | .Assign _ (.Iter (.Range _ _)) => " range"
            | .Assign p (.Iter (.Elems q)) =>
              let x := (Weft.Safety.elemsPlace q).local
              s!" itr {(repr (Weft.Safety.itrOf tys bd p.local)).pretty} heavy {(repr (Weft.Safety.heavyPlace tys bd i (Weft.Safety.elemsPlace q))).pretty} vref {(repr (Weft.Safety.vrefOf tys bd x)).pretty} refk {(repr (Weft.Safety.refKindOf tys bd x)).pretty} base {tyName tys bd x}"
            | .Bounds p o =>
              s!" {(repr p.proj).pretty} of {tyName tys bd p.local} vec {(repr (Weft.Safety.vecOf tys bd p.local)).pretty} vref {(repr (Weft.Safety.vrefOf tys bd p.local)).pretty} has {i.has p.local} idx {(repr (Weft.Safety.opKindM tys bd i o)).pretty}"
            | _ => ""
          let up := match st with
            | .Assign p _ | .Consume p => p.proj.isEmpty && Weft.Safety.upvarL bd p.local
            | .Live l => Weft.Safety.upvarL bd l
            | _ => false
          out := out.push (if up then s!"stmt {stmtName st}: write of an upvar local"
            else s!"stmt {stmtName st}{extra}")
      let i1 := i0.run (Weft.Safety.stmtsInit blk blk.stmts.size)
      let t := blk.term.kind
      if !((t matches .Return) || Weft.Safety.callFrag tys bd i1 t ||
          Weft.Safety.termFrag tys bd i1 t) then
        out := out.push <| match t with
          | .Call (.Fn _ _) args dest _ (some _) _ =>
            if !dest.proj.isEmpty then s!"term call fn: dest {projName dest}"
            else if (Weft.Safety.kindOf tys bd dest.local).isNone &&
                (Weft.Safety.vecOf tys bd dest.local).isNone &&
                (Weft.Safety.linOf tys bd dest.local).isNone then
              s!"term call fn: dest of type {tyName tys bd dest.local}{adtWhy tys bd dest.local}"
            else match args.toList.find? (fun o => (Weft.Safety.opKindM tys bd i1 o).isNone &&
                !Weft.Safety.refCopyOk tys bd i1 o &&
                !Weft.Safety.vrefArgOk tys bd o && !Weft.Safety.vecArgOk tys bd o &&
                !Weft.Safety.fnArgOk tys bd o && !Weft.Safety.linArgOk tys bd o) with
              | some o =>
                let base := match o with
                  | .Copy p | .Move p =>
                    if (Weft.Safety.kindOf tys bd p.local).isNone then
                      s!" (base of type {tyName tys bd p.local})"
                    else if !i1.has p.local then " (base with no value)" else ""
                  | _ => ""
                s!"term call fn: arg {operandName o}{base}"
              | none => "term call fn"
          | .Switch on _ _ => s!"term switch on {operandName on}"
          | .Call (.Value o) args dest _ n _ =>
            match o with
            | .Copy ⟨x, px⟩ =>
              if n.isNone then "term call value: no return"
              else if !px.isEmpty then "term call value: callee field"
              else if !Weft.Safety.fnOf tys bd x then s!"term call value: callee of type {tyName tys bd x}"
              else if !i1.has x then "term call value: callee with no value"
              else if !dest.proj.isEmpty then "term call value: dest field"
              else if (Weft.Safety.kindOf tys bd dest.local).isNone &&
                  (Weft.Safety.vecOf tys bd dest.local).isNone then
                s!"term call value: dest of type {tyName tys bd dest.local}{adtWhy tys bd dest.local}"
              else match args.toList.find? (fun o => (Weft.Safety.opKindM tys bd i1 o).isNone &&
                  !Weft.Safety.refCopyOk tys bd i1 o && !Weft.Safety.vrefArgOk tys bd o &&
                  !Weft.Safety.vecArgOk tys bd o && !Weft.Safety.fnArgOk tys bd o &&
                  !Weft.Safety.linArgOk tys bd o) with
                | some o =>
                  let base := match o with
                    | .Copy p | .Move p => s!" (base of type {tyName tys bd p.local})"
                    | _ => ""
                  s!"term call value: arg {operandName o}{base}"
                | none => "term call value"
            | _ => s!"term call value: callee {operandName o}"
          | .Scope _ dest _ _ | .Handle _ dest _ _ =>
            if !dest.proj.isEmpty then s!"term {termName t}: dest field"
            else s!"term {termName t}: dest of type {tyName tys bd dest.local}{adtWhy tys bd dest.local}"
          | .Perform cap _ args dest _ _ =>
              if (match cap with | .Local p => !p.proj.isEmpty | .Row _ => false) then
                "term perform: capability field"
              else if !dest.proj.isEmpty then s!"term perform: dest {projName dest}"
              else if (Weft.Safety.kindOf tys bd dest.local).isNone then
                s!"term perform: dest of type {tyName tys bd dest.local}"
              else match args.toList.find? (fun o =>
                  (Weft.Safety.opKindM tys bd i1 o).isNone) with
                | some o =>
                  let base := match o with
                    | .Copy q | .Move q => s!" (base of type {tyName tys bd q.local})"
                    | _ => ""
                  s!"term perform: arg {operandName o}{base}"
                | none => "term perform"
          | .IterNext ⟨x, px⟩ ⟨d, pd⟩ n m =>
            s!"term iter-next: itr {repr (Weft.Safety.itrOf tys bd x)} rk {repr (Weft.Safety.refKindOf tys bd d)} k {repr (Weft.Safety.kindOf tys bd d)} eref {Weft.Safety.erefL bd d} kept {Weft.Safety.keptL bd d} up {Weft.Safety.upvarL bd x}/{Weft.Safety.upvarL bd d} env {Weft.Safety.isEnvL bd d} tg {((Weft.Safety.targets tys bd).getD x []).all fun y => ((Weft.Safety.targets tys bd).getD d []).contains y} px {px.isEmpty} pd {pd.isEmpty} has {i1.has x} nm {n != m}"
          | _ => s!"term {termName t}"
      if !(t.normalSuccs.all fun k => match bd.blocks[k]? with
          | some b' => !b'.cleanup
          | none => false) then
        out := out.push "edge to a cleanup block"
    | _, _, _ => pure ()
  return out.toList

/-- The reasons of `whyBody` for each body of a file that is not in the scalar
fragment. -/
def whyOne (path : String) : IO (List (List String)) := do
  let text ← IO.FS.readFile path
  match Json.parseDoc text with
  | .error _ => return []
  | .ok d =>
    let tys := Weft.Safety.withPars { prog := d.program, tys := d.tys } d.tys
    return d.program.bodies.toList.filterMap fun bd =>
      if Weft.Safety.bodyFrag tys bd then none else some (whyBody tys bd)

/-- A program handler takes the `Fail` of a timeout. -/
def failHandled (env : Weft.Sem.Env) : Bool :=
  match Weft.Safety.failEff env with
  | some e => env.prog.handlers.toList.any (fun hd => hd.effect == e)
  | none => false

/-- Why `timeoutB` refuses a call of `with_timeout` (U5d). -/
def tmoWhy (env : Weft.Sem.Env) (tys : Tys) (bs : List Nat) (bd : Body) (i : Weft.IR.Cells)
    (args : Array Operand) (dest : Place) : String := Id.run do
  match args.toList with
  | [dv, .Move ⟨x, px⟩] =>
    if !px.isEmpty || !dest.proj.isEmpty then return "with_timeout: shape"
    let i' := i.run dv.initOps
    if !(i'.has x && Weft.Safety.fnOf tys bd x) then return "with_timeout: body local"
    if (Weft.Safety.fnProt tys bd i' x).contains x || !Weft.Safety.freeOf (Weft.Safety.targets tys bd) i' x ||
        Weft.Safety.upvarL bd x then return "with_timeout: body local protected"
    if !((Weft.Safety.fnSrcs tys bd).getD x []).all (Weft.Safety.tmoSrcB env tys bs bd dest.local) then
      return s!"with_timeout: closure body out{if failHandled env then ", Fail has a handler" else ""}"
    match bs.find? (fun b => !Weft.Safety.abortB env tys b) with
    | some b => match env.prog.bodies[b]? with
      | some cb =>
        let bad := (List.range cb.locals.size).find? fun l =>
          !(Weft.Safety.unwL tys cb l || Weft.Safety.linAbB env tys cb l || Weft.Safety.tskOf tys cb l)
        let w := if !Weft.Safety.lightBodyB cb then
            (if (List.range cb.locals.size).any (fun l => Weft.Safety.upvarL cb l) then "light: upvar"
            else match cb.blocks.toList.find? (fun blk => !Weft.Safety.lightBlockB cb blk) with
              | some blk =>
                if blk.cleanup then
                  (if !blk.stmts.all (fun st => Weft.Safety.lightStmt st.kind) then
                    s!"light: cleanup stmt {(blk.stmts.toList.find? (fun st => !Weft.Safety.lightStmt st.kind)).map (fun st => (repr st.kind).pretty.take 40)}"
                  else s!"light: cleanup term {(repr blk.term.kind).pretty.take 30}")
                else "light: pad not cleanup"
              | none => "light")
          else if let some l := bad then (match Weft.Safety.ownOf tys cb l with
            | some (.lin a ks) =>
              if !decide (Weft.Safety.VTy.strct a ks).flat then "unwL: linear with fields not flat"
              else match Weft.Safety.onAbFnOf env a with
                | none => "unwL: linear with no on abort"
                | some ob => match env.prog.bodies[ob]? with
                  | none => "unwL: on abort body"
                  | some ocb =>
                    if !Weft.Safety.entryOkB env ob ocb then "unwL: on abort entry"
                    else if let some blk := ocb.blocks.toList.find?
                        (fun blk => !Weft.Safety.onAbTB env ocb blk.term.kind) then
                      s!"unwL: on abort not leaf (term {termName blk.term.kind})"
                    else if Weft.Safety.envSizeB env.tys ocb != 0 then "unwL: on abort env"
                    else "unwL: on abort param or ret"
            | some _ => "unwL: owning shape"
            | none => "unwL: other")
          else "other"
        let fh := if failHandled env then ", Fail has a handler" else ""
        return s!"with_timeout: a body can not abort ({w}){fh}"
      | none => return "with_timeout: a body can not abort"
    | none => pure ()
    if !Weft.Safety.innerOkB env tys bs then return "with_timeout: a Fail handler above a scope or a timeout"
    if !Weft.Safety.tmOkB env tys bs then return "with_timeout: a Fail clause can not take the timeout"
    return "with_timeout: other"
  | _ => return "with_timeout: shape"

/-- The first reason why the check of the program fragment refuses body `b` of the set
`bs` (a body of the scalar fragment). -/
def pwhyBody (env : Weft.Sem.Env) (tys : Tys) (bs : List Nat) (b : Nat) : String := Id.run do
  let some bd := env.prog.bodies[b]? | return "no body"
  if !Weft.Safety.noRegionB env b then return "region body"
  if !Weft.Safety.cloB env tys bd then return "closure"
  if !Weft.Safety.vecEntryB env tys bd then return "vec entry"
  if !Weft.Safety.kontRuleB tys bd then return "kont rule"
  if !Weft.Safety.fragB tys bd (Weft.Safety.cellA bd) (Weft.Safety.initA bd) then return "not frag"
  for k in List.range bd.blocks.size do
    match bd.blocks[k]?, (Weft.Safety.cellA bd)[k]?, (Weft.Safety.initA bd)[k]? with
    | some blk, some (some _), some (some i0) =>
      let i := i0.run (Weft.Safety.stmtsInit blk blk.stmts.size)
      if Weft.Safety.callB env tys bs bd i (k == bd.entry) blk.term.kind then continue
      match blk.term.kind with
      | .Call (.Fn fn _) .. => match env.prog.fns[fn]? with
        | some d => match d.body with
          | some cb => return if bs.contains cb then "call fn: args or result" else "call fn: callee out"
          | none =>
            if d.intrinsic == some .WithTimeout then
              match blk.term.kind with
              | .Call _ args dest .. => return tmoWhy env tys bs bd i args dest
              | _ => return s!"call native {d.name}"
            return s!"call native {d.name}"
        | none => return "call: no fn"
      | .Call .. => return "call value"
      | .Handle h dest _ _ => match env.prog.handlers[h]? with
        | some hd =>
          if !dest.proj.isEmpty then return "handle: dest field"
          if !bs.contains hd.handled then
            match env.prog.bodies[hd.handled]? with
            | some cb => return s!"handle: handled body out ({(whyBody tys cb).headD "in scalar"})"
            | none => return "handle: handled body out"
          if !Weft.Safety.clausesB env tys hd bd i then return "handle: clauses"
          match env.prog.bodies[hd.handled]? with
          | some cb => match cb.caps.toList with
            | [(_, capL)] =>
              if !Weft.Safety.handledB env tys hd cb capL then return "handle: handled"
              if !Weft.Safety.retB tys cb bd dest.local then return "handle: ret"
              if !Weft.Safety.upSiteB tys bd cb i then return "handle: upvar site"
              if !Weft.Safety.resumesB env tys hd cb then return "handle: resumes"
              return "handle: clause rets"
            | cs => return s!"handle: {cs.length} caps"
          | none => return "handle: no body"
        | none => return "handle: no handler"
      | .Perform cap op args ⟨l, _⟩ _ _ =>
        match Weft.Safety.capEff tys bd i cap, Weft.Safety.kindOf tys bd l,
          Weft.Safety.opsKindM tys bd (i.run (Weft.Safety.capOps cap)) args.toList with
        | some e, some vk, some ks =>
          let some d := env.tys.effects[e]? | return "perform: no effect"
          let some od := d.ops[op]? | return "perform: no op"
          if od.multi then
            let S := Weft.Safety.flatSet env tys (Weft.Safety.anno env)
            for hd in env.prog.handlers.toList do
              if hd.clauses.toList.any (fun p => p.1 == op && Weft.Safety.multiClauseB env e op p.2) then
                if !S.contains hd.handled then return "perform multi: handled body not flat"
                if !hd.clauses.toList.all (fun p => Weft.Safety.noUpB env p.2) then
                  return "perform multi: clause with upvar"
            for b in List.range env.prog.bodies.size do
              if Weft.Safety.multiClauseB env e op b && !Weft.Safety.resumeAllB env tys b vk then
                return "perform multi: resume kind"
            return "perform multi: other"
          if Weft.Sem.isStd env e then
            if d.name != "Fail" then
              if env.prog.handlers.toList.any (·.effect == e) then
                return s!"perform: std effect {d.name}.{od.name} handled"
              if !Weft.Safety.rootKindB d op vk then
                return s!"perform: std effect {d.name}.{od.name}"
              return "perform: root other"
            if !Weft.Safety.adtsInL tys ks then return "perform Fail: arg text"
            match bs.find? (fun b => !Weft.Safety.abortB env tys b) with
            | some b' => match env.prog.bodies[b']? with
              | some bd' =>
                if !Weft.Safety.lightBodyB bd' then return "perform Fail: a body not light"
                return "perform Fail: a body with a linear owning local"
              | none => return "perform Fail: no body"
            | none =>
              if !Weft.Safety.innerOkB env tys bs then
                return "perform Fail: a Fail handler above a scope or a timeout"
              if !env.prog.handlers.toList.any (·.effect == e) then return "perform Fail: other"
          for hd in env.prog.handlers.toList do
            if hd.effect != e then continue
            for p in hd.clauses.toList do
              if p.1 != op then continue
              if !bs.contains p.2 then return "perform: clause body out"
              let some cbb := env.prog.bodies[p.2]? | return "perform: no clause body"
              let some (kl, _) := cbb.kont | return "perform: clause with no kont"
              if !Weft.Safety.clauseOkB env tys p.2 cbb kl then return "perform: clause not ClauseOk"
              if (Weft.Safety.parsOf cbb).map (Weft.Safety.kindOf tys cbb) != ks.map some then
                return "perform: clause params"
              if !Weft.Safety.resumeRB env tys cbb (Weft.Safety.initA cbb) vk &&
                  !Weft.Safety.retAbortB env tys bs (Weft.Safety.initA cbb) cbb then
                if Weft.Safety.retTB env cbb then return "perform: clause returns, a body not abortable"
                let t := match cbb.blocks[cbb.entry]? with
                  | some eb => termName eb.term.kind
                  | none => "none"
                return s!"perform: clause entry ends with {t}"
          return "perform: other"
        | _, _, _ => return "perform: shapes"
      | .Scope sc dest _ _ => match env.prog.scopes[sc]? with
        | some sd =>
          if !dest.proj.isEmpty then return "scope: dest field"
          if !bs.contains sd.body then
            match env.prog.bodies[sd.body]? with
            | some cb => return s!"scope: body out ({(whyBody tys cb).headD "in scalar"})"
            | none => return "scope: body out"
          match env.prog.bodies[sd.body]? with
          | some cb => match cb.params.toList with
            | [scL] =>
              if !Weft.Safety.scopeBodyB env tys sd cb scL then
                if !cb.caps.isEmpty then return "scope body: caps"
                if !cb.kont.isNone then return "scope body: kont"
                for l in List.range cb.locals.size do
                  if !(l == scL || Weft.Safety.plainKind (cb.locals[l]?.map (·.kind)) ||
                      Weft.Safety.upvarL cb l) then
                    return s!"scope body: local kind {reprStr (cb.locals[l]?.map (·.kind))}"
                  if cb.foreign l && !Weft.Safety.upvarL cb l then return "scope body: foreign local"
                if Weft.Safety.envSizeB tys cb != 0 then return "scope body: env"
                if !Weft.Safety.noRegionB env sd.body then return "scope body: region"
                return "scope: body not ScopeBodyOk"
              if !Weft.Safety.upSiteB tys bd cb i then return "scope: upvar site"
              return "scope: ret"
            | _ => return "scope: params"
          | none => return "scope: no body"
        | none => return "scope: no decl"
      | .Spawn _ (.Copy ⟨_, py⟩) (.Move ⟨x, px⟩) _ _ =>
        if !py.isEmpty || !px.isEmpty then return "spawn: proj"
        if Weft.Safety.upvarL bd x then return "spawn: upvar fn"
        if !Weft.Safety.freeOf (Weft.Safety.targets tys bd) i x then return "spawn: not free"
        for src in Weft.Safety.srcsOf tys bd x do
          match src with
          | .item _ => return "spawn: item src"
          | .clo c => match env.prog.closures[c]? with
            | some d => match env.prog.bodies[d.body]? with
              | some cb =>
                if !bs.contains d.body then
                  return s!"spawn: closure body out ({(whyBody tys cb).headD "in scalar"})"
                if !Weft.Safety.entryOkB env d.body cb then return "spawn: entry"
                if !(Weft.Safety.parsOf cb).isEmpty then return "spawn: params"
                if Weft.Safety.vecEnv tys c then return "spawn: vec env"
                if Weft.Safety.envSize tys c != 0 then return "spawn: env (captures)"
                if !Weft.Safety.retAllB env tys bs cb then return "spawn: ret"
              | none => return "spawn: no body"
            | none => return "spawn: no closure"
        return "spawn: other"
      | t => return s!"term {termName t}"
    | _, _, _ => continue
  return "other"

/-- The reasons of `pwhyBody` for the bodies of the scalar fragment of one file that are
not in the program fragment (the set of `progSet`), each at the round of the first search
that drops it. -/
def pwhyOne (path : String) : IO (List String) := do
  let text ← IO.FS.readFile path
  match Json.parseDoc text with
  | .error _ => return []
  | .ok d =>
    let env0 : Weft.Sem.Env := { prog := d.program, tys := d.tys }
    let tys := Weft.Safety.withPars env0 d.tys
    let env : Weft.Sem.Env := { prog := d.program, tys := tys }
    let n := env.prog.bodies.size
    let mut out : List String := []
    let mut bs := (List.range n).filter fun b => match env.prog.bodies[b]? with
      | some bd => Weft.Safety.bodyFrag env.tys bd
      | none => false
    let fin := progSet env
    let mut round := 0
    for _ in [0:n + 2] do
      let next := bs.filter fun b =>
        Weft.Safety.noRegionB env b && Weft.Safety.bodyProgB env env.tys bs b
      for b in bs do
        if !next.contains b && !fin.contains b then
          out := ((if round == 0 then "" else "(later) ") ++ pwhyBody env tys bs b) :: out
      round := round + 1
      if next.length == bs.length then break
      bs := next
    return out

/-- A survey only: the callee of the first call that keeps a body out (`callee out`). -/
def calleeOut (env : Weft.Sem.Env) (tys : Tys) (bs : List Nat) (b : Nat) : Option Nat := Id.run do
  let some bd := env.prog.bodies[b]? | return none
  for k in List.range bd.blocks.size do
    match bd.blocks[k]?, (Weft.Safety.cellA bd)[k]?, (Weft.Safety.initA bd)[k]? with
    | some blk, some (some _), some (some i0) =>
      let i := i0.run (Weft.Safety.stmtsInit blk blk.stmts.size)
      if Weft.Safety.callB env tys bs bd i (k == bd.entry) blk.term.kind then continue
      match blk.term.kind with
      | .Call (.Fn fn _) .. => match env.prog.fns[fn]? with
        | some d => match d.body with
          | some cb => return if bs.contains cb then none else some cb
          | none => return none
        | none => return none
      | .Handle h _ _ _ => match env.prog.handlers[h]? with
        | some hd => return if bs.contains hd.handled then none else some hd.handled
        | none => return none
      | .Scope sc _ _ _ => match env.prog.scopes[sc]? with
        | some sd => return if bs.contains sd.body then none else some sd.body
        | none => return none
      | .Spawn _ _ (.Move ⟨x, _⟩) _ _ =>
        for src in Weft.Safety.srcsOf tys bd x do
          match src with
          | .clo c => match env.prog.closures[c]? with
            | some d => if !bs.contains d.body then return some d.body
            | none => pure ()
          | _ => pure ()
        return none
      | _ => return none
    | _, _, _ => pure ()
  return none

/-- A survey only: for each body out of the program fragment, the reason at the end of
its chain of `callee out` callees. -/
def rwhyOne (path : String) : IO (List String) := do
  let text ← IO.FS.readFile path
  match Json.parseDoc text with
  | .error _ => return []
  | .ok d =>
    let env0 : Weft.Sem.Env := { prog := d.program, tys := d.tys }
    let tys := Weft.Safety.withPars env0 d.tys
    let env : Weft.Sem.Env := { prog := d.program, tys := tys }
    let n := env.prog.bodies.size
    let scalar := (List.range n).filter fun b => match env.prog.bodies[b]? with
      | some bd => Weft.Safety.bodyFrag env.tys bd
      | none => false
    let fin := progSet env
    let rootOf : Nat → String := fun b0 => Id.run do
      let mut b := b0
      for _ in [0:n + 1] do
        if !scalar.contains b then
          return match env.prog.bodies[b]? with
            | some bd => "scalar: " ++ ((whyBody env.tys bd).head?.getD "?")
            | none => "no body"
        match calleeOut env tys fin b with
        | some cb => b := cb
        | none => return "prog: " ++ pwhyBody env tys fin b
      return "loop"
    let tag := (← IO.getEnv "WEFTIR_RWHYF").isSome
    let mut out : List String := []
    for b in List.range n do
      if !fin.contains b then
        out := ((if tag then s!"{path} b{b}: " else "") ++ rootOf b) :: out
    return out

/-- A trial check of the cleanup blocks of a body (step D part 1, a measure only): the
first reason a cleanup block is refused, or none. -/
def cleanupWhy (tys : Tys) (bd : Body) : Option String := Id.run do
  for k in List.range bd.blocks.size do
    match bd.blocks[k]?, (Weft.Safety.cellA bd)[k]?, (Weft.Safety.initA bd)[k]? with
    | some blk, some (some c0), some (some i0) =>
      if !blk.cleanup then continue
      for j in List.range blk.stmts.size do
        let some st := blk.stmts[j]? | continue
        let c := c0.run (Weft.Safety.stmtsOps bd blk j)
        let i := i0.run (Weft.Safety.stmtsInit blk j)
        match st.kind with
        | .UnwindValue pl _ =>
          if !pl.proj.isEmpty then return some "unwind value: field"
          if (Weft.Safety.kindOf tys bd pl.local).isNone then
            return some s!"unwind value: type {tyName tys bd pl.local}"
          if !i.has pl.local then return some "unwind value: no value"
        | .UnwindKont _ => return some "unwind kont"
        | k => if !Weft.Safety.stmtFrag tys bd c i k then return some s!"stmt {stmtName k}"
      match blk.term.kind with
      | .Goto _ | .UnwindExit => continue
      | t => return some s!"term {termName t}"
    | some blk, _, _ => if blk.cleanup then continue else continue
    | _, _, _ => continue
  return none

/-- A histogram of the strings, largest first. -/
def histogram (xs : List String) : Array (Nat × String) :=
  let keys := xs.eraseDups.map fun k => (xs.count k, k)
  keys.toArray.qsort fun a b => a.1 > b.1 || (a.1 == b.1 && a.2 < b.2)

/-- The invalidation check of M6 part 1 (`Weft.Safety.invalOk`) on each body of a
file with the init analysis (`Weft.IR.Init`). Returns the bodies with a reference
local that gets a value, and the refusals (body, block, what). -/
def refsOne (path : String) : IO (Nat × List String) := do
  let text ← IO.FS.readFile path
  match Json.parseDoc text with
  | .error _ => return (0, [])
  | .ok d =>
    let mut withRefs := 0
    let mut bad : Array String := #[]
    for bi in List.range d.program.bodies.size do
      let some bd := d.program.bodies[bi]? | continue
      if (Weft.Safety.refEdges d.tys bd).isEmpty then continue
      withRefs := withRefs + 1
      let tg := Weft.Safety.targets d.tys bd
      let ia : CellAnn := initFix bd
      for b in List.range bd.blocks.size do
        match bd.blocks[b]?, ia[b]? with
        | some blk, some (some (i0 : Cells)) =>
          if blk.cleanup then continue
          let mut i := i0
          for st in blk.stmts.toList do
            if !Weft.Safety.invalOk tg (fun r => (Weft.Safety.vrefOf d.tys bd r).isSome) i st.kind then
              bad := bad.push s!"{path}: body b{bi} block {b}: {stmtName st.kind}"
            i := i.run st.kind.initOps
          if !Weft.Safety.invalTermOk tg i blk.term.kind then
            bad := bad.push s!"{path}: body b{bi} block {b}: term {termName blk.term.kind}"
        | _, _ => pure ()
    return (withRefs, bad.toList)

/-- The relations that the templates of `Weft.Facts.FactsOf` ask for. -/
def coveredRels : List String :=
  ["uses", "reads_at", "moved_at", "scope_end", "unwound_at", "cfg_edge"]

/-- `FactsOf` on each component of one output of `weft facts --frame`. Returns the
components, the requirements, the missing ones, the facts of the covered relations,
and the facts among them whose loss the check finds (the only fact that meets a
requirement). -/
def factsOfOne (path : String) : IO (Nat × Nat × Nat × Nat × Nat) := do
  let text ← IO.FS.readFile path
  let (first, rest) := match text.splitOn "\n" with
    | l :: ls => (l, "\n".intercalate ls)
    | [] => ("", "")
  let d ← match Json.parseDoc first with
    | .ok d => pure d
    | .error e => IO.eprintln s!"{path}: error: {e}"; return (0, 0, 1, 0, 0)
  let blocks ← match Weft.Spec.readBlocks rest with
    | .ok b => pure b
    | .error e => IO.eprintln s!"{path}: error: {e}"; return (0, 0, 1, 0, 0)
  let mut reqs := 0
  let mut miss := 0
  let mut covered := 0
  let mut found := 0
  for blk in blocks do
    let (fr, facts) := Weft.Facts.readFrame blk.facts
    let set : Std.HashSet Weft.Facts.Fact := Std.HashSet.ofList facts
    let req := Weft.Facts.required d.tys d.program fr
    reqs := reqs + req.length
    let ms := Weft.Facts.missing d.tys d.program fr set.contains
    miss := miss + ms.length
    for r in ms.take 3 do
      IO.eprintln s!"{path}: `{blk.name}`: no fact of {repr r}"
    -- The facts whose loss `drop_found` shows the check finds.
    let mut only : Std.HashSet Weft.Facts.Fact := {}
    for r in req do
      match r.filter set.contains with
      | [f] => only := only.insert f
      | _ => pure ()
    for f in facts do
      if coveredRels.contains f.1 then
        covered := covered + 1
        if only.contains f then found := found + 1
  return (blocks.size, reqs, miss, covered, found)

def main (args : List String) : IO UInt32 := do
  match args with
  | "read" :: files@(_ :: _) =>
    let mut bad := 0
    for f in files do
      unless (← readOne f) do bad := bad + 1
    if bad == 0 then return 0
    IO.eprintln s!"{bad} of {files.length} files failed"
    return 1
  | "mutate" :: files@(_ :: _) =>
    let mut bad := 0
    let mut applied := 0
    for f in files do
      let (n, ok) ← mutateOne f
      applied := applied + n
      unless ok do bad := bad + 1
    IO.println s!"mutations: {applied} applied on {files.length} files, {bad} files with a missed mutation"
    return (if bad == 0 && applied > 0 then 0 else 1)
  | "run" :: file :: opts =>
    let rec parse : List String → Option (Nat × Nat × Nat) → Option (Nat × Nat × Nat)
      | [], acc => acc
      | "--seed" :: n :: rest, some (_, w, q) => parse rest (n.toNat?.map (·, w, q))
      | "--workers" :: n :: rest, some (s, _, q) => parse rest (n.toNat?.map (s, ·, q))
      | "--quantum" :: n :: rest, some (s, w, _) => parse rest (n.toNat?.map (s, w, ·))
      | _, _ => none
    let some (seed, workers, quantum) := parse opts (some (0, 1, 1000))
      | IO.eprintln "weftir run: bad options"; return 2
    let text ← IO.FS.readFile file
    match Json.parseDoc text with
    | .error e => IO.eprintln s!"{file}: error: {e}"; return 2
    | .ok d =>
      let env : Weft.Sem.Env := {
        prog := d.program, tys := d.tys, noRuntime := d.no_runtime
        externs := d.user_externs
        seed := seed.toUInt64, workers := workers, quantum := quantum }
      let o := Weft.Sem.runMain env
      for l in o.out do IO.println l
      match o.stop with
      | none => IO.eprintln "status: ok"; return 0
      | some (.fault m) => IO.eprintln s!"status: fault {m}"; return 1
      | some (.ub m) => IO.eprintln s!"status: ub {m}"; return 3
      | some (.unsupported m) => IO.eprintln s!"status: unsupported {m}"; return 4
      | some .fuel => IO.eprintln "status: fuel"; return 5
  | "typed" :: files@(_ :: _) =>
    let mut bodies := 0
    let mut bad := 0
    let mut muts := 0
    for f in files do
      let (n, b, m) ← typedOne f
      bodies := bodies + n
      bad := bad + b
      muts := muts + m
    IO.println s!"typed: {files.length} files, {bodies} bodies, {bad} that break a typing rule or keep a mutant; {muts} mutants"
    return if bad == 0 then 0 else 1
  | "spec" :: files@(_ :: _) =>
    let mut bodies := 0
    let mut bad := 0
    for f in files do
      let (n, b) ← specOne f
      bodies := bodies + n
      bad := bad + b
    IO.println s!"spec: {files.length} files, {bodies} bodies, {bad} with a different model"
    return if bad == 0 then 0 else 1
  | "init" :: files@(_ :: _) =>
    let mut bodies := 0
    let mut frag := 0
    let mut bad := 0
    for f in files do
      let (n, fr, b) ← initOne f
      bodies := bodies + n
      frag := frag + fr
      bad := bad + b
    IO.println s!"init: {files.length} files, {bodies} bodies, {frag} in the fragment, {bad} with a read of a local with no value"
    return if bad == 0 then 0 else 1
  | "frag" :: files@(_ :: _) =>
    let mut bodies := 0
    let mut frag := 0
    let mut prog := 0
    let mut calls := 0
    for f in files do
      let (n, k, p, c) ← fragOne f
      prog := prog + p
      calls := calls + c
      bodies := bodies + n
      frag := frag + k
    IO.println s!"frag: {files.length} files, {bodies} bodies, {frag} in the scalar fragment, {prog} in the program fragment ({calls} with a call)"
    return 0
  | "refs" :: files@(_ :: _) =>
    let mut n := 0
    let mut bad : Array String := #[]
    for f in files do
      let (k, b) ← refsOne f
      n := n + k
      bad := bad ++ b.toArray
    for b in bad do IO.eprintln b
    IO.println s!"refs: {files.length} files, {n} bodies with a reference local, {bad.size} refusals of the invalidation check"
    return if bad.isEmpty then 0 else 1
  | "why" :: files@(_ :: _) =>
    let mut all : List (List String) := []
    for f in files do
      all := all ++ (← whyOne f)
    IO.println s!"why: {all.length} bodies out of the scalar fragment; the first refused item:"
    for (n, k) in histogram (all.filterMap List.head?) do
      IO.println s!"  {n}  {k}"
    let only := all.filterMap fun rs => match rs.eraseDups with
      | [r] => some r
      | _ => none
    IO.println s!"why: {only.length} bodies with one reason only:"
    for (n, k) in histogram only do
      IO.println s!"  {n}  {k}"
    return 0
  | "whyall" :: files@(_ :: _) =>
    let mut all : List (List String) := []
    for f in files do
      all := all ++ (← whyOne f)
    let sets := all.map fun rs => " | ".intercalate ((rs.map fun r => (r.take 60).toString).eraseDups)
    for (n, k) in histogram sets do
      IO.println s!"  {n}  {k}"
    return 0
  | "cwhy" :: files@(_ :: _) =>
    let mut all : List String := []
    let mut n := 0
    for f in files do
      let text ← IO.FS.readFile f
      match Json.parseDoc text with
      | .error _ => pure ()
      | .ok d =>
        let env0 : Weft.Sem.Env := { prog := d.program, tys := d.tys }
        let tys := Weft.Safety.withPars env0 d.tys
        let env : Weft.Sem.Env := { prog := d.program, tys := tys }
        for b in progSet env do
          let some bd := d.program.bodies[b]? | continue
          n := n + 1
          let hasOwn := (List.range bd.locals.size).any fun l => (Weft.Safety.ownOf tys bd l).isSome
          let hasVec := (List.range bd.locals.size).any fun l => (Weft.Safety.vecOf tys bd l).isSome
          let hasFn := (List.range bd.locals.size).any fun l => Weft.Safety.fnOf tys bd l
          let r := (cleanupWhy tys bd).getD "ok"
          all := all ++ [r ++ (if Weft.Safety.lightBodyB bd then " light" else " notlight") ++
            (if hasOwn then " own" else "") ++ (if hasVec then " vec" else "") ++ (if hasFn then " fn" else "")]
    IO.println s!"cwhy: {n} bodies of the program fragment; their cleanup blocks:"
    for (k, r) in histogram all do
      IO.println s!"  {k}  {r}"
    return 0
  | "upv" :: files@(_ :: _) =>
    -- The bodies with an upvar local: in the scalar fragment or the first reason, and
    -- the kinds of the upvar locals.
    let mut all : List String := []
    for f in files do
      let text ← IO.FS.readFile f
      match Json.parseDoc text with
      | .error _ => pure ()
      | .ok d =>
        let tys := Weft.Safety.withPars { prog := d.program, tys := d.tys } d.tys
        let env : Weft.Sem.Env := { prog := d.program, tys := tys }
        let ps := progSet env
        for b in List.range d.program.bodies.size do
          let some bd := d.program.bodies[b]? | continue
          let ups := (List.range bd.locals.size).filter fun l => Weft.Safety.upvarL bd l
          if ups.isEmpty then continue
          let ks := ups.map fun l => (match Weft.Safety.kindOf tys bd l with | some k => reprStr k | none => tyName tys bd l) ++
            (if (Weft.Safety.refKindOf tys bd l).isSome then " ref" else "")
          let user := if d.program.scopes.any (·.body == b) then "scope"
            else if d.program.handlers.any (·.handled == b) then "handled"
            else "other"
          let st := if ps.contains b then s!"program {user}"
            else if Weft.Safety.bodyFrag tys bd then s!"scalar {user}: {pwhyBody env tys ps b}"
            else ((whyBody tys bd).head?.getD "?")
          all := all ++ [s!"{st} | {ks.eraseDups}"]
    IO.println s!"upv: {all.length} bodies with an upvar local"
    for (n, k) in histogram all do
      IO.println s!"  {n}  {k}"
    return 0
  | "capm" :: files@(_ :: _) =>
    -- The capture modes of the closure operands that copy an upvar local.
    let mut all : List String := []
    for f in files do
      let text ← IO.FS.readFile f
      match Json.parseDoc text with
      | .error _ => pure ()
      | .ok d =>
        let tys := Weft.Safety.withPars { prog := d.program, tys := d.tys } d.tys
        for bd in d.program.bodies.toList do
          for blk in bd.blocks.toList do
            for st in blk.stmts.toList do
              match st.kind with
              | .Assign _ (.Aggregate (.Closure c) ops) =>
                let some cd := d.program.closures[c]? | continue
                for (cap, o) in cd.captures.toList.zip ops.toList do
                  match o with
                  | .Copy ⟨x, px⟩ =>
                    if Weft.Safety.upvarL bd x then
                      all := all ++ [s!"{reprStr cap.mode} proj {px.size} {tyName tys bd x}"]
                  | .Move ⟨x, _⟩ =>
                    if Weft.Safety.upvarL bd x then
                      all := all ++ [s!"move {reprStr cap.mode} {tyName tys bd x}"]
                  | _ => pure ()
              | _ => pure ()
    IO.println s!"capm: {all.length} closure operands of an upvar local"
    for (n, k) in histogram all do
      IO.println s!"  {n}  {k}"
    return 0
  | "rwhy" :: files@(_ :: _) =>
    let mut all : List String := []
    for f in files do
      all := all ++ (← rwhyOne f)
    IO.println s!"rwhy: {all.length} bodies out of the program fragment; the reason at the end of the callee chain:"
    for (n, k) in histogram all do
      IO.println s!"  {n}  {k}"
    return 0
  | "pwhy" :: files@(_ :: _) =>
    let mut all : List String := []
    for f in files do
      all := all ++ (← pwhyOne f)
    IO.println s!"pwhy: {all.length} bodies of the scalar fragment out of the program fragment; the first reason:"
    for (n, k) in histogram all do
      IO.println s!"  {n}  {k}"
    return 0
  | "factsof" :: files@(_ :: _) =>
    let mut comps := 0
    let mut reqs := 0
    let mut miss := 0
    let mut covered := 0
    let mut found := 0
    let mut noDrop := 0
    for f in files do
      let (c, r, m, cv, fd) ← factsOfOne f
      comps := comps + c
      reqs := reqs + r
      miss := miss + m
      covered := covered + cv
      found := found + fd
      if r > 0 && fd == 0 then
        noDrop := noDrop + 1
        IO.eprintln s!"{f}: the check finds the loss of no fact"
    IO.println s!"factsof: {files.length} files, {comps} components, {reqs} requirements, {miss} missing; the check finds the loss of {found} of {covered} facts of the covered relations; {noDrop} files with requirements where it finds no loss"
    return if miss == 0 && noDrop == 0 then 0 else 1
  | _ =>
    IO.eprintln "usage: weftir read FILE... | weftir mutate FILE... | weftir run FILE [--seed N] [--workers N] [--quantum N] | weftir spec FILE... | weftir typed FILE... | weftir init FILE... | weftir frag FILE... | weftir why FILE... | weftir refs FILE... | weftir factsof FILE..."
    return 2
