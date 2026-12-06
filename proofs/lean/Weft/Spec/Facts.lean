/-
The facts of `weft facts --model` (Track M, stage M3), and the comparison of the
Lean evaluator with the spec runner.

The text has one block for each body: the line ``// facts of `NAME` ``, the facts
(`rel(a, b, 3).`), the line `// model`, then the tuples that the spec runner
(`weft-datalog`) derives. `compareBody` runs `Spec.eval` on the facts and compares
each relation that a rule defines with the tuples of the spec runner.
-/
import Weft.Spec.Datalog

namespace Weft.Spec

/-- The facts of one body and the model of the spec runner. -/
structure Block where
  name : String
  facts : Array (String × Tuple) := #[]
  model : Array (String × Tuple) := #[]
  deriving Inhabited

/-- Reads a quoted symbol from `cs` (after the opening quote). -/
partial def readQuoted (cs : List Char) (acc : String) : Except String (String × List Char) :=
  match cs with
  | '"' :: rest => .ok (acc, rest)
  | '\\' :: c :: rest =>
    let e := match c with
      | 'n' => some '\n'
      | 't' => some '\t'
      | 'r' => some '\r'
      | '"' => some '"'
      | '\\' => some '\\'
      | _ => none
    match e with
    | some x => readQuoted rest (acc.push x)
    | none => .error s!"an escape that the reader does not know: \\{c}"
  | c :: rest => readQuoted rest (acc.push c)
  | [] => .error "a symbol with no closing quote"

/-- Reads one value. -/
def readValue (s : String) : Except String Value := do
  let t := s.trimAscii.toString
  match t.toList with
  | '"' :: rest =>
    let (v, after) ← readQuoted rest ""
    if !after.isEmpty then throw s!"text after a symbol: {t}"
    return .sym v
  | c :: _ =>
    if c.isDigit || c == '-' then
      match t.toInt? with
      | some i => return .int i
      | none => throw s!"a bad number: {t}"
    else if t.all (fun c => c.isAlphanum || c == '_') then return .sym t
    else throw s!"a bad value: {t}"
  | [] => throw "an empty value"

/-- Splits the arguments of a fact at the commas outside quotes. -/
partial def splitArgs (cs : List Char) (cur : String) (inQ : Bool) (acc : Array String) :
    Array String :=
  match cs with
  | [] => if cur.trimAscii.isEmpty && acc.isEmpty then acc else acc.push cur
  | '\\' :: c :: rest => if inQ then splitArgs rest ((cur.push '\\').push c) inQ acc
    else splitArgs (c :: rest) (cur.push '\\') inQ acc
  | '"' :: rest => splitArgs rest (cur.push '"') (!inQ) acc
  | ',' :: rest => if inQ then splitArgs rest (cur.push ',') inQ acc
    else splitArgs rest "" inQ (acc.push cur)
  | c :: rest => splitArgs rest (cur.push c) inQ acc

/-- Reads one fact: `rel(a, b).` -/
def readFact (line : String) : Except String (String × Tuple) := do
  let l := line.trimAscii.toString
  let some i := l.toList.findIdx? (· == '(') | throw s!"not a fact: {l}"
  if !l.endsWith ")." then throw s!"not a fact: {l}"
  let rel := String.ofList (l.toList.take i)
  let inner := String.ofList ((l.toList.drop (i + 1)).dropLast.dropLast)
  let args := splitArgs inner.toList "" false #[]
  let vs ← args.toList.mapM readValue
  return (rel, vs)

/-- Reads the blocks of `weft facts --model`. -/
def readBlocks (text : String) : Except String (Array Block) := do
  let mut out : Array Block := #[]
  let mut cur : Option Block := none
  let mut inModel := false
  for line in text.splitOn "\n" do
    let l := line.trimAscii.toString
    if l.isEmpty then continue
    if l.startsWith "// facts of `" then
      if let some b := cur then out := out.push b
      let name := ((l.drop "// facts of `".length).toString.dropEnd 1).toString
      cur := some { name }
      inModel := false
    else if l == "// model" then
      inModel := true
    else if l.startsWith "//" then
      continue
    else
      let some b := cur | throw s!"a fact before the first block: {l}"
      let f ← readFact l
      cur := some (if inModel then { b with model := b.model.push f }
        else { b with facts := b.facts.push f })
  if let some b := cur then out := out.push b
  return out

/-- Writes a value as `weft facts` does. -/
def Value.show : Value → String
  | .int i => toString i
  | .sym s => if s.all (fun c => c.isAlphanum || c == '_') && !s.isEmpty then s
    else "\"" ++ s ++ "\""

def showTuple (rel : String) (t : Tuple) : String :=
  rel ++ "(" ++ ", ".intercalate (t.map Value.show) ++ ")"

/-- Compares the Lean model of a block with the model of the spec runner. Returns
the differences (at most `limit`). -/
def compareBody (s : Spec) (b : Block) (limit : Nat := 5) : Except String (List String) := do
  let some d := s.eval b.facts.toList | throw s!"`{b.name}`: the evaluator gives no model"
  let want := DB.ofFacts b.model.toList
  let defined := (s.rules.map (·.head.rel)).eraseDups
  let mut diffs : List String := []
  for r in defined do
    for t in (d.rel r).toList do
      if !(want.rel r).contains t then diffs := diffs ++ [s!"only Lean: {showTuple r t}"]
    for t in (want.rel r).toList do
      if !(d.rel r).contains t then diffs := diffs ++ [s!"only the spec runner: {showTuple r t}"]
  return diffs.take limit

end Weft.Spec
