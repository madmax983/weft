/-
The statements that give a function local a value (Track M, stage M7 part 1,
`docs/plan/lean-soundness.md` 4.4g).

`fnRvOk` accepts, for a whole function local `l`, a constant function, a closure
aggregate with no operand, or a copy or a move of a whole function local with a value,
where each source of the rvalue is a source of `l` (`fnSrcs`). `fn_assign_step`: such
an assignment has no UB and keeps the frame invariant; `l` then holds a function value
of its sources (`FrameInv.fns`).

A closure aggregate needs the closure declaration to have no capture (`CloOk`): the
machine compares the number of operands with the number of captures.
-/
import Weft.Safety.VecMove

namespace Weft.Safety

open Weft.Sem Weft.IR

variable {O : Addr → Prop}

/-- Each closure aggregate of rvalue `rv` has a declaration with one capture for each
operand; each capture is `Kept` with a copy of a whole local, or `ByRef` with a move of
a whole local (M7 parts 2 and 3). -/
def CloOk (env : Env) (rv : Rvalue) : Prop :=
  ∀ c ops, rv = .Aggregate (.Closure c) ops →
    ∃ d, env.prog.closures[c]? = some d ∧ d.captures.size = ops.size ∧
      ∀ p ∈ d.captures.toList.zip ops.toList,
        (p.1.mode = .Kept ∧ ∃ x, p.2 = .Copy ⟨x, #[]⟩) ∨
        (p.1.mode = .ByRef ∧ ∃ r, p.2 = .Move ⟨r, #[]⟩)

/-- Each assignment of statement `st` has an rvalue of `CloOk`. -/
def StmtClo (env : Env) (st : StmtKind) : Prop :=
  ∀ p rv, st = .Assign p rv → CloOk env rv

/-- The sources of local `l`. -/
abbrev srcsOf (tys : Tys) (bd : Body) (l : LocalId) : List FnSrc := (fnSrcs tys bd).getD l []

/-- The operands of a closure aggregate of closure `c` that function local `l` gets
(M7 parts 2 and 3): one operand for each field of the environment. Operand `j` is a copy
of a whole local `x` with a value, of the shape of field `j`, that a closure aggregate
of `c` in the body captures (a kept capture); or a move of a whole receiver local `r`
with a value for a field that holds a reference to a `Vec` (a `ByRef` capture): no
reference with a value can point to `r`, and each target of `r` is a target of `l`. No
operand moves a local twice. -/
def cloOpsOk (tys : Tys) (bd : Body) (i : Cells) (l : LocalId) (c : ClosureId)
    (ops : Array Operand) : Bool :=
  ops.size == envSize tys c && decide (ops.toList.flatMap Operand.moved).Nodup &&
  (List.range ops.size).all fun j =>
    match ops[j]? with
    | some (.Copy ⟨x, p⟩) =>
      p.isEmpty && i.has x && capL bd c x &&
        (match envField tys c j with
         | some (.val k) => kindOf tys bd x == some k
         | some (.ref k) => refKindOf tys bd x == some k
         | some (.vref e) => vrefOf tys bd x == some e
         | none => false)
    | some (.Move ⟨r, p⟩) =>
      p.isEmpty && i.has r && !keptL bd r && freeOf (targets tys bd) i r &&
        (match envField tys c j with
         | some (.vref e) => vrefOf tys bd r == some e
         | _ => false) &&
        ((targets tys bd).getD r []).all (fun y => ((targets tys bd).getD l []).contains y)
    | _ => false

theorem cloOpsOk_size {tys : Tys} {bd : Body} {i : Cells} {l : LocalId} {c : ClosureId}
    {ops : Array Operand} (h : cloOpsOk tys bd i l c ops = true) : ops.size = envSize tys c := by
  simp only [cloOpsOk, Bool.and_eq_true, beq_iff_eq] at h; exact h.1.1

theorem cloOpsOk_nodup {tys : Tys} {bd : Body} {i : Cells} {l : LocalId} {c : ClosureId}
    {ops : Array Operand} (h : cloOpsOk tys bd i l c ops = true) :
    (ops.toList.flatMap Operand.moved).Nodup := by
  simp only [cloOpsOk, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1.2

theorem cloOpsOk_at {tys : Tys} {bd : Body} {i : Cells} {l : LocalId} {c : ClosureId}
    {ops : Array Operand} (h : cloOpsOk tys bd i l c ops = true) (j : Nat) (hj : j < ops.size) :
    (∃ (x : LocalId) (e : EnvF), ops[j] = .Copy ⟨x, #[]⟩ ∧ i.has x = true ∧ capL bd c x = true ∧
      LocalFits tys bd x e ∧ envField tys c j = some e) ∨
    (∃ (r : LocalId) (e : VTy), ops[j] = .Move ⟨r, #[]⟩ ∧ i.has r = true ∧ keptL bd r = false ∧
      freeOf (targets tys bd) i r = true ∧ envField tys c j = some (.vref e) ∧
      vrefOf tys bd r = some e ∧
      ∀ y ∈ (targets tys bd).getD r [], y ∈ (targets tys bd).getD l []) := by
  simp only [cloOpsOk, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  have hj' := h.2 j hj
  rw [Array.getElem?_eq_getElem hj] at hj'
  split at hj'
  · rename_i x p he
    simp only [Bool.and_eq_true, Array.isEmpty_iff] at hj'
    obtain ⟨⟨⟨hp, hi⟩, hc⟩, hk⟩ := hj'
    subst hp
    refine .inl ?_
    split at hk
    · rename_i k hf
      exact ⟨x, .val k, Option.some.inj he, hi, hc, (by simpa using hk : kindOf tys bd x = some k), hf⟩
    · rename_i k hf
      exact ⟨x, .ref k, Option.some.inj he, hi, hc, (by simpa using hk : refKindOf tys bd x = some k), hf⟩
    · rename_i k hf
      exact ⟨x, .vref k, Option.some.inj he, hi, hc, (by simpa using hk : vrefOf tys bd x = some k), hf⟩
    · cases hk
  · rename_i r p he
    simp only [Bool.and_eq_true, Array.isEmpty_iff, Bool.not_eq_true', List.all_eq_true,
      List.contains_iff_mem] at hj'
    obtain ⟨⟨⟨⟨⟨hp, hi⟩, hkl⟩, hfr⟩, hk⟩, hsub⟩ := hj'
    subst hp
    refine .inr ?_
    split at hk
    · rename_i k hf
      exact ⟨r, k, Option.some.inj he, hi, hkl, hfr, hf, by simpa using hk, hsub⟩
    · cases hk
  · cases hj'

/-- The state with the `kept` flag of cell `a` set (`mkClosure`, a kept capture). -/
def keptSet (s : State) (a : Addr) : State := { s with kept := s.kept.set! a true }

/-- The cell of the whole local of a copy operand in frame `f` (0 for other operands). -/
def opCell (f : Frame) : Operand → Addr
  | .Copy ⟨l, _⟩ => ((f.cells[l]?).bind id).getD 0
  | _ => 0

theorem topIs_keptSet {s : State} {f : Frame} (h : TopIs s f) (a : Addr) :
    TopIs (keptSet s a) f := h

theorem kept_keptSet (s : State) (a b : Addr) (h : b ≠ a) :
    (keptSet s a).kept.getD b false = s.kept.getD b false := by
  simp only [keptSet, Array.set!_eq_setIfInBounds, Array.getD_eq_getD_getElem?,
    Array.getElem?_setIfInBounds]
  simp [Ne.symm h]

theorem own_keptSet {s : State} {a : Addr} (h : OwnInv s) (ha : IsCell s a) :
    OwnInv (keptSet s a) :=
  ⟨h.tree, h.nodup, h.disj, fun a' b ha' hb => by
    obtain ⟨h1, h2, h3⟩ := h.out a' b ha' hb
    have hne : b ≠ a := fun e => h1 (e ▸ ha)
    exact ⟨h1, h2, by rw [kept_keptSet s a b hne]; exact h3⟩,
    h.capC, h.capB, h.csz⟩

/-- Setting the `kept` flag of the cell of a local that a closure aggregate of the body
captures keeps the frame invariant. -/
theorem inv_keptSet {tys : Tys} {bd : Body} {s : State} {f : Frame} {c i : Cells}
    (h : FrameInv tys bd s f c i) {x : LocalId} {a : Addr} (hx : f.cells[x]? = some (some a))
    (hk : keptL bd x = true) : FrameInv tys bd (keptSet s a) f c i := by
  refine ⟨h.top, h.noEnv, fun l b hb => ?_, h.distinct, h.cell, h.init, h.refs,
    by simpa [keptSet] using h.ksz, h.fsz, h.csz, own_keptSet h.own (isCell_top h.top hx),
    h.vecs, h.vrefs, h.owns, h.fns⟩
  obtain ⟨hk', hv⟩ := h.live l b hb
  refine ⟨?_, hv⟩
  by_cases e : b = a
  · subst e; exact .inr (h.distinct l x b hb hx ▸ hk)
  · rw [kept_keptSet s a b e]; exact hk'

theorem foot_keptSet {f : Frame} {s : State} {x : LocalId} {a : Addr}
    (hx : f.cells[x]? = some (some a)) : Foot f O s (keptSet s a) :=
  ⟨Nat.le_refl _, fun b _ hb _ => ⟨Or.inl rfl, kept_keptSet s a b (fun e => hb x (e ▸ hx)), rfl⟩, rfl,
    calm_same rfl rfl⟩

/-- The state with the capture flag of address `a` set (`mkClosure`, a `ByRef` capture). -/
def capSet (s : State) (a : Addr) : State := { s with capture := s.capture.set! a true }

/-- The cell of the whole local of a move operand in frame `f` (0 for other operands). -/
def moveCell (f : Frame) : Operand → Addr
  | .Move ⟨l, _⟩ => ((f.cells[l]?).bind id).getD 0
  | _ => 0

/-- The value at address `a` (`unit` if it has none). -/
def valAt (s : State) (a : Addr) : Val :=
  match s.heap[a]? with
  | some (some v) => v
  | _ => .unit

/-- One capture of `mkClosure` in frame `f`: the state after it and the cell of the
capture. A kept capture sets the `kept` flag of the cell of the local; a `ByRef`
capture moves the value of the local to a new capture cell. -/
def capStep (f : Frame) (p : Capture × Operand) (s : State) : State × Addr :=
  match p.1.mode with
  | .Kept => (keptSet s (opCell f p.2), opCell f p.2)
  | _ =>
    (capSet (allocState (storeCell s (moveCell f p.2) .moved) (valAt s (moveCell f p.2)))
      s.heap.size, s.heap.size)

theorem topIs_capStep {s : State} {f : Frame} (h : TopIs s f) (p : Capture × Operand) :
    TopIs (capStep f p s).1 f := by
  unfold capStep; split
  · exact h
  · exact h

/-- The state after the captures `L` of `mkClosure` in frame `f`. -/
def capFold (f : Frame) : List (Capture × Operand) → State → State
  | [], s => s
  | p :: L, s => capFold f L (capStep f p s).1

/-- The cells of the captures `L` of `mkClosure` in frame `f`. -/
def capCells (f : Frame) : List (Capture × Operand) → State → List Addr
  | [], _ => []
  | p :: L, s => (capStep f p s).2 :: capCells f L (capStep f p s).1

theorem hasv_capStep {s : State} {f : Frame} (p : Capture × Operand) {b : Addr}
    (h : ∃ v, s.heap[b]? = some (some v)) : ∃ v, (capStep f p s).1.heap[b]? = some (some v) := by
  obtain ⟨v, hv⟩ := h
  unfold capStep; split
  · exact ⟨v, hv⟩
  · have hb : b < s.heap.size := lt_of_getElem? hv
    show ∃ v', ((s.heap.set! (moveCell f p.2) (some .moved)).push
      (some (valAt s (moveCell f p.2))))[b]? = some (some v')
    rw [Array.getElem?_push]
    simp only [Array.size_set!, Nat.ne_of_lt hb, ↓reduceIte]
    by_cases e : moveCell f p.2 = b
    · subst e; exact ⟨.moved, by simp [Array.set!_eq_setIfInBounds, hb]⟩
    · exact ⟨v, by simp [Array.set!_eq_setIfInBounds, e, hv]⟩

theorem run_forIn_cap (f : Frame) (L : List (Capture × Operand)) (acc : Array Addr × Array Addr)
    (F : Capture × Operand → Array Addr × Array Addr → M (ForInStep (Array Addr × Array Addr)))
    (Q : State → Prop)
    (hF : ∀ x ∈ L, ∀ acc s, Q s → StateT.run (ExceptT.run (F x acc)) s =
      (.ok (.yield (acc.1.push (capStep f x s).2, acc.2)), (capStep f x s).1))
    (hQ : ∀ x ∈ L, ∀ s, Q s → Q (capStep f x s).1) (s : State) (hs : Q s) :
    StateT.run (ExceptT.run (forIn L acc F)) s =
      (.ok (acc.1 ++ (capCells f L s).toArray, acc.2), capFold f L s) := by
  induction L generalizing acc s with
  | nil => simp [capCells, capFold]; rfl
  | cons x L ih =>
    simp only [List.forIn_cons, run_bind, hF x (List.mem_cons_self ..) acc s hs]
    rw [ih _ (fun y hy => hF y (List.mem_cons_of_mem _ hy)) (fun y hy => hQ y (List.mem_cons_of_mem _ hy))
      _ (hQ x (List.mem_cons_self ..) s hs)]
    simp [capCells, capFold]

theorem topIs_capFold {f : Frame} (L : List (Capture × Operand)) (s : State) (h : TopIs s f) :
    TopIs (capFold f L s) f := by
  induction L generalizing s with
  | nil => exact h
  | cons p L ih => exact ih _ (topIs_capStep h p)

/-- A closure aggregate of kept captures of whole plain locals and `ByRef` captures of
moves of whole plain locals with values: the closure value with the cells of the
captures (`capCells`), in the state `capFold`. -/
theorem run_mkClosure_cap (env : Env) (s : State) (f : Frame) (c : ClosureId) (d : ClosureDecl)
    (ops : List Operand) (ht : TopIs s f) (hd : env.prog.closures[c]? = some d)
    (hz : d.captures.size = ops.length)
    (ho : ∀ p ∈ d.captures.toList.zip ops,
      (p.1.mode = .Kept ∧ ∃ x a, p.2 = .Copy ⟨x, #[]⟩ ∧ PlainLocal f x a) ∨
      (p.1.mode = .ByRef ∧ ∃ r a, p.2 = .Move ⟨r, #[]⟩ ∧ PlainLocal f r a ∧
        ∃ v, s.heap[a]? = some (some v))) :
    StateT.run (ExceptT.run (mkClosure env c ops)) s =
      (.ok (.closure c (capCells f (d.captures.toList.zip ops) s) [] f.henv),
        capFold f (d.captures.toList.zip ops) s) := by
  simp only [mkClosure, hd, hz, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, run_bind]
  rw [run_forIn_cap f _ _ _ (fun (s' : State) => TopIs s' f ∧ ∀ a : Addr, (∃ v : Val, s.heap[a]? = some (some v)) →
      ∃ v : Val, s'.heap[a]? = some (some v)) ?hF ?hQ s ⟨ht, fun _ h => h⟩]
  case hQ =>
    intro p _ s' ⟨ht', hv'⟩
    exact ⟨topIs_capStep ht' p, fun a h => hasv_capStep p (hv' a h)⟩
  case hF =>
    rintro ⟨cap, o⟩ hx acc s' ⟨ht', hv'⟩
    rcases ho _ hx with ⟨hm, x, a, rfl, hpl⟩ | ⟨hm, r, a, rfl, hpl, hva⟩
    · replace hm : cap.mode = .Kept := hm
      simp only [hm, evalPlace, deepFuel_succ, run_bind, run_evalPlace_local s' f x a 99999 ht' hpl]
      have hc : opCell f (.Copy ⟨x, #[]⟩) = a := by simp [opCell, hpl.cell]
      simp only [capStep, hm, List.isEmpty, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        run_bind, hc]
      rfl
    · replace hm : cap.mode = .ByRef := hm
      obtain ⟨v, hv⟩ := hv' a hva
      have hc : moveCell f (.Move ⟨r, #[]⟩) = a := by simp [moveCell, hpl.cell]
      have hvv : valAt s' a = v := by simp [valAt, hv]
      have hsz : (storeCell s' a .moved).heap.size = s'.heap.size := by simp [storeCell]
      simp only [hm, run_bind, run_readOperand_move s' f r a v ht' hpl hv, run_alloc, run_modify,
        run_pure, hsz]
      simp only [capStep, hm, hc, hvv]
      rfl
  simp only [run_top _ f (topIs_capFold _ s ht)]
  simp
  rfl

/-- The cell `a` of capture `p` of a closure that frame `f` makes (M7 part 3): the cell
of the local of a kept capture, or a capture cell that holds the value of the receiver
local of a `ByRef` capture. -/
def CapCell (tys : Tys) (bd : Body) (s : State) (f : Frame) (i : Cells) (p : Capture × Operand)
    (a : Addr) : Prop :=
  (p.1.mode = .Kept ∧ ∃ x, p.2 = .Copy ⟨x, #[]⟩ ∧ f.cells[x]? = some (some a)) ∨
  (p.1.mode = .ByRef ∧ ∃ r v, p.2 = .Move ⟨r, #[]⟩ ∧ s.capture.getD a false = true ∧
    s.heap[a]? = some (some v) ∧ (VRefAt tys bd s f i r v ∨ VRefBelow tys bd s f r v))

/-- `VRefAt` in a state where the cells of the `Vec` locals keep their values, with an
init state with fewer values. -/
theorem VRefAt.heap {tys : Tys} {bd : Body} {s s' : State} {f : Frame} {i i' : Cells}
    {r : LocalId} {v : Val} (h : VRefAt tys bd s f i r v)
    (hb : ∀ x b, (vecOf tys bd x).isSome = true → f.cells[x]? = some (some b) →
      s'.heap[b]? = s.heap[b]?)
    (hi : ∀ y, i'.has y = true → i.has y = true) : VRefAt tys bd s' f i' r v := by
  obtain ⟨e, x, b, hre, hxt, hxe, hv, hc | ⟨hc, hb'⟩⟩ := h
  · exact ⟨e, x, b, hre, hxt, hxe, hv, .inl hc⟩
  · exact ⟨e, x, b, hre, hxt, hxe, hv, .inr ⟨hc, fun hx => by
      rw [hb x b (by simp [hxe]) hc]; exact hb' (hi x hx)⟩⟩

theorem CapCell.keep {tys : Tys} {bd : Body} {s s' : State} {f : Frame} {i i' : Cells}
    {p : Capture × Operand} {a : Addr} (h : CapCell tys bd s f i p a)
    (hcap : s.capture.getD a false = true →
      s'.heap[a]? = s.heap[a]? ∧ s'.capture.getD a false = true)
    (hvec : ∀ x b, (vecOf tys bd x).isSome = true → f.cells[x]? = some (some b) →
      s'.heap[b]? = s.heap[b]?)
    (hi : ∀ y, i'.has y = true → i.has y = true)
    (htl : s'.frames.tail = s.frames.tail)
    (hnf : ∀ b u, (∀ x : LocalId, f.cells[x]? ≠ some (some b)) →
      s.heap[b]? = some (some (.vec u)) → s'.heap[b]? = s.heap[b]?) :
    CapCell tys bd s' f i' p a := by
  rcases h with h | ⟨hm, r, v, ho, hc, hv, hra⟩
  · exact .inl h
  · obtain ⟨hh, hc'⟩ := hcap hc
    refine .inr ⟨hm, r, v, ho, hc', by rw [hh]; exact hv, ?_⟩
    rcases hra with hra | hbl
    · exact .inl (hra.heap hvec hi)
    · exact .inr (hbl.keepAt htl (fun _ _ hx => .inl hx) fun b u hnfb hbu _ => hnf b u hnfb hbu)

/-- The check of capture `p` of a closure aggregate in frame `f` with init state `i`:
a kept capture of a whole local with a cell, or a `ByRef` capture that moves a whole
receiver local with a value. -/
def CapPre (tys : Tys) (bd : Body) (f : Frame) (i : Cells) (p : Capture × Operand) : Prop :=
  (p.1.mode = .Kept ∧ ∃ x a, p.2 = .Copy ⟨x, #[]⟩ ∧ f.cells[x]? = some (some a) ∧
    keptL bd x = true) ∨
  (p.1.mode = .ByRef ∧ ∃ r, p.2 = .Move ⟨r, #[]⟩ ∧ (vrefOf tys bd r).isSome = true ∧
    keptL bd r = false ∧ freeOf (targets tys bd) i r = true ∧ i.has r = true)

theorem freeOf_mono {tg : Array (List LocalId)} {i i' : Cells} {x : LocalId}
    (h : freeOf tg i x = true) (hi : ∀ y, i'.has y = true → i.has y = true) :
    freeOf tg i' x = true := by
  unfold freeOf at *
  rw [List.all_eq_true] at *
  intro r hr
  have := h r hr
  cases h' : i'.has r
  · rfl
  · rw [hi r h'] at this; cases this

/-- The value of the address `b` after a `ByRef` capture: an old address that is not the
cell of the moved local keeps its value. -/
theorem heap_capStep_byRef {s : State} {f : Frame} {p : Capture × Operand}
    (hm : p.1.mode = .ByRef) {b : Addr} (hb : b < s.heap.size) (hne : b ≠ moveCell f p.2) :
    (capStep f p s).1.heap[b]? = s.heap[b]? := by
  unfold capStep
  rw [hm]
  show ((s.heap.set! (moveCell f p.2) (some .moved)).push
      (some (valAt s (moveCell f p.2))))[b]? = s.heap[b]?
  rw [Array.getElem?_push]
  simp only [Array.size_set!, Nat.ne_of_lt hb, ↓reduceIte]
  simp [Array.set!_eq_setIfInBounds, Ne.symm hne]

theorem capture_capStep_byRef {s : State} {f : Frame} {p : Capture × Operand}
    (hm : p.1.mode = .ByRef) {b : Addr} (hb : b ≠ s.heap.size) :
    (capStep f p s).1.capture.getD b false = s.capture.getD b false := by
  unfold capStep
  rw [hm]
  show ((s.capture.push false).set! s.heap.size true).getD b false = s.capture.getD b false
  rw [getD_set_other _ _ _ _ hb, getD_push_false]

/-- One capture of a closure aggregate: the frame invariant with the init ops of the
operand, the footprint of the frame, the cell of the capture, and the cells of the
earlier captures stay good. -/
theorem inv_capStep {tys : Tys} {bd : Body} {s : State} {f : Frame} {c i : Cells}
    (hinv : FrameInv tys bd s f c i) (hlt : ∀ a, IsCell s a → a < s.heap.size)
    (p : Capture × Operand) (hp : CapPre tys bd f i p) :
    FrameInv tys bd (capStep f p s).1 f c (i.run p.2.initOps) ∧ Foot f O s (capStep f p s).1 ∧
      CapCell tys bd (capStep f p s).1 f (i.run p.2.initOps) p (capStep f p s).2 ∧
      (∀ y, (i.run p.2.initOps).has y = true → i.has y = true) ∧
      (∀ a, IsCell (capStep f p s).1 a → a < (capStep f p s).1.heap.size) ∧
      ∀ q a, CapCell tys bd s f i q a →
        CapCell tys bd (capStep f p s).1 f (i.run p.2.initOps) q a := by
  obtain ⟨cap, o⟩ := p
  rcases hp with ⟨hm, x, a, rfl, hxa, hk⟩ | ⟨hm, r, rfl, hrv, hkl, hfree, hri⟩
  · -- A kept capture: set the `kept` flag of the cell of `x`.
    replace hm : cap.mode = .Kept := hm
    have hc : opCell f (.Copy ⟨x, #[]⟩) = a := by simp [opCell, hxa]
    have hS : capStep f (cap, .Copy ⟨x, #[]⟩) s = (keptSet s a, a) := by
      simp [capStep, hm, hc]
    have hI : i.run (Operand.initOps (.Copy ⟨x, #[]⟩)) = i :=
      run_usesOnly i _ (by
        intro op hop
        simp [Operand.initOps, Place.readOps] at hop
        exact ⟨x, hop⟩)
    rw [hS, hI]
    exact ⟨inv_keptSet hinv hxa hk, foot_keptSet hxa, .inl ⟨hm, x, rfl, hxa⟩, fun _ h => h, hlt,
      fun q a' h => h.keep (fun hcf => ⟨rfl, hcf⟩) (fun _ _ _ _ => rfl) (fun _ h => h) rfl
        fun _ _ _ _ => rfl⟩
  · -- A `ByRef` capture: move the value of `r` to a new capture cell.
    replace hm : cap.mode = .ByRef := hm
    obtain ⟨ar, v, har, hv, hra⟩ := hinv.vrefs r hri hrv
    have hrsz : r < i.size := lt_of_has hri
    have hn : s.heap.size = (storeCell s ar .moved).heap.size := by simp [storeCell]
    obtain ⟨h1, hf1⟩ := kill_inv (O := O) hinv r hri ar har hfree (.inr hkl)
    have hc : moveCell f (.Move ⟨r, #[]⟩) = ar := by simp [moveCell, har]
    have hva : valAt s ar = v := by simp [valAt, hv]
    have hS : (capStep f (cap, .Move ⟨r, #[]⟩) s).1 =
        { allocState (storeCell s ar .moved) v with
          capture := (allocState (storeCell s ar .moved) v).capture.set!
            (storeCell s ar .moved).heap.size true } := by
      simp only [capStep, hm, hc, hva, capSet]; rw [← hn]
    have hS2 : (capStep f (cap, .Move ⟨r, #[]⟩) s).2 = s.heap.size := by
      simp only [capStep, hm]
    have hI : i.run (Operand.initOps (.Move ⟨r, #[]⟩)) = i.run [.kill r] := run_kill_use i r
    have hlt1 : ∀ a, IsCell (storeCell s ar .moved) a → a < (storeCell s ar .moved).heap.size :=
      fun a ha => hn ▸ hlt a ha
    -- The heap below the old size keeps its values, except the cell of `r`.
    have hh : ∀ b, b < s.heap.size → b ≠ ar →
        (capStep f (cap, .Move ⟨r, #[]⟩) s).1.heap[b]? = s.heap[b]? := fun b hb hne =>
      heap_capStep_byRef hm hb (by rw [hc]; exact hne)
    have hcp : ∀ b, b ≠ s.heap.size →
        (capStep f (cap, .Move ⟨r, #[]⟩) s).1.capture.getD b false = s.capture.getD b false :=
      fun b hb => capture_capStep_byRef hm hb
    -- A cell of a `Vec` local is not the cell of `r`.
    have hvne : ∀ x b, (vecOf tys bd x).isSome = true → f.cells[x]? = some (some b) → b ≠ ar :=
      fun x b hx hb e => by
        subst e
        have := hinv.distinct x r b hb har
        subst this
        obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hrv
        rw [vecOf_of_vref hk] at hx; cases hx
    have hvh : ∀ x b, (vecOf tys bd x).isSome = true → f.cells[x]? = some (some b) →
        (capStep f (cap, .Move ⟨r, #[]⟩) s).1.heap[b]? = s.heap[b]? := fun x b hx hb =>
      hh b (addr_lt hinv hb) (hvne x b hx hb)
    have hki : ∀ y, (i.run [.kill r]).has y = true → i.has y = true := fun y hy => by
      rw [has_kill i r y hrsz] at hy
      split at hy
      · cases hy
      · exact hy
    have hnfh : ∀ b u, (∀ x : LocalId, f.cells[x]? ≠ some (some b)) →
        s.heap[b]? = some (some (.vec u)) →
        (capStep f (cap, .Move ⟨r, #[]⟩) s).1.heap[b]? = s.heap[b]? := fun b _ hnf hbu =>
      hh b (lt_of_getElem? hbu) (fun e => hnf r (e ▸ har))
    have hcapk : ∀ a, s.capture.getD a false = true →
        (capStep f (cap, .Move ⟨r, #[]⟩) s).1.heap[a]? = s.heap[a]? ∧
        (capStep f (cap, .Move ⟨r, #[]⟩) s).1.capture.getD a false = true := fun a hca => by
      have hal := lt_of_capture hinv.own hca
      have hne : a ≠ ar := fun e => by
        rw [e, hinv.own.capC ar (isCell_top hinv.top har)] at hca; cases hca
      exact ⟨hh a hal hne, by rw [hcp a (Nat.ne_of_lt hal)]; exact hca⟩
    rw [hI]
    refine ⟨?_, ?_, ?_, hki, ?_, fun q a hq => hq.keep (hcapk a) hvh hki ?_ hnfh⟩
    · rw [hS]
      refine inv_keep (s := storeCell s ar .moved) h1 h1.top (fun l a ha => ⟨?_, ?_⟩) ?_ rfl
        (fun w hw l b hb => ?_) (own_capAlloc h1.own hlt1) (fun a hca => ⟨?_, ?_⟩)
      · refine keeps_of_eq ?_
        show ((storeCell s ar .moved).heap.push (some v))[a]? = _
        rw [Array.getElem?_push]; simp [Nat.ne_of_lt (addr_lt h1 ha)]
      · show ((storeCell s ar .moved).kept.push false).getD a false = _
        rw [getD_push_false]
      · show ((storeCell s ar .moved).kept.push false).size ≤
          ((storeCell s ar .moved).heap.push (some v)).size
        simp only [Array.size_push]; exact Nat.succ_le_succ h1.ksz
      · refine keeps_of_eq ?_
        show ((storeCell s ar .moved).heap.push (some v))[b]? = _
        rw [Array.getElem?_push]
        simp [Nat.ne_of_lt (hlt1 b ⟨w, List.mem_of_mem_tail hw, l, hb⟩)]
      · refine keeps_of_eq ?_
        show ((storeCell s ar .moved).heap.push (some v))[a]? = _
        rw [Array.getElem?_push]; simp [Nat.ne_of_lt (lt_of_capture h1.own hca)]
      · show (((storeCell s ar .moved).capture.push false).set!
          (storeCell s ar .moved).heap.size true).getD a false = true
        rw [getD_set_other _ _ _ _ (Nat.ne_of_lt (lt_of_capture h1.own hca)), getD_push_false]
        exact hca
    · refine foot_trans hf1 ⟨?_, fun b hb _ _ => ⟨keeps_of_eq ?_, ?_, ?_⟩, ?_, by
        rw [hS]; exact calm_same rfl rfl⟩
      · rw [hS]; show _ ≤ ((storeCell s ar .moved).heap.push (some v)).size
        rw [Array.size_push]; exact Nat.le_succ _
      · rw [hS]; show ((storeCell s ar .moved).heap.push (some v))[b]? = _
        rw [Array.getElem?_push]; simp [Nat.ne_of_lt hb]
      · rw [hS]; show ((storeCell s ar .moved).kept.push false).getD b false = _
        rw [getD_push_false]
      · rw [hS]; show (((storeCell s ar .moved).capture.push false).set!
          (storeCell s ar .moved).heap.size true).getD b false = _
        rw [getD_set_other _ _ _ _ (Nat.ne_of_lt hb), getD_push_false]
      · rw [hS]; rfl
    · rw [hS2]
      refine .inr ⟨hm, r, v, rfl, ?_, ?_, ?_⟩
      · rw [hS]
        show (((storeCell s ar .moved).capture.push false).set!
          (storeCell s ar .moved).heap.size true).getD s.heap.size false = true
        rw [← hn]
        simp [Array.set!_eq_setIfInBounds, Array.getD_eq_getD_getElem?,
          Array.getElem?_setIfInBounds]
        simp [storeCell, hinv.own.csz]
      · rw [hS]
        show ((storeCell s ar .moved).heap.push (some v))[s.heap.size]? = _
        rw [hn]; simp
      · rcases hra with hra | hbl
        · exact .inl (hra.heap hvh hki)
        · refine .inr (hbl.keepAt ?_ (fun _ _ hx => .inl hx) fun b u hnf hbu _ => hnfh b u hnf hbu)
          rw [hS]; rfl
    · intro a ha
      rw [hS] at ha ⊢
      show a < ((storeCell s ar .moved).heap.push (some v)).size
      rw [Array.size_push]; exact Nat.lt_succ_of_lt (hlt1 a ha)
    · rw [hS]; rfl

theorem has_run_capOp {tys : Tys} {bd : Body} {f : Frame} {i : Cells} {p : Capture × Operand}
    (hp : CapPre tys bd f i p) {y : LocalId} (hy : i.has y = true) (hm : y ∉ p.2.moved) :
    (i.run p.2.initOps).has y = true := by
  obtain ⟨cap, o⟩ := p
  rcases hp with ⟨-, x, a, rfl, -, -⟩ | ⟨-, r, rfl, -, -, -, hri⟩
  · rw [run_usesOnly i _ (by
      intro op hop
      simp [Operand.initOps, Place.readOps] at hop
      exact ⟨x, hop⟩)]
    exact hy
  · have hne : r ≠ y := fun e => hm (by simp [Operand.moved, e])
    show (i.run (Operand.initOps (.Move ⟨r, #[]⟩))).has y = true
    rw [run_kill_use, has_kill i r y (lt_of_has hri)]
    simp [hne, hy]

/-- The captures `L` of a closure aggregate: the frame invariant with the init ops of
the operands, the footprint of the frame, and the cell of each capture. -/
theorem inv_capFold {tys : Tys} {bd : Body} {f : Frame} {c : Cells} :
    ∀ (L : List (Capture × Operand)) (s : State) (i : Cells),
    FrameInv tys bd s f c i → (∀ a, IsCell s a → a < s.heap.size) →
    (∀ p ∈ L, CapPre tys bd f i p) → (L.flatMap (fun p => p.2.moved)).Nodup →
    FrameInv tys bd (capFold f L s) f c (i.run (L.flatMap (fun p => p.2.initOps))) ∧
      Foot f O s (capFold f L s) ∧ (capCells f L s).length = L.length ∧
      (∀ (j : Nat) (hj : j < L.length) (hj' : j < (capCells f L s).length),
        CapCell tys bd (capFold f L s) f (i.run (L.flatMap (fun p => p.2.initOps))) L[j]
          (capCells f L s)[j]) ∧
      (∀ y, (i.run (L.flatMap (fun p => p.2.initOps))).has y = true → i.has y = true) ∧
      ∀ q a, CapCell tys bd s f i q a →
        CapCell tys bd (capFold f L s) f (i.run (L.flatMap (fun p => p.2.initOps))) q a
  | [], s, i, hinv, _, _, _ =>
    ⟨hinv, foot_refl f s, rfl, fun _ hj => absurd hj (by simp), fun _ h => h, fun _ _ h => h⟩
  | p :: L, s, i, hinv, hlt, hpre, hnd => by
    have hpp := hpre p (List.mem_cons_self ..)
    obtain ⟨h1, hf1, hc1, hi1, hlt1, hk1⟩ := inv_capStep (O := O) hinv hlt p hpp
    rw [List.flatMap_cons] at hnd
    have hnd' := (List.nodup_append.mp hnd)
    have hpre' : ∀ q ∈ L, CapPre tys bd f (i.run p.2.initOps) q := by
      intro q hq
      rcases hpre q (List.mem_cons_of_mem _ hq) with h | ⟨hm, r, ho, hrv, hkl, hfree, hri⟩
      · exact .inl h
      · refine .inr ⟨hm, r, ho, hrv, hkl, freeOf_mono hfree hi1, has_run_capOp hpp hri ?_⟩
        intro hr
        have hr' : r ∈ L.flatMap (fun p => p.2.moved) :=
          List.mem_flatMap.mpr ⟨q, hq, by rw [ho]; simp [Operand.moved]⟩
        exact hnd'.2.2 r hr r hr' rfl
    obtain ⟨h2, hf2, hc2, hj2, hi2, hk2⟩ :=
      inv_capFold L _ _ h1 hlt1 hpre' hnd'.2.1
    have hrun : i.run ((p :: L).flatMap (fun p => p.2.initOps)) =
        (i.run p.2.initOps).run (L.flatMap (fun p => p.2.initOps)) := by
      simp only [List.flatMap_cons, Cells.run, List.foldl_append]
    simp only [capFold, capCells, hrun]
    refine ⟨h2, foot_trans hf1 hf2, by simp [hc2], fun j hj hj' => ?_,
      fun y hy => hi1 y (hi2 y hy), fun q a hq => hk2 q a (hk1 q a hq)⟩
    cases j with
    | zero => exact hk2 _ _ hc1
    | succ j =>
      simp only [List.getElem_cons_succ]
      exact hj2 j (by simpa using hj) (by simpa using hj')

/-- A local that no operand of `os` moves keeps its value over the init ops of `os`. -/
theorem has_initOps (x : LocalId) : ∀ (os : List Operand) (i : Cells),
    (∀ y ∈ os.flatMap Operand.moved, y ≠ x) → i.has x = true →
    (i.run (os.flatMap Operand.initOps)).has x = true
  | [], _, _, h => h
  | o :: os, i, hm, h => by
    rw [List.flatMap_cons, show ∀ (u : Cells) (x y : List CellOp), u.run (x ++ y) = (u.run x).run y from
      fun u x y => by simp only [Cells.run, List.foldl_append]]
    refine has_initOps x os _ (fun y hy => hm y (by
      rw [List.flatMap_cons]; exact List.mem_append_right _ hy)) ?_
    cases o with
    | Copy p => rw [Operand.initOps, run_usesOnly _ _ (usesOnly_readOps p)]; exact h
    | Move p =>
      rw [Operand.initOps, show ∀ (u : Cells) (x y : List CellOp), u.run (x ++ y) = (u.run x).run y from
        fun u x y => by simp only [Cells.run, List.foldl_append], run_usesOnly _ _ (usesOnly_readOps p)]
      have hne : p.local ≠ x := hm _ (by simp [Operand.moved])
      simp only [Cells.run, List.foldl]
      rw [Cells.has_step]
      simp [hne, h]
    | Const _ => exact h

/-- An rvalue that gives a function value of the sources of the function local `l`. -/
def fnRvOk (tys : Tys) (bd : Body) (i : Cells) (l : LocalId) : Rvalue → Bool
  | .Use (.Const (.Fn f _)) => fnOf tys bd l && (srcsOf tys bd l).contains (.item f)
  | .Aggregate (.Closure c) ops =>
    fnOf tys bd l && cloOpsOk tys bd i l c ops && (srcsOf tys bd l).contains (.clo c)
  | .Use (.Copy ⟨x, px⟩) =>
    px.isEmpty && fnOf tys bd l && fnOf tys bd x && i.has x &&
      (srcsOf tys bd x).all (fun y => (srcsOf tys bd l).contains y) &&
      ((targets tys bd).getD x []).all (fun y => ((targets tys bd).getD l []).contains y)
  | .Use (.Move ⟨x, px⟩) =>
    px.isEmpty && fnOf tys bd l && fnOf tys bd x && i.has x &&
      (srcsOf tys bd x).all (fun y => (srcsOf tys bd l).contains y) &&
      ((targets tys bd).getD x []).all (fun y => ((targets tys bd).getD l []).contains y) &&
      freeOf (targets tys bd) i x
  | _ => false

theorem fnRvOk_fn {tys : Tys} {bd : Body} {i : Cells} {l : LocalId} {rv : Rvalue}
    (h : fnRvOk tys bd i l rv = true) : fnOf tys bd l = true := by
  unfold fnRvOk at h
  split at h <;> simp_all

/-- A store of a function value of the sources of the function local `l` to its cell
keeps the frame invariant, and `l` has a value after it. -/
theorem fn_store_inv {tys : Tys} {bd : Body} {s : State} {f : Frame} {c i : Cells}
    (h : FrameInv tys bd s f c i) (l : LocalId) (a : Addr) (ha : f.cells[l]? = some (some a))
    (hfn : fnOf tys bd l = true) (r : Val) (hr : FnVal (srcsOf tys bd l) r)
    (hko : KeptOk tys bd f i (CapOk tys bd s f i l) r) (hsz : l < i.size) :
    FrameInv tys bd (storeCell s a r) f c (i.run (setOps l)) := by
  have hiS : ∀ x : LocalId, (i.run (setOps l)).has x = true → x ≠ l → i.has x = true :=
    fun x hx hne => by rw [has_setOps i l x hsz] at hx; simpa [Ne.symm hne] using hx
  have hvS : (vecOf tys bd l).isSome = true → (i.run (setOps l)).has l = true →
      ∃ u, r = .vec u := fun hv => by rw [vecOf_of_fn hfn] at hv; cases hv
  have hasz : a < s.heap.size := addr_lt h ha
  have hrf : Flat r := hr.flat
  refine ⟨topIs_storeCell s f a r h.top, h.noEnv, ?_, h.distinct, h.cell, ?_, ?_,
    by simpa [storeCell] using h.ksz, by rw [size_run]; exact h.fsz,
    by rw [size_run]; exact h.csz,
    own_store_flat h.own (isCell_top h.top ha) hasz hrf,
    vecs_storeCell h ha hasz (.inl (vecOf_of_fn hfn)) (fun l' hl' hne => by
      rw [has_setOps i l l' hsz] at hl'; simpa [Ne.symm hne] using hl'),
    vrefs_storeCell h ha hasz (.inl (vrefOf_of_fn hfn)) (fun l' hl' hne => by
      rw [has_setOps i l l' hsz] at hl'; simpa [Ne.symm hne] using hl')
      (fun _ _ _ _ hv => by rw [vecOf_of_fn hfn] at hv; cases hv),
    owns_storeCell h ha hasz (.inl (ownOf_of_fn hfn)) (fun l' hl' hne => by
      rw [has_setOps i l l' hsz] at hl'; simpa [Ne.symm hne] using hl'), ?_⟩
  · intro l' a' ha'
    obtain ⟨hk', v', hv', hf'⟩ := h.live l' a' ha'
    refine ⟨hk', ?_⟩
    rw [heap_storeCell s a a' r hasz]
    by_cases he : a = a'
    · subst he; exact ⟨r, by simp, .inl hrf⟩
    · simp only [he, ↓reduceIte]; exact ⟨v', hv', hf'⟩
  · intro l' hl' hn hvn hvr ho hf
    rw [has_setOps i l l' hsz] at hl'
    by_cases he : l = l'
    · subst he; rw [hfn] at hf; cases hf
    · simp only [he, ↓reduceIte] at hl'
      obtain ⟨a', v', k', ha', hv', hk', hvk⟩ := h.init l' hl' hn hvn hvr ho hf
      refine ⟨a', v', k', ha', ?_, hk', hvk⟩
      rw [heap_storeCell s a a' r hasz]
      have : a ≠ a' := fun hh => he (h.distinct l l' a ha (hh ▸ ha'))
      simp only [this, ↓reduceIte]; exact hv'
  · intro r' hr' hrk
    have hne : l ≠ r' := fun e => by subst e; rw [refKindOf_of_fn hfn] at hrk; cases hrk
    rw [has_setOps i l r' hsz] at hr'
    simp only [hne, ↓reduceIte] at hr'
    obtain ⟨b, v, hb, hv, hra⟩ := h.refs r' hr' hrk
    have hab : a ≠ b := fun hh => hne (h.distinct l r' a ha (hh ▸ hb))
    refine ⟨b, v, hb, by rw [heap_storeCell s a b r hasz]; simp [hab, hv],
      refAt_heap hra rfl ?_ ?_⟩
    · intro b' _ _ hb' _
      have : a ≠ b' := fun hh => hb' l (hh ▸ ha)
      refine keeps_of_eq ?_; rw [heap_storeCell s a b' r hasz]; simp [this]
    · intro x _ a' k' w hxa hxk hw hwk
      rw [heap_storeCell s a a' r hasz]
      by_cases he : a = a'
      · subst he
        have : x = l := h.distinct x l a hxa ha
        subst this
        rw [kindOf_of_fn hfn] at hxk; cases hxk
      · simp only [he, ↓reduceIte]; exact ⟨w, hw, hwk⟩
  · intro l' hl' hf'
    rw [has_setOps i l l' hsz] at hl'
    by_cases he : l = l'
    · subst he
      exact ⟨a, r, ha, by simp [heap_storeCell s a a r hasz], hr,
        hko.mono (fun _ x _ _ _ _ hx hxa => ⟨hxa, has_setOps_mono hsz hx⟩)
          fun _ _ _ hC => hC.storeCell h ha hasz hiS hvS⟩
    · simp only [he, ↓reduceIte] at hl'
      obtain ⟨a', v', ha', hv', hvk, hko'⟩ := h.fns l' hl' hf'
      refine ⟨a', v', ha', ?_, hvk, hko'.mono (fun _ x _ _ _ _ hx hxa =>
        ⟨hxa, has_setOps_mono hsz hx⟩) fun _ _ _ hC => hC.storeCell h ha hasz hiS hvS⟩
      rw [heap_storeCell s a a' r hasz]
      have : a ≠ a' := fun hh => he (h.distinct l l' a ha (hh ▸ ha'))
      simp only [this, ↓reduceIte]; exact hv'

/-- An assignment of a function value to a whole function local: the rvalue gives a
function value of the sources of the local and a state with the invariant; the store
keeps the invariant, and the footprint is the frame. -/
theorem assign_fn_gen (env : Env) (tys : Tys) (bd : Body) (s : State) (f : Frame) (c i1 : Cells)
    (l : LocalId) (rv : Rvalue) (hcl : c.has l = true)
    (hfn : fnOf tys bd l = true) (hsz : l < i1.size)
    (hrv : Safe (evalRvalue env rv) s fun v s' =>
      FnVal (srcsOf tys bd l) v ∧ KeptOk tys bd f i1 (CapOk tys bd s' f i1 l) v ∧
        FrameInv tys bd s' f c i1 ∧ Foot f O s s') :
    Safe (execStmt env bd (.Assign ⟨l, #[]⟩ rv)) s fun _ s'' =>
      FrameInv tys bd s'' f c (i1.run (setOps l)) ∧ Foot f O s s'' := by
  have e : StateT.run (ExceptT.run (execStmt env bd (.Assign ⟨l, #[]⟩ rv))) s =
      StateT.run (ExceptT.run (evalRvalue env rv >>= fun v =>
        evalPlace ⟨l, #[]⟩ >>= fun p => load p >>= fun old => dropVal old >>= fun _ =>
          store p v)) s := rfl
  refine (safe_congr _ _ s _ e).mpr ?_
  refine safe_bind _ _ s _ _ hrv ?_
  rintro v s' ⟨hv, hko, hinv, hfoot⟩
  obtain ⟨a, ha⟩ := hinv.cell l hcl
  obtain ⟨-, old, ho, hflat⟩ := hinv.live l a ha
  unfold Safe
  simp only [run_bind, evalPlace, deepFuel_succ,
    run_evalPlace_local s' f l a 99999 hinv.top (plain_of_inv hinv ha),
    run_load s' a old ho, run_dropVal_flat old s' (hflat.flat (vecOf_of_fn hfn) (ownOf_of_fn hfn)),
    run_store_cell s' a old v ho]
  exact ⟨fn_store_inv hinv l a ha hfn v hv hko hsz, foot_trans hfoot (foot_storeCell f s' l a v ha)⟩

/-- An rvalue of `fnRvOk`: no UB, a function value of the sources of `l`, the invariant
with the init ops of the rvalue, and a footprint in the frame. -/
theorem fn_rv_step (env : Env) {tys : Tys} {bd : Body} {s : State} {f : Frame} {c i : Cells}
    (hinv : FrameInv tys bd s f c i) (hlt : ∀ a, IsCell s a → a < s.heap.size) (l : LocalId)
    (rv : Rvalue) (h : fnRvOk tys bd i l rv = true) (hclo : CloOk env rv) :
    Safe (evalRvalue env rv) s fun v s' =>
      FnVal (srcsOf tys bd l) v ∧
        KeptOk tys bd f (i.run rv.initOps) (CapOk tys bd s' f (i.run rv.initOps) l) v ∧
        FrameInv tys bd s' f c (i.run rv.initOps) ∧ Foot f O s s' := by
  cases rv with
  | Use o =>
    cases o with
    | Const cst =>
      cases cst with
      | Fn fn t =>
        simp only [fnRvOk, Bool.and_eq_true, List.contains_iff_mem] at h
        unfold Safe
        simp only [evalRvalue, readOperand, run_pure]
        exact ⟨.inl ⟨fn, rfl, h.2⟩, trivial,
          by simpa [Rvalue.initOps, Operand.initOps, Cells.run] using hinv, foot_refl f s⟩
      | _ => simp [fnRvOk] at h
    | Copy p =>
      obtain ⟨x, px⟩ := p
      simp only [fnRvOk, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at h
      obtain ⟨⟨⟨⟨⟨hp, -⟩, hfx⟩, hi⟩, hsub⟩, htg⟩ := h
      have hp' : px = #[] := by simpa using hp
      subst hp'
      obtain ⟨a, v, ha, hv, hfv, hko⟩ := hinv.fns x hi hfx
      unfold Safe
      have e : evalRvalue env (.Use (.Copy ⟨x, #[]⟩)) = readOperand (.Copy ⟨x, #[]⟩) := rfl
      rw [e, run_readOperand_copy s f x a v hinv.top (plain_of_inv hinv ha) hv]
      have hops : i.run (Rvalue.initOps (.Use (.Copy ⟨x, #[]⟩))) = i :=
        run_usesOnly i _ (by
          intro op hop
          simp [Rvalue.initOps, Operand.initOps, Place.readOps] at hop
          exact ⟨x, hop⟩)
      rw [hops]
      exact ⟨hfv.mono hsub, hko.mono (fun _ _ _ _ _ _ hx hxa => ⟨hxa, hx⟩)
        fun _ _ _ hC => hC.retarget htg, hinv, foot_refl f s⟩
    | Move p =>
      obtain ⟨x, px⟩ := p
      simp only [fnRvOk, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at h
      obtain ⟨⟨⟨⟨⟨⟨hp, -⟩, hfx⟩, hi⟩, hsub⟩, htg⟩, hfree⟩ := h
      have hp' : px = #[] := by simpa using hp
      subst hp'
      obtain ⟨a, v, ha, hv, hfv, hko⟩ := hinv.fns x hi hfx
      obtain ⟨hinv', hfoot⟩ := kill_inv (O := O) hinv x hi a ha hfree (.inl (notFits_of_fn hfx))
      unfold Safe
      have e : evalRvalue env (.Use (.Move ⟨x, #[]⟩)) = readOperand (.Move ⟨x, #[]⟩) := rfl
      rw [e, run_readOperand_move s f x a v hinv.top (plain_of_inv hinv ha) hv]
      have hops : Rvalue.initOps (.Use (.Move ⟨x, #[]⟩)) = Operand.initOps (.Move ⟨x, #[]⟩) := rfl
      rw [hops, run_kill_use]
      refine ⟨hfv.mono hsub, hko.mono (fun _ y _ _ _ hky hy hya => ⟨hya, ?_⟩)
        fun _ _ _ hC => (hC.storeCell hinv ha (addr_lt hinv ha)
          (fun y hy hne => by rw [has_kill i x y (lt_of_has hi)] at hy; simpa [Ne.symm hne] using hy)
          (fun hv => by rw [vecOf_of_fn hfx] at hv; cases hv)).retarget htg, hinv', hfoot⟩
      have hyx : y ≠ x := by
        obtain ⟨e', he'⟩ := hky
        intro e; subst e; rw [fnOf_of_fits he'] at hfx; cases hfx
      rw [has_kill i x y (lt_of_has hi)]; simp [Ne.symm hyx, hy]
  | Aggregate k ops =>
    cases k with
    | Closure cl =>
      simp only [fnRvOk, Bool.and_eq_true, List.contains_iff_mem] at h
      obtain ⟨⟨-, hops⟩, hm⟩ := h
      obtain ⟨d, hd, hz, hmode⟩ := hclo cl ops rfl
      have hLlen : (d.captures.toList.zip ops.toList).length = ops.size := by simp [hz]
      have hsnd : (d.captures.toList.zip ops.toList).map Prod.snd = ops.toList :=
        List.map_snd_zip (by simp [hz])
      have hL2 : ∀ (j : Nat) (hj : j < (d.captures.toList.zip ops.toList).length),
          (d.captures.toList.zip ops.toList)[j].2 = ops[j]'(hLlen ▸ hj) := by
        intro j hj; simp
      -- The cell of a local of a field shape with a value.
      have hcellOf : ∀ (x : LocalId) (e : EnvF), i.has x = true → LocalFits tys bd x e →
          ∃ a, f.cells[x]? = some (some a) := by
        intro x e hi hk
        cases e with
        | val k =>
          obtain ⟨a, -, -, ha, -, -, -⟩ := hinv.init x hi (refKindOf_of_kind hk)
            (vecOf_of_kind hk) (vrefOf_of_kind hk) (ownOf_of_kind hk) (fnOf_of_kind hk)
          exact ⟨a, ha⟩
        | ref k =>
          have hk' : refKindOf tys bd x = some k := hk
          obtain ⟨a, -, ha, -, -⟩ := hinv.refs x hi (by simp [hk'])
          exact ⟨a, ha⟩
        | vref k =>
          have hk' : vrefOf tys bd x = some k := hk
          obtain ⟨a, -, ha, -, -⟩ := hinv.vrefs x hi (by simp [hk'])
          exact ⟨a, ha⟩
      -- Each capture passes `CapPre`.
      have hpre : ∀ p ∈ d.captures.toList.zip ops.toList, CapPre tys bd f i p := by
        intro p hp
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hp
        have hjo : j < ops.size := hLlen ▸ hj
        have h2 := hL2 j hj
        rcases hmode _ hp with ⟨hk, x, hx⟩ | ⟨hk, r, hr⟩
        · rcases cloOpsOk_at hops j hjo with ⟨x', e, he, hi, hc, hfit, -⟩ | ⟨r', e, he, -⟩
          · rw [hx, he] at h2; cases h2
            obtain ⟨a, ha⟩ := hcellOf x e hi hfit
            exact .inl ⟨hk, x, a, hx, ha, keptL_of_capL hc⟩
          · rw [hx, he] at h2; cases h2
        · rcases cloOpsOk_at hops j hjo with ⟨x', e, he, -⟩ | ⟨r', e, he, hi, hkl, hfr, -, hre, -⟩
          · rw [hr, he] at h2; cases h2
          · rw [hr, he] at h2; cases h2
            exact .inr ⟨hk, r, hr, by simp [hre], hkl, hfr, hi⟩
      have hnd : ((d.captures.toList.zip ops.toList).flatMap (fun p => p.2.moved)).Nodup := by
        have := cloOpsOk_nodup hops
        rw [← hsnd, List.flatMap_map] at this
        exact this
      have hinit : i.run (Rvalue.initOps (.Aggregate (.Closure cl) ops)) =
          i.run ((d.captures.toList.zip ops.toList).flatMap (fun p => p.2.initOps)) := by
        simp only [Rvalue.initOps, operandsInit]
        conv => lhs; rw [← hsnd]
        rw [List.flatMap_map]
      have ho : ∀ p ∈ d.captures.toList.zip ops.toList,
          (p.1.mode = .Kept ∧ ∃ x a, p.2 = .Copy ⟨x, #[]⟩ ∧ PlainLocal f x a) ∨
          (p.1.mode = .ByRef ∧ ∃ r a, p.2 = .Move ⟨r, #[]⟩ ∧ PlainLocal f r a ∧
            ∃ v, s.heap[a]? = some (some v)) := by
        intro p hp
        rcases hpre p hp with ⟨hk, x, a, hx, ha, -⟩ | ⟨hk, r, hr, hrv, -, -, hri⟩
        · exact .inl ⟨hk, x, a, hx, plain_of_inv hinv ha⟩
        · obtain ⟨ar, v, har, hv, -⟩ := hinv.vrefs r hri hrv
          exact .inr ⟨hk, r, ar, hr, plain_of_inv hinv har, v, hv⟩
      unfold Safe
      have e : evalRvalue env (.Aggregate (.Closure cl) ops) = mkClosure env cl ops.toList := rfl
      rw [e, run_mkClosure_cap env s f cl d ops.toList hinv.top hd (by simpa using hz) ho, hinit]
      obtain ⟨hinv', hfoot, hlen, hcells, -, -⟩ :=
        inv_capFold (O := O) _ s i hinv hlt hpre hnd
      -- A moved local is not kept.
      have hmvk : ∀ y ∈ ops.toList.flatMap Operand.moved, keptL bd y = false := by
        intro y hy
        obtain ⟨o, ho', hy⟩ := List.mem_flatMap.mp hy
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ho'
        rw [Array.length_toList] at hj
        rcases cloOpsOk_at hops j hj with ⟨x, e, he, -⟩ | ⟨r, e, he, -, hkl, -⟩
        · simp [Array.getElem_toList, he, Operand.moved] at hy
        · simp only [Array.getElem_toList, he, Operand.moved, List.mem_singleton] at hy
          subst hy; exact hkl
      refine ⟨.inr ⟨cl, _, f.henv, rfl, hm⟩, ⟨?_, fun j hj => ?_⟩, hinv', hfoot⟩
      · rw [hlen, hLlen]; exact cloOpsOk_size hops
      · have hjL : j < (d.captures.toList.zip ops.toList).length := hlen ▸ hj
        have hjo : j < ops.size := hLlen ▸ hjL
        have h2 := hL2 j hjL
        rcases hcells j hjL hj with ⟨-, x, hx, hxa⟩ | ⟨-, r, v, hr, hcp, hv, hra⟩
        · rcases cloOpsOk_at hops j hjo with ⟨x', e, he, hi, hc, hfit, hf⟩ | ⟨r', e, he, -⟩
          · rw [hx, he] at h2; cases h2
            refine .inl ⟨x, e, hc, hxa, ?_, hfit, hf⟩
            rw [← hinit]
            exact has_initOps x ops.toList i (fun y hy e' => by
              subst e'
              have := keptL_of_capL hc
              rw [hmvk y hy] at this; cases this) hi
          · rw [hx, he] at h2; cases h2
        · rcases cloOpsOk_at hops j hjo with ⟨x', e, he, -⟩ | ⟨r', e, he, -, -, -, hf, hre, hsub⟩
          · rw [hr, he] at h2; cases h2
          · rw [hr, he] at h2; cases h2
            exact .inr (.inr ⟨hcp, e, r, v, hf, hre, hsub, hv, hra⟩)
    | _ => simp [fnRvOk] at h
  | _ => simp [fnRvOk] at h

/-- An assignment of an rvalue of `fnRvOk` to a whole function local with a cell: no
UB, the frame invariant with the init ops of the statement, and a footprint in the
frame. -/
theorem fn_assign_step (env : Env) {tys : Tys} {bd : Body} {s : State} {f : Frame}
    {c i : Cells} (hinv : FrameInv tys bd s f c i) (hlt : ∀ a, IsCell s a → a < s.heap.size)
    (l : LocalId) (rv : Rvalue)
    (hcl : c.has l = true) (hsz : l < i.size) (h : fnRvOk tys bd i l rv = true)
    (hclo : CloOk env rv) :
    Safe (execStmt env bd (.Assign ⟨l, #[]⟩ rv)) s fun _ s' =>
      FrameInv tys bd s' f c (i.run (StmtKind.initOps (.Assign ⟨l, #[]⟩ rv))) ∧
        Foot f O s s' := by
  have hops : StmtKind.initOps (.Assign ⟨l, #[]⟩ rv) = rv.initOps ++ setOps l := by
    simp [StmtKind.initOps, Place.writeOps]
  have hrun : i.run (rv.initOps ++ setOps l) = (i.run rv.initOps).run (setOps l) := by
    simp only [Cells.run, List.foldl_append]
  rw [hops, hrun]
  exact assign_fn_gen env tys bd s f c _ l rv hcl (fnRvOk_fn h) (by rw [size_run]; exact hsz)
    (fn_rv_step env hinv hlt l rv h hclo)

end Weft.Safety
