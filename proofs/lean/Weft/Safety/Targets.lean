/-
Shared references to whole locals (Track M, stage M6 part 1): the targets of the
reference locals and the invalidation check.

`refKindOf` gives the shape `k` of a local of type `&T`, where `T` has the value
shape `k`. `targets` gives, for each reference local, the locals that it can point
to: a flow-insensitive fixpoint over the assignments of the body (`r = &x`,
`r = copy r'`, `r = move r'`). `refsTo bd x` are the reference locals that can point
to `x`.

The invalidation check (`invalOk`): at an op that ends the value or the cell of a
local `x` (a move of `x`, `Dead x`, `Live x`), no reference local that can point to
`x` has a value. The init state is flow-sensitive, so `Dead r` before `Dead x` is
enough. See `docs/plan/lean-soundness.md` 4.4a.
-/
import Weft.Safety.Frame

namespace Weft.Safety

open Weft.Sem Weft.IR

/-- A tuple or a struct shape. -/
def VTy.isAgg : VTy → Bool
  | .tuple _ | .strct _ _ | .lin _ _ => true
  | _ => false

mutual
/-- Each `Vec` part has a flat element shape, and no enum has a `Vec` part. -/
def VTy.ownOk : VTy → Bool
  | .tuple ks | .strct _ ks | .lin _ ks => ownOks ks
  | .enm _ kss => noVecss kss
  | .vec e => decide e.flat
  | _ => true
def ownOks : List VTy → Bool
  | [] => true
  | k :: ks => k.ownOk && ownOks ks
end

mutual
/-- The shape has a `Vec` part outside enums: each value of the shape holds a `Vec`
(stage O4). -/
def VTy.vecPart : VTy → Bool
  | .vec _ => true
  | .tuple ks | .strct _ ks | .lin _ ks => vecParts ks
  | _ => false
def vecParts : List VTy → Bool
  | [] => false
  | k :: ks => k.vecPart || vecParts ks
end

/-- The target shape of a receiver: a `Vec` with flat elements of depth below
`flatDepth`, or an owning shape with a `Vec` part outside enums (stage O4). -/
def VTy.heavy (k : VTy) : Prop :=
  (∃ e, k = .vec e ∧ e.flat ∧ e.depth < flatDepth) ∨ (∃ e, k = .vec e ∧ e.elemH) ∨
    (k.isAgg = true ∧ k.depth ≤ flatDepth ∧ k.ownOk = true ∧ k.vecPart = true)

instance (k : VTy) : Decidable k.heavy :=
  match k with
  | .vec e => decidable_of_iff ((e.flat ∧ e.depth < flatDepth) ∨ e.elemH) (by simp [VTy.heavy, VTy.isAgg])
  | .int | .bool | .unit | .str | .dur | .cap _ | .kont | .scp | .tsk _ | .enm _ _ | .rng =>
    isFalse (by simp [VTy.heavy, VTy.isAgg])
  | .tuple ks => decidable_of_iff ((VTy.tuple ks).depth ≤ flatDepth ∧ (VTy.tuple ks).ownOk = true ∧
      (VTy.tuple ks).vecPart = true) (by simp [VTy.heavy, VTy.isAgg])
  | .strct a ks => decidable_of_iff ((VTy.strct a ks).depth ≤ flatDepth ∧
      (VTy.strct a ks).ownOk = true ∧ (VTy.strct a ks).vecPart = true) (by simp [VTy.heavy, VTy.isAgg])
  | .lin a ks => decidable_of_iff ((VTy.lin a ks).depth ≤ flatDepth ∧
      (VTy.lin a ks).ownOk = true ∧ (VTy.lin a ks).vecPart = true) (by simp [VTy.heavy, VTy.isAgg])

theorem VTy.heavy.vecPart {k : VTy} (h : k.heavy) : k.vecPart = true := by
  rcases h with ⟨e, rfl, -⟩ | ⟨e, rfl, -⟩ | h
  · rfl
  · rfl
  · exact h.2.2.2

mutual
theorem noVec_of_vecPart : ∀ k : VTy, k.vecPart = true → k.noVec = false
  | .vec _, _ => rfl
  | .tuple ks, h | .strct _ ks, h => by
    simp only [VTy.vecPart] at h; simpa [VTy.noVec] using noVecs_of_vecParts ks h
  | .lin _ _, _ => rfl
  | .int, h | .bool, h | .unit, h | .str, h | .dur, h | .cap _, h | .kont, h | .scp, h
  | .tsk _, h | .enm _ _, h | .rng, h => by simp [VTy.vecPart] at h
theorem noVecs_of_vecParts : ∀ ks : List VTy, vecParts ks = true → noVecs ks = false
  | [], h => by simp [vecParts] at h
  | k :: ks, h => by
    simp only [vecParts, Bool.or_eq_true] at h
    rcases h with h | h
    · simp [noVecs, noVec_of_vecPart k h]
    · simp [noVecs, noVecs_of_vecParts ks h]
end

/-- A heavy shape is not flat. -/
theorem VTy.heavy.notFlat {k : VTy} (h : k.heavy) : ¬ k.flat := fun hf => by
  have := noVec_of_vecPart k h.vecPart
  rw [hf.2] at this; cases this

/-- The shape of the target of local `l`, if `l` is of type `&T` and `T` has a value
shape of depth at most `flatDepth`. -/
def refKindOf (tys : Tys) (bd : Body) (l : LocalId) : Option VTy :=
  match bd.locals[l]? with
  | some d =>
    match STy.unfold tys 64 (.mk d.ty []) with
    | some (.Ref t, env) =>
      match vtyOf tys 16 (.mk t env) with
      | some k => if k.flat then some k else none
      | none => none
    | _ => none
  | none => none

/-- The shape `e` of the elements of the slice of a slice reference local `l` (stage C2):
`l` is of type `&Slice(T)` and `T` has the flat value shape `e`. -/
def srefOf (tys : Tys) (bd : Body) (l : LocalId) : Option VTy :=
  match bd.locals[l]? with
  | some d =>
    match STy.unfold tys 64 (.mk d.ty []) with
    | some (.Ref t, env) =>
      match STy.unfold tys 64 (.mk t env) with
      | some (.Slice u, env') =>
        match vtyOf tys 16 (.mk u env') with
        | some k => if k.flat then some k else none
        | none => none
      | _ => none
    | _ => none
  | none => none

/-- The target shape `k` of a receiver local `l`: `l` is of type `&T` and `T` has the
heavy shape `k` (`VTy.heavy`). A receiver of `Vec.push` and `Vec.len` has a shape
`.vec e` (M6 part 4); a reference to a struct or a tuple with a `Vec` part has an owning
shape (stage O4). -/
def vrefOf (tys : Tys) (bd : Body) (l : LocalId) : Option VTy :=
  match bd.locals[l]? with
  | some d =>
    match STy.unfold tys 64 (.mk d.ty []) with
    | some (.Ref t, env) =>
      match vtyOf tys 16 (.mk t env) with
      | some k => if k.heavy then some k else none
      | none => none
    | _ => none
  | none => none

theorem vrefOf_heavy {tys : Tys} {bd : Body} {l : LocalId} {k : VTy}
    (h : vrefOf tys bd l = some k) : k.heavy := by
  unfold vrefOf at h
  split at h
  · split at h
    · split at h
      · split at h
        · rename_i hc; cases h; exact hc
        · cases h
      · cases h
    · cases h
  · cases h

/-- The flat elements of the target of a receiver of `Vec.push` have a depth below
`flatDepth`. A receiver can also have a target with heavy elements (stage NB). -/
theorem vrefOf_depth {tys : Tys} {bd : Body} {l : LocalId} {e : VTy}
    (h : vrefOf tys bd l = some (.vec e)) (hf : e.flat) : e.flat ∧ e.depth < flatDepth := by
  rcases vrefOf_heavy h with ⟨e', he, h⟩ | ⟨e', he, hh⟩ | ⟨h, -⟩
  · cases he; exact h
  · cases he; exact absurd (hf.2.symm.trans hh.2.2) (by simp)
  · cases h

/-- A receiver local has no value shape. -/
theorem kindOf_of_vref {tys : Tys} {bd : Body} {l : LocalId} {k : VTy}
    (h : vrefOf tys bd l = some k) : kindOf tys bd l = none := by
  unfold vrefOf at h
  unfold kindOf
  split at h
  · rename_i d hd
    rw [hd]
    split at h
    · rename_i t env hu
      simp only [vtyOf, hu]
    · cases h
  · cases h

/-- A receiver local is not a `Vec`. -/
theorem vecOf_of_vref {tys : Tys} {bd : Body} {l : LocalId} {k : VTy}
    (h : vrefOf tys bd l = some k) : vecOf tys bd l = none := by
  unfold vrefOf at h
  unfold vecOf
  split at h
  · rename_i d hd
    rw [hd]
    split at h
    · rename_i t env hu
      simp only [vtyOf, hu]
    · cases h
  · cases h

/-- A receiver local is not a reference local of a flat target. -/
theorem refKindOf_of_vref {tys : Tys} {bd : Body} {l : LocalId} {k : VTy}
    (h : vrefOf tys bd l = some k) : refKindOf tys bd l = none := by
  unfold vrefOf at h
  unfold refKindOf
  split at h
  · split at h
    · rename_i t env hu
      split at h
      · rename_i e he
        split at h
        · rename_i hh; simp [hh.notFlat]
        · cases h
      · cases h
    · cases h
  · cases h

theorem vrefOf_of_kind {tys : Tys} {bd : Body} {l : LocalId} {k : VTy}
    (h : kindOf tys bd l = some k) : vrefOf tys bd l = none := by
  cases hr : vrefOf tys bd l with
  | none => rfl
  | some k' => rw [kindOf_of_vref hr] at h; cases h

theorem vrefOf_of_vec {tys : Tys} {bd : Body} {l : LocalId} {k : VTy}
    (h : vecOf tys bd l = some k) : vrefOf tys bd l = none := by
  cases hr : vrefOf tys bd l with
  | none => rfl
  | some k' => rw [vecOf_of_vref hr] at h; cases h

theorem vrefOf_of_ref {tys : Tys} {bd : Body} {l : LocalId} {k : VTy}
    (h : refKindOf tys bd l = some k) : vrefOf tys bd l = none := by
  cases hr : vrefOf tys bd l with
  | none => rfl
  | some k' => rw [refKindOf_of_vref hr] at h; cases h

theorem vref_false_of_ref {tys : Tys} {bd : Body} {l : LocalId}
    (h : (refKindOf tys bd l).isSome = true) : (vrefOf tys bd l).isSome = false := by
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp h
  rw [vrefOf_of_ref hk]; rfl

/-- A local of a reference type has no value shape. -/
theorem kindOf_of_ref {tys : Tys} {bd : Body} {l : LocalId} {k : VTy}
    (h : refKindOf tys bd l = some k) : kindOf tys bd l = none := by
  unfold refKindOf at h
  unfold kindOf
  split at h
  · rename_i d hd
    rw [hd]
    split at h
    · rename_i t env hu
      simp only [vtyOf, hu]
    · cases h
  · cases h

/-- A local of a reference type is not a `Vec`. -/
theorem vecOf_of_ref {tys : Tys} {bd : Body} {l : LocalId} {k : VTy}
    (h : refKindOf tys bd l = some k) : vecOf tys bd l = none := by
  unfold refKindOf at h
  unfold vecOf
  split at h
  · rename_i d hd
    rw [hd]
    split at h
    · rename_i t env hu
      simp only [vtyOf, hu]
    · cases h
  · cases h

theorem refKindOf_of_kind {tys : Tys} {bd : Body} {l : LocalId} {k : VTy}
    (h : kindOf tys bd l = some k) : refKindOf tys bd l = none := by
  cases hr : refKindOf tys bd l with
  | none => rfl
  | some k' => rw [kindOf_of_ref hr] at h; cases h

/-- The projection `*` of a reference only. -/
def isDerefRef : List Proj → Bool
  | [.Deref .Ref] => true
  | _ => false

theorem isDerefRef_eq {ps : List Proj} (h : isDerefRef ps = true) : ps = [.Deref .Ref] := by
  unfold isDerefRef at h
  split at h
  · rfl
  · cases h

/-- Local `l` has a function type. -/
def fnOf (tys : Tys) (bd : Body) (l : LocalId) : Bool :=
  match bd.locals[l]? with
  | some d =>
    match STy.unfold tys 64 (.mk d.ty []) with
    | some (.Fn _, _) => true
    | _ => false
  | none => false

/-- Local `l` of body `bd` can be a kept capture: the operand `copy l` of a closure
aggregate of the body (M7 part 2). A kept capture sets the `kept` flag of the cell of
`l`, so `Dead l` keeps the cell. -/
def keptL (bd : Body) (l : LocalId) : Bool :=
  bd.blocks.any fun blk => blk.stmts.any fun st =>
    match st.kind with
    | .Assign _ (.Aggregate (.Closure _) ops) =>
      ops.any fun o => match o with
        | .Copy p => p.local == l
        | _ => false
    | _ => false

/-- Local `l` of body `bd` is an upvar local: its cell is a cell of the site. -/
def upvarL (bd : Body) (l : LocalId) : Bool :=
  match bd.locals[l]?.map (·.kind) with
  | some (LocalKind.Upvar _) => true
  | _ => false

/-- A flat terminator (stage EL): it runs no other code, so no other frame runs while the
frame waits. -/
def flatTerm : TermKind → Bool
  | .Goto _ | .Switch _ _ _ | .Return | .UnwindExit | .Unreachable | .Assert _ _ _
  | .IterNext _ _ _ _ => true
  | _ => false

/-- The destinations of the next steps of iterators in body `bd` (stage EL). -/
def erefSrc (bd : Body) : List LocalId :=
  bd.blocks.toList.filterMap fun blk => match blk.term.kind with
    | .IterNext _ ⟨d, _⟩ _ _ => some d
    | _ => none

/-- The copies and moves of a whole local to a whole local in body `bd`: `(r, r')` for
`r = r'` (stage EL). -/
def copyEdges (bd : Body) : List (LocalId × LocalId) :=
  bd.blocks.toList.flatMap fun blk => blk.stmts.toList.filterMap fun st => match st.kind with
    | .Assign ⟨r, p⟩ (.Use (.Copy ⟨r', p'⟩)) | .Assign ⟨r, p⟩ (.Use (.Move ⟨r', p'⟩)) =>
      if p.isEmpty && p'.isEmpty then some (r, r') else none
    | _ => none

/-- The locals that get a value of a local of `S` through the edges `es`, in `k` rounds. -/
def erefReach (es : List (LocalId × LocalId)) : Nat → List LocalId → List LocalId
  | 0, S => S
  | k + 1, S => erefReach es k (S ++ es.filterMap fun (r, r') =>
      if S.contains r' && !S.contains r then some r else none)

/-- Local `d` can hold an element reference (stage EL): it is the destination of the next
step of an iterator, or it gets a copy of such a local, and it is not a kept capture or an
upvar local. For elements that are not scalars, the next step gives a reference into the
buffer. A callee can change each buffer of the frame, so no element reference has a value at
a call (`erefFree`). The checks do not trust the closure of `erefReach`: a copy of a local
that can hold an element reference asks the same of its destination (`refRvOk`). -/
def erefL (bd : Body) (d : LocalId) : Bool :=
  (erefReach (copyEdges bd) bd.locals.size (erefSrc bd)).contains d && !keptL bd d &&
    !upvarL bd d

theorem erefL_kept {bd : Body} {d : LocalId} (h : keptL bd d = true) : erefL bd d = false := by
  simp [erefL, h]

/-- Local `p` is a parameter that body `bd` only reads (stage C2): no assignment writes
through it or to it, no rvalue borrows from it, and each terminator of the body is flat
(`flatTerm`: no call and no other code runs). -/
def roP (bd : Body) (p : LocalId) : Bool :=
  (match bd.locals[p]?.map (·.kind) with
    | some (LocalKind.Param _) => true
    | _ => false) &&
  bd.blocks.all fun blk =>
    flatTerm blk.term.kind &&
    blk.stmts.all fun st => match st.kind with
      | .Assign ⟨l, _⟩ rv => l != p && (match rv with
        | .Ref ⟨x, _⟩ => x != p
        | _ => true)
      | _ => true

/-- The sources of item references in body `bd` (stage C2): the destinations of the calls of
function items (the checks take only `par_item` there), and the parameters of a reference
shape that the body only reads (`roP`). -/
def irefSrc (tys : Tys) (bd : Body) : List LocalId :=
  (bd.blocks.toList.filterMap fun blk => match blk.term.kind with
    | .Call (.Fn _ _) _ ⟨d, _⟩ _ _ _ => some d
    | _ => none) ++
  (List.range bd.locals.size).filter fun p => (refKindOf tys bd p).isSome && roP bd p

/-- Local `d` can hold an item reference (stage C2): a reference into a buffer of a cell of
a parent task that waits at its `fork` mark (`ForkHeld`). It is a source of `irefSrc`, or
it gets a copy of such a local, and it is not a kept capture or an upvar local. No step of
this task changes that buffer, so an item reference can have a value at a call. -/
def irefL (tys : Tys) (bd : Body) (d : LocalId) : Bool :=
  (erefReach (copyEdges bd) bd.locals.size (irefSrc tys bd)).contains d && !keptL bd d &&
    !upvarL bd d

theorem irefL_kept {tys : Tys} {bd : Body} {d : LocalId} (h : keptL bd d = true) :
    irefL tys bd d = false := by
  simp [irefL, h]

theorem irefL_upvar {tys : Tys} {bd : Body} {d : LocalId} (h : upvarL bd d = true) :
    irefL tys bd d = false := by
  simp [irefL, h]

theorem erefL_upvar {bd : Body} {d : LocalId} (h : upvarL bd d = true) : erefL bd d = false := by
  simp [erefL, h]

/-- The shape of the elements of an iterator local `l` over the elements of a `Vec`
(stage E2): `l` has an iterator type, and some assignment gives it the elements of a place
(`iterElems`). -/
def itrOf (tys : Tys) (bd : Body) (l : LocalId) : Option VTy :=
  match bd.locals[l]? with
  | some d =>
    match STy.unfold tys 64 (.mk d.ty []) with
    | some (.Iter t, env) =>
      if iterElems bd l then
        match vtyOf tys 16 (.mk t env) with
        | some k => some k
        | none => match STy.unfold tys 64 (.mk t env) with
          | some (.Ref t', env') => match vtyOf tys 16 (.mk t' env') with
            | some k => if k.flat then some k else none
            | none => none
          | _ => none
      else none
    | _ => none
  | none => none

/-- The path of a list of `Field` steps only. -/
def fieldPath : List Proj → Option (List Nat)
  | [] => some []
  | .Field j :: r => (fieldPath r).map (j :: ·)
  | _ => none

/-- The path of `*` of a reference, then `Field` steps only. -/
def derefPath : List Proj → Option (List Nat)
  | .Deref .Ref :: r => fieldPath r
  | _ => none

/-- A source of the value of a reference local: the address of a local, or the value
of another reference local. -/
inductive RefSrc where
  | addr (x : LocalId)
  | copy (r : LocalId)

/-- The sources of the reference locals of a body: each assignment of a whole
reference local from `&x.ps` of a local (`Field` steps only), or from a copy or a move
of a whole reference local, or from `&(*r').ps` of a whole reference local (a copy of
`r'`). A function local gets the sources of a function local that it copies or moves,
and of each receiver that its closure aggregate moves (a `ByRef` capture, M7 part 3). An
iterator over the elements of a place `x.ps` or `(*x).ps` points to `x`, or to the targets
of `x` (stage E2). An element reference that the next step of an iterator gives points to
the targets of the iterator (stage EL). -/
def refEdges (tys : Tys) (bd : Body) : List (LocalId × RefSrc) :=
  bd.blocks.toList.flatMap fun blk => (match blk.term.kind with
    | .IterNext ⟨it, _⟩ ⟨d, _⟩ _ _ => if (refKindOf tys bd d).isSome then [(d, .copy it)] else []
    | _ => []) ++ blk.stmts.toList.flatMap fun st =>
    match st.kind with
    | .Assign ⟨r, proj⟩ rv =>
      if proj.isEmpty && ((refKindOf tys bd r).isSome || (vrefOf tys bd r).isSome ||
          fnOf tys bd r || (itrOf tys bd r).isSome) then
        match rv with
        | .Iter (.Elems ⟨x, px⟩) =>
          if (px.toList.head?) matches some (.Deref .Ref) then [(r, .copy x)] else [(r, .addr x)]
        | .Ref ⟨x, px⟩ =>
          if (fieldPath px.toList).isSome then [(r, .addr x)]
          else if (derefPath px.toList).isSome then [(r, .copy x)] else []
        | .Use (.Copy ⟨r', p'⟩) | .Use (.Move ⟨r', p'⟩) =>
          if p'.isEmpty then [(r, .copy r')] else []
        | .Aggregate (.Closure _) ops => ops.toList.filterMap fun o =>
          match o with
          | .Move ⟨r', p'⟩ =>
            if p'.isEmpty && (vrefOf tys bd r').isSome then some (r, .copy r') else none
          | _ => none
        | _ => []
      else []
    | _ => []

/-- One round of the targets: each edge adds its source to the targets of its
reference local. -/
def targetsRound (es : List (LocalId × RefSrc)) (t : Array (List LocalId)) :
    Array (List LocalId) :=
  es.foldl (fun t (r, src) =>
    let add := match src with
      | .addr x => [x]
      | .copy r' => t.getD r' []
    t.modify r fun xs => (xs ++ add.filter (fun x => !xs.contains x))) t

/-- The targets of each reference local of a body (a fixpoint by rounds). -/
def targets (tys : Tys) (bd : Body) : Array (List LocalId) :=
  let es := refEdges tys bd
  let n := bd.locals.size
  let rec go : Nat → Array (List LocalId) → Array (List LocalId)
    | 0, t => t
    | k + 1, t => go k (targetsRound es t)
  go (n + 1) (Array.replicate n [])

/-- The reference locals that can point to `x`. -/
def refsTo (tg : Array (List LocalId)) (x : LocalId) : List LocalId :=
  (List.range tg.size).filter fun r => (tg.getD r []).contains x

/-- No reference local that can point to `x` has a value in init state `i`. -/
def freeOf (tg : Array (List LocalId)) (i : Cells) (x : LocalId) : Bool :=
  (refsTo tg x).all fun r => !i.has r

/-- No reference local that can point to `x` and is not a receiver (`vr`) has a value
in init state `i`. A receiver can keep a value after `Dead x` of its target: it is
not used then (`Vec.push` and `Vec.len` need a value in each target). -/
def freeOfR (tg : Array (List LocalId)) (vr : LocalId → Bool) (i : Cells) (x : LocalId) : Bool :=
  (refsTo tg x).all fun r => vr r || !i.has r

theorem not_targetR {tg : Array (List LocalId)} {vr : LocalId → Bool} {i : Cells} {x r : LocalId}
    (h : freeOfR tg vr i x = true) (hr : i.has r = true) (hv : vr r = false)
    (hx : x ∈ tg.getD r []) : False := by
  have hlt : r < tg.size := by
    rcases Nat.lt_or_ge r tg.size with h' | h'
    · exact h'
    · simp [Array.getD, Nat.not_lt.mpr h'] at hx
  unfold freeOfR refsTo at h
  rw [List.all_eq_true] at h
  have := h r (List.mem_filter.mpr ⟨List.mem_range.mpr hlt, List.elem_eq_true_of_mem hx⟩)
  rw [hr, hv] at this; cases this

theorem not_target {tg : Array (List LocalId)} {i : Cells} {x r : LocalId}
    (h : freeOf tg i x = true) (hr : i.has r = true) (hx : x ∈ tg.getD r []) : False := by
  have hlt : r < tg.size := by
    rcases Nat.lt_or_ge r tg.size with h' | h'
    · exact h'
    · simp [Array.getD, Nat.not_lt.mpr h'] at hx
  unfold freeOf refsTo at h
  rw [List.all_eq_true] at h
  have := h r (List.mem_filter.mpr ⟨List.mem_range.mpr hlt, List.elem_eq_true_of_mem hx⟩)
  rw [hr] at this; cases this

/-- The locals that an operand moves. -/
def _root_.Weft.IR.Operand.moved : Operand → List LocalId
  | .Move p => [p.local]
  | _ => []

def _root_.Weft.IR.Rvalue.moved : Rvalue → List LocalId
  | .Use o | .Unary _ _ o => o.moved
  | .Binary _ _ x y => x.moved ++ y.moved
  | .Aggregate _ ops | .Concat ops => ops.toList.flatMap Operand.moved
  | _ => []

/-- The invalidation check of a statement in init state `i`: each local that the
statement moves, or whose cell it starts or ends, has no reference with a value that
can point to it. -/
def invalOk (tg : Array (List LocalId)) (vr : LocalId → Bool) (i : Cells) : StmtKind → Bool
  | .Live x => freeOf tg i x
  | .Dead x => freeOfR tg vr i x
  | .Assign _ rv => rv.moved.all (freeOf tg i)
  | .Print ops => (ops.toList.flatMap Operand.moved).all (freeOf tg i)
  | .Drop p => freeOf tg i p.local
  | _ => true

/-- The invalidation check of a terminator in init state `i`. -/
def invalTermOk (tg : Array (List LocalId)) (i : Cells) : TermKind → Bool
  | .Switch on _ _ => on.moved.all (freeOf tg i)
  | .Call _ args _ _ _ _ => (args.toList.flatMap Operand.moved).all (freeOf tg i)
  | _ => true

end Weft.Safety
