/-
The steps of a body of the scalar fragment (Track M, stage M5).

`At` says that the top frame is at a statement or at the terminator of a block of a
body of the fragment, and that the frame invariant holds with the cell state and the
init state that the analyses give there. `step_at` shows that a step of the machine
from such a state has no UB and comes to such a state again, until the frame comes
to a `Return`.
-/
import Weft.Safety.Foot
import Weft.Safety.Term
import Weft.Safety.IxStmt

namespace Weft.Safety

open Weft.Sem Weft.IR

variable {O : Addr → Prop}

/-- A `Goto` in a body with no copy region moves the top frame to the start of the
block, and keeps the heap. -/
theorem goto_post (env : Env) (s : State) (f : Frame) (b : BlockId) (ht : TopIs s f)
    (hr : NoRegion env f.body) :
    Safe (goto env b) s fun _ s' =>
      TopIs s' { f with block := b, stmt := 0 } ∧ s'.heap = s.heap ∧ s'.kept = s.kept ∧
      s'.capture = s.capture ∧ s'.frames.tail = s.frames.tail ∧ s'.lins = s.lins ∧
        CalmP s s' ∧ (f.block < b → s'.flow = s.flow) := by
  obtain ⟨fs, hfs⟩ := ht
  unfold Safe goto enterBlock enterAt
  simp only [run_bind, run_top s f ⟨fs, hfs⟩, find_region_none env f f.block hr,
    find_region_none env f b hr, run_pure, setTop, run_modify, run_get]
  rw [hfs]
  by_cases hc : (decide (b ≤ f.block) && !f.chain && decide (s.quantumUsed ≥ env.quantum)) = true
  · simp only [hc, ↓reduceIte, run_modify]
    refine ⟨⟨fs, rfl⟩, trivial, trivial, trivial, rfl, by trivial, ⟨rfl, Or.inr rfl, contsSame_refl _,
      Nat.le_refl _⟩, fun h => ?_⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    exact absurd h (Nat.not_lt.mpr hc.1.1)
  · simp only [hc, Bool.false_eq_true, ↓reduceIte]
    exact ⟨⟨fs, rfl⟩, rfl, rfl, rfl, rfl, rfl, (calm_same rfl rfl).p, fun _ => rfl⟩

/-- The frame invariant holds for a frame with the same cells in a state with the
same heap. -/
theorem inv_move {tys : Tys} {bd : Body} {s s' : State} {f g : Frame} {c i : Cells}
    (h : FrameInv tys bd s f c i) (ht : TopIs s' g) (hc : g.cells = f.cells)
    (he : g.copyEnvs = f.copyEnvs) (hv : g.views = f.views)
    (hh : s'.heap = s.heap) (hk : s'.kept = s.kept) (hcp : s'.capture = s.capture)
    (htl : s'.frames.tail = s.frames.tail) (hli : s'.lins = s.lins := by lins_eq)
    (hct : ContsSame s s' := by conts_same) (hhv : g.henv = f.henv := by henv_eq)
    (hsc : ScopesKeep s s' := by scopes_le) (hle : g.lent = f.lent := by lent_eq)
    (hfh : ERefIn tys bd i →
      ∀ b, ForkHeld s b → ForkHeld s' b := by intro _; fork_held) :
    FrameInv tys bd s' g c i := by
  refine ⟨ht, h.noEnv.cells he hv (fun l a ha _ => .inl (by rw [← hc]; exact ha))
    (fun l a ha _ => by rw [← hc]; exact ha) (fun l hl => by rw [hle]; exact hl), ?_, ?_, ?_, ?_, ?_, ?_, ?_, h.csz,
    own_cells h.own hh hk hcp (fun a ha => Or.inl (isCell_same_top h.top ht hc htl ha hct))
      (by apply linsUp_of_eq; rw [hli]),
    (fun l hl hv0 => by rw [hc, hh]; exact h.vecs l hl hv0),
    vrefs_keep h hc (fun _ hr => hr) (fun _ a _ => keeps_of_eq (by rw [hh])) (.of_eq htl)
      (fun _ _ _ _ _ => keeps_of_eq (by rw [hh])),
    fun l k hl ho => by
      obtain ⟨a, v, ha, hv, hvk, hlv⟩ := h.owns l k hl ho
      exact ⟨a, v, by rw [hc]; exact ha, by rw [hh]; exact hv, hvk, linLive_of_eq hli hlv⟩,
    fun l hl ho => by
      obtain ⟨a, v, ha, hv, hfv, hko⟩ := h.fns l hl ho
      exact ⟨a, v, by rw [hc]; exact ha, by rw [hh]; exact hv, hfv,
        hko.mono (fun _ x _ _ _ _ hx hxa => ⟨by rw [hc]; exact hxa, hx⟩)
          fun _ _ _ hC => hC.keep (fun hcf => ⟨keeps_of_eq (by rw [hh]), by rw [hcp]; exact hcf⟩)
            (fun _ _ _ => ⟨by rw [hc], fun _ _ hxi hold => by rw [hh]; exact hold hxi⟩)
            (.of_eq htl) (fun _ _ hb => .inl (by rw [← hc]; exact hb))
              (fun _ _ _ _ => keeps_of_eq (by rw [hh]))⟩,
    h.konts.keep (fun _ hl _ => hl) (fun _ _ _ => by rw [hc])
      (fun _ _ _ _ _ => keeps_of_eq (by rw [hh])) (Nat.le_of_eq hct.size.symm),
    h.scps.keep (fun _ hl _ => hl) (fun _ _ _ => by rw [hc])
      (fun _ _ _ _ _ => keeps_of_eq (by rw [hh])) hsc hhv,
    h.tsks.keep (fun _ hl _ => hl) (fun _ _ => by rw [hc])
      (fun _ _ _ _ => keeps_of_eq (by rw [hh])) (fun _ _ x => x) hsc,
    lent_mono h.lent (.of_eq htl) hle (fun l _ => by rw [hc]),
    fun l a v k ha hv hk hf => h.flatv l a v k (by rw [← hc]; exact ha) (by rw [← hh]; exact hv) hk hf,
    itrs_keep h hc (fun _ hr => hr) (fun _ _ _ => keeps_of_eq (by rw [hh])) (.of_eq htl)
      fun _ _ _ _ _ => keeps_of_eq (by rw [hh]),
    srefs_keep h hc (fun _ hr => hr) (fun _ _ _ => keeps_of_eq (by rw [hh]))
      (fun _ hx => ⟨keeps_of_eq (by rw [hh]), by rw [hcp]; exact hx⟩)
      (fun _ _ _ _ _ => ⟨by rw [hh], fun _ _ => by rw [hh]⟩) hfh,
    kmall_keep h.kmall h.kmall_lt (fun l a ha => by rw [← hc]; exact ha)
      (fun _ _ _ => keeps_of_eq (by rw [hh])) hct.kmine⟩
  · intro l a ha; rw [hc] at ha; rw [hh, hk]; exact h.live l a ha
  · intro l₁ l₂ a h₁ h₂; rw [hc] at h₁ h₂; exact h.distinct l₁ l₂ a h₁ h₂
  · intro l hl; rw [hc]; exact h.cell l hl
  · intro l hl hn hvn hvr ho hf hkt hsct htkt hitr hsr; rw [hc, hh]; exact h.init l hl hn hvn hvr ho hf hkt hsct htkt hitr hsr
  · intro l hl hr
    obtain ⟨a, v, ha, hv, hra⟩ := h.refs l hl hr
    exact ⟨a, v, by rw [hc]; exact ha, by rw [hh]; exact hv, refAt_congr hh htl hc (fun he => hfh ⟨l, hl, .inl ⟨hr, he⟩⟩) hra⟩
  · rw [hh, hk]; exact h.ksz
  · rw [hc]; exact h.fsz

theorem has_of_sub {a c : Cells} (h : Cells.Sub a c) (l : LocalId) (hl : a.has l = true) :
    c.has l = true := by
  simp only [Cells.has, Array.getD] at hl
  split at hl
  · rename_i hlt; exact h.2 l hlt hl
  · cases hl

/-- The frame invariant holds for smaller cell and init states of the same size. -/
theorem inv_sub {tys : Tys} {bd : Body} {s : State} {f : Frame} {c i c' i' : Cells}
    (h : FrameInv tys bd s f c i) (hc : Cells.Sub c' c) (hi : Cells.Sub i' i)
    (hkc : keptClosed tys bd i' = true)
    (htc : ∀ l, tskOf tys bd l = true → c.has l = true → c'.has l = true) :
    FrameInv tys bd s f c' i' := by
  refine ⟨h.top, h.noEnv, h.live, h.distinct, ?_, ?_, ?_, h.ksz, ?_, ?_, h.own,
    (fun l hl => h.vecs l (has_of_sub hi l hl)), fun l hl hv => by
      obtain ⟨a, v, ha, hv', hr⟩ := h.vrefs l (has_of_sub hi l hl) hv
      exact ⟨a, v, ha, hv', hr.imp (fun hr => hr.mono fun y hy => has_of_sub hi y hy) id⟩,
    fun l k hl ho => h.owns l k (has_of_sub hi l hl) ho,
    fun l hl ho => by
      obtain ⟨a, v, ha, hv, hfv, hko⟩ := h.fns l (has_of_sub hi l hl) ho
      refine ⟨a, v, ha, hv, hfv, hko.mono (fun c x _ hex hcx _ hx hxa => ⟨hxa, ?_⟩)
        fun _ _ _ hC => hC.keep (fun hcf => ⟨keeps_refl _ _, hcf⟩)
          (fun x _ _ => ⟨rfl, fun _ _ hxi hold => hold (has_of_sub hi x hxi)⟩) (.of_eq rfl)
          (fun _ _ hb => .inl hb) (fun _ _ _ _ => keeps_refl _ _)⟩
      exact keptClosed_has hkc hl ho (fnVal_clo hfv hex) hcx (hi.1 ▸ lt_of_has hx),
    fun l hl hk => h.konts l (has_of_sub hi l hl) hk, fun l hl hk => h.scps l (has_of_sub hi l hl) hk,
    ⟨fun l hl hk => h.tsks.1 l (has_of_sub hi l hl) hk,
      fun l a t hk ha hv => htc l hk (h.tsks.2 l a t hk ha hv), h.tsks.3, h.tsks.4⟩, h.lent, h.flatv,
    fun r hr => h.itrs r (has_of_sub hi r hr), fun r e hr => h.srefs r e (has_of_sub hi r hr),
    h.kmall⟩
  · intro l hl; exact h.cell l (has_of_sub hc l hl)
  · intro l hl; exact h.init l (has_of_sub hi l hl)
  · intro l hl; exact h.refs l (has_of_sub hi l hl)
  · rw [hi.1]; exact h.fsz
  · rw [hc.1, hi.1]; exact h.csz

/-- The cell ops of the first `k` statements of a block. -/
def stmtsOps (bd : Body) (blk : Block) (k : Nat) : List CellOp :=
  (blk.stmts.toList.take k).flatMap (fun st => bd.stmtOps st.kind)

/-- The init ops of the first `k` statements of a block. -/
def stmtsInit (blk : Block) (k : Nat) : List CellOp :=
  (blk.stmts.toList.take k).flatMap (fun st => st.kind.initOps)

theorem run_append (u : Cells) (a b : List CellOp) : u.run (a ++ b) = (u.run a).run b :=
  List.foldl_append ..

theorem stmtsOps_succ (bd : Body) (blk : Block) (k : Nat) (hk : k < blk.stmts.size) :
    stmtsOps bd blk (k + 1) = stmtsOps bd blk k ++ bd.stmtOps blk.stmts[k].kind := by
  simp [stmtsOps, List.take_add_one, hk]

theorem stmtsInit_succ (blk : Block) (k : Nat) (hk : k < blk.stmts.size) :
    stmtsInit blk (k + 1) = stmtsInit blk k ++ blk.stmts[k].kind.initOps := by
  simp [stmtsInit, List.take_add_one, hk]

theorem stmtsOps_all (bd : Body) (blk : Block) :
    stmtsOps bd blk blk.stmts.size = blk.stmts.toList.flatMap (fun st => bd.stmtOps st.kind) := by
  simp only [stmtsOps]
  rw [List.take_of_length_le (by simp)]

theorem stmtsInit_all (blk : Block) :
    stmtsInit blk blk.stmts.size = blk.stmts.toList.flatMap (fun st => st.kind.initOps) := by
  simp only [stmtsInit]
  rw [List.take_of_length_le (by simp)]

/-- A kind that a `Switch` can read: an integer or a bool. -/
def keyKind : Option VTy → Bool
  | some .int | some .bool => true
  | _ => false

theorem keyKind_some {k : Option VTy} (h : keyKind k = true) :
    ∃ k', k = some k' ∧ (k' = .int ∨ k' = .bool) := by
  match k, h with
  | some .int, _ => exact ⟨_, rfl, Or.inl rfl⟩
  | some .bool, _ => exact ⟨_, rfl, Or.inr rfl⟩

/-- The local `d` gets the item of the next step of the iterator local `x`: `x` is a range
iterator and `d` an integer, or `x` is an iterator over the elements of a scalar shape and
`d` has this shape. Or `x` is an iterator over the elements of another shape, and `d` is an
element reference local (`erefL`) to this shape, with each target of `x` (stage EL). -/
def iterNextOk (tys : Tys) (bd : Body) (x d : LocalId) : Bool :=
  (kindOf tys bd x == some .rng && kindOf tys bd d == some .int) ||
    match itrOf tys bd x with
    | some e => (scalarK e && kindOf tys bd d == some e) ||
      (!scalarK e && refKindOf tys bd d == some e && erefL bd d && !irefL tys bd d &&
        ((targets tys bd).getD x []).all fun y => ((targets tys bd).getD d []).contains y)
    | none => false

/-- A terminator of the fragment in init state `i`: a `Goto`, a `Switch` on an integer or a
bool of the fragment (a copy, or a move of a whole local), a `ScopeWait` on a scope local, an
`Unreachable`, or the next step of an iterator (stages O6 and E2). -/
def termFrag (tys : Tys) (bd : Body) (i : Cells) : TermKind → Bool
  | .Goto _ => true
  | .Switch on _ _ => keyKind (opKindM tys bd i on)
  | .ScopeWait ⟨x, px⟩ _ _ _ => px.isEmpty && i.has x && scpOf tys bd x
  -- The arm of a `match` that no value takes: a fault, not an undefined step (stage O6).
  | .Unreachable => true
  -- The next step of a range iterator (stage O6): the counter goes to a whole integer
  -- local on the edge to the loop body. Or the next step of an iterator over the elements of
  -- a `Vec` (stage E2): a copy of a scalar element goes to a whole local of its shape.
  | .IterNext ⟨x, px⟩ ⟨d, pd⟩ n m =>
    px.isEmpty && i.has x && iterNextOk tys bd x d && !upvarL bd x &&
      pd.isEmpty && !upvarL bd d && !isEnvL bd d && n != m
  | _ => false

/-- A copy or a move of a whole reference local with a value: an argument for a
reference parameter. -/
def refCopyOk (tys : Tys) (bd : Body) (i : Cells) : Operand → Bool
  | .Copy ⟨r, p⟩ | .Move ⟨r, p⟩ => p.isEmpty && i.has r && (refKindOf tys bd r).isSome
  | _ => false

/-- A move of a whole slice reference local (stage C2): the argument of `Slice.par_item`. -/
def srefMoveOk (tys : Tys) (bd : Body) : Operand → Bool
  | .Move ⟨t, pt⟩ => pt.isEmpty && (srefOf tys bd t).isSome
  | _ => false

/-- A copy or a move of a whole receiver local (the first argument of `Vec.push` and
`Vec.len`, or a reference to a heavy shape as an argument, stage O4). -/
def vrefArgOk (tys : Tys) (bd : Body) : Operand → Bool
  | .Copy ⟨r, pr⟩ | .Move ⟨r, pr⟩ => pr.isEmpty && (vrefOf tys bd r).isSome
  | _ => false

/-- A move of a whole `Vec` local (a `Vec` argument of a call). -/
def vecArgOk (tys : Tys) (bd : Body) : Operand → Bool
  | .Move ⟨x, px⟩ => px.isEmpty && (vecOf tys bd x).isSome
  | _ => false

/-- A move of a whole owning local (a linear argument of a call, M8; an owning argument,
stage O3). -/
def linArgOk (tys : Tys) (bd : Body) : Operand → Bool
  | .Move ⟨x, px⟩ => px.isEmpty && (ownOf tys bd x).isSome
  | _ => false

/-- The move of a `Vec` field out of an environment local (M7 part 5: the entry call of
a closure body that owns a `Vec`). -/
def envVecArgOk (tys : Tys) (bd : Body) : Operand → Bool
  | .Move ⟨x, px⟩ => isEnvL bd x && match px.toList with
    | [.Field j] => (match envFieldB tys bd j with
      | some (.vec _) => true
      | _ => false)
    | _ => false
  | _ => false

/-- A copy of a flat field of the environment local as an argument (M7 part 7). -/
def envCopyArgOk (tys : Tys) (bd : Body) : Operand → Bool
  | .Copy ⟨x, px⟩ => isEnvL bd x && match px.toList with
    | [.Field j] => (envKindB tys bd j).isSome
    | _ => false
  | _ => false

/-- A function argument: a copy or a move of a whole function local (M7 part 4). -/
def fnArgOk (tys : Tys) (bd : Body) : Operand → Bool
  | .Copy ⟨x, px⟩ | .Move ⟨x, px⟩ => px.isEmpty && fnOf tys bd x
  | _ => false

/-- The cell operations of the capability operand of a `perform` (as `TermKind.initOps`). -/
def capOps : CapOperand → List CellOp
  | .Local p => p.readOps
  | .Row _ => []

/-- The effect of a capability field `j` of the environment of a closure body (a `Cap`
capture, step K3). -/
def envCapB (tys : Tys) (bd : Body) (j : Nat) : Option EffectId :=
  match envKindB tys bd j with
  | some (.cap e) => some e
  | _ => none

/-- The effect of the capability operand of a `perform` of the fragment in init state
`i` (M9 step B.2): an effect row, a whole capability local with a value, or a capability
field `env.j` of the environment local (a captured capability). -/
def capEff (tys : Tys) (bd : Body) (i : Cells) : CapOperand → Option EffectId
  | .Row e => some e
  | .Local ⟨x, px⟩ =>
    if px.isEmpty && i.has x then
      match kindOf tys bd x with
      | some (.cap e) => some e
      | _ => none
    else if isEnvL bd x then
      match px.toList with
      | [.Field j] => envCapB tys bd j
      | _ => none
    else none

/-- The capability operand `cap` gives the effect `e`: it is the effect row `e`, a whole
capability local of the effect `e` with a value, or a capability field of the effect `e`
of the environment local. -/
def CapAt (tys : Tys) (bd : Body) (i : Cells) (cap : CapOperand) (e : EffectId) : Prop :=
  cap = .Row e ∨ (∃ x, cap = .Local ⟨x, #[]⟩ ∧ kindOf tys bd x = some (.cap e) ∧ i.has x = true) ∨
    ∃ x j, cap = .Local ⟨x, #[.Field j]⟩ ∧ isEnvL bd x = true ∧ envCapB tys bd j = some e

theorem capEff_sound {tys : Tys} {bd : Body} {i : Cells} {cap : CapOperand} {e : EffectId}
    (h : capEff tys bd i cap = some e) : CapAt tys bd i cap e := by
  unfold CapAt
  cases cap with
  | Row e' => simp only [capEff, Option.some.injEq] at h; exact .inl (by rw [h])
  | Local p =>
    obtain ⟨x, px⟩ := p
    simp only [capEff] at h
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, Array.isEmpty_iff] at hc
      obtain ⟨rfl, hx⟩ := hc
      split at h
      · rename_i e' hk
        simp only [Option.some.injEq] at h
        subst h
        exact .inr (.inl ⟨x, rfl, hk, hx⟩)
      · cases h
    · split at h
      · rename_i hx
        split at h
        · rename_i j hp
          have hp' : px = #[.Field j] := by
            have := congrArg List.toArray hp
            simpa using this
          subst hp'
          exact .inr (.inr ⟨x, j, rfl, hx, h⟩)
        · cases h
      · cases h

/-- The local of a branch operand of a `fork`: a move of a whole local (stage FK). -/
def forkLocal : Operand → Option LocalId
  | .Move ⟨x, px⟩ => if px.isEmpty then some x else none
  | _ => none

/-- The shape check of a `Fork` (stage FK): the destination is a whole local that is not an
environment local, and each branch moves a whole function local with a value, which is not
the destination; the branch locals are distinct. -/
def forkFrag (tys : Tys) (bd : Body) (i : Cells) (branches : Array Operand) (dest : Place) : Bool :=
  dest.proj.isEmpty && !isEnvL bd dest.local &&
    branches.toList.all (fun o => match forkLocal o with
      | some x => fnOf tys bd x && i.has x && x != dest.local
      | none => false) &&
    decide (branches.toList.filterMap forkLocal).Nodup

/-- A call of the fragment in init state `i`: a call of a function item, or of the value
of a whole function local with a value (M7 part 1), with arguments of the fragment,
whose result goes to a whole local of a shape, a `Vec` local or (for an item, step T) a
task handle local, and that returns to a block. -/
def callFrag (tys : Tys) (bd : Body) (i : Cells) : TermKind → Bool
  -- An `assert` (stage A): the condition is a bool. A false condition aborts the task.
  | .Assert o _ _ => opKindM tys bd i o == some .bool
  -- An item reference local can get the result (stage C2, `Slice.par_item`), and a move
  -- of a slice reference local can be an argument.
  | .Call (.Fn _ _) args dest _ (some _) _ =>
    dest.proj.isEmpty &&
      ((kindOf tys bd dest.local).isSome || (vecOf tys bd dest.local).isSome ||
        (ownOf tys bd dest.local).isSome || tskOf tys bd dest.local ||
        ((refKindOf tys bd dest.local).isSome && irefL tys bd dest.local)) &&
      args.all (fun o => (opKindM tys bd i o).isSome || envCopyArgOk tys bd o || refCopyOk tys bd i o || vrefArgOk tys bd o ||
        vecArgOk tys bd o || fnArgOk tys bd o || envVecArgOk tys bd o || linArgOk tys bd o ||
        srefMoveOk tys bd o)
  | .Call (.Value (.Copy ⟨x, px⟩)) args dest _ (some _) _ =>
    px.isEmpty && fnOf tys bd x && i.has x && dest.proj.isEmpty &&
      ((kindOf tys bd dest.local).isSome || (vecOf tys bd dest.local).isSome) &&
      args.all (fun o => (opKindM tys bd i o).isSome || envCopyArgOk tys bd o || refCopyOk tys bd i o || vrefArgOk tys bd o ||
        vecArgOk tys bd o || fnArgOk tys bd o || linArgOk tys bd o)
  -- A `handle` (M9): the result of the handled body goes to a whole local.
  | .Handle _ dest _ _ =>
    dest.proj.isEmpty &&
      ((kindOf tys bd dest.local).isSome || (vecOf tys bd dest.local).isSome ||
        (linOf tys bd dest.local).isSome)
  -- A `Scope` (M10 part 3): the result of the scope body goes to a whole local.
  | .Scope _ dest _ _ =>
    dest.proj.isEmpty &&
      ((kindOf tys bd dest.local).isSome || (vecOf tys bd dest.local).isSome ||
        (linOf tys bd dest.local).isSome || tskOf tys bd dest.local)
  -- A `spawn` (M10 part 3): a move of a whole function local with a value, as a child of
  -- the scope of a whole scope capability local with a value, with no handle local.
  | .Spawn _ (.Copy ⟨y, py⟩) (.Move ⟨x, px⟩) none _ =>
    py.isEmpty && i.has y && scpOf tys bd y && px.isEmpty && fnOf tys bd x && i.has x &&
      x != y
  -- A `spawn` that stores the task handle in a whole task handle local (M10 part 3, step
  -- 3d.4): the local is not the scope local, not the function local, and not an
  -- environment local.
  | .Spawn _ (.Copy ⟨y, py⟩) (.Move ⟨x, px⟩) (some ⟨l, pl⟩) _ =>
    py.isEmpty && i.has y && scpOf tys bd y && px.isEmpty && fnOf tys bd x && i.has x &&
      x != y && pl.isEmpty && tskOf tys bd l && l != x && l != y && !isEnvL bd l
  -- A `join` (M10 part 3, step 3f): a move of a whole task handle local with a value; the
  -- result goes to a whole local of the shape of the result of the handle, which is not
  -- the handle local and not an environment local.
  | .Join (.Move ⟨h, ph⟩) ⟨d, pd⟩ _ _ =>
    ph.isEmpty && i.has h && tskOf tys bd h && freeOf (targets tys bd) i h && !upvarL bd h &&
      pd.isEmpty &&
      (kindOf tys bd d).isSome && kindOf tys bd d == tskShape tys bd h && d != h && !isEnvL bd d
  -- A `resume` of a whole continuation local with a value (M9 step B.2): the argument has
  -- a shape, and the result goes to a whole local.
  | .Resume ⟨kl, pk⟩ arg dest _ _ =>
    pk.isEmpty && kontOf tys bd kl && i.has kl && dest.proj.isEmpty &&
      (opKindM tys bd i arg).isSome
  -- A `perform` through an effect row or a whole capability local with a value (M9 step
  -- B.2): the arguments have shapes, and the result goes to a whole local of a shape.
  | .Perform cap _ args ⟨l, pd⟩ _ _ =>
    pd.isEmpty && (capEff tys bd i cap).isSome && (kindOf tys bd l).isSome &&
      (opsKindM tys bd (i.run (capOps cap)) args.toList).isSome
  -- A `fork` (stage FK): each branch moves a whole function local with a value, and the
  -- tuple of the results goes to a whole local.
  | .Fork _ branches dest _ _ => forkFrag tys bd i branches dest
  | _ => false

theorem forkLocal_eq {o : Operand} {x : LocalId} (h : forkLocal o = some x) : o = .Move ⟨x, #[]⟩ := by
  rcases o with ⟨⟨y, py⟩⟩ | ⟨⟨y, py⟩⟩ | _ <;> simp [forkLocal] at h
  obtain ⟨hp, rfl⟩ := h
  have : py = #[] := by simpa using hp
  subst this; rfl

theorem forkLocals_eq : ∀ (os : List Operand), (∀ o ∈ os, (forkLocal o).isSome = true) →
    os = (os.filterMap forkLocal).map fun x => .Move ⟨x, #[]⟩
  | [], _ => rfl
  | o :: os, h => by
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (h o (List.mem_cons_self ..))
    rw [List.filterMap_cons, hx]
    simp only [List.map_cons]
    rw [← forkLocal_eq hx, ← forkLocals_eq os (fun o' ho' => h o' (List.mem_cons_of_mem _ ho'))]

theorem forkFrag_sound {tys : Tys} {bd : Body} {i : Cells} {branches : Array Operand} {dest : Place}
    (h : forkFrag tys bd i branches dest = true) :
    ∃ xs : List LocalId, branches.toList = xs.map (fun x => .Move ⟨x, #[]⟩) ∧ xs.Nodup ∧
      (∀ x ∈ xs, fnOf tys bd x = true ∧ i.has x = true ∧ x ≠ dest.local) ∧
      dest = ⟨dest.local, #[]⟩ ∧ isEnvL bd dest.local = false := by
  simp only [forkFrag, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨hp, he⟩, hall⟩, hnd⟩ := h
  have hsome : ∀ o ∈ branches.toList, (forkLocal o).isSome = true := fun o ho => by
    have := hall o ho
    revert this
    cases forkLocal o <;> simp
  refine ⟨_, forkLocals_eq _ hsome, hnd, fun x hx => ?_, ?_, he⟩
  · obtain ⟨o, ho, hox⟩ := List.mem_filterMap.mp hx
    have := hall o ho
    rw [hox] at this
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at this
    exact ⟨this.1.1, this.1.2, this.2⟩
  · obtain ⟨l, pl⟩ := dest
    have : pl = #[] := by simpa using hp
    subst this; rfl

/-- A `Fork` of the fragment passes `forkFrag` (stage FK). -/
theorem callFrag_fork {tys : Tys} {bd : Body} {i : Cells} {sites : Array SpawnId}
    {branches : Array Operand} {dest : Place} {n : BlockId} {u : Option BlockId}
    (h : callFrag tys bd i (.Fork sites branches dest n u) = true) :
    forkFrag tys bd i branches dest = true := by
  simpa [callFrag] using h

/-- A terminator that leaves the frame: a `Return` or a call, or an `assert`, which can
abort the task. -/
def _root_.Weft.IR.TermKind.leaves : TermKind → Bool
  | .Return | .Call .. | .Handle .. | .Resume .. | .Perform .. | .Scope .. | .Spawn .. | .Join ..
  | .Assert .. | .Fork .. => true
  | _ => false

/-- Each normal successor of the block is a block that is not a cleanup block. A
frame of the fragment does not unwind, so it does not come to a cleanup block. -/
def NormalOk (bd : Body) (blk : Block) : Prop :=
  ∀ k ∈ blk.term.kind.normalSuccs, ∃ b', bd.blocks[k]? = some b' ∧ b'.cleanup = false

/-- A call of a function with one argument, a move of a whole slice reference local
(stage C2). Only a native `par_item` call of the fragment has this shape: it gives an item
reference of the slice and runs no code, so the slice reference can have a value at it. -/
def itemTerm (tys : Tys) (bd : Body) : TermKind → Bool
  | .Call (.Fn _ _) args _ _ _ _ => match args.toList with
    | [.Move ⟨t, px⟩] => px.isEmpty && (srefOf tys bd t).isSome
    | _ => false
  | _ => false

/-- A call of a function value (stage C2): the frame can wait at it with an item
reference that has a value (`erefFreeL`). -/
def valueTerm : TermKind → Bool
  | .Call (.Value _) .. => true
  | _ => false

/-- A call is no `itemTerm` if its one moved argument is no slice reference local. -/
theorem itemTerm_fn {tys : Tys} {bd : Body} {fn : FnId} {ty : Array TyId} {args : Array Operand}
    {dest : Place} {caps : CapArgs} {n u : Option BlockId}
    (h : ∀ t px, args.toList = [.Move ⟨t, px⟩] → px.isEmpty = false ∨ srefOf tys bd t = none) :
    itemTerm tys bd (.Call (.Fn fn ty) args dest caps n u) = false := by
  simp only [itemTerm]
  split
  · rename_i t px hargs
    rcases h t px hargs with e | e <;> simp [e]
  · rfl

/-- A block of the fragment from the cell state `c0` and the init state `i0`: each
statement is of the fragment in the states before it (or reads an index that is checked
right before it), the terminator is a
`Return`, a call of the fragment, or of the fragment, and no normal edge goes to a
cleanup block. -/
def BlockFrag (tys : Tys) (bd : Body) (c0 i0 : Cells) (blk : Block) : Prop :=
  (∀ k (hk : k < blk.stmts.size), stmtFrag tys bd (c0.run (stmtsOps bd blk k))
      (i0.run (stmtsInit blk k)) blk.stmts[k].kind = true ∨
    ixFrag tys bd (guardsAt blk k) (c0.run (stmtsOps bd blk k))
      (i0.run (stmtsInit blk k)) blk.stmts[k].kind = true) ∧
  (blk.term.kind = .Return ∨
    callFrag tys bd (i0.run (stmtsInit blk blk.stmts.size)) blk.term.kind = true ∨
    termFrag tys bd (i0.run (stmtsInit blk blk.stmts.size)) blk.term.kind = true) ∧
  NormalOk bd blk ∧
  /- No element reference has a value at a terminator that is not flat (stage EL): a callee,
  a handler or another task can change each buffer. -/
  (flatTerm blk.term.kind = true ∨ itemTerm tys bd blk.term.kind = true ∨
    erefFree tys bd (i0.run (stmtsInit blk blk.stmts.size)) = true ∨
    (valueTerm blk.term.kind = true ∧
      erefFreeL tys bd (i0.run (stmtsInit blk blk.stmts.size)) = true))

/-- The cell ops `ops` with no use of an environment local (M7 part 2). A frame has no
cell and no value for its environment local: it has a view, and a statement of the
fragment reads an environment field only through the view (`envRvOk`). So the checks of
the analyses do not ask for a cell or a value of an environment local at a statement.
The ops of a terminator keep their uses. -/
def envOps (bd : Body) (ops : List CellOp) : List CellOp :=
  ops.filter fun op => match op with
    | .use l => !isEnvL bd l
    | _ => true

theorem run_envOps (bd : Body) (u : Cells) (ops : List CellOp) :
    u.run (envOps bd ops) = u.run ops := by
  induction ops generalizing u with
  | nil => rfl
  | cons op ops ih =>
    have e : ∀ (xs : List CellOp), u.run (op :: xs) = (u.step op).run xs := fun _ => rfl
    cases op with
    | use l =>
      have hst : u.step (.use l) = u := rfl
      rw [e, hst, ← ih u]
      unfold envOps
      rw [List.filter_cons]
      cases hl : isEnvL bd l
      · simp only [hl, Bool.not_false, ↓reduceIte]; rw [e, hst]
      · simp only [hl, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    | live l =>
      rw [e, ← ih]
      unfold envOps
      rw [List.filter_cons]
      rfl
    | kill l =>
      rw [e, ← ih]
      unfold envOps
      rw [List.filter_cons]
      rfl

/-- A use of a local that is not an environment local stays in `envOps`. -/
theorem mem_envOps {bd : Body} {ops : List CellOp} {l : LocalId} (h : CellOp.use l ∈ ops)
    (hn : isEnvL bd l = false) : CellOp.use l ∈ envOps bd ops :=
  List.mem_filter.mpr ⟨h, by simp [hn]⟩

/-- The cell ops of a block for the check of the fragment: the statements and the
terminator, with no use of an environment local. -/
def blockOpsE (bd : Body) (blk : Block) : List CellOp :=
  envOps bd (blk.stmts.toList.flatMap (fun s => bd.stmtOps s.kind)) ++
    envOps bd blk.term.kind.useOps

/-- The init ops of a block for the check of the fragment. -/
def initBlockOpsE (bd : Body) (blk : Block) : List CellOp :=
  envOps bd (blk.stmts.toList.flatMap (fun s => s.kind.initOps)) ++
    envOps bd (blk.term.kind.initOps bd.ret)

theorem run_blockOpsE (bd : Body) (blk : Block) (u : Cells) :
    u.run (blockOpsE bd blk) = u.run (bd.blockOps blk) := by
  rw [blockOpsE, Body.blockOps, run_append, run_append, run_envOps, run_envOps]

theorem run_initBlockOpsE (bd : Body) (blk : Block) (u : Cells) :
    u.run (initBlockOpsE bd blk) = u.run (bd.initBlockOps blk) := by
  rw [initBlockOpsE, Body.initBlockOps, run_append, run_append, run_envOps, run_envOps]

/-- `CellBlockOk` with the ops of `blockOpsE`. -/
def CellBlockOkE (bd : Body) (ann : CellAnn) (i : Nat) (blk : Block) : Prop :=
  ∀ s, ann[i]? = some (some s) →
    s.size = bd.locals.size ∧ bd.opsOk s (blockOpsE bd blk) = true ∧
    bd.exitOk (s.run (bd.blockOps blk)) blk.term.kind.exitClass = true ∧
    ∀ k ∈ blk.term.kind.succs, ∃ t, ann[k]? = some (some t) ∧
      Cells.Sub t (s.run (bd.blockOps blk))

/-- `CellsOk` with the ops of `blockOpsE`. -/
def CellsOkE (bd : Body) (ann : CellAnn) : Prop :=
  ann.size = bd.blocks.size ∧
  (∃ t, ann[bd.entry]? = some (some t) ∧ Cells.Sub t bd.entryCells) ∧
  ∀ i (h : i < bd.blocks.size), CellBlockOkE bd ann i bd.blocks[i]

/-- `InitBlockOk` with the ops of `initBlockOpsE`. -/
def InitBlockOkE (bd : Body) (ann : CellAnn) (i : Nat) (blk : Block) : Prop :=
  ∀ s, ann[i]? = some (some s) →
    s.size = bd.locals.size ∧ readsOk s (initBlockOpsE bd blk) = true ∧
    ∀ k ∈ blk.term.kind.succs, ∃ t, ann[k]? = some (some t) ∧
      readsOk (s.run (bd.initBlockOps blk)) (blk.term.kind.edgeOps k) = true ∧
      Cells.Sub t ((s.run (bd.initBlockOps blk)).run (blk.term.kind.edgeOps k))

/-- `InitOk` with the ops of `initBlockOpsE`. -/
def InitOkE (bd : Body) (ann : CellAnn) : Prop :=
  ann.size = bd.blocks.size ∧
  (∃ t, ann[bd.entry]? = some (some t) ∧ Cells.Sub t bd.entryInit) ∧
  ∀ i (h : i < bd.blocks.size), InitBlockOkE bd ann i bd.blocks[i]

def cellBlockOkBE (bd : Body) (ann : CellAnn) (i : Nat) (blk : Block) : Bool :=
  match ann[i]? with
  | some (some s) =>
    let out := s.run (bd.blockOps blk)
    s.size == bd.locals.size && bd.opsOk s (blockOpsE bd blk) &&
    bd.exitOk out blk.term.kind.exitClass &&
    blk.term.kind.succs.all (fun k => match ann[k]? with
      | some (some t) => Cells.subB t out
      | _ => false)
  | _ => true

theorem cellBlockOkBE_sound (bd : Body) (ann : CellAnn) (i : Nat) (blk : Block)
    (h : cellBlockOkBE bd ann i blk = true) : CellBlockOkE bd ann i blk := by
  intro s hs
  unfold cellBlockOkBE at h
  rw [hs] at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨hsz, hops⟩, hexit⟩, hsucc⟩ := h
  refine ⟨hsz, hops, hexit, fun k hk => ?_⟩
  have := hsucc k hk
  revert this
  cases hk' : ann[k]? with
  | none => simp
  | some o =>
    cases o with
    | none => simp
    | some t => intro ht; exact ⟨t, rfl, Cells.subB_sound _ _ ht⟩

def cellsOkBE (bd : Body) (ann : CellAnn) : Bool :=
  ann.size == bd.blocks.size &&
  (match ann[bd.entry]? with
    | some (some t) => Cells.subB t bd.entryCells
    | _ => false) &&
  (List.range bd.blocks.size).all (fun i => match bd.blocks[i]? with
    | some blk => cellBlockOkBE bd ann i blk
    | none => false)

theorem cellsOkBE_sound (bd : Body) (ann : CellAnn) (h : cellsOkBE bd ann = true) :
    CellsOkE bd ann := by
  unfold cellsOkBE at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨hsz, hentry⟩, hall⟩ := h
  refine ⟨hsz, ?_, fun i hi => ?_⟩
  · revert hentry
    cases he : ann[bd.entry]? with
    | none => simp
    | some o =>
      cases o with
      | none => simp
      | some t => intro ht; exact ⟨t, rfl, Cells.subB_sound _ _ ht⟩
  · have := hall i hi
    rw [Array.getElem?_eq_getElem hi] at this
    exact cellBlockOkBE_sound bd ann i _ this

def initBlockOkBE (bd : Body) (ann : CellAnn) (i : Nat) (blk : Block) : Bool :=
  match ann[i]? with
  | some (some s) =>
    let out := s.run (bd.initBlockOps blk)
    s.size == bd.locals.size && readsOk s (initBlockOpsE bd blk) &&
    blk.term.kind.succs.all (fun k => match ann[k]? with
      | some (some t) =>
        readsOk out (blk.term.kind.edgeOps k) && Cells.subB t (out.run (blk.term.kind.edgeOps k))
      | _ => false)
  | _ => true

theorem initBlockOkBE_sound (bd : Body) (ann : CellAnn) (i : Nat) (blk : Block)
    (h : initBlockOkBE bd ann i blk = true) : InitBlockOkE bd ann i blk := by
  intro s hs
  unfold initBlockOkBE at h
  rw [hs] at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨⟨hsz, hops⟩, hsucc⟩ := h
  refine ⟨hsz, hops, fun k hk => ?_⟩
  have := hsucc k hk
  revert this
  cases hk' : ann[k]? with
  | none => simp
  | some o =>
    cases o with
    | none => simp
    | some t =>
      intro ht
      simp only [Bool.and_eq_true] at ht
      exact ⟨t, rfl, ht.1, Cells.subB_sound _ _ ht.2⟩

def initOkBE (bd : Body) (ann : CellAnn) : Bool :=
  ann.size == bd.blocks.size &&
  (match ann[bd.entry]? with
    | some (some t) => Cells.subB t bd.entryInit
    | _ => false) &&
  (List.range bd.blocks.size).all (fun i => match bd.blocks[i]? with
    | some blk => initBlockOkBE bd ann i blk
    | none => false)

theorem initOkBE_sound (bd : Body) (ann : CellAnn) (h : initOkBE bd ann = true) :
    InitOkE bd ann := by
  unfold initOkBE at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨hsz, hentry⟩, hall⟩ := h
  refine ⟨hsz, ?_, fun i hi => ?_⟩
  · revert hentry
    cases he : ann[bd.entry]? with
    | none => simp
    | some o =>
      cases o with
      | none => simp
      | some t => intro ht; exact ⟨t, rfl, Cells.subB_sound _ _ ht⟩
  · have := hall i hi
    rw [Array.getElem?_eq_getElem hi] at this
    exact initBlockOkBE_sound bd ann i _ this

/-- The local that a terminator writes its result to, if it has one. -/
def termDest : TermKind → Option LocalId
  | .Call _ _ d _ _ _ | .Handle _ d _ _ | .Resume _ _ d _ _ | .Perform _ _ _ d _ _
  | .Scope _ d _ _ | .Join _ d _ _ | .Fork _ _ d _ _ | .IterNext _ d _ _ => some d.local
  | .Spawn _ _ _ (some d) _ => some d.local
  | _ => none

/-- Body `bd` is of the fragment with the cell annotation `ca` and the init
annotation `ia`: each block that is not a cleanup block is of the fragment. -/
structure Frag (tys : Tys) (bd : Body) (ca ia : CellAnn) : Prop where
  cells : CellsOkE bd ca
  init : InitOkE bd ia
  blocks : ∀ (b : BlockId) (blk : Block) (c0 i0 : Cells), bd.blocks[b]? = some blk →
    ca[b]? = some (some c0) → ia[b]? = some (some i0) → blk.cleanup = false →
    BlockFrag tys bd c0 i0 blk
  /-- Each init annotation keeps the captured locals of its closure values (M7 part
  2). -/
  closed : ∀ (b : BlockId) (i0 : Cells), ia[b]? = some (some i0) → keptClosed tys bd i0 = true
  /-- No block jumps to the entry block (M7 part 5: a frame is at its entry block only
  before its first step out of it). -/
  entry : ∀ (b : BlockId) (blk : Block), bd.blocks[b]? = some blk → bd.entry ∉ blk.term.kind.succs
  /-- The destination of a call is not an environment local (M7 part 5). -/
  dests : ∀ (b : BlockId) (blk : Block), bd.blocks[b]? = some blk →
    ∀ callee args d caps n u, blk.term.kind = .Call callee args d caps n u →
      isEnvL bd d.local = false
  /-- The destination of a `handle` is not an environment local (M9). -/
  hdests : ∀ (b : BlockId) (blk : Block), bd.blocks[b]? = some blk →
    ∀ h d n u, blk.term.kind = .Handle h d n u → isEnvL bd d.local = false
  /-- The destination of a `resume` is not an environment local (M9). -/
  rdests : ∀ (b : BlockId) (blk : Block), bd.blocks[b]? = some blk →
    ∀ kont arg d n u, blk.term.kind = .Resume kont arg d n u → isEnvL bd d.local = false
  /-- The destination of a `perform` is not an environment local (M9). -/
  pdests : ∀ (b : BlockId) (blk : Block), bd.blocks[b]? = some blk →
    ∀ cap op args d n u, blk.term.kind = .Perform cap op args d n u → isEnvL bd d.local = false
  /-- The destination of a `Scope` is not an environment local (M10 part 3). -/
  sdests : ∀ (b : BlockId) (blk : Block), bd.blocks[b]? = some blk →
    ∀ sc d n u, blk.term.kind = .Scope sc d n u → isEnvL bd d.local = false
  /-- The result local is not an environment local (M7 part 5). -/
  ret : isEnvL bd bd.ret = false
  /-- A result local that is a task handle local has a cell at the entry in the cell
  annotation (step T): its cell holds `moved` there, and the frame can store a handle in
  it. -/
  tretE : tskOf tys bd bd.ret = true → ∀ t, ca[bd.entry]? = some (some t) → t.has bd.ret = true
  /-- No local with a cell at the entry, other than the result, is a task handle local (M10
  part 3, step T). -/
  tentry : ∀ l ∈ bd.entryLocals, l ≠ bd.ret → tskOf tys bd l = false
  /-- A task handle local with a cell at the end of a block has a cell at the start of
  each successor (M10 part 3): the annotation does not lose a handle. -/
  tedges : ∀ (b : BlockId) (blk : Block) (c0 : Cells), bd.blocks[b]? = some blk →
    ca[b]? = some (some c0) → ∀ k ∈ blk.term.kind.succs, ∀ t : Cells, ca[k]? = some (some t) →
    ∀ l : LocalId, tskOf tys bd l = true → (c0.run (bd.blockOps blk)).has l = true →
      t.has l = true
  /-- No terminator writes its result to an upvar local: an upvar local of a frame can
  hold a cell of the site (`Frame.lent`), and the frame does not write such a cell. -/
  udests : ∀ (b : BlockId) (blk : Block), bd.blocks[b]? = some blk →
    ∀ d, termDest blk.term.kind = some d → upvarL bd d = false
  /-- The result local is not an upvar local. -/
  uret : upvarL bd bd.ret = false
  /-- No iterator over elements with a value can point to the local that a terminator
  writes its result to: the store frees the old buffer (Track M, stage E2). -/
  idests : ∀ (b : BlockId) (blk : Block) (i0 : Cells), bd.blocks[b]? = some blk →
    ia[b]? = some (some i0) → ∀ d, termDest blk.term.kind = some d →
      itrFree tys bd (i0.run (stmtsInit blk blk.stmts.size)) d = true

/-- The top frame `f` is in body `bd`, at a block that the analyses reach and that is
not a cleanup block, and the frame invariant holds with the states before its next
statement. -/
structure At (env : Env) (tys : Tys) (bd : Body) (ca ia : CellAnn) (s : State) (f : Frame) :
    Prop where
  body : env.prog.bodies[f.body]? = some bd
  noRegion : NoRegion env f.body
  pos : ∃ (blk : Block) (c0 i0 : Cells), bd.blocks[f.block]? = some blk ∧
    ca[f.block]? = some (some c0) ∧ ia[f.block]? = some (some i0) ∧ blk.cleanup = false ∧
    f.stmt ≤ blk.stmts.size ∧
    FrameInv tys bd s f (c0.run (stmtsOps bd blk f.stmt)) (i0.run (stmtsInit blk f.stmt))
  /-- The type table of the program is the table of the checks. -/
  tyEq : env.tys = tys
  /-- The indexes that are checked right before the next statement are in range. -/
  guard : ∀ blk, bd.blocks[f.block]? = some blk → ∀ g ∈ guardsAt blk f.stmt,
    Guard s.heap f.cells g

/-- A frame at the start of a block has no checked index. -/
theorem noGuard_start {bd : Body} {f : Frame} {H : Array (Option Val)} (h : f.stmt = 0) :
    ∀ blk, bd.blocks[f.block]? = some blk → ∀ g ∈ guardsAt blk f.stmt, Guard H f.cells g :=
  fun blk _ g hg => by rw [h, guardsAt_zero] at hg; cases hg

/-- No index is checked right before the next statement of frame `f`: a task can wait at
such a position, because another task can change the heap (Track M, stage E1). -/
def NoGuard (bd : Body) (f : Frame) : Prop :=
  ∀ blk, bd.blocks[f.block]? = some blk → guardsAt blk f.stmt = []

theorem noGuard_zero {bd : Body} {f : Frame} (h : f.stmt = 0) : NoGuard bd f :=
  fun blk _ => by rw [h, guardsAt_zero]

/-- A frame at the terminator of its block has no checked index. -/
theorem noGuard_term {bd : Body} {f : Frame} {blk : Block} (hb : bd.blocks[f.block]? = some blk)
    (h : f.stmt = blk.stmts.size) : NoGuard bd f :=
  fun blk' h' => by
    rw [hb] at h'; cases h'
    exact guardsAt_end blk (by omega)

theorem NoGuard.guard {bd : Body} {f : Frame} (h : NoGuard bd f) (H : Array (Option Val))
    (cs : Array (Option Addr)) : ∀ blk, bd.blocks[f.block]? = some blk → ∀ g ∈ guardsAt blk f.stmt,
      Guard H cs g :=
  fun blk hb g hg => by rw [h blk hb] at hg; cases hg

theorem run_setTop (s : State) (f g : Frame) (ht : TopIs s f) :
    StateT.run (ExceptT.run (setTop g)) s = (.ok (), withTop s g) := by
  obtain ⟨fs, h⟩ := ht
  simp only [setTop, run_modify, withTop, h]

/-- The new position `g` of a frame after a step from `f` in body `bd`: the same views
and owned cells, and the next statement of the same block or the start of a successor of
the block (M7 part 5). -/
def Moved (bd : Body) (f g : Frame) : Prop :=
  g.views = f.views ∧ g.owned = f.owned ∧ g.henv = f.henv ∧
    (g.block = f.block ∧ g.stmt = f.stmt + 1 ∨
      ∃ blk, bd.blocks[f.block]? = some blk ∧ g.block ∈ blk.term.kind.succs ∧ g.stmt = 0) ∧
    g.lent = f.lent

/-- A step from a terminator comes to the start of a block: no checked index. -/
theorem noGuard_moved {env : Env} {tys : Tys} {bd : Body} {ca ia : CellAnn} {s : State}
    {f g : Frame} {blk : Block} (hat : At env tys bd ca ia s g) (hm : Moved bd f g)
    (hblk : bd.blocks[f.block]? = some blk) (he : f.stmt = blk.stmts.size) : NoGuard bd g := by
  rcases hm.2.2.2.1 with ⟨h', h''⟩ | ⟨-, -, -, h0⟩
  · obtain ⟨blk', -, -, hblk', -, -, -, hle, -⟩ := hat.pos
    rw [h', hblk] at hblk'; cases hblk'
    omega
  · exact noGuard_zero h0

/-- A `Goto` to a successor of a block of the fragment from the end of the block comes
to the start of the successor. -/
theorem goto_at (env : Env) (tys : Tys) (bd : Body) (ca ia : CellAnn) (s : State)
    (f : Frame) (hfrag : Frag tys bd ca ia) (hb : env.prog.bodies[f.body]? = some bd)
    (hr : NoRegion env f.body) (htys : env.tys = tys) (blk : Block) (c0 i0 : Cells)
    (hblk : bd.blocks[f.block]? = some blk) (hc0 : ca[f.block]? = some (some c0))
    (hi0 : ia[f.block]? = some (some i0)) (b : BlockId) (hs : b ∈ blk.term.kind.succs)
    (hbc : ∀ blk', bd.blocks[b]? = some blk' → blk'.cleanup = false)
    (hinv : FrameInv tys bd s f (c0.run (bd.blockOps blk))
      ((i0.run (bd.initBlockOps blk)).run (blk.term.kind.edgeOps b))) :
    Safe (goto env b) s fun _ s' =>
      (∃ g, At env tys bd ca ia s' g ∧ NewCells f g s ∧ g.body = f.body ∧ g.chain = f.chain ∧ Moved bd f g) ∧
        FootP f O s s' := by
  have hlt : f.block < bd.blocks.size := lt_of_getElem? hblk
  have hbe : bd.blocks[f.block] = blk := by
    rw [Array.getElem?_eq_getElem hlt] at hblk; exact Option.some.inj hblk
  obtain ⟨-, -, -, hcs⟩ := (hbe ▸ hfrag.cells.2.2 f.block hlt) c0 hc0
  obtain ⟨-, -, his⟩ := (hbe ▸ hfrag.init.2.2 f.block hlt) i0 hi0
  obtain ⟨t, ht, hsub⟩ := hcs b hs
  obtain ⟨t', ht', -, hsub'⟩ := his b hs
  have hbl : b < bd.blocks.size := hfrag.cells.1 ▸ lt_of_getElem? ht
  refine safe_mono _ s _ _ (goto_post env s f b hinv.top hr) ?_
  rintro _ s' ⟨htop, hh, hk, hcp, htl, hli, hcm, -⟩
  refine ⟨⟨{ f with block := b, stmt := 0 }, ⟨hb, hr, ⟨bd.blocks[b], t, t',
    Array.getElem?_eq_getElem hbl, ht, ht', hbc _ (Array.getElem?_eq_getElem hbl),
    Nat.zero_le _, ?_⟩, htys, noGuard_start rfl⟩,
    fun l a h => Or.inl ⟨l, h, id⟩, rfl, rfl, ⟨rfl, rfl, rfl, Or.inr ⟨blk, hblk, hs, rfl⟩, rfl⟩⟩,
    footP_frames f s s' hh hk hcp htl hcm⟩
  have h1 := inv_move hinv htop rfl rfl rfl hh hk hcp htl hli (hfh := fun _ => hcm.forkHeld)
  exact inv_sub h1 hsub hsub' (hfrag.closed b t' ht')
    (hfrag.tedges f.block blk c0 hblk hc0 b hs t ht)

theorem run_step_code (env : Env) (s : State) (f : Frame) (fs : List SFrame) (bd : Body)
    (blk : Block) (hfr : s.frames = .code f :: fs) (hb : env.prog.bodies[f.body]? = some bd)
    (hblk : bd.blocks[f.block]? = some blk) :
    StateT.run (ExceptT.run (step env)) s =
      StateT.run (ExceptT.run (if h : f.stmt < blk.stmts.size then
        (setTop { f with stmt := f.stmt + 1 } >>= fun _ => execStmt env bd blk.stmts[f.stmt].kind)
        else execTerm env bd blk.term.kind)) s := by
  unfold step body
  simp only [run_bind, run_get, hfr, hb, hblk, run_pure]

theorem opsOk_append (bd : Body) (u : Cells) (xs ys : List CellOp) :
    bd.opsOk u (xs ++ ys) = (bd.opsOk u xs && bd.opsOk (u.run xs) ys) := by
  induction xs generalizing u with
  | nil => simp [Body.opsOk, Cells.run]
  | cons x xs ih =>
    simp only [List.cons_append, Body.opsOk, ih, Bool.and_assoc]
    rfl

theorem opsOk_uses (bd : Body) (u : Cells) (ops : List CellOp) (hu : UsesOnly ops)
    (h : bd.opsOk u ops = true) (l : LocalId) (hl : CellOp.use l ∈ ops) : u.has l = true := by
  induction ops with
  | nil => cases hl
  | cons op ops ih =>
    obtain ⟨j, rfl⟩ := hu op (List.mem_cons_self ..)
    simp only [Body.opsOk, Body.opOk, Bool.and_eq_true] at h
    have hst : u.step (.use j) = u := run_usesOnly u [.use j] (fun o ho => by
      simp at ho; exact ⟨j, ho⟩)
    rcases List.mem_cons.mp hl with e | hl
    · cases e; exact h.1
    · rw [hst] at h
      exact ih (fun o ho => hu o (List.mem_cons_of_mem _ ho)) h.2 hl

/-- The next step of a range iterator (stage O6): it goes to the block after the loop with
no change, or it stores the next iterator and the counter and goes to the loop body. -/
theorem iterNext_run (env : Env) {tys : Tys} {bd : Body} {s : State} {f : Frame} {c i : Cells}
    (hinv : FrameInv tys bd s f c i) (x d : LocalId) (n m : BlockId) (hx : i.has x = true)
    (hkx : kindOf tys bd x = some .rng) (hux : upvarL bd x = false)
    (hkd : kindOf tys bd d = some .int) (hud : upvarL bd d = false) (hcd : c.has d = true) :
    StateT.run (ExceptT.run (execTerm env bd (.IterNext ⟨x, #[]⟩ ⟨d, #[]⟩ n m))) s =
        StateT.run (ExceptT.run (goto env m)) s ∨
      ∃ s', StateT.run (ExceptT.run (execTerm env bd (.IterNext ⟨x, #[]⟩ ⟨d, #[]⟩ n m))) s =
          StateT.run (ExceptT.run (goto env n)) s' ∧
        FrameInv tys bd s' f c (i.run (setOps d)) ∧ Foot f O s s' := by
  obtain ⟨a, v, k, ha, hv, hk, hvk⟩ := hinv.init x hx (refKindOf_of_kind hkx)
    (vecOf_of_kind hkx) (vrefOf_of_kind hkx) (ownOf_of_kind hkx) (fnOf_of_kind hkx)
    (kontOf_of_kind hkx) (scpOf_of_kind hkx) (tskOf_of_kind hkx) (itrOf_of_kind hkx) (srefOf_of_kind hkx)
  rw [hkx] at hk; cases hk
  obtain ⟨p, q, rfl⟩ := valOk_rng.mp hvk
  unfold execTerm
  simp only [run_bind, evalPlace, deepFuel_succ,
    run_evalPlace_local s f x a 99999 hinv.top (plain_of_inv hinv ha), run_load s a _ hv]
  by_cases hpq : p < q
  · refine .inr ?_
    simp only [hpq, ↓reduceIte, run_bind, run_store_cell s a _ _ hv]
    have h1 := store_inv hinv x a ha .rng hkx (.iter (.range (p + 1) q)) trivial (lt_of_has hx)
    rw [run_setOps_has hx] at h1
    obtain ⟨b, hb⟩ := h1.cell d hcd
    obtain ⟨-, old, ho, -⟩ := h1.live d b hb
    have h2 := store_inv h1 d b hb .int hkd (.int p) trivial
      (h1.fsz ▸ lt_of_getElem? hb)
    refine ⟨_, ?_, h2, foot_trans (foot_storeCell f s x a _ ha (hinv.notLent hux))
      (foot_storeCell f _ d b _ hb (hinv.notLent hud))⟩
    simp only [run_evalPlace_local _ f d b 99999 h1.top (plain_of_inv h1 hb),
      run_store_cell _ b _ _ ho]
  · refine .inl ?_
    simp only [hpq, ↓reduceIte]

/-- A value of a shape that is not scalar is not a scalar value. -/
theorem isScalar_false_of_valOk {k : VTy} {v : Val} (hk : scalarK k = false) (hv : ValOk k v) :
    v.isScalar = false := by
  cases v <;> first | rfl | (cases k <;> simp_all [scalarK, ValOk])

/-- The next step of an iterator over the elements of a `Vec` of a shape that is not scalar
(stage EL): it goes to the block after the loop with no change, or it stores the next
iterator and a reference to the element in an element reference local, and goes to the loop
body. -/
theorem itrNextRef_run (env : Env) {tys : Tys} {bd : Body} {s : State} {f : Frame}
    {c i : Cells} (hinv : FrameInv tys bd s f c i) (x d : LocalId) (n m : BlockId) (e : VTy)
    (hx : i.has x = true) (hkx : itrOf tys bd x = some e) (hux : upvarL bd x = false)
    (hsc : scalarK e = false) (hkd : refKindOf tys bd d = some e) (hre : erefL bd d = true)
    (hri : irefL tys bd d = false)
    (htg : ∀ y ∈ (targets tys bd).getD x [], y ∈ (targets tys bd).getD d [])
    (hud : upvarL bd d = false) (hcd : c.has d = true) :
    StateT.run (ExceptT.run (execTerm env bd (.IterNext ⟨x, #[]⟩ ⟨d, #[]⟩ n m))) s =
        StateT.run (ExceptT.run (goto env m)) s ∨
      ∃ s', StateT.run (ExceptT.run (execTerm env bd (.IterNext ⟨x, #[]⟩ ⟨d, #[]⟩ n m))) s =
          StateT.run (ExceptT.run (goto env n)) s' ∧
        FrameInv tys bd s' f c (i.run (setOps d)) ∧ Foot f O s s' := by
  obtain ⟨a, v, ha, hv, hat⟩ := hinv.itrs x hx (by rw [hkx]; rfl)
  obtain ⟨e', b, buf, ps, w, j, hi, he', rfl, hw, hkr, hp, hor⟩ := id hat
  rw [hkx] at he'; cases he'
  have hcb : IsCell s b := by
    rcases hor with ⟨y, -, hyb, -⟩ | ⟨-, w', hw', l, hl⟩
    · exact isCell_top hinv.top hyb
    · exact .inl ⟨w', List.mem_of_mem_tail hw', l, hl⟩
  have hab' : a ≠ b := by
    intro hab; subst hab
    rcases hor with ⟨y, -, hyb, hh⟩ | ⟨hn, -⟩
    · have hxy := hinv.distinct x y a ha hyb
      subst hxy
      have hk : (itrOf tys bd x).isSome = true := by rw [hkx]; rfl
      rcases hh with hh | hh
      · rw [vecOf_of_itr hk] at hh; cases hh
      · rw [ownOf_of_itr hk] at hh; cases hh
    · exact hn x ha
  obtain ⟨hab, xs, hxs⟩ : buf ∈ bufsAt s.heap b ∧
      ∃ xs, s.heap[buf]? = some (some (Val.list (some e) xs)) := by
    rcases hinv.own.treeC b hcb w hw with ⟨bs, hbs⟩ | ⟨tk, htk⟩
    · obtain ⟨h1, h2⟩ := get_vec_tree _ ps _ w bs buf _ hbs hp
      exact ⟨by rw [bufsAt_some hw hbs]; exact h1, h2⟩
    · subst htk; cases ps <;> simp [Val.get?, Val.part?] at hp
  unfold execTerm
  simp only [run_bind, evalPlace, deepFuel_succ,
    run_evalPlace_local s f x a 99999 hinv.top (plain_of_inv hinv ha), run_load s a _ hv,
    run_load s buf _ hxs]
  cases hj : (if j < hi then xs[j]? else none) with
  | none => exact .inl rfl
  | some y =>
    refine .inr ?_
    have hy : xs[j]? = some y := by
      split at hj
      · exact hj
      · cases hj
    have hyk : ValOk e y := (hinv.own.nolin b buf hcb hab xs hxs y (List.mem_of_getElem? hy)).valOk rfl
    have hsy : y.isScalar = false := isScalar_false_of_valOk hsc hyk
    simp only [run_bind, run_store_cell s a _ _ hv, hsy, Bool.false_eq_true, ↓reduceIte]
    have h1 := itr_store_inv hinv x a ha (.iter (.elems buf (j + 1) hi))
      ⟨e, b, buf, ps, w, j + 1, hi, hkx, rfl, hw, hkr, hp, hor⟩ (lt_of_has hx)
    rw [run_setOps_has hx] at h1
    have hbk := bufKeep_storeCell (x := .iter (.elems buf (j + 1) hi)) hinv.own
      (isCell_top hinv.top ha) hcb hab'
    obtain ⟨b2, hb⟩ := h1.cell d hcd
    obtain ⟨-, old, ho, -⟩ := h1.live d b2 hb
    have hra : RefAt tys bd (storeCell s a (.iter (.elems buf (j + 1) hi))) f d
        (.ref ⟨buf, [j]⟩) := by
      refine .inr ⟨e, b, buf, j, xs, y, .inl hre, hkd, rfl, by rw [hbk.1]; exact hab,
        by rw [hbk.2 buf hab]; exact hxs, hy, hyk, ?_, fun h => by rw [hri] at h; cases h⟩
      rcases hor with ⟨y', hy', hyb, hh⟩ | ⟨hn, w', hw', l, hl⟩
      · exact .inl ⟨y', htg y' hy', hyb, hh⟩
      · exact .inr ⟨hn, .inl ⟨w', hw', l, hl⟩⟩
    have h2 := ref_store_inv h1 d b2 hb _ hra (h1.fsz ▸ lt_of_getElem? hb)
    refine ⟨_, ?_, h2, foot_trans (foot_storeCell f s x a _ ha (hinv.notLent hux))
      (foot_storeCell f _ d b2 _ hb (hinv.notLent hud))⟩
    simp only [run_evalPlace_local _ f d b2 99999 h1.top (plain_of_inv h1 hb),
      run_store_cell _ b2 _ _ ho]

/-- The next step of an iterator of the fragment (`iterNextOk`). -/
theorem iterNextOk_run (env : Env) {tys : Tys} {bd : Body} {s : State} {f : Frame} {c i : Cells}
    (hinv : FrameInv tys bd s f c i) (x d : LocalId) (n m : BlockId) (hx : i.has x = true)
    (hok : iterNextOk tys bd x d = true) (hux : upvarL bd x = false) (hud : upvarL bd d = false)
    (hcd : c.has d = true) :
    StateT.run (ExceptT.run (execTerm env bd (.IterNext ⟨x, #[]⟩ ⟨d, #[]⟩ n m))) s =
        StateT.run (ExceptT.run (goto env m)) s ∨
      ∃ s', StateT.run (ExceptT.run (execTerm env bd (.IterNext ⟨x, #[]⟩ ⟨d, #[]⟩ n m))) s =
          StateT.run (ExceptT.run (goto env n)) s' ∧
        FrameInv tys bd s' f c (i.run (setOps d)) ∧ Foot f O s s' := by
  simp only [iterNextOk, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hok
  rcases hok with ⟨hkx, hkd⟩ | hok
  · exact iterNext_run env hinv x d n m hx hkx hux hkd hud hcd
  · split at hok
    · rename_i e he
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true',
        List.all_eq_true, List.contains_iff_mem] at hok
      rcases hok with hok | ⟨⟨⟨⟨hsc, hkd⟩, hre⟩, hri⟩, htg⟩
      · exact itrNext_run env hinv x d n m e hx he hux hok.1 hok.2 hud hcd
      · exact itrNextRef_run env hinv x d n m e hx he hux hsc hkd hre (by simpa using hri) htg hud hcd
    · cases hok

/-- A terminator of the fragment changes no cell state. -/
theorem termFrag_uses {tys : Tys} {bd : Body} {i : Cells} {tk : TermKind}
    (h : termFrag tys bd i tk = true) :
    UsesOnly tk.useOps := by
  cases tk with
  | Goto _ | Unreachable => exact fun _ h => (by cases h)
  | Switch on _ _ => exact usesOnly_operand on
  | IterNext p d _ _ => exact usesOnly_append (usesOnly_place p) (usesOnly_place d)
  | ScopeWait p orphans _ _ =>
    refine usesOnly_append (usesOnly_place p) ?_
    intro op hop
    obtain ⟨l, _, rfl⟩ := List.mem_map.mp hop
    exact ⟨l, rfl⟩
  | _ => simp [termFrag] at h

theorem run_derefVal_scope (sid : Nat) (s : State) :
    StateT.run (ExceptT.run (derefVal (.scope sid))) s = (.ok (.scope sid), s) := rfl

/-- `allM isDone` reads the state and changes nothing (M10 part 3). -/
theorem run_allM_isDone (s : State) : ∀ cs : List Nat,
    StateT.run (ExceptT.run (cs.allM isDone)) s =
      (.ok (cs.all fun c => ((s.tasks[c]?).map (·.st == .done)).getD true), s)
  | [] => rfl
  | c :: cs => by
    have ih := run_allM_isDone s cs
    have hc : StateT.run (ExceptT.run (isDone c)) s =
        (.ok (((s.tasks[c]?).map (·.st == .done)).getD true), s) := rfl
    simp only [List.allM, run_bind, hc, List.all_cons]
    cases ((s.tasks[c]?).map (·.st == .done)).getD true
    · rfl
    · simp only [ih, Bool.true_and]

/-- Each child of the scope is done (or is no task). -/
def ChildrenDone (s : State) (sc : ScopeRec) : Prop :=
  ∀ c ∈ sc.children, ∀ tc : Weft.Sem.Task, s.tasks[c]? = some tc → tc.st = .done

theorem all_isDone {s : State} {sc : ScopeRec} (h : ChildrenDone s sc) :
    (sc.children.all fun c => ((s.tasks[c]?).map (·.st == .done)).getD true) = true := by
  rw [List.all_eq_true]
  intro c hc
  cases e : s.tasks[c]? with
  | none => rfl
  | some tc => simp only [h c hc tc e, Option.map_some, Option.getD_some]; rfl

/-- A `ScopeWait` on a scope with no failure (or whose failure went to the owner before)
whose children are all done goes to its
next block. -/
theorem run_scopeWait_term (env : Env) (bd : Body) (s : State) (f : Frame) (x : LocalId)
    (orphans : Array LocalId) (n : BlockId) (u : Option BlockId) (a : Addr) (sid : Nat)
    (sc : ScopeRec) (ht : TopIs s f) (hpl : PlainLocal f x a)
    (hv : s.heap[a]? = some (some (.scope sid))) (hsc : s.scopes[sid]? = some sc)
    (hfl : sc.failure = none ∨ sc.propagated = true) (hcd : ChildrenDone s sc) :
    StateT.run (ExceptT.run (execTerm env bd (.ScopeWait ⟨x, #[]⟩ orphans n u))) s =
      StateT.run (ExceptT.run (goto env n)) s := by
  unfold execTerm
  simp only [run_bind, evalPlace, deepFuel_succ, run_evalPlace_local s f x a 99999 ht hpl,
    run_load s a _ hv, run_derefVal_scope, run_get, hsc, Option.map_some, Option.getD_some,
    run_allM_isDone, all_isDone hcd, ↓reduceIte]
  rcases hfl with h | h
  · rw [h]
  · cases sc.failure with
    | none => rfl
    | some m => simp only [h]; rfl

/-- The top frame is at a `ScopeWait` whose scope has a child task that is not done
(M10 part 3), or whose failure the owner did not see (stage X4): the task blocks there,
or it runs `fail`. -/
def AtWaitB (env : Env) (s : State) : Prop :=
  ∃ (f : Frame) (ws : List SFrame) (bd : Body) (blk : Block) (x : LocalId) (o : Array LocalId)
    (n : BlockId) (u : Option BlockId) (a : Addr) (sid : Nat) (sc : ScopeRec),
    s.frames = .code f :: ws ∧ env.prog.bodies[f.body]? = some bd ∧
    bd.blocks[f.block]? = some blk ∧ f.stmt = blk.stmts.size ∧
    blk.term.kind = .ScopeWait ⟨x, #[]⟩ o n u ∧ f.cells[x]? = some (some a) ∧
    s.heap[a]? = some (some (.scope sid)) ∧ s.scopes[sid]? = some sc ∧
    (¬ ChildrenDone s sc ∨ (sc.failure ≠ none ∧ sc.propagated = false))

/-- A statement step of a frame at block `blk` of body `bd` whose statements are of the
fragment: no UB, and the frame invariant holds at the next statement (M9 step D: for a
block and a cleanup block). -/
theorem stmt_gen (env : Env) (tys : Tys) (bd : Body) (s : State) (f : Frame)
    (hb : env.prog.bodies[f.body]? = some bd) (htys : env.tys = tys) (blk : Block) (c0 i0 : Cells)
    (hblk : bd.blocks[f.block]? = some blk)
    (hk : f.stmt < blk.stmts.size)
    (hst : stmtFrag tys bd (c0.run (stmtsOps bd blk f.stmt))
        (i0.run (stmtsInit blk f.stmt)) blk.stmts[f.stmt].kind = true ∨
      (ixFrag tys bd (guardsAt blk f.stmt) (c0.run (stmtsOps bd blk f.stmt))
        (i0.run (stmtsInit blk f.stmt)) blk.stmts[f.stmt].kind = true ∧
        ∀ g ∈ guardsAt blk f.stmt, Guard s.heap f.cells g))
    (hinv : FrameInv tys bd s f (c0.run (stmtsOps bd blk f.stmt)) (i0.run (stmtsInit blk f.stmt)))
    (hvw : ViewVals tys bd s f) (hvr : ViewRefs tys bd s f)
    (hO : ∀ (l : LocalId) (a : Addr), f.cells[l]? = some (some a) → ∀ b ∈ bufsAt s.heap a, O b)
    (hclo : ∀ blk, bd.blocks[f.block]? = some blk → ∀ (j : Nat) (hj : j < blk.stmts.size),
      StmtClo env tys blk.stmts[j].kind) (hlt : ∀ a, IsCell s a → a < s.heap.size) :
    Safe (step env) s fun _ s' =>
      (∃ cs, FrameInv tys bd s' { f with stmt := f.stmt + 1, cells := cs }
          (c0.run (stmtsOps bd blk (f.stmt + 1))) (i0.run (stmtsInit blk (f.stmt + 1))) ∧
        NewCells f { f with stmt := f.stmt + 1, cells := cs } s ∧
        ((∀ g ∈ guardsAt blk f.stmt, Guard s.heap f.cells g) →
          ∀ g ∈ guardsAt blk (f.stmt + 1), Guard s'.heap cs g)) ∧ Foot f O s s' := by
  obtain ⟨fs, hfr⟩ := hinv.top
  refine (safe_congr _ _ s _ (run_step_code env s f fs bd blk hfr hb hblk)).mpr ?_
  simp only [hk, ↓reduceDIte]
  have h1 := inv_move (s' := withTop s { f with stmt := f.stmt + 1 }) hinv
    (topIs_withTop s f _ ⟨fs, hfr⟩) rfl rfl rfl (heap_withTop _ _) (kept_withTop _ _)
    (capture_withTop _ _) (tail_withTop' _ _)
  have hvw1 : ViewVals tys bd (withTop s { f with stmt := f.stmt + 1 })
      { f with stmt := f.stmt + 1 } := viewVals_congr hvw rfl (heap_withTop _ _)
  have hvr1 : ViewRefs tys bd (withTop s { f with stmt := f.stmt + 1 })
      { f with stmt := f.stmt + 1 } :=
    viewRefs_congr hvr rfl rfl (heap_withTop _ _) (tail_withTop' _ _)
      fun _ hb => hb.congr (cur_withTop _ _).symm (tasks_withTop _ _).symm (.of_eq (scopes_withTop _ _).symm)
  have hlt1 : ∀ a, IsCell (withTop s { f with stmt := f.stmt + 1 }) a →
      a < (withTop s { f with stmt := f.stmt + 1 }).heap.size := fun a ha => by
    rw [heap_withTop]
    exact hlt a (isCell_withTop_sub (g := { f with stmt := f.stmt + 1 }) ⟨fs, hfr⟩
      (fun l b hb => ⟨l, hb⟩) ha)
  have h2 : Safe (execStmt env bd blk.stmts[f.stmt].kind)
      (withTop s { f with stmt := f.stmt + 1 }) fun _ s' =>
      ((∃ cs, FrameInv tys bd s' { f with stmt := f.stmt + 1, cells := cs }
          ((c0.run (stmtsOps bd blk f.stmt)).run (bd.stmtOps blk.stmts[f.stmt].kind))
          ((i0.run (stmtsInit blk f.stmt)).run blk.stmts[f.stmt].kind.initOps)) ∧
        Foot { f with stmt := f.stmt + 1 } O (withTop s { f with stmt := f.stmt + 1 }) s') ∧
        ∀ g, TopIs s' g → NewCells { f with stmt := f.stmt + 1 } g
          (withTop s { f with stmt := f.stmt + 1 }) := by
    rcases hst with hst | ⟨hst, hG⟩
    · exact safe_and _ _ _ _ (safe_and _ _ _ _ (stmt_inv env tys bd _ _ _ _ htys _ h1 hvw1 hvr1 hst
        (hclo blk hblk f.stmt hk) hlt1)
        (stmt_foot (O := O) env tys bd _ _ _ _ htys _ h1 hvw1 hvr1 hst (hclo blk hblk f.stmt hk)
          (fun l a h b hb => hO l a h b (by rwa [heap_withTop] at hb)) hlt1))
        (stmt_new env tys bd _ _ _ _ htys _ h1 hvw1 hvr1 hst (hclo blk hblk f.stmt hk) hlt1)
    · refine safe_mono _ _ _ _ (ix_step (O := O) env htys h1 _
        (fun g hg => by rw [heap_withTop]; exact hG g hg) _ hst) ?_
      rintro _ s' ⟨h3, h4⟩
      refine ⟨⟨⟨f.cells, h3⟩, h4⟩, fun g hg => ?_⟩
      have : g = _ := topIs_unique hg h3.top
      subst this
      exact fun l' a' h' => Or.inl ⟨l', h', id⟩
  -- A bounds check adds its index to the checked indexes.
  have h2g : Safe (execStmt env bd blk.stmts[f.stmt].kind)
      (withTop s { f with stmt := f.stmt + 1 }) fun _ s' =>
      (∀ g ∈ guardsAt blk f.stmt, Guard s.heap f.cells g) →
        ∀ cs, TopIs s' { f with stmt := f.stmt + 1, cells := cs } →
          ∀ g ∈ guardsAt blk (f.stmt + 1), Guard s'.heap cs g := by
    by_cases hbd : ∃ p j, blk.stmts[f.stmt].kind = .Bounds p (.Copy ⟨j, #[]⟩)
    · obtain ⟨p, j, he⟩ := hbd
      have hs : stmtFrag tys bd (c0.run (stmtsOps bd blk f.stmt))
          (i0.run (stmtsInit blk f.stmt)) (.Bounds p (.Copy ⟨j, #[]⟩)) = true := by
        rw [he] at hst
        rcases hst with hst | ⟨hst, _⟩
        · exact hst
        · simp [ixFrag] at hst
      rw [he]
      refine safe_mono _ _ _ _ (bounds_guard env h1 p j hs) ?_
      rintro _ s' ⟨hs', hgd⟩ hG cs hcs g hg
      subst hs'
      have hc := topIs_unique hcs h1.top
      have hc' : cs = f.cells := by injection hc
      subst hc'
      obtain ⟨p', j', he', hg'⟩ := guardsAt_succ blk hk hg
      rw [he] at he'
      injection he' with e1 e2
      injection e2 with e2
      injection e2 with e2
      subst e1 e2
      rcases hg' with rfl | hg'
      · exact hgd
      · rw [heap_withTop]; exact hG g hg'
    · refine safe_mono _ _ _ _ h2 fun _ _ _ _ _ _ g hg => ?_
      obtain ⟨p', j', he', -⟩ := guardsAt_succ blk hk hg
      exact absurd ⟨p', j', he'⟩ hbd
  refine safe_bind _ _ s _ (fun _ s' => s' = withTop s { f with stmt := f.stmt + 1 })
    (by unfold Safe; rw [run_setTop s f _ ⟨fs, hfr⟩]) ?_
  rintro _ s1 rfl
  refine safe_mono _ _ _ _ (safe_and _ _ _ _ h2 h2g) ?_
  rintro _ s' ⟨⟨⟨⟨cs, h3⟩, hft⟩, hnew⟩, hgd⟩
  have hfoot : Foot f O s s' :=
    foot_pre f _ s _ s' (heap_withTop _ _) (kept_withTop _ _) (capture_withTop' _ _) (tail_withTop _ _)
      (calm_withTop _ _) rfl hft
  have hnc : NewCells f { f with stmt := f.stmt + 1, cells := cs } s := by
    intro l a h
    rcases hnew _ h3.top l a h with ⟨l', h'⟩ | h'
    · exact Or.inl ⟨l', h'⟩
    · rw [heap_withTop] at h'; exact Or.inr h'
  refine ⟨⟨cs, ?_, hnc, fun hG => hgd hG cs h3.top⟩, hfoot⟩
  rw [stmtsOps_succ bd blk f.stmt hk, stmtsInit_succ blk f.stmt hk, run_append, run_append]
  exact h3

/-- A statement step of a frame of the fragment (before the terminator of its block):
no UB, and the frame stays at its block (M9 step B.2). -/
theorem stmt_at (env : Env) (tys : Tys) (bd : Body) (ca ia : CellAnn) (s : State)
    (f : Frame) (hfrag : Frag tys bd ca ia) (hat : At env tys bd ca ia s f)
    (hvw : ViewVals tys bd s f) (hvr : ViewRefs tys bd s f)
    (hO : ∀ (l : LocalId) (a : Addr), f.cells[l]? = some (some a) → ∀ b ∈ bufsAt s.heap a, O b)
    (hclo : ∀ blk, bd.blocks[f.block]? = some blk → ∀ (j : Nat) (hj : j < blk.stmts.size),
      StmtClo env tys blk.stmts[j].kind) (hlt : ∀ a, IsCell s a → a < s.heap.size)
    (hk0 : ∀ blk, bd.blocks[f.block]? = some blk → f.stmt < blk.stmts.size) :
    Safe (step env) s fun _ s' =>
      (∃ g, At env tys bd ca ia s' g ∧ NewCells f g s ∧ g.body = f.body ∧ g.chain = f.chain ∧
        Moved bd f g ∧ g.block = f.block ∧ g.stmt = f.stmt + 1) ∧ Foot f O s s' := by
  obtain ⟨hb, hr, ⟨blk, c0, i0, hblk, hc0, hi0, hcl, hle, hinv⟩, htys, hgd⟩ := hat
  have hbf := hfrag.blocks f.block blk c0 i0 hblk hc0 hi0 hcl
  have hk := hk0 blk hblk
  refine safe_mono _ s _ _ (stmt_gen env tys bd s f hb htys blk c0 i0 hblk hk
    ((hbf.1 f.stmt hk).imp id fun h => ⟨h, hgd blk hblk⟩) hinv hvw hvr hO hclo hlt) ?_
  rintro _ s' ⟨⟨cs, h3, hnc, hgd'⟩, hfoot⟩
  exact ⟨⟨{ f with stmt := f.stmt + 1, cells := cs }, ⟨hb, hr, ⟨blk, c0, i0, hblk, hc0, hi0,
    hcl, hk, h3⟩, htys, fun blk' h' => by
      rw [hblk] at h'; cases h'; exact hgd' (hgd blk hblk)⟩, hnc, rfl, rfl, ⟨rfl, rfl, rfl, Or.inl ⟨rfl, rfl⟩, rfl⟩, rfl, rfl⟩, hfoot⟩

/-- A step of the machine from a state at a body of the fragment, not at a `Return`,
has no UB and comes to a state at the body again. -/
theorem step_at (env : Env) (tys : Tys) (bd : Body) (ca ia : CellAnn) (s : State)
    (f : Frame) (hfrag : Frag tys bd ca ia) (hat : At env tys bd ca ia s f)
    (hvw : ViewVals tys bd s f) (hvr : ViewRefs tys bd s f)
    (hnr : ∀ blk, bd.blocks[f.block]? = some blk → f.stmt = blk.stmts.size →
      blk.term.kind.leaves = false)
    (hO : ∀ (l : LocalId) (a : Addr), f.cells[l]? = some (some a) → ∀ b ∈ bufsAt s.heap a, O b)
    (hclo : ∀ blk, bd.blocks[f.block]? = some blk → ∀ (j : Nat) (hj : j < blk.stmts.size),
      StmtClo env tys blk.stmts[j].kind) (hlt : ∀ a, IsCell s a → a < s.heap.size)
    (hwb : ¬ AtWaitB env s) :
    Safe (step env) s fun _ s' =>
      (∃ g, At env tys bd ca ia s' g ∧ NewCells f g s ∧ g.body = f.body ∧ g.chain = f.chain ∧ Moved bd f g) ∧
        FootP f O s s' := by
  by_cases hk0 : ∀ blk, bd.blocks[f.block]? = some blk → f.stmt < blk.stmts.size
  · exact safe_mono _ s _ _ (stmt_at env tys bd ca ia s f hfrag hat hvw hvr hO hclo hlt hk0)
      fun _ _ ⟨⟨g, h1, h2, h3, h4, h5, _⟩, hf⟩ => ⟨⟨g, h1, h2, h3, h4, h5⟩, hf.p⟩
  obtain ⟨hb, hr, ⟨blk, c0, i0, hblk, hc0, hi0, hcl, hle, hinv⟩, htys⟩ := hat
  obtain ⟨fs, hfr⟩ := hinv.top
  have hbf := hfrag.blocks f.block blk c0 i0 hblk hc0 hi0 hcl
  refine (safe_congr _ _ s _ (run_step_code env s f fs bd blk hfr hb hblk)).mpr ?_
  split
  · rename_i hk
    exact absurd (fun blk' h' => by rw [hblk] at h'; cases h'; exact hk) hk0
  · rename_i hk
    have he : f.stmt = blk.stmts.size := by omega
    have htf : termFrag tys bd (i0.run (stmtsInit blk blk.stmts.size)) blk.term.kind = true := by
      have hl := hnr blk hblk he
      rcases hbf.2.1 with h | h | h
      · rw [h] at hl; cases hl
      · revert hl h
        cases blk.term.kind <;> simp [callFrag, Weft.IR.TermKind.leaves]
      · exact h
    rw [he] at hinv
    have hu := termFrag_uses htf
    have hinv' : ∀ s1 b, FrameInv tys bd s1 f (c0.run (stmtsOps bd blk blk.stmts.size))
        (((i0.run (stmtsInit blk blk.stmts.size)).run (blk.term.kind.initOps bd.ret)).run
          (blk.term.kind.edgeOps b)) →
        FrameInv tys bd s1 f (c0.run (bd.blockOps blk))
          ((i0.run (bd.initBlockOps blk)).run (blk.term.kind.edgeOps b)) := by
      intro s1 b h
      rw [Body.blockOps, Body.initBlockOps, run_append, run_append,
        run_usesOnly _ _ hu, ← stmtsOps_all, ← stmtsInit_all]
      exact h
    -- After the terminator reads its operand (state `s1`), a `Goto` to a normal
    -- successor comes to the start of the successor.
    have hge : ∀ s1 b, FrameInv tys bd s1 f (c0.run (stmtsOps bd blk blk.stmts.size))
        (((i0.run (stmtsInit blk blk.stmts.size)).run (blk.term.kind.initOps bd.ret)).run
          (blk.term.kind.edgeOps b)) →
        Foot f O s s1 → b ∈ blk.term.kind.normalSuccs →
        Safe (goto env b) s1 fun _ s' =>
          (∃ g, At env tys bd ca ia s' g ∧ NewCells f g s ∧ g.body = f.body ∧
            g.chain = f.chain ∧ Moved bd f g) ∧ FootP f O s s' := by
      intro s1 b h1 hf1 hs
      refine safe_mono _ s1 _ _ (goto_at (O := O) env tys bd ca ia s1 f hfrag hb hr htys blk c0 i0 hblk
        hc0 hi0 b (List.mem_append_left _ hs) (fun blk' h' => by
          obtain ⟨b', hb', hc'⟩ := hbf.2.2.1 b hs
          rw [h'] at hb'; cases hb'; exact hc') (hinv' s1 b h1)) ?_
      rintro _ s' ⟨⟨g, hg, hn, hgb, hgc⟩, hf⟩
      exact ⟨⟨g, hg, fun l a h => (hn l a h).imp id (Nat.le_trans hf1.1), hgb, hgc⟩,
        footP_trans hf1 hf⟩
    -- The cell of the destination of a loop step.
    obtain ⟨-, hops, -, -⟩ := ((show bd.blocks[f.block]'(lt_of_getElem? hblk) = blk by
      have := hblk; rw [Array.getElem?_eq_getElem (lt_of_getElem? hblk)] at this
      exact Option.some.inj this) ▸ hfrag.cells.2.2 f.block (lt_of_getElem? hblk)) c0 hc0
    rw [blockOpsE, opsOk_append, run_envOps, ← stmtsOps_all] at hops
    generalize htk : blk.term.kind = tk at htf hge hops hu
    have hga : (∀ b, tk.edgeOps b = []) → ∀ s1, FrameInv tys bd s1 f
        (c0.run (stmtsOps bd blk blk.stmts.size))
        ((i0.run (stmtsInit blk blk.stmts.size)).run (tk.initOps bd.ret)) →
        Foot f O s s1 → ∀ b, b ∈ tk.normalSuccs →
        Safe (goto env b) s1 fun _ s' =>
          (∃ g, At env tys bd ca ia s' g ∧ NewCells f g s ∧ g.body = f.body ∧
            g.chain = f.chain ∧ Moved bd f g) ∧ FootP f O s s' := fun he s1 h1 hf1 b hs =>
      hge s1 b (by rw [he b]; exact h1) hf1 hs
    cases tk with
    | Goto b => exact hga (fun _ => rfl) s hinv (foot_refl f s) b (by simp [TermKind.normalSuccs])
    | Switch on arms other =>
      simp only [termFrag] at htf
      obtain ⟨k, hk, hku⟩ := keyKind_some htf
      refine (safe_congr _ (readOperand on >>= fun v => switchKey v >>= fun key =>
        match arms.find? (fun (x, _) => x == key) with
        | some (_, b) => goto env b
        | none => goto env other) s _ rfl).mpr ?_
      refine safe_bind _ _ s _ _ (opKindM_step (O := O) hinv on k hk) ?_
      rintro v s1 ⟨hv, hinv1, hf1⟩
      have hsc : Scalar v ∧ v ≠ .unit := by
        rcases hku with rfl | rfl
        · obtain ⟨_, rfl⟩ := valOk_int.mp hv; exact ⟨trivial, by simp⟩
        · obtain ⟨_, rfl⟩ := valOk_bool.mp hv; exact ⟨trivial, by simp⟩
      obtain ⟨key, hkey⟩ := run_switchKey_scalar v s1 hsc.1 hsc.2
      refine safe_bind _ _ s1 _ (fun x s' => s' = s1 ∧ x = key) (by unfold Safe; rw [hkey]; simp) ?_
      rintro key' s2 ⟨hs2, rfl⟩
      rw [hs2]
      split
      · rename_i x b hf
        refine hga (fun _ => rfl) s1 hinv1 hf1 b ?_
        simp only [TermKind.normalSuccs, List.mem_append, List.mem_map, List.mem_cons]
        left
        exact ⟨(x, b), Array.mem_toList_iff.mpr (Array.mem_of_find?_eq_some hf), rfl⟩
      · exact hga (fun _ => rfl) s1 hinv1 hf1 other (by simp [TermKind.normalSuccs])
    | ScopeWait p orphans n u =>
      obtain ⟨x, px⟩ := p
      simp only [termFrag, Bool.and_eq_true, Array.isEmpty_iff] at htf
      obtain ⟨⟨rfl, hhas⟩, hsp⟩ := htf
      obtain ⟨a, sid, ha, hv, sc, hsc, -⟩ := hinv.scps x hhas hsp
      have hcd : ChildrenDone s sc := by
        intro c hc tc htc
        by_cases hd : tc.st = .done
        · exact hd
        · exact absurd ⟨f, fs, bd, blk, x, orphans, n, u, a, sid, sc, hfr, hb, hblk, he, htk, ha, hv,
            hsc, .inl fun h => hd (h c hc tc htc)⟩ hwb
      have hfl : sc.failure = none ∨ sc.propagated = true := by
        by_cases h1 : sc.failure = none
        · exact .inl h1
        by_cases h2 : sc.propagated = true
        · exact .inr h2
        exact absurd ⟨f, fs, bd, blk, x, orphans, n, u, a, sid, sc, hfr, hb, hblk, he, htk, ha, hv,
          hsc, .inr ⟨h1, by simpa using h2⟩⟩ hwb
      refine (safe_congr _ _ s _ (run_scopeWait_term env bd s f x orphans n u a sid _ ⟨fs, hfr⟩
        (plain_of_inv hinv ha) hv hsc hfl hcd)).mpr ?_
      refine hga (fun _ => rfl) s ?_ (foot_refl f s) n (by simp [TermKind.normalSuccs])
      rw [TermKind.initOps, run_usesOnly _ _ (usesOnly_readOps _)]
      exact hinv
    | Unreachable => exact safe_fault _ _ _
    | IterNext it dst n m =>
      obtain ⟨x, px⟩ := it
      obtain ⟨d, pd⟩ := dst
      simp only [termFrag, Bool.and_eq_true, Array.isEmpty_iff,
        Bool.not_eq_true', bne_iff_ne, ne_eq] at htf
      obtain ⟨⟨⟨⟨⟨⟨⟨rfl, hx⟩, hok⟩, hux⟩, rfl⟩, hud⟩, hne⟩, hnm⟩ := htf
      have hcd : (c0.run (stmtsOps bd blk blk.stmts.size)).has d = true := by
        simp only [Bool.and_eq_true] at hops
        exact opsOk_uses bd _ _ (fun op ho => hu op (List.mem_filter.mp ho).1) hops.2 d
          (mem_envOps (by simp [TermKind.useOps, Place.useOps]) hne)
      have hi : (i0.run (stmtsInit blk blk.stmts.size)).run
          (TermKind.initOps bd.ret (.IterNext ⟨x, #[]⟩ ⟨d, #[]⟩ n m)) =
          i0.run (stmtsInit blk blk.stmts.size) := run_usesOnly _ _ (usesOnly_readOps _)
      rw [hi] at hge
      rcases iterNextOk_run (O := O) env hinv x d n m hx hok hux hud hcd with he | ⟨s1, he, h1, hf1⟩
      · refine (safe_congr _ _ s _ he).mpr (hge s m ?_ (foot_refl f s)
          (by simp [TermKind.normalSuccs]))
        simp only [TermKind.edgeOps, hnm, ↓reduceIte]
        exact hinv
      · refine (safe_congr2 _ _ s s1 _ he).mpr (hge s1 n ?_ hf1 (by simp [TermKind.normalSuccs]))
        simpa [TermKind.edgeOps, Place.writeOps] using h1
    | _ => simp [termFrag] at htf

/-- The terminator is a `Goto` or a `Switch` (U5g.7). -/
def IsJump (k : TermKind) : Prop :=
  (∃ n, k = .Goto n) ∨ ∃ on arms o, k = .Switch on arms o

/-- A `Goto` or a `Switch` at the end of a block of the fragment, whose normal successors
come after the block (U5g.7): the frame goes on at the start of a successor, and the
quantum does not end (the flow does not change). -/
theorem jump_at {O : Addr → Prop} (env : Env) (tys : Tys) (bd : Body) (ca ia : CellAnn)
    (s : State) (f : Frame) (hfrag : Frag tys bd ca ia) (hat : At env tys bd ca ia s f)
    (blk : Block) (hblk : bd.blocks[f.block]? = some blk) (hend : f.stmt = blk.stmts.size)
    (hj : IsJump blk.term.kind) (hfw : ∀ m ∈ blk.term.kind.normalSuccs, f.block < m) :
    Safe (step env) s fun _ s' =>
      ((∃ g, At env tys bd ca ia s' g ∧ NewCells f g s ∧ g.body = f.body ∧ g.chain = f.chain ∧
        Moved bd f g ∧ g.block ∈ blk.term.kind.normalSuccs) ∧ FootP f O s s') ∧
        s'.flow = s.flow := by
  obtain ⟨hb, hr, ⟨blk', c0, i0, hblk', hc0, hi0, hcl, -, hinv⟩, htys⟩ := hat
  rw [hblk] at hblk'; cases hblk'
  obtain ⟨fs, hfr⟩ := hinv.top
  have hbf := hfrag.blocks f.block blk c0 i0 hblk hc0 hi0 hcl
  refine (safe_congr _ _ s _ (run_step_code env s f fs bd blk hfr hb hblk)).mpr ?_
  simp only [show ¬ f.stmt < blk.stmts.size by omega, ↓reduceDIte]
  have htf : termFrag tys bd (i0.run (stmtsInit blk blk.stmts.size)) blk.term.kind = true := by
    rcases hbf.2.1 with h | h | h
    · rcases hj with ⟨n, hk⟩ | ⟨on, arms, o, hk⟩ <;> rw [hk] at h <;> cases h
    · rcases hj with ⟨n, hk⟩ | ⟨on, arms, o, hk⟩ <;> rw [hk] at h <;> simp [callFrag] at h
    · exact h
  rw [hend] at hinv
  have hu := termFrag_uses htf
  have hed : ∀ b, blk.term.kind.edgeOps b = [] := by
    rcases hj with ⟨n, hk⟩ | ⟨on, arms, o, hk⟩ <;> rw [hk] <;> exact fun _ => rfl
  have hinv' : ∀ s1 b, FrameInv tys bd s1 f (c0.run (stmtsOps bd blk blk.stmts.size))
      ((i0.run (stmtsInit blk blk.stmts.size)).run (blk.term.kind.initOps bd.ret)) →
      FrameInv tys bd s1 f (c0.run (bd.blockOps blk))
        ((i0.run (bd.initBlockOps blk)).run (blk.term.kind.edgeOps b)) := by
    intro s1 b h
    rw [hed b, Body.blockOps, Body.initBlockOps, run_append, run_append,
      run_usesOnly _ _ hu, ← stmtsOps_all, ← stmtsInit_all]
    exact h
  -- After the terminator reads its operand (state `s1`), a `Goto` to a normal
  -- successor comes to the start of the successor, on a forward edge.
  have hga : ∀ s1, FrameInv tys bd s1 f (c0.run (stmtsOps bd blk blk.stmts.size))
      ((i0.run (stmtsInit blk blk.stmts.size)).run (blk.term.kind.initOps bd.ret)) →
      Foot f O s s1 → ∀ b, b ∈ blk.term.kind.normalSuccs →
      Safe (goto env b) s1 fun _ s' =>
        ((∃ g, At env tys bd ca ia s' g ∧ NewCells f g s ∧ g.body = f.body ∧
          g.chain = f.chain ∧ Moved bd f g ∧ g.block ∈ blk.term.kind.normalSuccs) ∧
          FootP f O s s') ∧ s'.flow = s.flow := by
    intro s1 h1 hf1 b hs
    refine safe_mono _ s1 _ _ (safe_and _ _ _ _ (goto_at (O := O) env tys bd ca ia s1 f hfrag hb
      hr htys blk c0 i0 hblk hc0 hi0 b (List.mem_append_left _ hs) (fun blk' h' => by
        obtain ⟨b', hb', hc'⟩ := hbf.2.2.1 b hs
        rw [h'] at hb'; cases hb'; exact hc') (hinv' s1 b h1))
      (goto_post env s1 f b h1.top hr)) ?_
    rintro _ s' ⟨⟨⟨g, hg, hn, hgb, hgc, hgm⟩, hf⟩, htop, -, -, -, -, -, -, hfl⟩
    obtain ⟨-, -, ⟨_, _, _, _, _, _, _, _, hinvg⟩, -⟩ := id hg
    obtain ⟨xs, hxs⟩ := hinvg.top
    obtain ⟨ys, hys⟩ := htop
    rw [hxs] at hys
    have hge := (List.cons.inj hys).1
    injection hge with hge
    exact ⟨⟨⟨g, hg, fun l a h => (hn l a h).imp id (Nat.le_trans hf1.1), hgb, hgc, hgm,
      by rw [hge]; exact hs⟩, footP_trans hf1 hf⟩, (hfl (hfw b hs)).trans hf1.2.2.2.1.2.1⟩
  generalize htk : blk.term.kind = tk at htf hga hj
  cases tk with
  | Goto b => exact hga s hinv (foot_refl f s) b (by simp [TermKind.normalSuccs])
  | Switch on arms other =>
    simp only [termFrag] at htf
    obtain ⟨k, hk, hku⟩ := keyKind_some htf
    refine (safe_congr _ (readOperand on >>= fun v => switchKey v >>= fun key =>
      match arms.find? (fun (x, _) => x == key) with
      | some (_, b) => goto env b
      | none => goto env other) s _ rfl).mpr ?_
    refine safe_bind _ _ s _ _ (opKindM_step (O := O) hinv on k hk) ?_
    rintro v s1 ⟨hv, hinv1, hf1⟩
    have hsc : Scalar v ∧ v ≠ .unit := by
      rcases hku with rfl | rfl
      · obtain ⟨_, rfl⟩ := valOk_int.mp hv; exact ⟨trivial, by simp⟩
      · obtain ⟨_, rfl⟩ := valOk_bool.mp hv; exact ⟨trivial, by simp⟩
    obtain ⟨key, hkey⟩ := run_switchKey_scalar v s1 hsc.1 hsc.2
    refine safe_bind _ _ s1 _ (fun x s' => s' = s1 ∧ x = key) (by unfold Safe; rw [hkey]; simp) ?_
    rintro key' s2 ⟨hs2, rfl⟩
    rw [hs2]
    split
    · rename_i x b hf
      refine hga s1 hinv1 hf1 b ?_
      simp only [TermKind.normalSuccs, List.mem_append, List.mem_map, List.mem_cons]
      left
      exact ⟨(x, b), Array.mem_toList_iff.mpr (Array.mem_of_find?_eq_some hf), rfl⟩
    · exact hga s1 hinv1 hf1 other (by simp [TermKind.normalSuccs])
  | _ => rcases hj with ⟨_, h⟩ | ⟨_, _, _, h⟩ <;> cases h

/-! ### The check -/

/-- `BlockFrag` as a check. -/
def blockFragB (tys : Tys) (bd : Body) (c0 i0 : Cells) (blk : Block) : Bool :=
  (List.finRange blk.stmts.size).all (fun k =>
    stmtFrag tys bd (c0.run (stmtsOps bd blk k)) (i0.run (stmtsInit blk k)) blk.stmts[k].kind ||
      ixFrag tys bd (guardsAt blk k) (c0.run (stmtsOps bd blk k)) (i0.run (stmtsInit blk k))
        blk.stmts[k].kind) &&
  ((blk.term.kind matches .Return) ||
    callFrag tys bd (i0.run (stmtsInit blk blk.stmts.size)) blk.term.kind ||
    termFrag tys bd (i0.run (stmtsInit blk blk.stmts.size)) blk.term.kind) &&
  blk.term.kind.normalSuccs.all (fun k => match bd.blocks[k]? with
    | some b' => !b'.cleanup
    | none => false) &&
  (flatTerm blk.term.kind || itemTerm tys bd blk.term.kind ||
    erefFree tys bd (i0.run (stmtsInit blk blk.stmts.size)) ||
    valueTerm blk.term.kind && erefFreeL tys bd (i0.run (stmtsInit blk blk.stmts.size)))

theorem blockFragB_sound (tys : Tys) (bd : Body) (c0 i0 : Cells) (blk : Block)
    (h : blockFragB tys bd c0 i0 blk = true) : BlockFrag tys bd c0 i0 blk := by
  simp only [blockFragB, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨hs, ht⟩, hn⟩, he⟩ := h
  refine ⟨fun k hk => hs ⟨k, hk⟩ (List.mem_finRange _), ?_, ?_, by
    rcases he with ((h | h) | h) | ⟨h1, h2⟩
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr ⟨h1, h2⟩))⟩
  · rcases ht with (ht | ht) | ht
    · left
      revert ht
      cases blk.term.kind <;> simp
    · exact Or.inr (Or.inl ht)
    · exact Or.inr (Or.inr ht)
  · intro k hk
    have := hn k hk
    revert this
    cases bd.blocks[k]? with
    | none => simp
    | some b' => intro h; exact ⟨b', rfl, by simpa using h⟩

/-- The check of `Frag.tedges`. -/
def tedgesB (tys : Tys) (bd : Body) (ca : CellAnn) : Bool :=
  (List.range bd.blocks.size).all fun b =>
    match bd.blocks[b]?, ca[b]? with
    | some blk, some (some c0) => blk.term.kind.succs.all fun k =>
      match ca[k]? with
      | some (some t) => (List.range bd.locals.size).all fun l =>
        !tskOf tys bd l || !(c0.run (bd.blockOps blk)).has l || t.has l
      | _ => true
    | _, _ => true

theorem tedgesB_sound {tys : Tys} {bd : Body} {ca : CellAnn} (h : tedgesB tys bd ca = true)
    (b : BlockId) (blk : Block) (c0 : Cells) (hblk : bd.blocks[b]? = some blk)
    (hc0 : ca[b]? = some (some c0)) (k : BlockId) (hk : k ∈ blk.term.kind.succs) (t : Cells)
    (ht : ca[k]? = some (some t)) (l : LocalId) (hl : tskOf tys bd l = true)
    (hh : (c0.run (bd.blockOps blk)).has l = true) : t.has l = true := by
  simp only [tedgesB, List.all_eq_true, List.mem_range] at h
  have h1 := h b (lt_of_getElem? hblk)
  rw [hblk, hc0] at h1
  simp only [List.all_eq_true] at h1
  have h2 := h1 k hk
  rw [ht] at h2
  simp only [List.all_eq_true, List.mem_range] at h2
  have hlz : l < bd.locals.size := by
    obtain ⟨d, k', hd, -⟩ := tskOf_eq hl
    exact lt_of_getElem? hd
  have h3 := h2 l hlz
  simp only [hl, hh, Bool.not_true, Bool.false_or] at h3
  exact h3


/-- The check of `Frag.tretE`. -/
def retTskB (tys : Tys) (bd : Body) (ca : CellAnn) : Bool :=
  !tskOf tys bd bd.ret || match ca[bd.entry]? with
    | some (some t) => t.has bd.ret
    | _ => true

theorem retTskB_sound {tys : Tys} {bd : Body} {ca : CellAnn} (h : retTskB tys bd ca = true) :
    tskOf tys bd bd.ret = true → ∀ t, ca[bd.entry]? = some (some t) → t.has bd.ret = true := by
  intro hk t ht
  simp only [retTskB, hk, ht, Bool.not_true, Bool.false_or] at h
  exact h

/-- `Frag` as a check, with given annotations. -/
def fragB (tys : Tys) (bd : Body) (ca ia : CellAnn) : Bool :=
  cellsOkBE bd ca && initOkBE bd ia &&
  ((List.range bd.blocks.size).all fun b =>
    match bd.blocks[b]?, ca[b]?, ia[b]? with
    | some blk, some (some c0), some (some i0) => blk.cleanup || blockFragB tys bd c0 i0 blk
    | _, _, _ => true) &&
  ((List.range ia.size).all fun b =>
    match ia[b]? with
    | some (some i0) => keptClosed tys bd i0
    | _ => true) &&
  (bd.blocks.toList.all fun blk => !blk.term.kind.succs.contains bd.entry) &&
  (bd.blocks.toList.all fun blk => match blk.term.kind with
    | .Call _ _ d _ _ _ | .Handle _ d _ _ | .Resume _ _ d _ _ | .Perform _ _ _ d _ _
    | .Scope _ d _ _ => !isEnvL bd d.local
    | _ => true) &&
  !isEnvL bd bd.ret && retTskB tys bd ca && tedgesB tys bd ca &&
  bd.entryLocals.all (fun l => l == bd.ret || !tskOf tys bd l) &&
  (bd.blocks.toList.all fun blk => match termDest blk.term.kind with
    | some d => !upvarL bd d
    | none => true) &&
  !upvarL bd bd.ret &&
  ((List.range bd.blocks.size).all fun b =>
    match bd.blocks[b]?, ia[b]? with
    | some blk, some (some i0) => match termDest blk.term.kind with
      | some d => itrFree tys bd (i0.run (stmtsInit blk blk.stmts.size)) d
      | none => true
    | _, _ => true)

theorem fragB_sound (tys : Tys) (bd : Body) (ca ia : CellAnn) (h : fragB tys bd ca ia = true) :
    Frag tys bd ca ia := by
  simp only [fragB, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hc, hi⟩, hb⟩, hk⟩, he⟩, hds⟩, hrt⟩, htr⟩, hte⟩, hten⟩, hud⟩, hur⟩, hid⟩ := h
  refine ⟨cellsOkBE_sound bd ca hc, initOkBE_sound bd ia hi, ?blocks, fun b i0 hi0 => ?closed,
    fun b blk hblk hm => ?entry, fun b blk hblk callee args d caps n u hkd => ?dests,
    fun b blk hblk h d n u hkd => ?hdests, fun b blk hblk kont arg d n u hkd => ?rdests,
    fun b blk hblk cap op args d n u hkd => ?pdests, fun b blk hblk sc d n u hkd => ?sdests,
    by simpa using hrt, retTskB_sound htr, fun l hl hne => by simpa [hne] using hten l hl,
    tedgesB_sound hte, fun b blk hblk d hd => ?udests, by simpa using hur,
    fun b blk i0 hblk hi0 d hd => ?idests⟩
  case idests =>
    have := hid b (lt_of_getElem? hblk)
    simpa only [hblk, hi0, hd] using this
  case udests =>
    have := hud blk (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hblk))
    rw [hd] at this
    simpa using this
  case sdests =>
    have := hds blk (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hblk))
    rw [hkd] at this
    simpa using this
  case rdests =>
    have := hds blk (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hblk))
    rw [hkd] at this
    simpa using this
  case pdests =>
    have := hds blk (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hblk))
    rw [hkd] at this
    simpa using this
  case hdests =>
    have := hds blk (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hblk))
    rw [hkd] at this
    simpa using this
  case closed =>
    have := hk b (lt_of_getElem? hi0)
    rw [hi0] at this; exact this
  case entry =>
    have := he blk (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hblk))
    simp only [Bool.not_eq_true'] at this
    rw [List.contains_iff_mem.mpr hm] at this
    cases this
  case dests =>
    have := hds blk (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hblk))
    rw [hkd] at this
    simpa using this
  case blocks =>
    intro b blk c0 i0 hblk hc0 hi0 hcl
    have := hb b (lt_of_getElem? hblk)
    rw [hblk, hc0, hi0] at this
    simp only [hcl, Bool.false_or] at this
    exact blockFragB_sound tys bd c0 i0 blk this

/-- The check of body `bd` with the annotations of the two analyses. -/
def bodyFrag (tys : Tys) (bd : Body) : Bool := fragB tys bd (cellFix bd) (initFix bd)

theorem bodyFrag_sound (tys : Tys) (bd : Body) (h : bodyFrag tys bd = true) :
    ∃ ca ia, Frag tys bd ca ia :=
  ⟨_, _, fragB_sound tys bd _ _ h⟩

/-- At a `Return` of a body of the fragment, no task handle local that is not foreign and
is not the result has a cell in the cell state (M10 part 3): V6 leaves only the
result. -/
theorem Frag.noTskAtRet {tys : Tys} {bd : Body} {ca ia : CellAnn} (hfrag : Frag tys bd ca ia)
    {b : BlockId} {blk : Block} {c0 : Cells} (hblk : bd.blocks[b]? = some blk)
    (hc0 : ca[b]? = some (some c0)) (hk : blk.term.kind = .Return) :
    ∀ l, tskOf tys bd l = true → bd.foreign l = false → l ≠ bd.ret →
      (c0.run (stmtsOps bd blk blk.stmts.size)).has l = false := by
  intro l hl hfo hne
  have hlt : b < bd.blocks.size := lt_of_getElem? hblk
  have hbe : bd.blocks[b] = blk := by
    rw [Array.getElem?_eq_getElem hlt] at hblk; exact Option.some.inj hblk
  obtain ⟨-, -, hexit, -⟩ := (hbe ▸ hfrag.cells.2.2 b hlt) c0 hc0
  rw [Body.blockOps, hk, run_append, ← stmtsOps_all] at hexit
  simp only [TermKind.useOps, TermKind.exitClass, Body.exitOk, List.all_eq_true,
    List.mem_range] at hexit
  cases hh : (c0.run (stmtsOps bd blk blk.stmts.size)).has l with
  | false => rfl
  | true =>
    have hsz : l < (c0.run (stmtsOps bd blk blk.stmts.size) |>.run []).size := by
      simp only [Cells.run, List.foldl_nil]; exact lt_of_has hh
    have := hexit l hsz
    simp only [Cells.run, List.foldl_nil] at this
    simp only [Cells.run] at hh
    simp [hh, hfo] at this
    exact absurd this hne

end Weft.Safety
