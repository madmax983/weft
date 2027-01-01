import Weft.Safety.Stack
import Weft.Safety.CopyInv

/-!
# The frames above a `multi` mark are flat (stage MM, MM-e3 part 3)

A `perform` of a `multi` operation keeps the frames from the top down to the mark as
the template of the continuation. A static check gives a flat set `S` of bodies
(`FlatClosed`) that holds the handled body of each handler with a `multi` operation.
This file shows, by the chain of the stack, that each frame above such a mark is a code
frame of a body of `S`, with no view and no closure cell. A frame of `S` waits only at a
direct call of a body of `S`, so the frame above it is of a body of `S` too. A body of
`S` is not the body of a handler, so no `handle` or clause mark is above the frame.
-/

namespace Weft.Safety
open Weft.Sem Weft.IR

/-- A frame of a body with no environment local has no view. -/
theorem views_nil_of_env {tys : Tys} {bd : Body} {s : State} {g : Frame}
    (hv : ViewVals tys bd s g) (he : ∀ l, isEnvL bd l = false) : g.views = [] := by
  match e : g.views with
  | [] => rfl
  | (l, caps) :: rest =>
    have hl : g.views.lookup l = some caps := by rw [e]; simp [List.lookup]
    have := hv.keys l caps hl
    rw [he l] at this
    cases this

/-- A frame of a body of the flat set `S` that waits for body `b` waits at a direct call
of `b`: so `b` is in `S` and is not the body of a handler. The frame has no view. -/
theorem waits_flat {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} {S : List BodyId} {g : Frame}
    {fs : List SFrame} {b : BodyId} (hS : FlatClosed env tys ann S)
    (hw : Waits env tys B ann s g fs b) (hg : g.body ∈ S) :
    b ∈ S ∧ NotHB env b ∧ g.views = [] := by
  obtain ⟨bd, hbd, -, -, henv, hterm, -⟩ := hS g.body hg
  obtain ⟨bd', blk, _, _, _, _, _, _, hbd', hblk, -, -, -, -, hwt, -⟩ := hw.pos
  rw [hbd] at hbd'; cases hbd'
  have hmem : blk ∈ bd.blocks.toList := by
    obtain ⟨hlt, e⟩ := Array.getElem?_eq_some_iff.mp hblk
    rw [← e]; exact Array.getElem_mem_toList hlt
  have hft := hterm blk hmem
  have hv := views_nil_of_env (hw.views bd hbd).vals fun l => (henv l).1
  rcases hwt with ⟨callee, caps, u, hk, hco, hcb⟩ | ⟨_, _, _, hk, -⟩ | ⟨_, _, _, _, _, hk, -⟩ |
      ⟨_, _, _, hk, -⟩
  · rw [hk] at hft
    cases callee with
    | Value _ => simp [FlatTerm] at hft
    | Fn fn ty =>
      obtain ⟨d, hd, ⟨bb, hdb, hbS, hnot⟩ | ⟨hdb, hint, -⟩⟩ := hft
      · have e := hcb fn ty d bb rfl hd hdb
        subst e
        exact ⟨hbS, hnot, hv⟩
      · rcases hco with ⟨fn', ty', e1, hnat⟩ | ⟨x, e1⟩
        · cases e1; exact absurd hint (hnat d hd hdb)
        · cases e1
  all_goals (rw [hk] at hft; simp [FlatTerm] at hft)

/-- A frame of a body of the flat set `S` is not at a `scope`, a `with_timeout` call or a
`sim.run` call. -/
theorem flat_not_at {env : Env} {tys : Tys} {ann : BodyId → CellAnn × CellAnn} {S : List BodyId}
    {g : Frame}
    (hS : FlatClosed env tys ann S) (hg : g.body ∈ S) :
    ¬ AtScope env g ∧ ¬ AtTimeout env g ∧ ¬ AtSim env g := by
  obtain ⟨bd, hbd, -, -, -, hterm, -⟩ := hS g.body hg
  have hft : ∀ blk, bd.blocks[g.block]? = some blk → FlatTerm env S blk.term.kind := by
    intro blk hblk
    obtain ⟨hlt, e⟩ := Array.getElem?_eq_some_iff.mp hblk
    exact hterm blk (by rw [← e]; exact Array.getElem_mem_toList hlt)
  refine ⟨fun ⟨bd', blk, _, _, _, _, hbd', hblk, hk⟩ => ?_,
    fun ⟨bd', blk, fn, _, d, _, _, _, _, _, hbd', hblk, hk, hd, hto⟩ => ?_,
    fun ⟨bd', blk, fn, _, d, _, _, _, _, _, hbd', hblk, hk, hd, hsi⟩ => ?_⟩
  · rw [hbd] at hbd'; cases hbd'
    have := hft blk hblk
    rw [hk] at this; simp [FlatTerm] at this
  · rw [hbd] at hbd'; cases hbd'
    have := hft blk hblk
    rw [hk] at this
    obtain ⟨d', hd', ⟨bb, hdb, -⟩ | ⟨-, hint, -⟩⟩ := this <;> rw [hd] at hd' <;> cases hd'
    · rw [hto.1] at hdb; cases hdb
    · rw [hto.2] at hint; cases hint
  · rw [hbd] at hbd'; cases hbd'
    have := hft blk hblk
    rw [hk] at this
    obtain ⟨d', hd', ⟨bb, hdb, -⟩ | ⟨-, hint, -⟩⟩ := this <;> rw [hd] at hd' <;> cases hd'
    · rw [hsi.1] at hdb; cases hdb
    · rw [hsi.2] at hint; cases hint

/-- The frames above a `handle` mark whose frame above it is of a body of the flat set
`S` (`hm`): the top body `b` is in `S`, and each frame of `Q` is a code frame of a body
of `S` with no view and no closure cell. -/
theorem chain_flat {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} {S : List BodyId} (hS : FlatClosed env tys ann S)
    {i : Nat} {c : List Clause} {o : HEnv} {g : Frame} {fs : List SFrame}
    (hm : ∀ b' h', MarkOk env tys B ann s h' i c o g.henv b' (Waits env tys B ann s g fs)
      (.code g :: fs) → b' ∈ S) :
    ∀ (n : Nat) (Q : List SFrame) (b : BodyId) (h : HEnv), Q.length ≤ n →
      (∀ w ∈ Q, isUnwind w = false) →
      Chain env tys B ann s b h (Q ++ .handle i c o :: .code g :: fs) →
      b ∈ S ∧ ∀ w ∈ Q, ∃ cf, w = .code cf ∧ cf.body ∈ S ∧ cf.views = [] ∧ cf.owned = [] := by
  intro n
  induction n with
  | zero =>
    intro Q b h hQ _ hch
    match Q, hQ, hch with
    | [], _, hch => exact ⟨hm b h hch.1, fun _ hw => absurd hw List.not_mem_nil⟩
  | succ n ih =>
    intro Q b h hQ hQu hch
    match Q, hQ, hQu, hch with
    | [], _, _, hch => exact ⟨hm b h hch.1, fun _ hw => absurd hw List.not_mem_nil⟩
    | x :: Q', hQ, hQu, hch =>
      have hQ' : Q'.length ≤ n := by simp at hQ; omega
      rcases chain_cases hch with heq | ⟨g1, fs1, hw1, hc1, ⟨heq, -⟩ |
          ⟨_, _, _, heq, ⟨hid, hd, hhd, -, -, -, -, -, -, hhb, -⟩⟩ |
          ⟨_, heq, -, -, ⟨hidc, hdc, hhc, op, hop⟩, -⟩ | ⟨_, heq, hat, -⟩ | ⟨_, _, heq, ⟨hat, -⟩, -⟩ |
          ⟨_, _, heq, hat, -⟩⟩ | ⟨_, _, _, _, _, _, heq, -⟩
      · cases heq
      · -- A code frame: the frame waits at a direct call of `b`.
        obtain ⟨rfl, rfl⟩ := List.cons.inj heq
        obtain ⟨hg1, hQS⟩ :=
          ih Q' g1.body g1.henv hQ' (fun w hw => hQu w (List.mem_cons_of_mem _ hw)) hc1
        obtain ⟨hbS, -, hv⟩ := waits_flat hS hw1 hg1
        refine ⟨hbS, fun w hw => ?_⟩
        rcases List.mem_cons.mp hw with rfl | hw
        · exact ⟨g1, rfl, hg1, hv, hw1.owned⟩
        · exact hQS w hw
      all_goals
        obtain ⟨rfl, heq'⟩ := List.cons.inj heq
        first
          | (have hu := hQu _ (List.mem_cons_self ..)
             simp [isUnwind] at hu
             done)
          | skip
      all_goals
        match Q', hQ', hQu, heq' with
        | [], _, _, heq' => cases heq'
        | y :: Q'', hQ', hQu, heq' =>
          obtain ⟨rfl, rfl⟩ := List.cons.inj heq'
          obtain ⟨hg1, -⟩ := ih Q'' g1.body g1.henv (by simp at hQ'; omega)
            (fun w hw => hQu w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw))) hc1
          first
            | (obtain ⟨-, hnot, -⟩ := waits_flat hS hw1 hg1
               exact absurd hhb (hnot hid hd hhd).1)
            | (obtain ⟨-, hnot, -⟩ := waits_flat hS hw1 hg1
               exact absurd hop ((hnot hidc hdc hhc).2 op))
            | exact absurd hat (flat_not_at hS hg1).1
            | exact absurd hat (flat_not_at hS hg1).2.1
            | exact absurd hat (flat_not_at hS hg1).2.2
            | exact absurd hat.1 (flat_not_at hS hg1).1
            | exact absurd hat.1 (flat_not_at hS hg1).2.1
            | exact absurd hat.1 (flat_not_at hS hg1).2.2

/-! ## The static check of the flat set -/

/-- `NotHB` as a check. -/
def notHBB (env : Env) (bb : BodyId) : Bool :=
  env.prog.handlers.all fun hd => hd.handled != bb && hd.clauses.all fun x => x.2 != bb

theorem notHBB_sound {env : Env} {bb : BodyId} (h : notHBB env bb = true) : NotHB env bb := by
  intro hid hd hhd
  obtain ⟨hlt, e⟩ := Array.getElem?_eq_some_iff.mp hhd
  have := (Array.all_eq_true.mp h) hid hlt
  rw [e] at this
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at this
  refine ⟨this.1, fun op hop => ?_⟩
  obtain ⟨j, hj, ej⟩ := List.getElem_of_mem hop
  rw [Array.length_toList] at hj
  have := (Array.all_eq_true.mp this.2) j hj
  rw [Array.getElem_toList] at ej
  rw [ej] at this
  simp at this

/-- `FlatTerm` as a check. -/
def flatTermB (env : Env) (S : List BodyId) : TermKind → Bool
  | .Handle .. => false
  | .Scope .. => false
  | .Resume .. => false
  | .Call (.Fn fn _) .. =>
    match env.prog.fns[fn]? with
    | some d => match d.body with
      | some bb => S.contains bb && notHBB env bb
      | none => d.intrinsic.isNone && d.name != "sleep" && d.name != "sim.clock.advance"
    | none => false
  | .Call (.Value _) .. => false
  | _ => true

theorem flatTermB_sound {env : Env} {S : List BodyId} {k : TermKind}
    (h : flatTermB env S k = true) : FlatTerm env S k := by
  cases k with
  | Call callee args dest caps n u =>
    cases callee with
    | Value _ => simp [flatTermB] at h
    | Fn fn ty =>
      simp only [flatTermB] at h
      split at h
      · rename_i d hd
        split at h
        · rename_i bb hb
          simp only [Bool.and_eq_true, List.contains_iff_mem] at h
          exact ⟨d, hd, .inl ⟨bb, hb, h.1, notHBB_sound h.2⟩⟩
        · rename_i hb
          simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, bne_iff_ne, ne_eq] at h
          exact ⟨d, hd, .inr ⟨hb, h.1.1, h.1.2, h.2⟩⟩
      · simp at h
  | Handle => simp [flatTermB] at h
  | Scope => simp [flatTermB] at h
  | Resume => simp [flatTermB] at h
  | _ => trivial

/-- `IsHandled` as a check. -/
def isHandledB (env : Env) (b : BodyId) : Bool := env.prog.handlers.any (·.handled == b)

theorem isHandledB_sound {env : Env} {b : BodyId} (h : isHandledB env b = true) :
    IsHandled env b := by
  obtain ⟨j, hj, e⟩ := Array.any_iff_exists.mp h
  exact ⟨j, _, Array.getElem?_eq_getElem hj, by simp at e; first | exact e | exact e.2⟩

/-- The local `l` of body `b` (`bd`) has the facts of `FlatOk` (a check). -/
def flatLocalB (env : Env) (tys : Tys) (b : BodyId) (bd : Body) (l : LocalId) : Bool :=
  !isEnvL bd l && (!bd.foreign l || (upvarL bd l && isHandledB env b)) &&
    (kindOf tys bd l).all (fun k => decide k.flat) && (refKindOf tys bd l).isNone &&
    ((vecOf tys bd l).isNone || bd.foreign l) && (ownOf tys bd l).isNone && !fnOf tys bd l &&
    !kontOf tys bd l && !scpOf tys bd l && !tskOf tys bd l &&
    (bd.foreign l || (kindOf tys bd l).isSome || (vrefOf tys bd l).isSome) &&
    (itrOf tys bd l).isNone && (srefOf tys bd l).isNone

/-- `WaitI` as a check. -/
def waitIB (tys : Tys) (bd : Body) (i : Cells) : Bool :=
  (List.range bd.locals.size).all fun l =>
    (!bd.foreign l || i.has l) && (!i.has l || (vrefOf tys bd l).isNone)

theorem waitIB_sound {tys : Tys} {bd : Body} {i : Cells} (h : waitIB tys bd i = true) :
    WaitI tys bd i := by
  intro l
  by_cases hl : l < bd.locals.size
  · have := List.all_eq_true.mp h l (List.mem_range.mpr hl)
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      Option.isNone_iff_eq_none] at this
    refine ⟨fun hf => ?_, fun hi => ?_⟩
    · rcases this.1 with e | e
      · rw [hf] at e; cases e
      · exact e
    · rcases this.2 with e | e
      · rw [hi] at e; cases e
      · exact e
  · have e : bd.locals[l]? = none := Array.getElem?_eq_none (Nat.not_lt.mp hl)
    refine ⟨fun hf => by simp [Body.foreign, Body.localKind?, e] at hf, fun _ => ?_⟩
    simp [vrefOf, e]

/-- `WaitsAt` as a check. -/
def waitsAtB (tys : Tys) (ann : BodyId → CellAnn × CellAnn) (b : BodyId) (bd : Body) : Bool :=
  (List.range bd.blocks.size).all fun k =>
    match bd.blocks[k]?, (ann b).2[k]? with
    | some blk, some (some i0) => blk.cleanup || match blk.term.kind with
      | .Perform .. => waitIB tys bd ((i0.run (stmtsInit blk blk.stmts.size)).run
          (blk.term.kind.initOps bd.ret))
      | .Call _ args .. => waitIB tys bd ((i0.run (stmtsInit blk blk.stmts.size)).run
          (args.toList.flatMap Operand.initOps))
      | _ => true
    | _, _ => true

theorem waitsAtB_sound {tys : Tys} {ann : BodyId → CellAnn × CellAnn} {b : BodyId} {bd : Body}
    (h : waitsAtB tys ann b bd = true) : WaitsAt tys ann b bd := by
  intro k blk i0 hblk hi hcl
  have hk : k < bd.blocks.size := lt_of_getElem? hblk
  have := List.all_eq_true.mp h k (List.mem_range.mpr hk)
  rw [hblk, hi] at this
  simp only [hcl, Bool.false_or] at this
  refine ⟨fun cap op args pl n u e => ?_, fun callee args dest caps n u e => ?_⟩
  · rw [e] at this; rw [e]; exact waitIB_sound this
  · rw [e] at this; exact waitIB_sound this

/-- `FlatOk` as a check. -/
def flatOkB (env : Env) (tys : Tys) (ann : BodyId → CellAnn × CellAnn) (S : List BodyId)
    (b : BodyId) : Bool :=
  match env.prog.bodies[b]? with
  | some bd => (List.range bd.locals.size).all (flatLocalB env tys b bd) &&
      (bd.blocks.all fun blk => flatTermB env S blk.term.kind) && bd.kont.isNone &&
      waitsAtB tys ann b bd
  | none => false

theorem flatOkB_sound {env : Env} {tys : Tys} {ann : BodyId → CellAnn × CellAnn}
    {S : List BodyId} {b : BodyId}
    (h : flatOkB env tys ann S b = true) : FlatOk env tys ann S b := by
  unfold flatOkB at h
  cases hb : env.prog.bodies[b]? with
  | none => rw [hb] at h; simp at h
  | some bd =>
    rw [hb] at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨hl, ht⟩, hkn⟩, hw⟩ := h
    have hloc : ∀ l, l < bd.locals.size → flatLocalB env tys b bd l = true := fun l hl' =>
      List.all_eq_true.mp hl l (List.mem_range.mpr hl')
    have hout : ∀ l, ¬ l < bd.locals.size → bd.locals[l]? = none := fun l hl' =>
      Array.getElem?_eq_none (Nat.not_lt.mp hl')
    have hL : ∀ l, l < bd.locals.size → isEnvL bd l = false ∧
        (bd.foreign l = true → upvarL bd l = true ∧ IsHandled env b) ∧
        (∀ k, kindOf tys bd l = some k → k.flat) ∧ refKindOf tys bd l = none ∧
        (vecOf tys bd l = none ∨ bd.foreign l = true) ∧ ownOf tys bd l = none ∧
        fnOf tys bd l = false ∧ kontOf tys bd l = false ∧ scpOf tys bd l = false ∧
        tskOf tys bd l = false ∧
        (bd.foreign l = true ∨ (kindOf tys bd l).isSome = true ∨ (vrefOf tys bd l).isSome = true) ∧
        itrOf tys bd l = none ∧ srefOf tys bd l = none := by
      intro l hl'
      have := hloc l hl'
      simp only [flatLocalB, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
        Option.isNone_iff_eq_none] at this
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩ := this
      refine ⟨h1, fun hf => ?_, fun k hk => ?_, h4, ?_, h6, h7, h8, h9, h10, ?_, h12, h13⟩
      · rcases h2 with e | ⟨hu, hh⟩
        · rw [hf] at e; cases e
        · exact ⟨hu, isHandledB_sound hh⟩
      · rw [hk] at h3; simpa using h3
      · rcases h5 with e | e
        · exact .inl e
        · exact .inr e
      · rcases h11 with (e | e) | e
        · exact .inl e
        · exact .inr (.inl e)
        · exact .inr (.inr e)
    refine ⟨bd, hb, fun l => ?_, fun l hl' hf => ?_, fun l => ?_, fun blk hblk => ?_,
      Option.isNone_iff_eq_none.mp hkn, waitsAtB_sound hw⟩
    · by_cases hl' : l < bd.locals.size
      · obtain ⟨-, -, -, h4, h5, h6, h7, h8, h9, h10, -, h12, h13⟩ := hL l hl'
        exact ⟨h4, h5, h6, h7, h8, h9, h10, h12, h13⟩
      · have e := hout l hl'
        simp [refKindOf, vecOf, ownOf, fnOf, kontOf, scpOf, tskOf, itrOf, srefOf, e]
    · rcases (hL l hl').2.2.2.2.2.2.2.2.2.2.1 with e | e | e
      · rw [hf] at e; cases e
      · exact .inl e
      · exact .inr e
    · by_cases hl' : l < bd.locals.size
      · obtain ⟨h1, h2, h3, -⟩ := hL l hl'
        exact ⟨h1, h2, h3⟩
      · refine ⟨by simp [isEnvL, hout l hl'], fun hf => ?_, fun k hk => ?_⟩
        · simp [Body.foreign, Body.localKind?, hout l hl'] at hf
        · simp [kindOf, hout l hl'] at hk
    · obtain ⟨j, hj, ej⟩ := List.getElem_of_mem hblk
      rw [Array.length_toList] at hj
      have := (Array.all_eq_true.mp ht) j hj
      rw [Array.getElem_toList] at ej
      rw [ej] at this
      exact flatTermB_sound this

/-- `FlatClosed` as a check. -/
def flatClosedB (env : Env) (tys : Tys) (ann : BodyId → CellAnn × CellAnn) (S : List BodyId) :
    Bool := S.all (flatOkB env tys ann S)

theorem flatClosedB_sound {env : Env} {tys : Tys} {ann : BodyId → CellAnn × CellAnn}
    {S : List BodyId} (h : flatClosedB env tys ann S = true) : FlatClosed env tys ann S :=
  fun b hb => flatOkB_sound (List.all_eq_true.mp h b hb)

/-- The bodies of `S` that are flat in `S`. -/
def flatShrink (env : Env) (tys : Tys) (ann : BodyId → CellAnn × CellAnn) (S : List BodyId) :
    List BodyId :=
  S.filter (flatOkB env tys ann S)

/-- `n` steps of `flatShrink`. -/
def flatIter (env : Env) (tys : Tys) (ann : BodyId → CellAnn × CellAnn) :
    Nat → List BodyId → List BodyId
  | 0, S => S
  | n + 1, S => flatIter env tys ann n (flatShrink env tys ann S)

/-- The flat set of the program: the bodies that stay after the steps of `flatShrink`
from all bodies. The proofs use only `flatClosedB` of it. -/
def flatSet (env : Env) (tys : Tys) (ann : BodyId → CellAnn × CellAnn) : List BodyId :=
  flatIter env tys ann (env.prog.bodies.size + 1) (List.range env.prog.bodies.size)

end Weft.Safety
