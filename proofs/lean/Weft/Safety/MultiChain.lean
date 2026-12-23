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
    {fs : List SFrame} {b : BodyId} (hS : FlatClosed env tys S)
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
  rcases hwt with ⟨callee, caps, u, hk, -, hcb⟩ | ⟨_, _, _, hk, -⟩ | ⟨_, _, _, _, _, hk, -⟩ |
      ⟨_, _, _, hk, -⟩
  · rw [hk] at hft
    cases callee with
    | Value _ => simp [FlatTerm] at hft
    | Fn fn ty =>
      obtain ⟨d, bb, hd, hdb, hbS, hnot⟩ := hft
      have e := hcb fn ty d bb rfl hd hdb
      subst e
      exact ⟨hbS, hnot, hv⟩
  all_goals (rw [hk] at hft; simp [FlatTerm] at hft)

/-- A frame of a body of the flat set `S` is not at a `scope`, a `with_timeout` call or a
`sim.run` call. -/
theorem flat_not_at {env : Env} {tys : Tys} {S : List BodyId} {g : Frame}
    (hS : FlatClosed env tys S) (hg : g.body ∈ S) :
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
    obtain ⟨d', bb, hd', hdb, -⟩ := this
    rw [hd] at hd'; cases hd'
    rw [hto.1] at hdb; cases hdb
  · rw [hbd] at hbd'; cases hbd'
    have := hft blk hblk
    rw [hk] at this
    obtain ⟨d', bb, hd', hdb, -⟩ := this
    rw [hd] at hd'; cases hd'
    rw [hsi.1] at hdb; cases hdb

/-- The frames above a `handle` mark whose frame above it is of a body of the flat set
`S` (`hm`): the top body `b` is in `S`, and each frame of `Q` is a code frame of a body
of `S` with no view and no closure cell. -/
theorem chain_flat {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} {S : List BodyId} (hS : FlatClosed env tys S)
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
          ⟨_, heq, -, -, ⟨hidc, hdc, hhc, op, hop⟩⟩ | ⟨_, heq, hat, -⟩ | ⟨_, _, heq, ⟨hat, -⟩, -⟩ |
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
      | none => false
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
          exact ⟨d, bb, hd, hb, h.1, notHBB_sound h.2⟩
        · simp at h
      · simp at h
  | Handle => simp [flatTermB] at h
  | Scope => simp [flatTermB] at h
  | Resume => simp [flatTermB] at h
  | _ => trivial

/-- The local `l` of body `bd` is flat (a check of the conjuncts of `FlatBody`, a flat
kind, and no environment local). -/
def flatLocalB (tys : Tys) (bd : Body) (l : LocalId) : Bool :=
  (refKindOf tys bd l).isNone && (vecOf tys bd l).isNone && (vrefOf tys bd l).isNone &&
    (ownOf tys bd l).isNone && !fnOf tys bd l && !kontOf tys bd l && !scpOf tys bd l &&
    !tskOf tys bd l && (kindOf tys bd l).isSome && !isEnvL bd l && !bd.foreign l &&
    (kindOf tys bd l).all (fun k => decide k.flat)

/-- `FlatOk` as a check. -/
def flatOkB (env : Env) (tys : Tys) (S : List BodyId) (b : BodyId) : Bool :=
  match env.prog.bodies[b]? with
  | some bd => (List.range bd.locals.size).all (flatLocalB tys bd) &&
      (bd.blocks.all fun blk => flatTermB env S blk.term.kind) && bd.kont.isNone
  | none => false

theorem flatOkB_sound {env : Env} {tys : Tys} {S : List BodyId} {b : BodyId}
    (h : flatOkB env tys S b = true) : FlatOk env tys S b := by
  unfold flatOkB at h
  cases hb : env.prog.bodies[b]? with
  | none => rw [hb] at h; simp at h
  | some bd =>
    rw [hb] at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨hl, ht⟩, hkn⟩ := h
    have hloc : ∀ l, l < bd.locals.size → flatLocalB tys bd l = true := fun l hl' =>
      List.all_eq_true.mp hl l (List.mem_range.mpr hl')
    have hout : ∀ l, ¬ l < bd.locals.size → bd.locals[l]? = none := fun l hl' =>
      Array.getElem?_eq_none (Nat.not_lt.mp hl')
    refine ⟨bd, hb, fun l => ?_, fun l hl' => ?_, fun l => ?_, fun blk hblk => ?_,
      Option.isNone_iff_eq_none.mp hkn⟩
    · by_cases hl' : l < bd.locals.size
      · have := hloc l hl'
        simp only [flatLocalB, Bool.and_eq_true, Option.isNone_iff_eq_none, Bool.not_eq_true',
          Option.isSome_iff_exists] at this
        exact ⟨this.1.1.1.1.1.1.1.1.1.1.1, this.1.1.1.1.1.1.1.1.1.1.2, this.1.1.1.1.1.1.1.1.1.2, this.1.1.1.1.1.1.1.1.2,
          this.1.1.1.1.1.1.1.2, this.1.1.1.1.1.1.2, this.1.1.1.1.1.2, this.1.1.1.1.2⟩
      · have e := hout l hl'
        simp [refKindOf, vecOf, vrefOf, ownOf, fnOf, kontOf, scpOf, tskOf, e]
    · have := hloc l hl'
      simp only [flatLocalB, Bool.and_eq_true] at this
      exact this.1.1.1.2
    · by_cases hl' : l < bd.locals.size
      · have := hloc l hl'
        simp only [flatLocalB, Bool.and_eq_true, Bool.not_eq_true'] at this
        refine ⟨this.1.1.2, this.1.2, fun k hk => ?_⟩
        have h2 := this.2
        rw [hk] at h2
        simpa using h2
      · refine ⟨by simp [isEnvL, hout l hl'], by simp [Body.foreign, Body.localKind?, hout l hl'],
          fun k hk => ?_⟩
        simp [kindOf, hout l hl'] at hk
    · obtain ⟨j, hj, ej⟩ := List.getElem_of_mem hblk
      rw [Array.length_toList] at hj
      have := (Array.all_eq_true.mp ht) j hj
      rw [Array.getElem_toList] at ej
      rw [ej] at this
      exact flatTermB_sound this

/-- `FlatClosed` as a check. -/
def flatClosedB (env : Env) (tys : Tys) (S : List BodyId) : Bool := S.all (flatOkB env tys S)

theorem flatClosedB_sound {env : Env} {tys : Tys} {S : List BodyId}
    (h : flatClosedB env tys S = true) : FlatClosed env tys S :=
  fun b hb => flatOkB_sound (List.all_eq_true.mp h b hb)

/-- The bodies of `S` that are flat in `S`. -/
def flatShrink (env : Env) (tys : Tys) (S : List BodyId) : List BodyId :=
  S.filter (flatOkB env tys S)

/-- `n` steps of `flatShrink`. -/
def flatIter (env : Env) (tys : Tys) : Nat → List BodyId → List BodyId
  | 0, S => S
  | n + 1, S => flatIter env tys n (flatShrink env tys S)

/-- The flat set of the program: the bodies that stay after the steps of `flatShrink`
from all bodies. The proofs use only `flatClosedB` of it. -/
def flatSet (env : Env) (tys : Tys) : List BodyId :=
  flatIter env tys (env.prog.bodies.size + 1) (List.range env.prog.bodies.size)

end Weft.Safety
