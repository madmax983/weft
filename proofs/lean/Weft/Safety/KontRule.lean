import Weft.Safety.Clause

/-! # The rule for continuation locals (stage MM, MM-d1)

A `resume` of a `multi` continuation copies its template onto the frame that resumes.
The proof needs that frame to be the clause frame of the record. So each body of the
fragment keeps a static rule (`ProgFrag.kontR`): a frame comes to a `resume` only in its
resume region. After its first `resume` (before it, the continuation is fresh and
`FreshInv` holds), it runs there only `Live` and `Dead` statements of other locals. The
cell of its continuation local then holds the continuation of its clause mark. -/

namespace Weft.Safety
open Weft.Sem Weft.IR

/-- The blocks of `bd` whose terminator is a `resume`. -/
def resumeBlocks (bd : Body) : List BlockId :=
  (List.range bd.blocks.size).filter fun b =>
    match bd.blocks[b]? with
    | some blk => (blk.term.kind matches .Resume ..)
    | none => false

/-- One round of the resume region: the blocks with a normal successor in `r`. -/
def regionStep (bd : Body) (r : List BlockId) : List BlockId :=
  (r ++ (List.range bd.blocks.size).filter fun b =>
    match bd.blocks[b]? with
    | some blk => blk.term.kind.normalSuccs.any (r.contains ·)
    | none => false).eraseDups

/-- `n` rounds of `regionStep`. -/
def regionIter (bd : Body) : Nat → List BlockId → List BlockId
  | 0, r => r
  | n + 1, r => regionIter bd n (regionStep bd r)

/-- The resume region of `bd`: the blocks from which a `resume` is reachable along
normal edges (a candidate; `kontRuleB` checks that it is closed). -/
def resumeRegion (bd : Body) : List BlockId := regionIter bd (bd.blocks.size + 1) (resumeBlocks bd)

/-- The blocks of clause body `cb` before its `resume` (U5g.7): the blocks that the normal
edges reach from the entry block, with no edge out of a block that ends with a `resume`.
The search stops after one round for each block; the check `resumeRB` tests that the
list is closed. -/
def preRegion (cb : Body) : List BlockId := Id.run do
  let mut r : List BlockId := [cb.entry]
  for _ in [0:cb.blocks.size] do
    let next := r.flatMap fun b => match cb.blocks[b]? with
      | some blk => match blk.term.kind with
        | .Resume .. => []
        | k => k.normalSuccs
      | none => []
    let r' := (r ++ next).eraseDups
    if r'.length == r.length then break
    r := r'
  return r

/-- A statement of a resume region: `Live` or `Dead` of a local that is not the
continuation local, and `Dead` only of a local with a flat shape. -/
def RegionStmt (tys : Tys) (bd : Body) : StmtKind → Prop
  | .Live l => ∀ kl t, bd.kont = some (kl, t) → l ≠ kl
  | .Dead l => (∀ kl t, bd.kont = some (kl, t) → l ≠ kl) ∧ (kindOf tys bd l).isSome = true
  | _ => False

def regionStmtB (tys : Tys) (bd : Body) : StmtKind → Bool
  | .Live l => match bd.kont with
    | some (kl, _) => l != kl
    | none => true
  | .Dead l => (match bd.kont with
    | some (kl, _) => l != kl
    | none => true) && (kindOf tys bd l).isSome
  | _ => false

theorem regionStmtB_sound {tys : Tys} {bd : Body} {k : StmtKind} (h : regionStmtB tys bd k = true) :
    RegionStmt tys bd k := by
  cases k with
  | Live l =>
    intro kl t e
    simp only [regionStmtB, e, bne_iff_ne, ne_eq] at h
    exact h
  | Dead l =>
    simp only [regionStmtB, Bool.and_eq_true] at h
    refine ⟨fun kl t e => ?_, h.2⟩
    have h1 := h.1
    simp only [e, bne_iff_ne, ne_eq] at h1
    exact h1
  | _ => simp [regionStmtB] at h

/-- A terminator of a resume region. -/
def RegionTerm : TermKind → Prop
  | .Goto _ | .Resume .. => True
  | _ => False

def regionTermB : TermKind → Bool
  | .Goto _ | .Resume .. => true
  | _ => false

theorem regionTermB_sound {k : TermKind} (h : regionTermB k = true) : RegionTerm k := by
  cases k <;> simp_all [regionTermB, RegionTerm]

/-- One round of the forward region: the successors of the blocks of `r`. -/
def fwdStep (bd : Body) (r : List BlockId) : List BlockId :=
  (r ++ r.flatMap fun b => match bd.blocks[b]? with
    | some blk => blk.term.kind.succs
    | none => []).eraseDups

/-- `n` rounds of `fwdStep`. -/
def fwdIter (bd : Body) : Nat → List BlockId → List BlockId
  | 0, r => r
  | n + 1, r => fwdIter bd n (fwdStep bd r)

/-- The blocks where a frame goes on after a `resume`. -/
def resumeNexts (bd : Body) : List BlockId :=
  (List.range bd.blocks.size).flatMap fun b => match bd.blocks[b]? with
    | some blk => (match blk.term.kind with
      | .Resume _ _ _ n _ => [n]
      | _ => [])
    | none => []

/-- The blocks after a first `resume` (a candidate; `kontRuleB` checks that it is closed
under the successors). Before its first `resume`, a clause frame has a fresh
continuation, and `FreshInv` holds; the rule is for the code after it. -/
def afterRegion (bd : Body) : List BlockId :=
  fwdIter bd (bd.blocks.size + 1) (resumeNexts bd)

/-- The local that a terminator that waits writes (a call, a `perform`, a `handle`, a
`resume`, a `Scope` or a `Fork`). -/
def waitDest : TermKind → Option LocalId
  | .Call _ _ d _ _ _ | .Handle _ d _ _ | .Resume _ _ d _ _ | .Scope _ d _ _
  | .Perform _ _ _ d _ _ | .Fork _ _ d _ _ => some d.local
  | _ => none

/-- The rule for the continuation local of body `bd` (MM-d1). A `resume` reads the
continuation local and writes another local; it is in the resume region, and the frame
goes on in the region after a first `resume`. The resume region is closed: a block with
a successor in it is in it. The region after a first `resume` is closed under the
successors. A block in both regions is not a cleanup block, its statements are
`RegionStmt`, and its terminator is a jump or a `resume`. No terminator that waits
writes the continuation local. -/
structure KontRule (tys : Tys) (bd : Body) : Prop where
  kont : ∀ (b : BlockId) (blk : Block), bd.blocks[b]? = some blk →
    ∀ kont arg dest n u, blk.term.kind = .Resume kont arg dest n u →
    ∃ kl t, bd.kont = some (kl, t) ∧ kont = ⟨kl, #[]⟩ ∧ dest.local ≠ kl ∧
      ∀ p, arg = .Move p → p.local ≠ kl
  res : ∀ (b : BlockId) (blk : Block), bd.blocks[b]? = some blk →
    ∀ kont arg dest n u, blk.term.kind = .Resume kont arg dest n u →
      b ∈ resumeRegion bd ∧ n ∈ afterRegion bd
  closed : ∀ (b : BlockId) (blk : Block) (b' : BlockId), bd.blocks[b]? = some blk →
    b' ∈ blk.term.kind.succs → b' ∈ resumeRegion bd → b ∈ resumeRegion bd
  fwd : ∀ (b : BlockId) (blk : Block) (b' : BlockId), bd.blocks[b]? = some blk →
    b' ∈ blk.term.kind.succs → b ∈ afterRegion bd → b' ∈ afterRegion bd
  inR : ∀ (b : BlockId) (blk : Block), b ∈ resumeRegion bd → b ∈ afterRegion bd →
    bd.blocks[b]? = some blk →
    blk.cleanup = false ∧ RegionTerm blk.term.kind ∧
      ∀ (j : Nat) (hj : j < blk.stmts.size), RegionStmt tys bd blk.stmts[j].kind
  dest : ∀ (b : BlockId) (blk : Block), bd.blocks[b]? = some blk →
    ∀ l kl t, waitDest blk.term.kind = some l → bd.kont = some (kl, t) → l ≠ kl

/-- The check of `KontRule`. -/
def kontRuleB (tys : Tys) (bd : Body) : Bool :=
  let R := resumeRegion bd
  let F := afterRegion bd
  (List.range bd.blocks.size).all fun b =>
    match bd.blocks[b]? with
    | some blk =>
      (match blk.term.kind with
        | .Resume ⟨kl', pk⟩ arg dest n _ =>
          pk.isEmpty && R.contains b && F.contains n && (match bd.kont with
            | some (kl, _) => kl' == kl && dest.local != kl &&
              (match arg with
                | .Move p => p.local != kl
                | _ => true)
            | none => false)
        | _ => true) &&
      (blk.term.kind.succs.all fun b' => !R.contains b' || R.contains b) &&
      (!F.contains b || blk.term.kind.succs.all (F.contains ·)) &&
      (!R.contains b || !F.contains b || (!blk.cleanup && regionTermB blk.term.kind &&
        blk.stmts.toList.all fun st => regionStmtB tys bd st.kind)) &&
      (match waitDest blk.term.kind, bd.kont with
        | some l, some (kl, _) => l != kl
        | _, _ => true)
    | none => true

theorem kontRuleB_sound {tys : Tys} {bd : Body} (h : kontRuleB tys bd = true) : KontRule tys bd := by
  have hb : ∀ b blk, bd.blocks[b]? = some blk → _ := fun b blk hblk => by
    have hlt : b < bd.blocks.size := lt_of_getElem? hblk
    have := List.all_eq_true.mp h b (List.mem_range.mpr hlt)
    simp only [hblk] at this
    exact this
  refine ⟨fun b blk hblk kont arg dest n u hk => ?_, fun b blk hblk kont arg dest n u hk => ?_,
    fun b blk b' hblk hs hr => ?_, fun b blk b' hblk hs hf => ?_, fun b blk hr hf hblk => ?_,
    fun b blk hblk l kl t hl hk => ?_⟩
  · have h1 := hb b blk hblk
    simp only [hk, Bool.and_eq_true] at h1
    obtain ⟨⟨⟨⟨⟨⟨⟨hpk, -⟩, -⟩, h3⟩, -⟩, -⟩, -⟩, -⟩ := h1
    obtain ⟨kl', pk⟩ := kont
    cases e : bd.kont with
    | none => simp [e] at h3
    | some p =>
      obtain ⟨kl, t⟩ := p
      simp only [e, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h3
      refine ⟨kl, t, rfl, ?_, h3.1.2, fun p hp => ?_⟩
      · simp only [Array.isEmpty_iff] at hpk
        rw [hpk, h3.1.1]
      · have h4 := h3.2
        rw [hp] at h4
        simpa using h4
  · have h1 := hb b blk hblk
    simp only [hk, Bool.and_eq_true] at h1
    exact ⟨List.contains_iff_mem.mp h1.1.1.1.1.1.1.2, List.contains_iff_mem.mp h1.1.1.1.1.1.2⟩
  · have h1 := (hb b blk hblk)
    simp only [Bool.and_eq_true] at h1
    have h2 := List.all_eq_true.mp h1.1.1.1.2 b' hs
    simp only [Bool.or_eq_true, Bool.not_eq_true', List.contains_iff_mem] at h2
    rcases h2 with h2 | h2
    · rw [List.contains_iff_mem.mpr hr] at h2; cases h2
    · exact h2
  · have h1 := (hb b blk hblk)
    simp only [Bool.and_eq_true] at h1
    have h2 := h1.1.1.2
    have hc : (afterRegion bd).contains b = true := List.contains_iff_mem.mpr hf
    simp only [hc, Bool.not_true, Bool.false_or] at h2
    exact List.contains_iff_mem.mp (List.all_eq_true.mp h2 b' hs)
  · have h1 := (hb b blk hblk)
    simp only [Bool.and_eq_true] at h1
    have h2 := h1.1.2
    have hc : (resumeRegion bd).contains b = true := List.contains_iff_mem.mpr hr
    have hc' : (afterRegion bd).contains b = true := List.contains_iff_mem.mpr hf
    simp only [hc, hc', Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true'] at h2
    obtain ⟨⟨hcl, ht⟩, hs⟩ := h2
    refine ⟨hcl, regionTermB_sound ht, fun j hj => regionStmtB_sound ?_⟩
    exact List.all_eq_true.mp hs _ (Array.mem_toList_iff.mpr (Array.getElem_mem hj))
  · have h1 := (hb b blk hblk)
    simp only [Bool.and_eq_true] at h1
    have h2 := h1.2
    rw [hl, hk] at h2
    simpa using h2

/-- Frame `f` in its resume region is after a first `resume` and holds the continuation
`k` in the cell of its continuation local (MM-d1), when its body keeps the rule. -/
def KontIf (env : Env) (s : State) (f : Frame) (k : Nat) : Prop :=
  ∀ bd, env.prog.bodies[f.body]? = some bd → KontRule env.tys bd → f.block ∈ resumeRegion bd →
    f.block ∈ afterRegion bd ∧ KontCell bd s f k

end Weft.Safety
