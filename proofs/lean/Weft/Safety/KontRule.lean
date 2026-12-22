import Weft.Safety.Clause

/-! # The rule for continuation locals (stage MM, MM-d1)

A `resume` of a `multi` continuation copies its template onto the frame that resumes.
The proof needs that frame to be the clause frame of the record. So a program with a
`multi` operation keeps a static rule: a frame comes to a `resume` only in its resume
region, and there it runs only `Live` and `Dead` statements of other locals. The cell
of its continuation local then holds the continuation of its clause mark. -/

namespace Weft.Safety
open Weft.Sem Weft.IR

/-- The program has a `multi` operation. -/
def MultiProg (env : Env) : Prop :=
  ∃ (e : Nat) (d : EffectDecl) (op : Nat) (od : OpDecl), env.tys.effects[e]? = some d ∧
    d.ops[op]? = some od ∧ od.multi = true

/-- The check of `MultiProg`. -/
def multiProgB (env : Env) : Bool :=
  env.tys.effects.toList.any fun d => d.ops.toList.any (·.multi)

theorem multiProgB_of {env : Env} (h : MultiProg env) : multiProgB env = true := by
  obtain ⟨e, d, op, od, hd, hod, hm⟩ := h
  unfold multiProgB
  refine List.any_eq_true.mpr ⟨d, ?_, List.any_eq_true.mpr ⟨od, ?_, hm⟩⟩
  · exact Array.mem_toList_iff.mpr (Array.mem_of_getElem? hd)
  · exact Array.mem_toList_iff.mpr (Array.mem_of_getElem? hod)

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

/-- The rule for the continuation local of body `bd` (MM-d1). A `resume` reads the
continuation local and writes another local; it is in the resume region. The region
is closed: a block with a successor in it is in it. A block of the region is
not a cleanup block, its statements are `RegionStmt`, and its terminator is a jump or
a `resume`. -/
structure KontRule (tys : Tys) (bd : Body) : Prop where
  kont : ∀ (b : BlockId) (blk : Block), bd.blocks[b]? = some blk →
    ∀ kont arg dest n u, blk.term.kind = .Resume kont arg dest n u →
    ∃ kl t, bd.kont = some (kl, t) ∧ kont = ⟨kl, #[]⟩ ∧ dest.local ≠ kl ∧
      ∀ p, arg = .Move p → p.local ≠ kl
  res : ∀ (b : BlockId) (blk : Block), bd.blocks[b]? = some blk →
    ∀ kont arg dest n u, blk.term.kind = .Resume kont arg dest n u → b ∈ resumeRegion bd
  closed : ∀ (b : BlockId) (blk : Block) (b' : BlockId), bd.blocks[b]? = some blk →
    b' ∈ blk.term.kind.succs → b' ∈ resumeRegion bd → b ∈ resumeRegion bd
  inR : ∀ (b : BlockId) (blk : Block), b ∈ resumeRegion bd → bd.blocks[b]? = some blk →
    blk.cleanup = false ∧ RegionTerm blk.term.kind ∧
      ∀ (j : Nat) (hj : j < blk.stmts.size), RegionStmt tys bd blk.stmts[j].kind

/-- The check of `KontRule`. -/
def kontRuleB (tys : Tys) (bd : Body) : Bool :=
  let R := resumeRegion bd
  (List.range bd.blocks.size).all fun b =>
    match bd.blocks[b]? with
    | some blk =>
      (match blk.term.kind with
        | .Resume ⟨kl', pk⟩ arg dest _ _ =>
          pk.isEmpty && R.contains b && (match bd.kont with
            | some (kl, _) => kl' == kl && dest.local != kl &&
              (match arg with
                | .Move p => p.local != kl
                | _ => true)
            | none => false)
        | _ => true) &&
      (blk.term.kind.succs.all fun b' => !R.contains b' || R.contains b) &&
      (!R.contains b || (!blk.cleanup && regionTermB blk.term.kind &&
        blk.stmts.toList.all fun st => regionStmtB tys bd st.kind))
    | none => true

theorem kontRuleB_sound {tys : Tys} {bd : Body} (h : kontRuleB tys bd = true) : KontRule tys bd := by
  have hb : ∀ b blk, bd.blocks[b]? = some blk → _ := fun b blk hblk => by
    have hlt : b < bd.blocks.size := lt_of_getElem? hblk
    have := List.all_eq_true.mp h b (List.mem_range.mpr hlt)
    simp only [hblk] at this
    exact this
  refine ⟨fun b blk hblk kont arg dest n u hk => ?_, fun b blk hblk kont arg dest n u hk => ?_,
    fun b blk b' hblk hs hr => ?_, fun b blk hr hblk => ?_⟩
  · have h1 := hb b blk hblk
    simp only [hk, Bool.and_eq_true] at h1
    obtain ⟨⟨⟨⟨hpk, -⟩, h3⟩, -⟩, -⟩ := h1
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
    exact List.contains_iff_mem.mp h1.1.1.1.2
  · have h1 := (hb b blk hblk)
    simp only [Bool.and_eq_true] at h1
    have h2 := List.all_eq_true.mp h1.1.2 b' hs
    simp only [Bool.or_eq_true, Bool.not_eq_true', List.contains_iff_mem] at h2
    rcases h2 with h2 | h2
    · rw [List.contains_iff_mem.mpr hr] at h2; cases h2
    · exact h2
  · have h1 := (hb b blk hblk)
    simp only [Bool.and_eq_true] at h1
    have h2 := h1.2
    have hc : (resumeRegion bd).contains b = true := List.contains_iff_mem.mpr hr
    simp only [hc, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true'] at h2
    obtain ⟨⟨hcl, ht⟩, hs⟩ := h2
    refine ⟨hcl, regionTermB_sound ht, fun j hj => regionStmtB_sound ?_⟩
    exact List.all_eq_true.mp hs _ (Array.mem_toList_iff.mpr (Array.getElem_mem hj))

/-- Each body of the program keeps the rule for continuation locals (MM-d1). A program
may perform a `multi` operation only then, and the new facts of the proofs have this
guard: a program that does not keep the rule keeps its proofs as they are. -/
def KontsAll (env : Env) : Prop :=
  ∀ (b : BodyId) (bd : Body), env.prog.bodies[b]? = some bd → KontRule env.tys bd

/-- The check of `KontsAll`. -/
def kontsAllB (env : Env) : Bool := env.prog.bodies.toList.all (kontRuleB env.tys)

theorem kontsAllB_sound {env : Env} (h : kontsAllB env = true) : KontsAll env := by
  intro b bd hb
  exact kontRuleB_sound (List.all_eq_true.mp h bd (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hb)))

/-- Frame `f` in its resume region holds the continuation `k` in the cell of its
continuation local (MM-d1), in a program that keeps the rule. -/
def KontIf (env : Env) (s : State) (f : Frame) (k : Nat) : Prop :=
  KontsAll env → ∀ bd, env.prog.bodies[f.body]? = some bd → f.block ∈ resumeRegion bd →
    KontCell bd s f k

/-- With no rule, `KontIf` holds. -/
theorem kontIf_of_not {env : Env} {s : State} {f : Frame} {k : Nat} (h : ¬ KontsAll env) :
    KontIf env s f k := fun hm => absurd hm h

end Weft.Safety
