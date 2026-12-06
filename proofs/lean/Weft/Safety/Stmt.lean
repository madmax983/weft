/-
The statements of the scalar fragment (Track M, stage M5).

`stmtFrag` accepts a statement of the fragment in a cell state and an init state:
an assignment of an rvalue of the fragment to a whole scalar local of the same kind,
`Live`, and `Dead` of a local that is not foreign. `stmt_inv` shows that such a
statement has no UB and keeps the frame invariant, with the cell state moved by the
cell ops of the statement and the init state moved by its init ops.
-/
import Weft.Safety.RvMove

namespace Weft.Safety

open Weft.Sem Weft.IR

/-- A statement of the scalar fragment in cell state `c` and init state `i`. -/
def stmtFrag (tys : Tys) (bd : Body) (c i : Cells) : StmtKind → Bool
  | .Assign p rv =>
    p.proj.isEmpty && c.has p.local && decide (p.local < i.size) &&
      (match rvKindM tys bd i rv, kindOf tys bd p.local with
       | some k, some k' => k == k'
       | _, _ => false)
  | .Live l => decide (l < i.size)
  | .Dead l => !bd.foreign l && c.has l && decide (l < i.size)
  | .Print ops => ops.toList.all (showOk tys bd i)
  | _ => false

/-- An assignment of an rvalue of the fragment (with moves) to a whole local of the
same kind: no UB, the frame invariant with the init ops of the statement, and a
footprint in the frame. -/
theorem assign_step (env : Env) {tys : Tys} {bd : Body} {s : State} {f : Frame} {c i : Cells}
    (htys : env.tys = tys) (hinv : FrameInv tys bd s f c i) (l : LocalId) (rv : Rvalue)
    (k : VTy) (hcl : c.has l = true) (hk : rvKindM tys bd i rv = some k)
    (hk' : kindOf tys bd l = some k) (hsz : l < i.size) :
    Safe (execStmt env bd (.Assign ⟨l, #[]⟩ rv)) s fun _ s' =>
      FrameInv tys bd s' f c (i.run (StmtKind.initOps (.Assign ⟨l, #[]⟩ rv))) ∧
        Foot f s s' := by
  have hops : StmtKind.initOps (.Assign ⟨l, #[]⟩ rv) = rv.initOps ++ setOps l := by
    simp [StmtKind.initOps, Place.writeOps]
  have hrun : i.run (rv.initOps ++ setOps l) = (i.run rv.initOps).run (setOps l) := by
    simp only [Cells.run, List.foldl_append]
  rw [hops, hrun]
  exact assign_gen env tys bd s f c _ l rv k hcl hk' (by rw [size_run]; exact hsz)
    (rvKindM_step env htys hinv rv k hk)

/-- A statement of the fragment has no UB and keeps the frame invariant. -/
theorem stmt_inv (env : Env) (tys : Tys) (bd : Body) (s : State) (f : Frame) (c i : Cells)
    (htys : env.tys = tys) (st : StmtKind) (hinv : FrameInv tys bd s f c i) (hst : stmtFrag tys bd c i st = true) :
    Safe (execStmt env bd st) s fun _ s' =>
      ∃ cs, FrameInv tys bd s' { f with cells := cs } (c.run (bd.stmtOps st))
        (i.run st.initOps) := by
  match st, hst with
  | .Assign ⟨l, proj⟩ rv, hst =>
    simp only [stmtFrag, Bool.and_eq_true, decide_eq_true_eq] at hst
    obtain ⟨⟨⟨hp, hcl⟩, hsz⟩, hm⟩ := hst
    have hp' : proj = #[] := by simpa using hp
    subst hp'
    split at hm
    · rename_i k k' hk hk'
      have hkk : k = k' := by simpa using hm
      subst hkk
      have hc : c.run (bd.stmtOps (.Assign ⟨l, #[]⟩ rv)) = c :=
        run_usesOnly c _ (usesOnly_append (usesOnly_rvalue rv) (usesOnly_place _))
      rw [hc]
      exact safe_mono _ s _ _ (assign_step env htys hinv l rv k hcl hk hk' hsz)
        (fun _ _ h => ⟨f.cells, h.1⟩)
    · cases hm
  | .Live l, hst =>
    simp only [stmtFrag, decide_eq_true_eq] at hst
    exact safe_mono _ s _ _ (live_inv env tys bd s f c i l hinv hst)
      (fun _ _ h => h)
  | .Dead l, hst =>
    simp only [stmtFrag, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hst
    obtain ⟨⟨hfor, hcl⟩, hsz⟩ := hst
    have hc : l < c.size := hinv.csz ▸ hsz
    have hops : c.run (bd.stmtOps (.Dead l)) = c.run [.kill l] := by
      simp only [Body.stmtOps, hfor, Bool.false_eq_true, ↓reduceIte]
      split <;> rfl
    rw [hops]
    exact safe_mono _ s _ _ (dead_inv env tys bd s f c i l hinv hcl hfor hc hsz)
      (fun _ _ h => h)
  | .Drop _, hst => cases hst
  | .Consume _, hst => cases hst
  | .Uninit _, hst => cases hst
  | .Bounds _ _, hst => cases hst
  | .Mention _, hst => cases hst
  | .Print ops, hst =>
    simp only [stmtFrag] at hst
    have hc : c.run (bd.stmtOps (.Print ops)) = c := run_usesOnly c _ (usesOnly_flatMap _)
    have hi : i.run (StmtKind.initOps (.Print ops)) = i :=
      run_usesOnly i _ (usesOnly_showInit _ hst)
    rw [hc, hi]
    exact safe_mono _ s _ _ (print_safe env htys hinv ops hst) fun _ s' ⟨o, hs'⟩ => by
      subst hs'; exact ⟨f.cells, inv_out hinv o⟩
  | .UnwindValue _ _, hst => cases hst
  | .UnwindKont _, hst => cases hst

end Weft.Safety
