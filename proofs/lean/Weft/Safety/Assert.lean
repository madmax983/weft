/-
The `assert` terminator (Track M, stage A). The condition is a bool. When it is `true`,
the frame goes on at the next block, as for a `goto` (`assert_true_step`). When it is
`false`, the task aborts, as for a `fail` that no handler takes: the frames become an
unwinding that ends the task (`abort_ok`). So a program with an `assert` asks that its
bodies can abort (`AllAbort`, `ProgFrag.assert`).
-/
import Weft.Safety.Fail

namespace Weft.Safety
open Weft.Sem Weft.IR

/-- An `assert` is not a terminator of the body of an `on abort` function. -/
theorem not_onAbT_assert (env : Env) (bd : Body) (o : Operand) (n : BlockId)
    (u : Option BlockId) : ¬ OnAbT env bd (.Assert o n u) := by
  rintro (⟨h | h | h | ⟨_, h⟩ | ⟨_, _, _, h⟩⟩ | ⟨_, _, _, _, _, _, _, _, h, -⟩ |
    ⟨_, _, _, _, _, _, _, _, h, -⟩) <;> cases h

/-- A step at an `assert` of the fragment (stage A) from a stack with no fresh
continuation has no UB. When the condition is `true`, the step keeps the stack
invariant, as a step of the frame. When it is `false`, the task aborts: the frames are
an unwinding to the end of the task (`UnwF`), and the bodies can abort. -/
theorem stack_assert (env : Env) (tys : Tys) (B : BodyId → Prop)
    (ann : BodyId → CellAnn × CellAnn) (hP : ProgFrag env tys B ann) (s : State)
    (h0 : StackInv0 env tys B ann s) (hnf : NoFresh s) (has : AtAssert env s)
    (hO : Others s) :
    Safe (step env) s fun _ s' =>
      (((StackInv0 env tys B ann s' ∧ CalmP s s') ∧ OthersStep s s') ∧ FlowPM env tys s s') ∨
      (((UnwF env s' ∧ AllAbort env tys B) ∧ Still s s') ∧ OthersStep s s') := by
  have hnc := hnf.frames
  obtain ⟨f, ws, bd, hfr, hB, hb, hat, hch, hc, hd, hvw, hpm, hid, hfo, htk⟩ := h0
  obtain ⟨f', ws', bd', blk, o, n, u, hfr', hb', hblk, hst, hkd⟩ := has
  rw [hfr] at hfr'
  have e1 := List.cons.inj hfr'
  injection e1.1 with e3
  subst e3; have e2 := e1.2; subst e2
  rw [hb] at hb'; cases hb'
  have hat1 := hat
  obtain ⟨-, -, ⟨blk', c0, i0, hblk', hc0, hi0, hcl, hle, hinv⟩, -⟩ := id hat
  rw [hblk] at hblk'; cases hblk'
  rw [hst] at hinv
  have hfrag := (frag_unique hP f.body bd hB hb).1
  have hbf := hfrag.blocks f.block blk c0 i0 hblk hc0 hi0 hcl
  have hko := assert_kind hbf hkd
  have hS := opKindM_step (O := fun b => ∃ a : Addr, IsCellS s a ∧ b ∈ bufsAt s.heap a)
    hinv o .bool hko
  -- The run of the step up to the read of the condition.
  have hstep : StateT.run (ExceptT.run (step env)) s =
      StateT.run (ExceptT.run (readOperand o >>= fun v => derefVal v >>= fun w => match w with
        | .bool true => goto env n
        | .bool false => abortTask (.failed "the condition is false")
        | _ => ub "an assert of a value that is not a bool")) s := by
    rw [run_step_code env s f ws bd blk hfr hb hblk]
    simp only [show ¬ f.stmt < blk.stmts.size by omega, ↓reduceDIte, hkd]
    rfl
  unfold Safe at hS
  cases hrun : StateT.run (ExceptT.run (readOperand o)) s with
  | mk r s1 =>
  rw [hrun] at hS
  cases r with
  | error e =>
    -- The read faults: the step faults.
    unfold Safe
    rw [hstep, run_bind, hrun]
    cases e <;> exact hS
  | ok v =>
    obtain ⟨hv, hinv1, hft⟩ := hS
    obtain ⟨c, rfl⟩ := valOk_bool.mp hv
    cases c with
    | true =>
      -- The condition is `true`: a step of the frame.
      have hT : Safe (readOperand o) s fun v _ => v = .bool true := by
        unfold Safe; rw [hrun]
      refine safe_mono _ s _ _ (stack_frame env tys B ann s f ws bd hfr hB hb hat1 hch hc hd hvw
        (entry_lite hP hB hb hblk hle fun _ _ _ _ _ _ _ _ _ _ hk' => by
          rw [hkd] at hk'; cases hk') hid hfo hO
        (frag_unique hP f.body bd hB hb).1.entry htk.1
        (.inl (notRegion_of_term htk hb hblk (by rw [hkd]; simp [RegionTerm])))
        (fun h => absurd (h blk hblk) (by omega))
        (assert_true_step env tys bd _ _ s f hfrag hat1 blk hblk hst o n u hkd hT))
        fun _ _ h => .inl h
    | false =>
      -- The condition is `false`: the task aborts.
      have hab := hP.assert f.body bd hB hb f.block blk c0 i0 hblk hc0 hi0 o n u hkd
      have hs1f : s1.frames = .code f :: ws := by
        obtain ⟨xs, hxs⟩ := hinv1.top
        have htl := hft.2.2.1
        rw [hxs, hfr] at htl
        simp only [List.tail_cons] at htl
        rw [hxs, htl]
      obtain ⟨⟨hU, hst'⟩, hos⟩ := abort_ok hP hab hfr hs1f hB hb hat.noRegion hfo hc hd hnf hO
        hinv hinv1 hft f.pending (.failed "the condition is false")
        (chain_noU_of_term hc hb hblk (by rw [hkd]; exact not_onAbT_assert env bd o n u))
      have he : abortedState { s1 with frames := .code { f with pending := f.pending } :: ws }
          (.failed "the condition is false") =
          { s1 with frames := [.unwind s1.frames [] (.finish (.failed "the condition is false"))
            false []] } := by
        simp only [abortedState, hs1f]
      rw [he] at hU hst' hos
      unfold Safe
      rw [hstep, run_bind, hrun]
      dsimp only
      rw [run_bind]
      unfold derefVal; rw [deepFuel_succ]; unfold derefVal.go
      simp only [abortTask, run_pure, run_modify]
      exact .inr ⟨⟨⟨hU, hab⟩, hst'⟩, hos⟩

end Weft.Safety
