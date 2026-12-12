/-
The `perform` step (Track M, stage M9 step B.2).

A `perform` of a `once` operation through a capability local finds the mark of a
handler on the stack. The frames from the mark up become a fresh continuation, and the
frame of the clause body goes on top of a clause mark (`stack_perform`). The stack then
has the invariant `FreshInv`. `stack_step` is the main theorem of the stack: each step
keeps `StackInv`.
-/
import Weft.Safety.Stack

namespace Weft.Safety

open Weft.Sem Weft.IR

/-- The main theorem of stage M5: a step of a stack of frames of the fragment has no
UB and keeps the stack invariant, but at the `Return` of the last frame (the end of
the task). -/
theorem stack_step (env : Env) (tys : Tys) (B : BodyId → Prop)
    (ann : BodyId → CellAnn × CellAnn) (hP : ProgFrag env tys B ann) (s : State)
    (hs : StackInv env tys B ann s) (hl : ¬ LastReturn env s) :
    Safe (step env) s fun _ s' => StackInv env tys B ann s' ∧ Steady s s' := by
  rcases hs with ⟨h0, hnf⟩ | hf
  · refine safe_mono _ s _ _ (stack_step0 env tys B ann hP s h0 hnf hl) ?_
    rintro _ s' ⟨h0', hcm⟩
    exact ⟨.inl ⟨h0', hnf.keep hcm.conts⟩, hcm.steady⟩
  by_cases hk0 : ∀ f ws, s.frames = .code f :: ws → ∀ bd blk, env.prog.bodies[f.body]? = some bd →
      bd.blocks[f.block]? = some blk → f.stmt < blk.stmts.size
  · exact safe_mono _ s _ _ (stack_fresh_stmt env tys B ann hP s hf hk0)
      fun _ _ h => ⟨.inr h.1, h.2.steady⟩
  -- At the end of its entry block the clause frame is at the `resume`.
  exact safe_mono _ s _ _ (stack_resume env tys B ann hP s hf hk0)
    fun _ _ h => ⟨.inl h.1, h.2⟩

end Weft.Safety
