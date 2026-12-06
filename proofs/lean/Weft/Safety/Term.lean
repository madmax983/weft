/-
Terminators of the machine (Track M, stage M5): `Goto` and `Switch` in a body with
no copy region.
-/
import Weft.Safety.Place

namespace Weft.Safety

open Weft.Sem Weft.IR

/-- Body `b` has no copy region (`Program.regions`). -/
def NoRegion (env : Env) (b : BodyId) : Prop := ∀ r ∈ env.prog.regions.toList, r.body ≠ b

theorem find_region_none (env : Env) (f : Frame) (b : BlockId) (h : NoRegion env f.body) :
    env.prog.regions.toList.find? (fun r => r.body == f.body && r.blocks.contains b) = none := by
  rw [List.find?_eq_none]
  intro r hr
  simp [h r hr]

/-- A `Goto` in a body with no copy region has no UB. -/
theorem goto_safe (env : Env) (s : State) (f : Frame) (b : BlockId) (ht : TopIs s f)
    (hr : NoRegion env f.body) : Safe (goto env b) s fun _ _ => True := by
  obtain ⟨fs, hfs⟩ := ht
  unfold Safe goto enterBlock enterAt
  simp only [run_bind, run_top s f ⟨fs, hfs⟩, find_region_none env f f.block hr,
    find_region_none env f b hr, run_pure, setTop, run_modify, run_get]
  rw [hfs]
  by_cases hc : (decide (b ≤ f.block) && !f.chain && decide (s.quantumUsed ≥ env.quantum)) = true
  · simp [hc]
  · simp only [hc, Bool.false_eq_true, ↓reduceIte]
    exact trivial

end Weft.Safety

namespace Weft.Safety
open Weft.Sem Weft.IR

theorem run_switchKey_scalar (v : Val) (s : State) (hv : Scalar v) (hu : v ≠ .unit) :
    ∃ k, StateT.run (ExceptT.run (switchKey v)) s = (.ok k, s) := by
  cases v <;> simp only [Scalar] at hv
  · exact absurd rfl hu
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

/-- A `Switch` on a copy of a plain local that holds a scalar, in a body with no copy
region, has no UB. -/
theorem switch_safe (env : Env) (bd : Body) (s : State) (f : Frame) (l : LocalId)
    (a : Addr) (v : Val) (arms : Array (Nat × BlockId)) (otherwise : BlockId)
    (ht : TopIs s f) (hl : PlainLocal f l a) (hv : s.heap[a]? = some (some v))
    (hs : Scalar v) (hu : v ≠ .unit) (hr : NoRegion env f.body) :
    Safe (execTerm env bd (.Switch (.Copy ⟨l, #[]⟩) arms otherwise)) s fun _ _ => True := by
  obtain ⟨k, hk⟩ := run_switchKey_scalar v s hs hu
  have e : StateT.run (ExceptT.run (execTerm env bd (.Switch (.Copy ⟨l, #[]⟩) arms otherwise)))
      s = StateT.run (ExceptT.run (goto env (match arms.find? (fun (x, _) => x == k) with
        | some (_, b) => b
        | none => otherwise))) s := by
    show StateT.run (ExceptT.run (readOperand (.Copy ⟨l, #[]⟩) >>= fun v => switchKey v >>=
      fun k => match arms.find? (fun (x, _) => x == k) with
        | some (_, b) => goto env b
        | none => goto env otherwise)) s = _
    simp only [run_bind, run_readOperand_copy s f l a v ht hl hv, hk]
    split <;> rfl
  exact (safe_congr _ _ s _ e).mpr (goto_safe env s f _ ht hr)

end Weft.Safety
