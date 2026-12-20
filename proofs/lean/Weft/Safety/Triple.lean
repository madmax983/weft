/-
Hoare triples for the machine monad (Track M, stage M5).

`Triple P m Q`: from each state that holds `P`, the run of `m` does not stop with UB;
if it gives a value `a`, the state after it holds `Q a`. A defined stop (a fault,
`unsupported`, the fuel) is not UB, so a triple says nothing about the state after
it. The safety theorems of M5 to M12 are triples of `step`.
-/
import Weft.Sem.Machine

namespace Weft.Safety

open Weft.Sem

/-- The run of `m` from state `s` does not stop with UB; a value `a` and the state
`s'` after it hold `Q a s'`. -/
def Safe {α} (m : M α) (s : State) (Q : α → State → Prop) : Prop :=
  match (m.run).run s with
  | (.ok a, s') => Q a s'
  | (.error (.ub _), _) => False
  | (.error _, _) => True

/-- A Hoare triple of the machine monad. -/
def Triple {α} (P : State → Prop) (m : M α) (Q : α → State → Prop) : Prop :=
  ∀ s, P s → Safe m s Q

theorem safe_pure {α} (a : α) (s : State) (Q : α → State → Prop) (h : Q a s) :
    Safe (pure a : M α) s Q := by
  exact h

theorem safe_bind {α β} (m : M α) (f : α → M β) (s : State) (Q : β → State → Prop)
    (R : α → State → Prop) (hm : Safe m s R) (hf : ∀ a s', R a s' → Safe (f a) s' Q) :
    Safe (m >>= f) s Q := by
  unfold Safe at *
  have e : StateT.run (ExceptT.run (m >>= f)) s =
      match StateT.run (ExceptT.run m) s with
      | (.ok a, s') => StateT.run (ExceptT.run (f a)) s'
      | (.error e, s') => (.error e, s') := by
    rw [ExceptT.run_bind, StateT.run_bind]
    generalize StateT.run (ExceptT.run m) s = x
    rcases x with ⟨r | r, s'⟩ <;> rfl
  rw [e]
  cases h : StateT.run (ExceptT.run m) s with
  | mk r s' =>
    rw [h] at hm
    cases r with
    | ok a => exact hf a s' hm
    | error e => cases e <;> simp_all

theorem safe_fault {α} (msg : String) (s : State) (Q : α → State → Prop) :
    Safe (fault msg : M α) s Q := by
  exact trivial

theorem triple_bind {α β} (P : State → Prop) (m : M α) (f : α → M β)
    (R : α → State → Prop) (Q : β → State → Prop)
    (hm : Triple P m R) (hf : ∀ a, Triple (R a) (f a) Q) : Triple P (m >>= f) Q :=
  fun s hs => safe_bind m f s Q R (hm s hs) fun a s' h => hf a s' h

theorem triple_pure {α} (P : State → Prop) (a : α) : Triple P (pure a : M α) fun _ => P :=
  fun s hs => safe_pure a s _ hs

/-- Make the post-condition of a safe run weaker. -/
theorem safe_and {α} (m : M α) (s : State) (P Q : α → State → Prop)
    (hp : Safe m s P) (hq : Safe m s Q) : Safe m s fun a s' => P a s' ∧ Q a s' := by
  unfold Safe at *
  split at hp <;> simp_all

theorem safe_mono {α} (m : M α) (s : State) (P Q : α → State → Prop)
    (h : Safe m s P) (hq : ∀ a s', P a s' → Q a s') : Safe m s Q := by
  unfold Safe at *
  split at h <;> simp_all

theorem triple_conseq {α} (P P' : State → Prop) (m : M α) (Q Q' : α → State → Prop)
    (hp : ∀ s, P' s → P s) (h : Triple P m Q) (hq : ∀ a s, Q a s → Q' a s) :
    Triple P' m Q' := by
  intro s hs
  have := h s (hp s hs)
  unfold Safe at *
  split at this <;> simp_all

end Weft.Safety

namespace Weft.Safety
open Weft.Sem

theorem derefVal_int (x : Int) (s : State) :
    StateT.run (ExceptT.run (derefVal (.int x))) s = (.ok (.int x), s) := by
  rfl

/-- Two programs with the same run are safe together. -/
theorem safe_congr {α} (m m' : M α) (s : State) (Q : α → State → Prop)
    (h : StateT.run (ExceptT.run m) s = StateT.run (ExceptT.run m') s) :
    Safe m s Q ↔ Safe m' s Q := by
  unfold Safe; rw [h]

/-- Two programs with the same run from two states are safe together. -/
theorem safe_congr2 {α} (m m' : M α) (s s' : State) (Q : α → State → Prop)
    (h : StateT.run (ExceptT.run m) s = StateT.run (ExceptT.run m') s') :
    Safe m s Q ↔ Safe m' s' Q := by
  unfold Safe; rw [h]

theorem safe_modify (g : State → State) (s : State) (Q : Unit → State → Prop) (h : Q () (g s)) :
    Safe (modify g : M Unit) s Q := h

@[simp] theorem run_pure {α} (a : α) (s : State) :
    StateT.run (ExceptT.run (pure a : M α)) s = (.ok a, s) := rfl

@[simp] theorem run_get (s : State) :
    StateT.run (ExceptT.run (get : M State)) s = (.ok s, s) := rfl

@[simp] theorem run_ub {α} (m : String) (s : State) :
    StateT.run (ExceptT.run (ub m : M α)) s = (.error (.ub m), s) := rfl

@[simp] theorem run_modify (g : State → State) (s : State) :
    StateT.run (ExceptT.run (modify g : M Unit)) s = (.ok (), g s) := rfl

@[simp] theorem run_set (x : State) (s : State) :
    StateT.run (ExceptT.run (set x : M PUnit)) s = (.ok PUnit.unit, x) := rfl

@[simp] theorem run_fault {α} (m : String) (s : State) :
    StateT.run (ExceptT.run (fault m : M α)) s = (.error (.fault m), s) := rfl

/-- A misuse of a linear value is not safe (`ub_linear`, stage M8): the machine gives
UB for it, so a proof of `Safe` shows that it does not happen. -/
theorem not_safe_linFault {α} (m : String) (s : State) (Q : α → State → Prop) :
    ¬ Safe (linFault m : M α) s Q := fun h => h

@[simp] theorem run_bind {α β} (m : M α) (f : α → M β) (s : State) :
    StateT.run (ExceptT.run (m >>= f)) s =
      match StateT.run (ExceptT.run m) s with
      | (.ok a, s') => StateT.run (ExceptT.run (f a)) s'
      | (.error e, s') => (.error e, s') := by
  rw [ExceptT.run_bind, StateT.run_bind]
  generalize StateT.run (ExceptT.run m) s = x
  rcases x with ⟨r | r, s'⟩ <;> rfl

/-- `checkInt` gives an integer or a fault (an overflow), never UB. -/
theorem checkInt_safe (t : Option Weft.IR.IntTy) (i : Int) (s : State) :
    Safe (checkInt t i) s fun v s' => s' = s ∧ v = .int i := by
  unfold Safe checkInt
  dsimp only
  generalize hc : (decide (i < -9223372036854775808) || decide (i > 9223372036854775807) ||
    decide (i < ((t.map intTyRange).getD (intTyRange .I64)).1) ||
    decide (i > ((t.map intTyRange).getD (intTyRange .I64)).2)) = c
  cases c
  · exact ⟨rfl, rfl⟩
  · simp

theorem checkInt_safe' (t : Option Weft.IR.IntTy) (i : Int) (s : State) :
    Safe (checkInt t i) s fun _ s' => s' = s := by
  have := checkInt_safe t i s
  unfold Safe at *
  split at this <;> simp_all

/-- An operator of the IR on two integers gives a value or a fault (an overflow, a
division by zero), never UB. -/
theorem binary_int_safe (op : Weft.IR.BinOp) (t : Option Weft.IR.IntTy) (x y : Int)
    (s : State) : Safe (binary op t (.int x) (.int y)) s fun _ s' => s' = s := by
  cases op
  all_goals first
    | exact (safe_congr _ (checkInt t _) s _ rfl).mpr (checkInt_safe' _ _ _)
    | exact (safe_congr _ (pure _) s _ rfl).mpr (safe_pure _ s _ rfl)
    | skip
  · refine (safe_congr _ (if y == 0 then fault "division by zero" else checkInt t (x.tdiv y))
      s _ rfl).mpr ?_
    split
    · exact safe_fault _ _ _
    · exact checkInt_safe' _ _ _
  · refine (safe_congr _ (if y == 0 then fault "division by zero" else checkInt t (x.tmod y))
      s _ rfl).mpr ?_
    split
    · exact safe_fault _ _ _
    · exact checkInt_safe' _ _ _

end Weft.Safety
