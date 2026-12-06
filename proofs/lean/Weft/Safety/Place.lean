/-
Places and operands of the machine (Track M, stage M5): the run of `evalPlace`,
`load` and `readOperand` on a place of a local of the top frame, with no
dereference.
-/
import Weft.Safety.Triple

namespace Weft.Safety

open Weft.Sem Weft.IR

/-- The top frame of the state is the code frame `f`. -/
def TopIs (s : State) (f : Frame) : Prop := ∃ fs, s.frames = .code f :: fs

theorem run_top (s : State) (f : Frame) (h : TopIs s f) :
    StateT.run (ExceptT.run top) s = (.ok f, s) := by
  obtain ⟨fs, h⟩ := h
  unfold top
  simp only [run_bind, run_get, h]
  rfl

end Weft.Safety

namespace Weft.Safety
open Weft.Sem Weft.IR

/-- Local `l` of frame `f` is a plain local: no closure environment, its cell is `a`. -/
structure PlainLocal (f : Frame) (l : LocalId) (a : Addr) : Prop where
  copyEnv : f.copyEnvs.lookup l = none
  view : f.views.lookup l = none
  cell : f.cells[l]? = some (some a)

theorem run_cellOf (s : State) (f : Frame) (l : LocalId) (a : Addr) (ht : TopIs s f)
    (hc : f.cells[l]? = some (some a)) :
    StateT.run (ExceptT.run (cellOf l)) s = (.ok a, s) := by
  unfold cellOf
  simp only [run_bind, run_top s f ht, hc]
  rfl

/-- The place of a whole plain local is its cell. -/
theorem run_evalPlace_local (s : State) (f : Frame) (l : LocalId) (a : Addr) (n : Nat)
    (ht : TopIs s f) (hl : PlainLocal f l a) :
    StateT.run (ExceptT.run (evalPlace.go (n + 1) ⟨l, #[]⟩)) s = (.ok ⟨a, []⟩, s) := by
  unfold evalPlace.go
  simp only [run_bind, run_top s f ht, hl.copyEnv, hl.view]
  simp only [run_cellOf s f l a ht hl.cell]
  rfl

end Weft.Safety

namespace Weft.Safety
open Weft.Sem Weft.IR

theorem run_load (s : State) (a : Addr) (v : Val) (hv : s.heap[a]? = some (some v)) :
    StateT.run (ExceptT.run (load ⟨a, []⟩)) s = (.ok v, s) := by
  unfold load
  simp only [run_bind, run_get, hv]
  rfl

theorem deepFuel_succ : deepFuel = 99999 + 1 := rfl

/-- A copy of a whole plain local reads the value of its cell. -/
theorem run_readOperand_copy (s : State) (f : Frame) (l : LocalId) (a : Addr) (v : Val)
    (ht : TopIs s f) (hl : PlainLocal f l a) (hv : s.heap[a]? = some (some v)) :
    StateT.run (ExceptT.run (readOperand (.Copy ⟨l, #[]⟩))) s = (.ok v, s) := by
  simp only [readOperand, evalPlace, deepFuel_succ, run_bind,
    run_evalPlace_local s f l a 99999 ht hl, run_load s a v hv]

end Weft.Safety

namespace Weft.Safety
open Weft.Sem Weft.IR

/-- Local `l` of the top frame holds the integer `x` in its plain cell. -/
def HoldsInt (s : State) (f : Frame) (l : LocalId) (x : Int) : Prop :=
  ∃ a, PlainLocal f l a ∧ s.heap[a]? = some (some (.int x))

/-- An operator on copies of two locals that hold integers gives a value or a fault,
never UB, and does not change the state. -/
theorem evalRvalue_binary_safe (env : Env) (s : State) (f : Frame) (op : BinOp)
    (t : Option IntTy) (l₁ l₂ : LocalId) (x y : Int) (ht : TopIs s f)
    (h₁ : HoldsInt s f l₁ x) (h₂ : HoldsInt s f l₂ y) :
    Safe (evalRvalue env (.Binary op t (.Copy ⟨l₁, #[]⟩) (.Copy ⟨l₂, #[]⟩))) s
      fun _ s' => s' = s := by
  obtain ⟨a₁, hl₁, hv₁⟩ := h₁
  obtain ⟨a₂, hl₂, hv₂⟩ := h₂
  have e : StateT.run (ExceptT.run
      (evalRvalue env (.Binary op t (.Copy ⟨l₁, #[]⟩) (.Copy ⟨l₂, #[]⟩)))) s =
      StateT.run (ExceptT.run (binary op t (.int x) (.int y))) s := by
    simp only [evalRvalue, run_bind, run_readOperand_copy s f l₁ a₁ _ ht hl₁ hv₁,
      run_readOperand_copy s f l₂ a₂ _ ht hl₂ hv₂]
  exact (safe_congr _ _ s _ e).mpr (binary_int_safe op t x y s)

end Weft.Safety

namespace Weft.Safety
open Weft.Sem Weft.IR

theorem run_dropVal_int (x : Int) (s : State) :
    StateT.run (ExceptT.run (dropVal (.int x))) s = (.ok (), s) := rfl

theorem run_dropVal_bool (b : Bool) (s : State) :
    StateT.run (ExceptT.run (dropVal (.bool b))) s = (.ok (), s) := rfl

/-- The state after a store of `x` into the whole cell `a`. -/
def storeCell (s : State) (a : Addr) (x : Val) : State :=
  { s with heap := s.heap.set! a (some x) }

theorem run_store_cell (s : State) (a : Addr) (v x : Val) (hv : s.heap[a]? = some (some v)) :
    StateT.run (ExceptT.run (store ⟨a, []⟩ x)) s = (.ok (), storeCell s a x) := by
  unfold store
  simp only [run_bind, run_get, hv]
  rfl

end Weft.Safety

namespace Weft.Safety
open Weft.Sem Weft.IR

/-- A scalar value: an integer, a bool or the unit. -/
def Scalar : Val → Prop
  | .int _ | .bool _ | .unit => True
  | _ => False

/-- An operator on two integers gives a scalar and keeps the state. -/
theorem binary_int_scalar (op : BinOp) (t : Option IntTy) (x y : Int) (s : State) :
    Safe (binary op t (.int x) (.int y)) s fun v s' => s' = s ∧ Scalar v := by
  have ck : ∀ i, Safe (checkInt t i) s fun v s' => s' = s ∧ Scalar v := fun i => by
    have := checkInt_safe t i s
    unfold Safe at *
    split at this <;> simp_all [Scalar]
  cases op
  all_goals first
    | exact (safe_congr _ (checkInt t _) s _ rfl).mpr (ck _)
    | exact (safe_congr _ (pure _) s _ rfl).mpr (safe_pure _ s _ ⟨rfl, trivial⟩)
    | skip
  · refine (safe_congr _ (if y == 0 then fault "division by zero" else checkInt t (x.tdiv y))
      s _ rfl).mpr ?_
    split
    · exact safe_fault _ _ _
    · exact ck _
  · refine (safe_congr _ (if y == 0 then fault "division by zero" else checkInt t (x.tmod y))
      s _ rfl).mpr ?_
    split
    · exact safe_fault _ _ _
    · exact ck _

/-- The statement `l = op(copy l₁, copy l₂)` on plain locals that hold integers, where
`l` holds a scalar: no UB, and the cell of `l` gets a scalar. -/
theorem execStmt_assign_binary_safe (env : Env) (bd : Body) (s : State) (f : Frame)
    (op : BinOp) (t : Option IntTy) (l l₁ l₂ : LocalId) (x y : Int) (a : Addr) (old : Val)
    (ht : TopIs s f) (h₁ : HoldsInt s f l₁ x) (h₂ : HoldsInt s f l₂ y)
    (hl : PlainLocal f l a) (ho : s.heap[a]? = some (some old)) (hs : Scalar old) :
    Safe (execStmt env bd (.Assign ⟨l, #[]⟩ (.Binary op t (.Copy ⟨l₁, #[]⟩) (.Copy ⟨l₂, #[]⟩))))
      s fun _ s' => ∃ r, Scalar r ∧ s' = storeCell s a r := by
  obtain ⟨a₁, hl₁, hv₁⟩ := h₁
  obtain ⟨a₂, hl₂, hv₂⟩ := h₂
  have e : StateT.run (ExceptT.run
      (execStmt env bd (.Assign ⟨l, #[]⟩ (.Binary op t (.Copy ⟨l₁, #[]⟩) (.Copy ⟨l₂, #[]⟩)))))
      s = StateT.run (ExceptT.run (binary op t (.int x) (.int y) >>= fun v =>
        dropVal old >>= fun _ => store ⟨a, []⟩ v)) s := by
    simp only [execStmt, evalRvalue, run_bind, run_readOperand_copy s f l₁ a₁ _ ht hl₁ hv₁,
      run_readOperand_copy s f l₂ a₂ _ ht hl₂ hv₂]
    have hb := binary_int_scalar op t x y s
    unfold Safe at hb
    split at hb
    · rename_i v s' heq
      obtain ⟨hss, -⟩ := hb
      rw [hss] at heq
      simp only [heq, evalPlace, deepFuel_succ, run_evalPlace_local s f l a 99999 ht hl,
        run_load s a old ho]
    · rename_i heq; simp only [heq]
    · rename_i heq; simp only [heq]
  refine (safe_congr _ _ s _ e).mpr ?_
  refine safe_bind _ _ s _ (fun v s' => s' = s ∧ Scalar v) (binary_int_scalar op t x y s) ?_
  rintro v s' ⟨hss, hv⟩
  rw [hss]
  have hd : StateT.run (ExceptT.run (dropVal old)) s = (.ok (), s) := by
    cases old <;> simp_all [Scalar] <;> rfl
  refine safe_bind _ _ s _ (fun _ s' => s' = s) (by unfold Safe; rw [hd]) ?_
  rintro _ s2 hs2
  rw [hs2]
  unfold Safe; rw [run_store_cell s a old v ho]
  exact ⟨v, hv, rfl⟩

end Weft.Safety

namespace Weft.Safety
open Weft.Sem Weft.IR

/-- The assignment of a scalar rvalue to a whole plain local that holds a scalar: no
UB, and the cell of the local gets a scalar. The rvalue must be safe, keep the state
and give a scalar. -/
theorem execStmt_assign_scalar (env : Env) (bd : Body) (s : State) (f : Frame)
    (l : LocalId) (rv : Rvalue) (a : Addr) (old : Val)
    (ht : TopIs s f) (hl : PlainLocal f l a) (ho : s.heap[a]? = some (some old))
    (hs : Scalar old) (hrv : Safe (evalRvalue env rv) s fun v s' => s' = s ∧ Scalar v) :
    Safe (execStmt env bd (.Assign ⟨l, #[]⟩ rv)) s
      fun _ s' => ∃ r, Scalar r ∧ s' = storeCell s a r := by
  have e : StateT.run (ExceptT.run (execStmt env bd (.Assign ⟨l, #[]⟩ rv))) s =
      StateT.run (ExceptT.run (evalRvalue env rv >>= fun v =>
        evalPlace ⟨l, #[]⟩ >>= fun p => load p >>= fun old => dropVal old >>= fun _ =>
          store p v)) s := rfl
  refine (safe_congr _ _ s _ e).mpr ?_
  refine safe_bind _ _ s _ (fun v s' => s' = s ∧ Scalar v) hrv ?_
  rintro v s' ⟨hss, hv⟩
  rw [hss]
  have hd : StateT.run (ExceptT.run (dropVal old)) s = (.ok (), s) := by
    cases old <;> simp_all [Scalar] <;> rfl
  unfold Safe
  simp only [run_bind, evalPlace, deepFuel_succ, run_evalPlace_local s f l a 99999 ht hl,
    run_load s a old ho, hd, run_store_cell s a old v ho]
  exact ⟨v, hv, rfl⟩

/-- A copy of a plain local that holds a scalar. -/
theorem evalRvalue_use_copy_scalar (env : Env) (s : State) (f : Frame) (l : LocalId)
    (a : Addr) (v : Val) (ht : TopIs s f) (hl : PlainLocal f l a)
    (hv : s.heap[a]? = some (some v)) (hs : Scalar v) :
    Safe (evalRvalue env (.Use (.Copy ⟨l, #[]⟩))) s fun v s' => s' = s ∧ Scalar v := by
  unfold Safe
  rw [show StateT.run (ExceptT.run (evalRvalue env (.Use (.Copy ⟨l, #[]⟩)))) s =
    StateT.run (ExceptT.run (readOperand (.Copy ⟨l, #[]⟩))) s from rfl,
    run_readOperand_copy s f l a v ht hl hv]
  exact ⟨rfl, hs⟩

/-- A constant integer or bool. -/
theorem evalRvalue_const_scalar (env : Env) (s : State) (c : Const)
    (hc : (∃ i t, c = .Int i t) ∨ ∃ b, c = .Bool b) :
    Safe (evalRvalue env (.Use (.Const c))) s fun v s' => s' = s ∧ Scalar v := by
  rcases hc with ⟨i, t, rfl⟩ | ⟨b, rfl⟩
  · exact ⟨rfl, trivial⟩
  · exact ⟨rfl, trivial⟩

/-- `-x` and `!b` of a plain local that holds an integer or a bool. -/
theorem evalRvalue_unary_scalar (env : Env) (s : State) (f : Frame) (op : UnOp)
    (t : Option IntTy) (l : LocalId) (a : Addr) (v : Val) (ht : TopIs s f)
    (hl : PlainLocal f l a) (hv : s.heap[a]? = some (some v))
    (hop : (op = .Neg ∧ ∃ x, v = .int x) ∨ (op = .Not ∧ ∃ b, v = .bool b)) :
    Safe (evalRvalue env (.Unary op t (.Copy ⟨l, #[]⟩))) s fun v s' => s' = s ∧ Scalar v := by
  rcases hop with ⟨rfl, x, rfl⟩ | ⟨rfl, b, rfl⟩
  · have e : StateT.run (ExceptT.run (evalRvalue env (.Unary .Neg t (.Copy ⟨l, #[]⟩)))) s =
        StateT.run (ExceptT.run (checkInt t (-x))) s := by
      simp only [evalRvalue, run_bind, run_readOperand_copy s f l a _ ht hl hv]
      rfl
    refine (safe_congr _ _ s _ e).mpr ?_
    have := checkInt_safe t (-x) s
    unfold Safe at *
    split at this <;> simp_all [Scalar]
  · have e : StateT.run (ExceptT.run (evalRvalue env (.Unary .Not t (.Copy ⟨l, #[]⟩)))) s =
        (.ok (.bool !b), s) := by
      simp only [evalRvalue, run_bind, run_readOperand_copy s f l a _ ht hl hv]
      rfl
    unfold Safe; rw [e]; exact ⟨rfl, trivial⟩

end Weft.Safety
