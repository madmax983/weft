/-
The cells of a frame (Track M, stage M5): the runs of `Live` and `Dead` on a plain
local.
-/
import Weft.Safety.Term

namespace Weft.Safety

open Weft.Sem Weft.IR

/-- The state after an allocation of `v`. -/
def allocState (s : State) (v : Val) : State :=
  { s with heap := s.heap.push (some v), strong := s.strong.push 0,
           kept := s.kept.push false, capture := s.capture.push false }

theorem run_alloc (s : State) (v : Val) :
    StateT.run (ExceptT.run (alloc v)) s = (.ok s.heap.size, allocState s v) := rfl

/-- The state with frame `f` on top in place of the top code frame. -/
def withTop (s : State) (f : Frame) : State :=
  match s.frames with
  | .code _ :: fs => { s with frames := .code f :: fs }
  | _ => s

theorem run_setCell (s : State) (f : Frame) (l : LocalId) (a : Option Addr) (ht : TopIs s f)
    (hl : l < f.cells.size) :
    StateT.run (ExceptT.run (setCell l a)) s =
      (.ok (), withTop s { f with cells := f.cells.set! l a }) := by
  unfold setCell
  simp only [run_bind, run_top s f ht, hl, ↓reduceIte]
  rfl

theorem topIs_withTop (s : State) (f g : Frame) (ht : TopIs s f) : TopIs (withTop s g) g := by
  obtain ⟨fs, h⟩ := ht
  exact ⟨fs, by simp [withTop, h]⟩

theorem topIs_alloc (s : State) (f : Frame) (v : Val) (ht : TopIs s f) :
    TopIs (allocState s v) f := ht

/-- `Live l` of a local of the frame gives it a new cell with no value. -/
theorem run_live (env : Env) (bd : Body) (s : State) (f : Frame) (l : LocalId)
    (ht : TopIs s f) (hl : l < f.cells.size) :
    StateT.run (ExceptT.run (execStmt env bd (.Live l))) s =
      (.ok (), withTop (allocState s .moved)
        { f with cells := f.cells.set! l (some s.heap.size) }) := by
  show StateT.run (ExceptT.run (alloc .moved >>= fun a => setCell l (some a))) s = _
  simp only [run_bind, run_alloc]
  exact run_setCell _ f l _ (topIs_alloc s f _ ht) hl

end Weft.Safety

namespace Weft.Safety
open Weft.Sem Weft.IR

/-- A scalar or no value: `dropVal` frees nothing. -/
def Flat (v : Val) : Prop := Scalar v ∨ v = .moved

theorem run_dropVal_flat (v : Val) (s : State) (hv : Flat v) :
    StateT.run (ExceptT.run (dropVal v)) s = (.ok (), s) := by
  rcases hv with hv | rfl
  · cases v <;> simp_all [Scalar] <;> rfl
  · rfl

/-- The state after `free a`. -/
def freeState (s : State) (a : Addr) : State := { s with heap := s.heap.set! a none }

theorem run_free (s : State) (a : Addr) :
    StateT.run (ExceptT.run (free a)) s = (.ok (), freeState s a) := rfl

theorem topIs_free (s : State) (f : Frame) (a : Addr) (ht : TopIs s f) :
    TopIs (freeState s a) f := ht

/-- `Dead l` of a plain local whose cell is not kept and holds a flat value frees the
cell, and the local has no cell after it. -/
theorem run_dead (env : Env) (bd : Body) (s : State) (f : Frame) (l : LocalId) (a : Addr)
    (v : Val) (ht : TopIs s f) (hl : PlainLocal f l a) (hfor : bd.foreign l = false)
    (hk : s.kept.getD a false = false) (hv : s.heap[a]? = some (some v)) (hf : Flat v) :
    StateT.run (ExceptT.run (execStmt env bd (.Dead l))) s =
      (.ok (), withTop (freeState s a) { f with cells := f.cells.set! l none }) := by
  have hsz : l < f.cells.size := by
    have := hl.cell
    rcases Nat.lt_or_ge l f.cells.size with h | h
    · exact h
    · rw [Array.getElem?_eq_none h] at this; cases this
  show StateT.run (ExceptT.run (if bd.foreign l then pure () else endCell l)) s = _
  rw [hfor]
  simp only [Bool.false_eq_true, ↓reduceIte]
  unfold endCell isKept
  simp only [run_bind, run_top s f ht, hl.cell, run_get, run_pure, hk, Bool.false_eq_true,
    ↓reduceIte, hv, run_dropVal_flat v s hf, run_free]
  exact run_setCell _ f l none (topIs_free s f a ht) hsz

end Weft.Safety
