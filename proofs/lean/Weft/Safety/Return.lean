/-
`Return` of a frame of the scalar fragment (Track M, stage M5 part 2).

`run_ownCells` and `run_endFrame` give the run of the end of a frame: each own cell
with a flat value is freed. `deliver_code` gives the run of a value that comes back
to a caller frame that waits in a whole plain local, and `return_to_code` composes
them: the result goes to the caller's cell, the callee's own cells are freed, and
the caller goes on at its next block. The stack invariant that gives the
hypotheses from `At` is the next step.
-/
import Weft.Safety.Block
namespace Weft.Safety
open Weft.Sem Weft.IR

theorem run_forIn_yield {β} (s : State) (xs : List Nat) (acc : β)
    (F : Nat → β → M (ForInStep β)) (g : Nat → β → β)
    (hF : ∀ l b, StateT.run (ExceptT.run (F l b)) s = (.ok (.yield (g l b)), s)) :
    StateT.run (ExceptT.run (forIn xs acc F)) s = (.ok (xs.foldl (fun b l => g l b) acc), s) := by
  induction xs generalizing acc with
  | nil => rfl
  | cons l xs ih =>
    simp only [List.forIn_cons, run_bind, hF, List.foldl_cons]
    exact ih _

def ownPred (s : State) (bd : Body) (f : Frame) (l : LocalId) : Option Addr :=
  if bd.foreign l then none
  else match f.cells[l]? with
    | some (some a) =>
      if (s.heap[a]? matches some (some _)) && !(s.kept.getD a false) then some a else none
    | _ => none

theorem foldl_push_filterMap (p : Nat → Option Addr) (xs : List Nat) (acc : Array Addr) :
    xs.foldl (fun b l => match p l with | some a => b.push a | none => b) acc =
      acc ++ (xs.filterMap p).toArray := by
  induction xs generalizing acc with
  | nil => simp
  | cons l xs ih =>
    simp only [List.foldl_cons, List.filterMap_cons]
    rw [ih]
    cases p l <;> simp

theorem run_ownCells (env : Env) (s : State) (f : Frame) (bd : Body)
    (hb : env.prog.bodies[f.body]? = some bd) :
    StateT.run (ExceptT.run (ownCells env f)) s =
      (.ok ((List.range f.cells.size).reverse.filterMap (ownPred s bd f)), s) := by
  unfold ownCells body
  simp only [run_bind, hb, run_pure]
  rw [run_forIn_yield s _ _ _ (fun l b => match ownPred s bd f l with
    | some a => b.push a | none => b)]
  · rw [foldl_push_filterMap]; simp
  · intro l b
    unfold ownPred
    by_cases hf : bd.foreign l = true
    · simp [hf]; rfl
    · simp only [hf, Bool.false_eq_true, ↓reduceIte]
      split
      · rename_i a hc
        simp only [run_bind, run_get, isKept, hc]
        cases hv : s.heap[a]? with
        | none => rfl
        | some o =>
          cases o with
          | none => rfl
          | some v =>
            cases hk : s.kept[a]?.getD false
            · simp [hk, Array.getD_eq_getD_getElem?]; rfl
            · simp [hk, Array.getD_eq_getD_getElem?]; rfl
      · rename_i o ho
        cases hc : f.cells[l]? with
        | none => rfl
        | some o' =>
          cases o' with
          | none => rfl
          | some a => exact absurd hc (ho a)

theorem run_forIn_unit {α} (xs : List α) (F : α → PUnit → M (ForInStep PUnit))
    (g : α → State → State) (P : State → Prop)
    (hF : ∀ a ∈ xs, ∀ s, P s → StateT.run (ExceptT.run (F a ⟨⟩)) s = (.ok (.yield ⟨⟩), g a s))
    (hP : ∀ a ∈ xs, ∀ s, P s → P (g a s)) (s : State) (hs : P s) :
    StateT.run (ExceptT.run (forIn xs ⟨⟩ F)) s = (.ok ⟨⟩, xs.foldl (fun s a => g a s) s) := by
  induction xs generalizing s with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.forIn_cons, run_bind, hF a (List.mem_cons_self ..) s hs, List.foldl_cons]
    exact ih (fun b hb => hF b (List.mem_cons_of_mem _ hb))
      (fun b hb => hP b (List.mem_cons_of_mem _ hb)) _ (hP a (List.mem_cons_self ..) s hs)

/-- Each value at an address of `xs` is flat. -/
def FlatAt (xs : List Addr) (s : State) : Prop :=
  ∀ a ∈ xs, ∀ v, s.heap[a]? = some (some v) → Flat v

theorem flatAt_free (xs : List Addr) (s : State) (b : Addr) (h : FlatAt xs s) :
    FlatAt xs (freeState s b) := by
  intro a ha v hv
  simp only [freeState, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds] at hv
  split at hv
  · split at hv <;> simp_all
  · exact h a ha v hv

theorem run_endFrame (env : Env) (s : State) (f : Frame) (bd : Body)
    (hb : env.prog.bodies[f.body]? = some bd)
    (hflat : FlatAt ((List.range f.cells.size).reverse.filterMap (ownPred s bd f)) s) :
    StateT.run (ExceptT.run (endFrame env f)) s =
      (.ok (), ((List.range f.cells.size).reverse.filterMap (ownPred s bd f)).foldl
        freeState s) := by
  unfold endFrame
  simp only [run_bind, run_ownCells env s f bd hb]
  rw [run_forIn_unit _ _ (fun a s => freeState s a)
    (FlatAt ((List.range f.cells.size).reverse.filterMap (ownPred s bd f))) ?_ ?_ s hflat]
  · rfl
  · intro a ha s' hs'
    simp only [run_bind, run_get]
    split
    · rename_i v hv
      simp only [run_bind, run_dropVal_flat v s' (hs' a ha v hv), run_free]
      rfl
    · simp only [run_bind, run_free]; rfl
  · intro a _ s' hs'
    exact flatAt_free _ s' a hs'

/-- A value comes back to a caller frame that waits for it in a whole plain local
with a flat value: the value goes to the cell, and the frame goes on at the next
block. -/
theorem deliver_code (env : Env) (s : State) (g : Frame) (rest : List SFrame) (v : Val)
    (l : LocalId) (b : Addr) (old : Val) (n : BlockId)
    (hfr : s.frames = .code g :: rest) (hch : g.chain = false)
    (hp : g.pending = some ⟨⟨l, #[]⟩, some n⟩) (hl : PlainLocal g l b)
    (ho : s.heap[b]? = some (some old)) (hfl : Flat old) (hr : NoRegion env g.body) :
    Safe (deliver env v) s fun _ s' =>
      TopIs s' { g with pending := none, chain := false, block := n, stmt := 0 } ∧
      s'.heap = (storeCell s b v).heap ∧ s'.kept = s.kept ∧ s'.frames.tail = rest ∧
      Calm s s' := by
  let g1 : Frame := { g with pending := none, chain := false }
  have hs1 : TopIs (withTop s g1) g1 := topIs_withTop s g g1 ⟨rest, hfr⟩
  have hl1 : PlainLocal g1 l b := ⟨hl.copyEnv, hl.view, hl.cell⟩
  have ho1 : (withTop s g1).heap[b]? = some (some old) := by rw [heap_withTop]; exact ho
  have e : StateT.run (ExceptT.run (deliver env v)) s =
      StateT.run (ExceptT.run (goto env n)) (storeCell (withTop s g1) b v) := by
    unfold deliver
    rw [deepFuel_succ]
    unfold deliver.go
    simp only [run_bind, run_get, hfr, hch, hp, Bool.false_eq_true, ↓reduceIte]
    rw [run_setTop s g g1 ⟨rest, hfr⟩]
    simp only [evalPlace, deepFuel_succ, run_evalPlace_local _ g1 l b 99999 hs1 hl1,
      run_load _ b old ho1, run_dropVal_flat old _ hfl, run_store_cell _ b old v ho1]
  have hs2 : TopIs (storeCell (withTop s g1) b v) g1 := hs1
  have h := goto_post env _ g1 n hs2 hr
  unfold Safe at h ⊢
  rw [e]
  split at h
  · rename_i heq
    rw [heq]
    obtain ⟨ht, hh, hk, htl, hcm⟩ := h
    refine ⟨ht, ?_, ?_, ?_, hcm.trans (calm_withTop s g1)⟩
    · rw [hh]; simp [storeCell, heap_withTop]
    · rw [hk]; simp [storeCell, kept_withTop]
    · rw [htl]; simp [storeCell, withTop, hfr]
  · rename_i heq; rw [heq]; exact h
  · rename_i heq; rw [heq]; split <;> simp_all

/-- The own cells of frame `f` in state `s`. -/
def ownList (s : State) (bd : Body) (f : Frame) : List Addr :=
  (List.range f.cells.size).reverse.filterMap (ownPred s bd f)

/-- The state after the end of frame `f` (its own cells freed) and its pop. -/
def popState (s : State) (bd : Body) (f : Frame) (rest : List SFrame) : State :=
  { (ownList s bd f).foldl freeState s with frames := rest }

theorem heap_foldl_free (xs : List Addr) (s : State) (b : Addr) (hb : b ∉ xs) :
    (xs.foldl freeState s).heap[b]? = s.heap[b]? := by
  induction xs generalizing s with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.foldl_cons]
    rw [ih _ (fun h => hb (List.mem_cons_of_mem _ h))]
    simp only [freeState, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
    have : a ≠ b := fun h => hb (h ▸ List.mem_cons_self ..)
    simp [this]

theorem kept_foldl_free (xs : List Addr) (s : State) : (xs.foldl freeState s).kept = s.kept := by
  induction xs generalizing s with
  | nil => rfl
  | cons a xs ih => simp only [List.foldl_cons]; rw [ih]; rfl

theorem calm_foldl_free (xs : List Addr) (s : State) :
    Calm s { xs.foldl freeState s with frames := (xs.foldl freeState s).frames } := by
  induction xs generalizing s with
  | nil => exact calm_same rfl rfl
  | cons a xs ih => exact (ih (freeState s a)).trans (calm_same rfl rfl)

theorem frames_foldl_free (xs : List Addr) (s : State) :
    (xs.foldl freeState s).frames = s.frames := by
  induction xs generalizing s with
  | nil => rfl
  | cons a xs ih => simp only [List.foldl_cons]; rw [ih]; rfl

theorem run_pop (s : State) (x : SFrame) (rest : List SFrame) (h : s.frames = x :: rest) :
    StateT.run (ExceptT.run pop) s = (.ok (some x), { s with frames := rest }) := by
  unfold pop
  simp only [run_bind, run_get, h, run_modify]
  rfl

/-- `Return` of a frame whose result cell holds `v`, to a caller frame that waits in
a whole plain local: the result goes to the caller's cell, and the caller goes on at
its next block. -/
theorem return_to_code (env : Env) (bd : Body) (s : State) (f g : Frame)
    (rest : List SFrame) (a : Addr) (v : Val) (l : LocalId) (b : Addr) (old : Val)
    (n : BlockId)
    (hfr : s.frames = .code f :: .code g :: rest) (hb : env.prog.bodies[f.body]? = some bd)
    (hret : f.cells[bd.ret]? = some (some a)) (hv : s.heap[a]? = some (some v))
    (hflat : FlatAt (ownList (storeCell s a .moved) bd f) (storeCell s a .moved))
    (hch : g.chain = false) (hp : g.pending = some ⟨⟨l, #[]⟩, some n⟩)
    (hl : PlainLocal g l b) (hab : a ≠ b) (hbo : b ∉ ownList (storeCell s a .moved) bd f)
    (ho : s.heap[b]? = some (some old)) (hfl : Flat old) (hr : NoRegion env g.body) :
    Safe (execTerm env bd .Return) s fun _ s' =>
      TopIs s' { g with pending := none, chain := false, block := n, stmt := 0 } ∧
      s'.heap = (storeCell (popState (storeCell s a .moved) bd f (.code g :: rest)) b v).heap ∧
      s'.kept = s.kept ∧ s'.frames.tail = rest ∧ Calm s s' := by
  let s1 := storeCell s a .moved
  let s2 := popState s1 bd f (.code g :: rest)
  have ho2 : s2.heap[b]? = some (some old) := by
    show ((ownList s1 bd f).foldl freeState s1).heap[b]? = _
    rw [heap_foldl_free _ _ _ hbo]
    simp only [s1, storeCell, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
    simp [hab, ho]
  have e : StateT.run (ExceptT.run (execTerm env bd .Return)) s =
      StateT.run (ExceptT.run (deliver env v)) s2 := by
    show StateT.run (ExceptT.run (top >>= fun f => match f.cells[bd.ret]? with
      | some (some a) => load ⟨a, []⟩ >>= fun v => store ⟨a, []⟩ .moved >>= fun _ =>
          endFrame env f >>= fun _ => pop >>= fun _ => deliver env v
      | _ => ub "the result has no cell")) s = _
    simp only [run_bind, run_top s f ⟨_, hfr⟩, hret, run_load s a v hv, run_store_cell s a v _ hv,
      run_endFrame env _ f bd hb hflat]
    rw [run_pop _ (.code f) (.code g :: rest) (by rw [frames_foldl_free]; exact hfr)]
    rfl
  have h := deliver_code env s2 g rest v l b old n rfl hch hp hl ho2 hfl hr
  unfold Safe at h ⊢
  rw [e]
  split at h
  · rename_i heq
    rw [heq]
    obtain ⟨ht, hh, hk, htl, hcm⟩ := h
    refine ⟨ht, hh, ?_, htl, hcm.trans (calm_foldl_free _ s1)⟩
    rw [hk]
    show ((ownList s1 bd f).foldl freeState s1).kept = s.kept
    rw [kept_foldl_free]; rfl
  · rename_i heq; rw [heq]; exact h
  · rename_i heq; rw [heq]; split <;> simp_all
end Weft.Safety
