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
import Weft.Safety.Drop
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

/-- The end of frame `f` drops each own cell: it frees its buffers and the cell
(M6 part 4). -/
theorem run_endFrame (env : Env) (s : State) (f : Frame) (bd : Body)
    (hb : env.prog.bodies[f.body]? = some bd) (hown : OwnInv s)
    (hc : ∀ a ∈ (List.range f.cells.size).reverse.filterMap (ownPred s bd f), IsCell s a)
    (hnd : ((List.range f.cells.size).reverse.filterMap (ownPred s bd f)).Nodup)
    (hnt : NoTaskIn s ((List.range f.cells.size).reverse.filterMap (ownPred s bd f))) :
    StateT.run (ExceptT.run (endFrame env f)) s =
      (.ok (), endState s ((List.range f.cells.size).reverse.filterMap (ownPred s bd f))) := by
  unfold endFrame
  simp only [run_bind, run_ownCells env s f bd hb]
  rw [run_forIn_rest _ _ (fun a t => dropState s.heap t a)
    (fun ys t => (∀ a ∈ ys, IsCell s a) ∧ ys.Nodup ∧ DropRest s t ys ∧ NoTaskIn s ys) ?_ ?_ s
    ⟨hc, hnd, fun a _ => ⟨rfl, fun _ _ => rfl⟩, hnt⟩]
  · rfl
  · intro a ys t ⟨hsub, _, hr, hnt'⟩
    obtain ⟨ht, hsame⟩ := hr a (List.mem_cons_self ..)
    simp only [run_bind, run_get]
    split
    · rename_i v hv
      obtain ⟨hbt, hnd'⟩ := dropCell_free s t a v hown (hsub a (List.mem_cons_self ..)) hv ht hsame
        (hnt' a (List.mem_cons_self ..) v (ht ▸ hv))
      simp only [run_bind, run_dropVal_free v t _ hbt hnd', run_free]
      rfl
    · rename_i hv
      have hb0 := dropCell_none s t a ht (fun v e => hv v e)
      simp only [run_bind, run_free]
      have hd0 : dropAt s.heap a = [] := dropAt_nil hb0
      simp only [dropState, hd0, List.foldl_nil]
      rfl
  · intro a ys t ⟨hsub, hn, hr, hnt'⟩
    exact ⟨fun b hb => hsub b (List.mem_cons_of_mem _ hb), (List.nodup_cons.mp hn).2,
      dropRest_step s t a ys hown hsub hn hr, fun b hb => hnt' b (List.mem_cons_of_mem _ hb)⟩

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
      s'.heap = (storeCell s b v).heap ∧ s'.kept = s.kept ∧ s'.capture = s.capture ∧
      s'.frames.tail = rest ∧ s'.lins = s.lins ∧ CalmP s s' := by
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
    obtain ⟨ht, hh, hk, hcp, htl, hli, hcm⟩ := h
    refine ⟨ht, ?_, ?_, ?_, ?_, ?_, hcm.trans (calm_withTop s g1)⟩
    rotate_left 4
    · rw [hli]; simp [storeCell, lins_withTop]
    · rw [hh]; simp [storeCell, heap_withTop]
    · rw [hk]; simp [storeCell, kept_withTop]
    · rw [hcp]; simp [storeCell, capture_withTop]
    · rw [htl]; simp [storeCell, withTop, hfr]
  · rename_i heq; rw [heq]; exact h
  · rename_i heq; rw [heq]; split <;> simp_all

/-- The own cells of frame `f` in state `s`. -/
def ownList (s : State) (bd : Body) (f : Frame) : List Addr :=
  (List.range f.cells.size).reverse.filterMap (ownPred s bd f)

theorem ownPred_cell {s : State} {bd : Body} {f : Frame} {l : LocalId} {x : Addr}
    (h : ownPred s bd f l = some x) : f.cells[l]? = some (some x) := by
  simp only [ownPred] at h
  split at h
  · cases h
  · generalize hc : f.cells[l]? = c at h
    rcases c with _ | _ | a'
    · cases h
    · cases h
    · have : a' = x := by
        revert h
        cases (s.heap[a']? matches some (some _)) && !(s.kept.getD a' false) <;> simp
      subst this; rfl

/-- After the move of the result out of cell `a`, the own cells of a frame of
`FrameInv` hold no task handle, if no task handle local that is not foreign has a cell
in the cell state (M10 part 3: a cell of a task handle local that holds a handle is in
the cell state, `TsksAt`). -/
theorem ownList_noTask {tys : Tys} {bd : Body} {s : State} {f : Frame} {c i : Cells}
    (hinv : FrameInv tys bd s f c i) (a : Addr) (ha : a < s.heap.size)
    (hnc : ∀ l, tskOf tys bd l = true → bd.foreign l = false → c.has l = false) :
    NoTaskIn (storeCell s a .moved) (ownList (storeCell s a .moved) bd f) := by
  intro x hx v hv t
  obtain ⟨l, -, hl⟩ := List.mem_filterMap.mp hx
  have hc := ownPred_cell hl
  have hfo : bd.foreign l = false := by
    cases e : bd.foreign l with
    | false => rfl
    | true => simp [ownPred, e] at hl
  rw [heap_storeCell s a x _ ha] at hv
  split at hv
  · cases hv; intro e; cases e
  · obtain ⟨-, w, hw, hcv⟩ := hinv.live l x hc
    rw [hw] at hv; cases hv
    cases htk : tskOf tys bd l with
    | false => exact hcv.notTask htk t
    | true =>
      intro e; subst e
      have := hinv.tsks.2 l x t htk hc hw
      rw [hnc l htk hfo] at this; cases this

theorem nodup_filterMap {α β} (p : α → Option β)
    (hinj : ∀ a a' b, p a = some b → p a' = some b → a = a') :
    ∀ xs : List α, xs.Nodup → (xs.filterMap p).Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    obtain ⟨hx, hxs⟩ := List.nodup_cons.mp h
    cases hp : p x with
    | none => simp only [List.filterMap_cons, hp]; exact nodup_filterMap p hinj xs hxs
    | some b =>
      simp only [List.filterMap_cons, hp]
      refine List.nodup_cons.mpr ⟨fun hm => ?_, nodup_filterMap p hinj xs hxs⟩
      obtain ⟨y, hy, hpy⟩ := List.mem_filterMap.mp hm
      exact hx (hinj y x b hpy hp ▸ hy)

/-- The own cells of a frame whose locals have different cells are all different. -/
theorem ownList_nodup {s : State} {bd : Body} {f : Frame}
    (hd : ∀ (l₁ l₂ : LocalId) (a : Addr), f.cells[l₁]? = some (some a) →
      f.cells[l₂]? = some (some a) → l₁ = l₂) : (ownList s bd f).Nodup := by
  unfold ownList
  refine nodup_filterMap _ ?_ _ (List.pairwise_reverse.mpr (List.nodup_range.imp Ne.symm))
  intro l₁ l₂ x h₁ h₂
  exact hd l₁ l₂ x (ownPred_cell h₁) (ownPred_cell h₂)

/-- The state after the end of frame `f` (its own cells dropped) and its pop. -/
def popState (s : State) (bd : Body) (f : Frame) (rest : List SFrame) : State :=
  { endState s (ownList s bd f) with frames := rest }

theorem taskFrames_popState (s : State) (bd : Body) (f : Frame) (rest : List SFrame) :
    taskFrames (popState s bd f rest) = taskFrames s := by
  rw [popState, taskFrames_setFrames, taskFrames_endState]

macro_rules
  | `(tactic| tasks_eq) => `(tactic| first
    | (simp only [taskFrames_popState, taskFrames_withTop, taskFrames_dropBufs,
        taskFrames_storeCell, taskFrames_endState, taskFrames_dropState]; done)
    | (simp only [taskFrames_popState, taskFrames_withTop, taskFrames_dropBufs,
        taskFrames_storeCell, taskFrames_endState, taskFrames_dropState]; rfl))

theorem kept_endState (s : State) (xs : List Addr) : (endState s xs).kept = s.kept := by
  rw [endState_eq]

theorem capture_endState (s : State) (xs : List Addr) :
    (endState s xs).capture = s.capture := by
  rw [endState_eq]

theorem lins_endState (s : State) (xs : List Addr) : (endState s xs).lins = s.lins := by
  rw [endState_eq]

theorem frames_endState (s : State) (xs : List Addr) : (endState s xs).frames = s.frames := by
  rw [endState_eq]

theorem calm_endState (s : State) (xs : List Addr) :
    Calm s { endState s xs with frames := (endState s xs).frames } := by
  rw [endState_eq]; exact calm_same rfl rfl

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
    (hown : OwnInv (storeCell s a .moved))
    (hcl : ∀ x ∈ ownList (storeCell s a .moved) bd f, IsCell (storeCell s a .moved) x)
    (hnd : (ownList (storeCell s a .moved) bd f).Nodup)
    (hnt : NoTaskIn (storeCell s a .moved) (ownList (storeCell s a .moved) bd f))
    (hch : g.chain = false) (hp : g.pending = some ⟨⟨l, #[]⟩, some n⟩)
    (hl : PlainLocal g l b) (hab : a ≠ b) (hbo : b ∉ ownList (storeCell s a .moved) bd f)
    (hbb : ∀ x ∈ ownList (storeCell s a .moved) bd f, b ∉ bufsAt (storeCell s a .moved).heap x)
    (ho : s.heap[b]? = some (some old)) (hfl : Flat old) (hr : NoRegion env g.body) :
    Safe (execTerm env bd .Return) s fun _ s' =>
      TopIs s' { g with pending := none, chain := false, block := n, stmt := 0 } ∧
      s'.heap = (storeCell (popState (storeCell s a .moved) bd f (.code g :: rest)) b v).heap ∧
      s'.kept = s.kept ∧ s'.capture = s.capture ∧ s'.frames.tail = rest ∧ s'.lins = s.lins ∧
      CalmP s s' := by
  let s1 := storeCell s a .moved
  let s2 := popState s1 bd f (.code g :: rest)
  have ho2 : s2.heap[b]? = some (some old) := by
    show (endState s1 (ownList s1 bd f)).heap[b]? = _
    rw [heap_endState _ _ _ hbo hbb]
    simp only [storeCell, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
    simp [hab, ho]
  have e : StateT.run (ExceptT.run (execTerm env bd .Return)) s =
      StateT.run (ExceptT.run (deliver env v)) s2 := by
    show StateT.run (ExceptT.run (top >>= fun f => match f.cells[bd.ret]? with
      | some (some a) => load ⟨a, []⟩ >>= fun v => store ⟨a, []⟩ .moved >>= fun _ =>
          endFrame env f >>= fun _ => pop >>= fun _ => deliver env v
      | _ => ub "the result has no cell")) s = _
    simp only [run_bind, run_top s f ⟨_, hfr⟩, hret, run_load s a v hv, run_store_cell s a v _ hv,
      run_endFrame env _ f bd hb hown hcl hnd hnt]
    rw [run_pop _ (.code f) (.code g :: rest) (by rw [frames_endState]; exact hfr)]
    rfl
  have h := deliver_code env s2 g rest v l b old n rfl hch hp hl ho2 hfl hr
  unfold Safe at h ⊢
  rw [e]
  split at h
  · rename_i heq
    rw [heq]
    obtain ⟨ht, hh, hk, hcp, htl, hli, hcm⟩ := h
    refine ⟨ht, hh, ?_, ?_, htl, ?_, hcm.trans (calm_endState s1 _)⟩
    rotate_left 2
    · rw [hli]
      show (endState s1 (ownList s1 bd f)).lins = s.lins
      rw [lins_endState]; rfl
    · rw [hk]
      show (endState s1 (ownList s1 bd f)).kept = s.kept
      rw [kept_endState]; rfl
    · rw [hcp]
      show (endState s1 (ownList s1 bd f)).capture = s.capture
      rw [capture_endState]; rfl
  · rename_i heq; rw [heq]; exact h
  · rename_i heq; rw [heq]; split <;> simp_all
end Weft.Safety
