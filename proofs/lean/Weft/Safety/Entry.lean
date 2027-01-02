/-
The entry of a frame (Track M, stage M5): a call of a function item of the fragment
pushes a frame of the callee at its entry block. The new frame keeps the frame
invariant with the cells and the values at the entry (`entry_inv`), and only new
cells are its cells. The caller waits with its pending result (`call_step`).
-/
import Weft.Safety.Loose
import Weft.Safety.Return

namespace Weft.Safety
open Weft.Sem Weft.IR

variable {O : Addr → Prop}

theorem run_forIn_st {α β} (xs : List α) (acc : β) (F : α → β → M (ForInStep β))
    (g : α → β × State → β × State)
    (hF : ∀ a b s, StateT.run (ExceptT.run (F a b)) s = (.ok (.yield (g a (b, s)).1), (g a (b, s)).2))
    (s : State) :
    StateT.run (ExceptT.run (forIn xs acc F)) s =
      (.ok (xs.foldl (fun p a => g a p) (acc, s)).1, (xs.foldl (fun p a => g a p) (acc, s)).2) := by
  induction xs generalizing acc s with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.forIn_cons, run_bind, hF, List.foldl_cons]
    exact ih _ _

/-- One step of the loop that gives each parameter a cell with its argument. -/
def argStep (x : LocalId × Val) (p : Array (Option Addr) × State) : Array (Option Addr) × State :=
  if x.1 < p.1.size then (p.1.set! x.1 (some p.2.heap.size), allocState p.2 x.2) else p

/-- A kind of local that `mkFrame` gives no cell and no view. -/
def plainKind : Option LocalKind → Bool
  | some .Env | some .ScopeCap | some (.Upvar _) => false
  | _ => true

/-- A body whose locals are all plain has no upvar local. -/
theorem upvarL_plain {cb : Body}
    (h : ∀ l < cb.locals.size, plainKind (cb.locals[l]?.map (·.kind)) = true) (l : LocalId) :
    upvarL cb l = false := by
  unfold upvarL
  by_cases hl : l < cb.locals.size
  · have := h l hl
    revert this
    generalize cb.locals[l]?.map (·.kind) = ok
    rcases ok with _ | k
    · simp
    · cases k <;> simp [plainKind]
  · rw [Array.getElem?_eq_none (Nat.not_lt.mp hl)]; rfl

/-- The parameters that get an argument (`mkFrame`): the `Param` locals of the list of
parameters. The list of a closure body also has its environment local (M7 part 1). -/
def parsOf (cb : Body) : List LocalId :=
  cb.params.toList.filter fun l => (cb.locals[l]?.map (·.kind)) matches some (LocalKind.Param _)

theorem parsOf_param {cb : Body} {l : LocalId} (h : l ∈ parsOf cb) :
    ∃ n, (cb.locals[l]?.map (·.kind)) = some (.Param n) := by
  simp only [parsOf, List.mem_filter] at h
  obtain ⟨-, h⟩ := h
  split at h
  · rename_i n hn; exact ⟨n, hn⟩
  · cases h

theorem mem_parsOf {cb : Body} {l : LocalId} (h : l ∈ cb.params.toList)
    (hp : isEnvL cb l = false ∨ ∃ n, (cb.locals[l]?.map (·.kind)) = some (.Param n))
    (hk : ∀ l ∈ cb.params.toList, (∃ n, (cb.locals[l]?.map (·.kind)) = some (.Param n)) ∨
      isEnvL cb l = true) : l ∈ parsOf cb := by
  simp only [parsOf, List.mem_filter]
  refine ⟨h, ?_⟩
  have : ∃ n, (cb.locals[l]?.map (·.kind)) = some (.Param n) := by
    rcases hp with hp | hp
    · rcases hk l h with hk | hk
      · exact hk
      · rw [hp] at hk; cases hk
    · exact hp
  obtain ⟨n, hn⟩ := this
  rw [hn]

/-- The cells and the state after the parameters. -/
def argCells (cb : Body) (args : List Val) (s : State) : Array (Option Addr) × State :=
  ((parsOf cb).zip args).foldl (fun p x => argStep x p) (Array.replicate cb.locals.size none, s)

theorem argStep_size (x : LocalId × Val) (p : Array (Option Addr) × State) :
    (argStep x p).1.size = p.1.size := by
  unfold argStep; split <;> simp

theorem foldl_argStep_size (xs : List (LocalId × Val)) (p : Array (Option Addr) × State) :
    (xs.foldl (fun p x => argStep x p) p).1.size = p.1.size := by
  induction xs generalizing p with
  | nil => rfl
  | cons x xs ih => simp only [List.foldl_cons]; rw [ih, argStep_size]

theorem foldl_argStep_lins (xs : List (LocalId × Val)) (p : Array (Option Addr) × State) :
    (xs.foldl (fun p x => argStep x p) p).2.lins = p.2.lins := by
  induction xs generalizing p with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]; rw [ih]; unfold argStep; split <;> rfl

theorem argCells_size (cb : Body) (args : List Val) (s : State) :
    (argCells cb args s).1.size = cb.locals.size := by
  simp [argCells, foldl_argStep_size]

theorem run_forIn_yield_mem {β} (s : State) (xs : List Nat) (acc : β)
    (F : Nat → β → M (ForInStep β))
    (hF : ∀ l ∈ xs, ∀ b, StateT.run (ExceptT.run (F l b)) s = (.ok (.yield b), s)) :
    StateT.run (ExceptT.run (forIn xs acc F)) s = (.ok acc, s) := by
  induction xs generalizing acc with
  | nil => rfl
  | cons l xs ih =>
    simp only [List.forIn_cons, run_bind, hF l (List.mem_cons_self ..)]
    exact ih _ (fun l hl => hF l (List.mem_cons_of_mem _ hl))

/-- `run_forIn_st` with the step known only on the elements of the list. -/
theorem run_forIn_st_mem' {α β} (xs : List α) (acc : β) (F : α → β → M (ForInStep β))
    (g : α → β × State → β × State)
    (hF : ∀ a ∈ xs, ∀ b s, StateT.run (ExceptT.run (F a b)) s = (.ok (.yield (g a (b, s)).1), (g a (b, s)).2))
    (s : State) :
    StateT.run (ExceptT.run (forIn xs acc F)) s =
      (.ok (xs.foldl (fun p a => g a p) (acc, s)).1, (xs.foldl (fun p a => g a p) (acc, s)).2) := by
  induction xs generalizing acc s with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.forIn_cons, run_bind, hF a (List.mem_cons_self ..), List.foldl_cons]
    exact ih _ (fun a ha => hF a (List.mem_cons_of_mem _ ha)) _

/-- The views that `mkFrame` gives a frame of body `cb` with the capture cells `caps`:
one view with the cells for each environment local (M7). -/
def envViews (cb : Body) (caps : Array Addr := #[]) : List (LocalId × Array Addr) :=
  (List.range cb.locals.size).foldl (fun vs l => if isEnvL cb l then (l, caps) :: vs else vs) []

/-- One step of the loop of `mkFrame` over the locals, on plain and environment locals. -/
def envStep (cb : Body) (caps : Array Addr) (l : LocalId)
    (p : (Array (Option Addr) × List (LocalId × Array Addr)) × State) :
    (Array (Option Addr) × List (LocalId × Array Addr)) × State :=
  (if isEnvL cb l then (p.1.1, (l, caps) :: p.1.2) else p.1, p.2)

theorem foldl_envStep (cb : Body) (caps : Array Addr) : ∀ (xs : List LocalId)
    (c : Array (Option Addr)) (v : List (LocalId × Array Addr)) (s : State),
    xs.foldl (fun p l => envStep cb caps l p) ((c, v), s) =
      ((c, xs.foldl (fun vs l => if isEnvL cb l then (l, caps) :: vs else vs) v), s)
  | [], _, _, _ => rfl
  | l :: xs, c, v, s => by
    simp only [List.foldl_cons, envStep]
    split <;> exact foldl_envStep cb caps xs _ _ _

@[simp] theorem lentOf_nil (bd : Body) : lentOf bd [] = [] := by
  simp [lentOf]

theorem run_mkFrame (env : Env) (b : BodyId) (cb : Body) (args : List Val) (henv : HEnv)
    (caps : Array Addr) (s : State) (hb : env.prog.bodies[b]? = some cb)
    (hlen : (parsOf cb).length = args.length) (hcaps : cb.caps = #[]) (hkont : cb.kont = none)
    (hloc : ∀ l < cb.locals.size, plainKind (cb.locals[l]?.map (·.kind)) = true ∨ isEnvL cb l = true)
    (hret : cb.ret < cb.locals.size) (hreg : NoRegion env b) :
    StateT.run (ExceptT.run (mkFrame env b args henv (envCaps := caps))) s =
      (.ok { body := b, block := cb.entry, stmt := 0,
             cells := (argCells cb args s).1.set! cb.ret (some (argCells cb args s).2.heap.size),
             views := envViews cb caps, henv := henv },
       allocState (argCells cb args s).2 .moved) := by
  unfold mkFrame
  simp only [run_bind, body, hb, run_pure]
  split
  · rename_i h; rw [bne_iff_ne] at h; exact absurd hlen h
  rw [run_bind, run_forIn_st _ _ _ (fun x p => argStep x p) (fun a b s => by
    unfold argStep; split <;> rfl)]
  dsimp only
  rw [foldl_argStep_size, Array.size_replicate]
  simp only [hret, ↓reduceIte]
  simp only [run_bind, run_alloc, hcaps, hkont]
  have he : ∀ (a : Array (Option Addr)) (s' : State), StateT.run (ExceptT.run (forIn (#[] : Array (EffectId × LocalId)) a
      (fun x (__s : Array (Option Addr)) => (do
        ub "a body with a capability local gets no capability"
        pure (ForInStep.yield __s) : M (ForInStep (Array (Option Addr))))))) s' = (.ok a, s') := fun _ _ => rfl
  rw [he]
  dsimp only
  rw [run_forIn_st_mem' _ _ _ (envStep cb caps)]
  · rw [foldl_envStep]
    have hc : List.filterMap (fun r => if (r.body == b) = true then Option.map (fun x => (x, r.value)) r.env_local
        else none) env.prog.regions.toList = [] := by
      rw [List.filterMap_eq_nil_iff]
      intro r hr
      simp [hreg r hr]
    simp only [hc, argCells, lentOf_nil]
    rfl
  · intro l hl bs st
    have := hloc l (List.mem_range.mp hl)
    unfold envStep isEnvL at *
    generalize Option.map (fun x => x.kind) cb.locals[l]? = ok at this ⊢
    rcases ok with _ | k
    · rfl
    · cases k <;> first | rfl | simp [plainKind] at this

/-- The cells and the state of a new frame while `mkFrame` gives the cells, from
state `s0`: each cell is a new allocation, with a value that keeps `F` and `Q`. -/
structure SlotInv (F : Val → Prop) (s0 : State) (n : Nat) (Q : LocalId → Val → Prop)
    (p : Array (Option Addr) × State) : Prop where
  size : p.1.size = n
  hsz : s0.heap.size ≤ p.2.heap.size
  ksz : p.2.kept.size ≤ p.2.heap.size
  old : ∀ a : Addr, a < s0.heap.size →
    p.2.heap[a]? = s0.heap[a]? ∧ p.2.kept.getD a false = s0.kept.getD a false
  newk : ∀ a : Addr, s0.heap.size ≤ a → p.2.kept.getD a false = false
  frames : p.2.frames = s0.frames
  cell : ∀ (l : LocalId) (a : Addr), p.1[l]? = some (some a) → s0.heap.size ≤ a ∧
    ∃ v, p.2.heap[a]? = some (some v) ∧ F v ∧ Q l v
  distinct : ∀ (l₁ l₂ : LocalId) (a : Addr), p.1[l₁]? = some (some a) →
    p.1[l₂]? = some (some a) → l₁ = l₂
  /-- Each new allocation holds a value that keeps `F`. -/
  newflat : ∀ a : Addr, s0.heap.size ≤ a → ∀ v, p.2.heap[a]? = some (some v) → F v
  /-- The capture flags (M7 part 3): the old flags stay, a new address has none. -/
  oldc : ∀ a : Addr, a < s0.heap.size → p.2.capture.getD a false = s0.capture.getD a false
  newc : ∀ a : Addr, s0.heap.size ≤ a → p.2.capture.getD a false = false
  csz : p.2.capture.size = p.2.heap.size

theorem slotInv_init (F : Val → Prop) (s0 : State) (n : Nat) (Q : LocalId → Val → Prop)
    (hk : s0.kept.size ≤ s0.heap.size) (hc : s0.capture.size = s0.heap.size) :
    SlotInv F s0 n Q (Array.replicate n none, s0) := by
  refine ⟨by simp, Nat.le_refl _, hk, fun _ _ => ⟨rfl, rfl⟩, ?_, rfl, ?_, ?_, ?_,
    fun _ _ => rfl, fun a ha => by
      simp only [Array.getD]
      have : ¬ a < s0.capture.size := Nat.not_lt.mpr (hc ▸ ha)
      simp [this], hc⟩
  · intro a ha
    simp only [Array.getD]
    have : ¬ a < s0.kept.size := Nat.not_lt.mpr (Nat.le_trans hk ha)
    simp [this]
  · intro l a h; simp [Array.getElem?_replicate] at h
  · intro l _ a h; simp [Array.getElem?_replicate] at h
  · intro a ha v hv; rw [Array.getElem?_eq_none ha] at hv; cases hv

theorem slotInv_step {F : Val → Prop} {s0 : State} {n : Nat} {Q : LocalId → Val → Prop}
    {p : Array (Option Addr) × State} (h : SlotInv F s0 n Q p) (l : LocalId) (v : Val)
    (hl : l < p.1.size) (hf : F v) (hq : Q l v) :
    SlotInv F s0 n Q (p.1.set! l (some p.2.heap.size), allocState p.2 v) := by
  obtain ⟨cs, st⟩ := p
  dsimp only at hl ⊢
  have hsz : s0.heap.size ≤ st.heap.size := h.hsz
  have hks : st.kept.size ≤ st.heap.size := h.ksz
  have hold : ∀ a : Addr, a < s0.heap.size →
      st.heap[a]? = s0.heap[a]? ∧ st.kept.getD a false = s0.kept.getD a false := h.old
  have hnewk : ∀ a : Addr, s0.heap.size ≤ a → st.kept.getD a false = false := h.newk
  have hcell : ∀ (l : LocalId) (a : Addr), cs[l]? = some (some a) → s0.heap.size ≤ a ∧
      ∃ v, st.heap[a]? = some (some v) ∧ F v ∧ Q l v := h.cell
  have hN : ∀ (j : LocalId) (b : Addr), cs[j]? = some (some b) → b < st.heap.size := by
    intro j b hb
    obtain ⟨-, w, hw, -⟩ := hcell j b hb
    exact lt_of_getElem? hw
  refine ⟨by simp [h.size], by simp [allocState]; omega,
    by simp [allocState]; omega, ?_, ?_, h.frames, ?_, ?_, ?_,
    fun a ha => by simp only [allocState]; rw [getD_push_false]; exact h.oldc a ha,
    fun a ha => by simp only [allocState]; rw [getD_push_false]; exact h.newc a ha,
    by simp only [allocState, Array.size_push, h.csz]⟩
  · intro a ha
    obtain ⟨h1, h2⟩ := hold a ha
    refine ⟨?_, ?_⟩
    · simp only [allocState]; rw [Array.getElem?_push]; simp [Nat.ne_of_lt (Nat.lt_of_lt_of_le ha hsz), h1]
    · simp only [allocState]; rw [getD_push_false]; exact h2
  · intro a ha
    simp only [allocState]; rw [getD_push_false]; exact hnewk a ha
  · intro l' a' ha'
    rw [cells_set _ _ _ _ hl] at ha'
    simp only [allocState]
    by_cases he : l = l'
    · simp only [he, ↓reduceIte, Option.some.injEq] at ha'
      subst ha' he
      exact ⟨hsz, v, by simp, hf, hq⟩
    · simp only [he, ↓reduceIte] at ha'
      have hlt := hN l' a' ha'
      obtain ⟨hge, w, hw, hfw, hqw⟩ := hcell l' a' ha'
      refine ⟨hge, w, ?_, hfw, hqw⟩
      rw [Array.getElem?_push]; simp [Nat.ne_of_lt hlt, hw]
  · intro l₁ l₂ a h₁ h₂
    rw [cells_set _ _ _ _ hl] at h₁ h₂
    by_cases e1 : l = l₁ <;> by_cases e2 : l = l₂
    · exact e1 ▸ e2
    · simp only [e2, ↓reduceIte] at h₂
      simp only [e1, ↓reduceIte, Option.some.injEq] at h₁
      have := hN l₂ a h₂; subst h₁; exact absurd this (Nat.lt_irrefl _)
    · simp only [e1, ↓reduceIte] at h₁
      simp only [e2, ↓reduceIte, Option.some.injEq] at h₂
      have := hN l₁ a h₁; subst h₂; exact absurd this (Nat.lt_irrefl _)
    · simp only [e1, e2, ↓reduceIte] at h₁ h₂
      exact h.distinct l₁ l₂ a h₁ h₂
  · intro a ha w hw
    simp only [allocState] at hw
    rw [Array.getElem?_push] at hw
    split at hw
    · cases hw; exact hf
    · exact h.newflat a ha w hw

theorem slotInv_args {F : Val → Prop} {s0 : State} {n : Nat} {Q : LocalId → Val → Prop}
    (xs : List (LocalId × Val)) (hx : ∀ x ∈ xs, F x.2 ∧ Q x.1 x.2)
    (p : Array (Option Addr) × State) (h : SlotInv F s0 n Q p) :
    SlotInv F s0 n Q (xs.foldl (fun p x => argStep x p) p) := by
  induction xs generalizing p with
  | nil => exact h
  | cons x xs ih =>
    simp only [List.foldl_cons]
    refine ih (fun y hy => hx y (List.mem_cons_of_mem _ hy)) _ ?_
    unfold argStep
    split
    · obtain ⟨hf, hq⟩ := hx x (List.mem_cons_self ..)
      exact slotInv_step h x.1 x.2 (by assumption) hf hq
    · exact h

/-- After the loop, each local of `xs` in range has a cell. -/
theorem args_cell (xs : List (LocalId × Val)) (p : Array (Option Addr) × State)
    (l : LocalId) (hl : l < p.1.size) (hin : (∃ v, (l, v) ∈ xs) ∨ ∃ a, p.1[l]? = some (some a)) :
    ∃ a, (xs.foldl (fun p x => argStep x p) p).1[l]? = some (some a) := by
  induction xs generalizing p with
  | nil =>
    rcases hin with ⟨v, hv⟩ | h
    · cases hv
    · exact h
  | cons x xs ih =>
    simp only [List.foldl_cons]
    refine ih _ (by rw [argStep_size]; exact hl) ?_
    rcases hin with ⟨v, hv⟩ | ⟨a, ha⟩
    · rcases List.mem_cons.mp hv with e | hv
      · right
        subst e
        unfold argStep
        simp only [hl, ↓reduceIte]
        rw [cells_set _ _ _ _ hl]; simp
      · exact Or.inl ⟨v, hv⟩
    · right
      unfold argStep
      split
      · rename_i hx
        rw [cells_set _ _ _ _ hx]
        split
        · exact ⟨_, rfl⟩
        · exact ⟨a, ha⟩
      · exact ⟨a, ha⟩

/-- When each local of `xs` has a slot, the loop allocates one new cell for each pair
of `xs`, in order, with its value. -/
theorem foldl_argStep_heap (xs : List (LocalId × Val)) (p : Array (Option Addr) × State)
    (hx : ∀ x ∈ xs, x.1 < p.1.size) :
    (xs.foldl (fun p x => argStep x p) p).2.heap.size = p.2.heap.size + xs.length ∧
    (∀ a : Nat, a < p.2.heap.size → (xs.foldl (fun p x => argStep x p) p).2.heap[a]? = p.2.heap[a]?) ∧
    ∀ (j : Nat) (hj : j < xs.length),
      (xs.foldl (fun p x => argStep x p) p).2.heap[p.2.heap.size + j]? = some (some xs[j].2) := by
  induction xs generalizing p with
  | nil => exact ⟨rfl, fun _ _ => rfl, fun j hj => absurd hj (by simp)⟩
  | cons x xs ih =>
    simp only [List.foldl_cons]
    have hx0 : x.1 < p.1.size := hx x (List.mem_cons_self ..)
    have e : argStep x p = (p.1.set! x.1 (some p.2.heap.size), allocState p.2 x.2) := by
      unfold argStep; simp [hx0]
    rw [e]
    obtain ⟨h1, h2, h3⟩ := ih (p.1.set! x.1 (some p.2.heap.size), allocState p.2 x.2)
      (fun y hy => by simpa using hx y (List.mem_cons_of_mem _ hy))
    have hs : (allocState p.2 x.2).heap.size = p.2.heap.size + 1 := by simp [allocState]
    refine ⟨by rw [h1, hs]; simp; omega, fun a ha => ?_, fun j hj => ?_⟩
    · rw [h2 a (by rw [hs]; omega)]
      simp only [allocState]
      rw [Array.getElem?_push]; simp [Nat.ne_of_lt ha]
    · cases j with
      | zero =>
        simp only [Nat.add_zero, List.getElem_cons_zero]
        rw [h2 _ (by rw [hs]; omega)]
        simp [allocState]
      | succ k =>
        have := h3 k (by simpa using hj)
        rw [hs] at this
        simp only [List.getElem_cons_succ]
        rw [show p.2.heap.size + (k + 1) = p.2.heap.size + 1 + k by omega]
        exact this

theorem has_foldl_set (xs : List LocalId) (u : Cells) (j : LocalId)
    (h : (xs.foldl (fun s l => s.setIfInBounds l true) u).has j = true) : j ∈ xs ∨ u.has j = true := by
  induction xs generalizing u with
  | nil => exact Or.inr h
  | cons x xs ih =>
    rcases ih _ h with h | h
    · exact Or.inl (List.mem_cons_of_mem _ h)
    · simp only [Cells.has, Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds] at h
      split at h
      · rename_i e; exact Or.inl (e ▸ List.mem_cons_self ..)
      · exact Or.inr (by simp only [Cells.has, Array.getD_eq_getD_getElem?]; exact h)

/-- The conditions on a body that the fragment calls: `mkFrame` gives a cell to
each parameter and to the result, and to no other local. -/
structure EntryOk (env : Env) (b : BodyId) (cb : Body) : Prop where
  body : env.prog.bodies[b]? = some cb
  /-- Each parameter is a `Param` local or the environment local. -/
  par : ∀ l ∈ cb.params.toList, (∃ n, (cb.locals[l]?.map (·.kind)) = some (.Param n)) ∨
    isEnvL cb l = true
  caps : cb.caps = #[]
  kont : cb.kont = none
  /-- Each local is plain or an environment local (a closure body, M7 part 1). -/
  plain : ∀ l < cb.locals.size, plainKind (cb.locals[l]?.map (·.kind)) = true ∨ isEnvL cb l = true
  /-- The result local is not an environment local. -/
  retEnv : isEnvL cb cb.ret = false
  /-- The only foreign local is the environment local. -/
  foreign : ∀ l, cb.foreign l = true → isEnvL cb l = true
  ret : cb.ret < cb.locals.size
  reg : NoRegion env b
  /-- The entry block is not a cleanup block. -/
  entry : ∀ blk, cb.blocks[cb.entry]? = some blk → blk.cleanup = false

/-- A body of `EntryOk` has no upvar local. -/
theorem EntryOk.noUp {env : Env} {b : BodyId} {cb : Body} (he : EntryOk env b cb) (l : LocalId) :
    upvarL cb l = false := by
  unfold upvarL
  by_cases hl : l < cb.locals.size
  · rcases he.plain l hl with h | h
    · revert h
      generalize cb.locals[l]?.map (·.kind) = ok
      rcases ok with _ | k
      · simp
      · cases k <;> simp [plainKind]
    · revert h
      unfold isEnvL
      generalize cb.locals[l]?.map (·.kind) = ok
      rcases ok with _ | k
      · simp
      · cases k <;> simp
  · rw [Array.getElem?_eq_none (Nat.not_lt.mp hl)]; rfl

/-- The facts of `EntryOk` but `plain` (M10 part 3): the entry state of a frame
(`entry_inv`) needs only these. A scope body has a scope capability local, which is not
plain. -/
structure EntryBase (env : Env) (b : BodyId) (cb : Body) : Prop where
  body : env.prog.bodies[b]? = some cb
  par : ∀ l ∈ cb.params.toList, (∃ n, (cb.locals[l]?.map (·.kind)) = some (.Param n)) ∨
    isEnvL cb l = true
  caps : cb.caps = #[]
  kont : cb.kont = none
  retEnv : isEnvL cb cb.ret = false
  foreign : ∀ l, cb.foreign l = true → isEnvL cb l = true ∨ upvarL cb l = true
  ret : cb.ret < cb.locals.size
  reg : NoRegion env b
  entry : ∀ blk, cb.blocks[cb.entry]? = some blk → blk.cleanup = false
  /-- The result local is not an upvar local. -/
  retUp : upvarL cb cb.ret = false

theorem EntryOk.base {env : Env} {b : BodyId} {cb : Body} (h : EntryOk env b cb) :
    EntryBase env b cb :=
  ⟨h.body, h.par, h.caps, h.kont, h.retEnv, fun l h' => .inl (h.foreign l h'), h.ret, h.reg, h.entry,
    h.noUp _⟩

/-- The cells at the entry of a frame: the cells of the analysis, with no environment
local. -/
def entryC (cb : Body) : Cells := upClear cb (envClear cb cb.entryCells)

/-- The values at the entry of a frame, with no environment local. -/
def entryI (cb : Body) : Cells := upClear cb (envClear cb cb.entryInit)

theorem entry_has (env : Env) (b : BodyId) (cb : Body) (he : EntryBase env b cb) (j : LocalId)
    (h : (entryC cb).has j = true) : j ∈ parsOf cb ∨ j = cb.ret := by
  rw [entryC, upClear_has, Bool.and_eq_true] at h
  obtain ⟨h, hnu⟩ := h
  have hne := envClear_noEnv h
  rw [envClear_has] at h
  simp only [Bool.and_eq_true] at h
  have h := h.1
  unfold Body.entryCells at h
  rcases has_foldl_set _ _ _ h with h | h
  · simp only [Body.entryLocals, he.caps, he.kont] at h
    simp only [List.map_nil, Option.toList_none, List.append_nil,
      List.mem_append, List.mem_singleton, List.mem_filter, List.mem_range] at h
    rcases h with (h | h) | ⟨-, h⟩
    · exact .inl (mem_parsOf h (.inl hne) he.par)
    · exact .inr h
    · rcases he.foreign j h with h' | h'
      · rw [h'] at hne; cases hne
      · rw [h'] at hnu; cases hnu
  · simp only [Cells.has, Array.getD_eq_getD_getElem?, Array.getElem?_replicate] at h
    split at h <;> simp at h

theorem entryInit_has (cb : Body) (j : LocalId) (h : cb.entryInit.has j = true) :
    j ≠ cb.ret ∧ cb.entryCells.has j = true := by
  simp only [Body.entryInit, Cells.has, Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds] at h
  by_cases e : cb.ret = j
  · subst e; exfalso; revert h; split
    · split <;> simp
    · rename_i h; exact absurd rfl h
  · simp only [e, ↓reduceIte] at h
    exact ⟨fun h' => e h'.symm, by simp only [Cells.has, Array.getD_eq_getD_getElem?]; exact h⟩

/-- The frame that a call of body `b` pushes, from the cells and the state after
the parameters. -/
def entryFrame (b : BodyId) (cb : Body) (henv : HEnv) (P : Array (Option Addr) × State)
    (caps : Array Addr := #[]) : Frame :=
  { body := b, block := cb.entry, stmt := 0,
    cells := P.1.set! cb.ret (some P.2.heap.size), views := envViews cb caps, henv := henv }

theorem lookup_ne_none {β} : ∀ (xs : List (Nat × β)) (l : Nat), xs.lookup l ≠ none → ∃ p ∈ xs, p.1 = l
  | [], _, h => absurd rfl h
  | (k, v) :: xs, l, h => by
    by_cases e : l = k
    · exact ⟨(k, v), List.mem_cons_self .., e.symm⟩
    · have hb : (l == k) = false := by simp [e]
      have : (List.lookup l ((k, v) :: xs)) = xs.lookup l := by
        simp only [List.lookup, hb]
      rw [this] at h
      obtain ⟨p, hp, hp1⟩ := lookup_ne_none xs l h
      exact ⟨p, List.mem_cons_of_mem _ hp, hp1⟩

theorem envViews_env (cb : Body) (caps : Array Addr) (l : LocalId)
    (h : (envViews cb caps).lookup l ≠ none) : isEnvL cb l = true := by
  have key : ∀ (xs : List LocalId) (v : List (LocalId × Array Addr)), (∀ p ∈ v, isEnvL cb p.1 = true) →
      ∀ p ∈ xs.foldl (fun vs l => if isEnvL cb l then (l, caps) :: vs else vs) v, isEnvL cb p.1 = true := by
    intro xs
    induction xs with
    | nil => intro v hv; exact hv
    | cons x xs ih =>
      intro v hv
      simp only [List.foldl_cons]
      apply ih
      split
      · rename_i hx
        intro p hp
        rcases List.mem_cons.mp hp with rfl | hp
        · exact hx
        · exact hv p hp
      · exact hv
  obtain ⟨p, hp, rfl⟩ := lookup_ne_none _ l h
  exact key _ [] (fun _ h => by cases h) p hp

/-- Each view of `envViews cb caps` has the cells `caps`. -/
theorem envViews_caps (cb : Body) (caps : Array Addr) (l : LocalId) (c : Array Addr)
    (h : (envViews cb caps).lookup l = some c) : c = caps := by
  have key : ∀ (xs : List LocalId) (v : List (LocalId × Array Addr)),
      (∀ p ∈ v, p.2 = caps) →
      ∀ p ∈ xs.foldl (fun vs l => if isEnvL cb l then (l, caps) :: vs else vs) v, p.2 = caps := by
    intro xs
    induction xs with
    | nil => intro v hv; exact hv
    | cons x xs ih =>
      intro v hv
      simp only [List.foldl_cons]
      apply ih
      split
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp
        · rfl
        · exact hv p hp
      · exact hv
  have hm : ∀ (xs : List (LocalId × Array Addr)), xs.lookup l = some c → (l, c) ∈ xs := by
    intro xs
    induction xs with
    | nil => intro h; cases h
    | cons p xs ih =>
      intro h
      obtain ⟨k, v⟩ := p
      by_cases e : l = k
      · subst e
        simp only [List.lookup, beq_self_eq_true] at h
        cases h; exact List.mem_cons_self ..
      · have hb : (l == k) = false := by simp [e]
        simp only [List.lookup, hb] at h
        exact List.mem_cons_of_mem _ (ih h)
  exact key _ [] (fun _ h => by cases h) _ (hm _ h)

/-- Only an environment local has a view in `envViews cb caps`. -/
theorem envViews_keys (cb : Body) (caps : Array Addr) (l : LocalId) (c : Array Addr)
    (h : (envViews cb caps).lookup l = some c) : isEnvL cb l = true := by
  have key : ∀ (xs : List LocalId) (v : List (LocalId × Array Addr)),
      (∀ p ∈ v, isEnvL cb p.1 = true) →
      ∀ p ∈ xs.foldl (fun vs l => if isEnvL cb l then (l, caps) :: vs else vs) v,
        isEnvL cb p.1 = true := by
    intro xs
    induction xs with
    | nil => intro v hv; exact hv
    | cons x xs ih =>
      intro v hv
      simp only [List.foldl_cons]
      apply ih
      split
      · rename_i hx
        intro p hp
        rcases List.mem_cons.mp hp with rfl | hp
        · exact hx
        · exact hv p hp
      · exact hv
  have hm : ∀ (xs : List (LocalId × Array Addr)), xs.lookup l = some c → (l, c) ∈ xs := by
    intro xs
    induction xs with
    | nil => intro h; cases h
    | cons p xs ih =>
      intro h
      obtain ⟨k, v⟩ := p
      by_cases e : l = k
      · subst e
        simp only [List.lookup, beq_self_eq_true] at h
        cases h; exact List.mem_cons_self ..
      · have hb : (l == k) = false := by simp [e]
        simp only [List.lookup, hb] at h
        exact List.mem_cons_of_mem _ (ih h)
  exact key _ [] (fun _ h => by cases h) _ (hm _ h)

/-- Each environment local has a view in `envViews cb caps`. -/
theorem envViews_has (cb : Body) (caps : Array Addr) (l : LocalId) (h : isEnvL cb l = true) :
    (envViews cb caps).lookup l ≠ none := by
  have hlt : l < cb.locals.size := by
    unfold isEnvL at h
    cases e : cb.locals[l]? with
    | none => rw [e] at h; cases h
    | some _ => exact lt_of_getElem? e
  have key : ∀ (xs : List LocalId) (v : List (LocalId × Array Addr)),
      (l ∈ xs ∨ v.lookup l ≠ none) →
      (xs.foldl (fun vs l => if isEnvL cb l then (l, caps) :: vs else vs) v).lookup l ≠ none := by
    intro xs
    induction xs with
    | nil =>
      intro v hv
      rcases hv with hv | hv
      · cases hv
      · exact hv
    | cons x xs ih =>
      intro v hv
      simp only [List.foldl_cons]
      apply ih
      by_cases e : x = l
      · subst e
        right
        simp [h]
      · rcases hv with hv | hv
        · rcases List.mem_cons.mp hv with rfl | hv
          · exact absurd rfl e
          · exact .inl hv
        · right
          split
          · have hb : (l == x) = false := by simp [Ne.symm e]
            simpa [List.lookup, hb] using hv
          · exact hv
  exact key _ [] (.inl (List.mem_range.mpr hlt))

theorem argCells_param (cb : Body) (vs : List Val) (s : State) (l : LocalId) (a : Addr)
    (h : (argCells cb vs s).1[l]? = some (some a)) : l ∈ parsOf cb := by
  have key : ∀ (xs : List (LocalId × Val)) (p : Array (Option Addr) × State),
      (xs.foldl (fun p x => argStep x p) p).1[l]? = some (some a) →
      p.1[l]? = some (some a) ∨ ∃ v, (l, v) ∈ xs := by
    intro xs
    induction xs with
    | nil => intro p h; exact .inl h
    | cons x xs ih =>
      intro p h
      rcases ih _ h with h' | ⟨v, hv⟩
      · unfold argStep at h'
        dsimp only at h'
        split at h'
        · rename_i hlt
          by_cases e : x.1 = l
          · exact .inr ⟨x.2, by rw [← e]; exact List.mem_cons_self ..⟩
          · left
            simp only [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds, e,
              ↓reduceIte] at h'
            exact h'
        · exact .inl h'
      · exact .inr ⟨v, List.mem_cons_of_mem _ hv⟩
  rcases key _ _ h with h' | ⟨v, hv⟩
  · dsimp only at h'
    rw [Array.getElem?_replicate] at h'
    split at h' <;> cases h'
  · exact (List.of_mem_zip hv).1

/-- The frame of a body of `EntryOk` at its entry has its environments right: a local
with a view is an environment local, and the cells are the cells of the parameters and
of the result. -/
theorem envOk_entry {env : Env} {b : BodyId} {cb : Body} (henv : HEnv)
    (P : Array (Option Addr) × State) (caps : Array Addr) (he : EntryBase env b cb)
    (hP : ∀ l a, P.1[l]? = some (some a) → l ∈ parsOf cb) (hr : cb.ret < P.1.size) :
    EnvOk cb (entryFrame b cb henv P caps) := by
  refine ⟨rfl, fun l hl => ⟨envViews_env cb caps l hl, fun a ha => ?_⟩, fun l a hu ha => ?_⟩
  rotate_left
  · exfalso
    change (P.1.set! cb.ret (some P.2.heap.size))[l]? = some (some a) at ha
    rw [cells_set _ _ _ _ hr] at ha
    by_cases e : cb.ret = l
    · subst e; rw [he.retUp] at hu; cases hu
    · simp only [e, ↓reduceIte] at ha
      obtain ⟨n, hn⟩ := parsOf_param (hP l a ha)
      unfold upvarL at hu
      rw [hn] at hu
      cases hu
  have hel := envViews_env cb caps l hl
  change (P.1.set! cb.ret (some P.2.heap.size))[l]? = some (some a) at ha
  rw [cells_set _ _ _ _ hr] at ha
  by_cases e : cb.ret = l
  · subst e; rw [he.retEnv] at hel; cases hel
  · simp only [e, ↓reduceIte] at ha
    obtain ⟨n, hn⟩ := parsOf_param (hP l a ha)
    unfold isEnvL at hel
    rw [hn] at hel
    cases hel

/-- The state after a call of body `b` from the top frame `f`. -/
def callState (b : BodyId) (cb : Body) (henv : HEnv) (f : Frame) (dest : Place) (next : Option BlockId)
    (vs : List Val) (s : State) (caps : Array Addr := #[]) : State :=
  let P := argCells cb vs (withTop s { f with pending := some ⟨dest, next⟩ })
  let s2 := allocState P.2 .moved
  { s2 with frames := .code (entryFrame b cb henv P caps) :: s2.frames }

theorem calm_argCells (cb : Body) (args : List Val) (s : State) :
    Calm s (argCells cb args s).2 := by
  have : ∀ (xs : List (LocalId × Val)) (p : Array (Option Addr) × State),
      Calm p.2 (xs.foldl (fun p x => argStep x p) p).2 := by
    intro xs
    induction xs with
    | nil => intro p; exact calm_same rfl rfl
    | cons x xs ih =>
      intro p
      simp only [List.foldl_cons]
      refine (ih _).trans ?_
      unfold argStep; split <;> exact calm_same rfl rfl
  exact this _ _

theorem calm_callState (b : BodyId) (cb : Body) (henv : HEnv) (f : Frame) (dest : Place)
    (next : Option BlockId) (vs : List Val) (s : State) (caps : Array Addr := #[]) :
    Calm s (callState b cb henv f dest next vs s caps) :=
  (calm_argCells cb vs _ : Calm _ _).trans (calm_withTop s _)

/-- `conts_same` knows that a call state keeps the continuations. -/
macro_rules
  | `(tactic| conts_same) => `(tactic| exact (calm_callState _ _ _ _ _ _ _ _ _).conts)
macro_rules
  | `(tactic| scopes_le) => `(tactic| exact (calm_callState _ _ _ _ _ _ _ _ _).scopesLe)

theorem run_mkFrame' (env : Env) (b : BodyId) (cb : Body) (args : List Val) (henv : HEnv)
    (caps : Array Addr) (s : State) (he : EntryOk env b cb)
    (hlen : (parsOf cb).length = args.length) :
    StateT.run (ExceptT.run (mkFrame env b args henv (envCaps := caps))) s =
      (.ok (entryFrame b cb henv (argCells cb args s) caps),
        allocState (argCells cb args s).2 .moved) :=
  run_mkFrame env b cb args henv caps s he.body hlen he.caps he.kont he.plain he.ret he.reg

theorem frames_argCells (cb : Body) (args : List Val) (s : State) :
    (argCells cb args s).2.frames = s.frames := by
  have : ∀ (xs : List (LocalId × Val)) (p : Array (Option Addr) × State),
      (xs.foldl (fun p x => argStep x p) p).2.frames = p.2.frames := by
    intro xs
    induction xs with
    | nil => intro p; rfl
    | cons x xs ih =>
      intro p
      simp only [List.foldl_cons]; rw [ih]
      unfold argStep; split <;> rfl
  exact this _ _

theorem run_callFn (env : Env) (fn : FnId) (d : FnDecl) (b : BodyId) (cb : Body) (vs : List Val)
    (dest : Place) (next : Option BlockId) (s : State) (f : Frame) (ht : TopIs s f)
    (hd : env.prog.fns[fn]? = some d) (hdb : d.body = some b) (he : EntryOk env b cb)
    (hlen : (parsOf cb).length = vs.length) :
    StateT.run (ExceptT.run (callFn env fn vs dest next)) s =
      (.ok (), callState b cb f.henv f dest next vs s) := by
  obtain ⟨fs, hfs⟩ := ht
  have ht1 : TopIs (withTop s { f with pending := some ⟨dest, next⟩ })
      { f with pending := some ⟨dest, next⟩ } := topIs_withTop s f _ ⟨fs, hfs⟩
  unfold callFn await pushCode enterBlock enterAt
  simp only [run_bind, hd, hdb, run_top s f ⟨fs, hfs⟩, run_setTop s f _ ⟨fs, hfs⟩]
  rw [run_top _ _ ht1]
  dsimp only
  rw [run_mkFrame' env b cb vs _ #[] _ he hlen]
  dsimp only
  simp only [push, run_modify]
  rw [run_top _ (entryFrame b cb f.henv _) ⟨_, rfl⟩]
  dsimp only
  rw [find_region_none env (entryFrame b cb f.henv _) _ he.reg]
  simp only [run_pure]
  rw [run_setTop _ (entryFrame b cb f.henv _) _ ⟨_, rfl⟩]
  rfl

/-- An allocation does not change the frames. -/
theorem allocState_withTop (s : State) (g : Frame) (v : Val) :
    allocState (withTop s g) v = withTop (allocState s v) g := by
  unfold withTop allocState; split <;> rename_i h <;> simp [h]

theorem foldl_argStep_withTop (g : Frame) : ∀ (xs : List (LocalId × Val)) (c : Array (Option Addr)) (s : State),
    xs.foldl (fun p x => argStep x p) (c, withTop s g) =
      ((xs.foldl (fun p x => argStep x p) (c, s)).1, withTop (xs.foldl (fun p x => argStep x p) (c, s)).2 g)
  | [], _, _ => rfl
  | x :: xs, c, s => by
    simp only [List.foldl_cons]
    have : argStep x (c, withTop s g) = ((argStep x (c, s)).1, withTop (argStep x (c, s)).2 g) := by
      unfold argStep; dsimp only; split
      · rw [heap_withTop, allocState_withTop]
      · rfl
    rw [this]; exact foldl_argStep_withTop g xs _ _

theorem argCells_withTop (cb : Body) (vs : List Val) (s : State) (g : Frame) :
    argCells cb vs (withTop s g) = ((argCells cb vs s).1, withTop (argCells cb vs s).2 g) :=
  foldl_argStep_withTop g _ _ _

/-- The loop of `valueFrame` over the cells of a closure value that owns no cell: the
capture cells are the cells, and the state does not change. -/
theorem run_forIn_caps {β : Type} (cs : List Addr) (acc : Array Addr) (mine : β)
    (F : Addr → Array Addr × β → M (ForInStep (Array Addr × β)))
    (hF : ∀ a ∈ cs, ∀ acc s, StateT.run (ExceptT.run (F a acc)) s =
      (.ok (.yield (acc.1.push a, acc.2)), s))
    (s : State) :
    StateT.run (ExceptT.run (forIn cs (acc, mine) F)) s = (.ok (acc ++ cs.toArray, mine), s) := by
  induction cs generalizing acc s with
  | nil => simp; rfl
  | cons a cs ih =>
    simp only [List.forIn_cons, run_bind, hF a (List.mem_cons_self ..) _ s]
    rw [ih _ (fun x hx => hF x (List.mem_cons_of_mem _ hx))]
    simp

/-- A call of a closure value that owns no cell pushes a frame of its body, as a call of
an item does, with the handlers of the closure value and a view of its cells for the
environment local (M7). -/
theorem run_callClosure (env : Env) (c : ClosureId) (d : ClosureDecl) (h : HEnv) (b : BodyId)
    (cb : Body) (cs : List Addr) (vs : List Val) (dest : Place) (next : Option BlockId)
    (s : State) (f : Frame)
    (ht : TopIs s f) (hd : env.prog.closures[c]? = some d) (hdb : d.body = b)
    (he : EntryOk env b cb) (hlen : (parsOf cb).length = vs.length) :
    StateT.run (ExceptT.run (callClosure env (.closure c cs [] h) vs dest next)) s =
      (.ok (), callState b cb h f dest next vs s cs.toArray) := by
  subst hdb
  unfold callClosure valueFrame enterAt await
  have hdv : StateT.run (ExceptT.run (derefVal (.closure c cs [] h))) s =
      (.ok (.closure c cs [] h), s) := rfl
  simp only [run_bind, hdv, hd]
  rw [run_forIn_caps cs #[] [] _ (fun a _ acc s' => by simp; rfl) s]
  dsimp only
  have e1 : (#[] : Array Addr) ++ cs.toArray = cs.toArray := by simp
  rw [e1, run_mkFrame' env d.body cb vs h _ _ he hlen]
  dsimp only
  rw [find_region_none env (entryFrame d.body cb h _ _) _ he.reg]
  simp only [run_pure]
  have ht2 : TopIs (allocState (argCells cb vs s).2 .moved) f := by
    obtain ⟨fs, hfs⟩ := ht
    exact ⟨fs, by simp only [allocState]; rw [frames_argCells, hfs]⟩
  rw [run_top _ _ ht2]
  dsimp only
  rw [run_setTop _ _ _ ht2]
  dsimp only
  simp only [push, run_modify]
  simp only [callState, argCells_withTop, allocState_withTop, entryFrame, heap_withTop]

theorem has_lt {u : Cells} {l : LocalId} (h : u.has l = true) : l < u.size := by
  simp only [Cells.has, Array.getD_eq_getD_getElem?] at h
  rcases Nat.lt_or_ge l u.size with h' | h'
  · exact h'
  · rw [Array.getElem?_eq_none h'] at h; simp at h

theorem size_foldl_set (xs : List LocalId) (u : Cells) :
    (xs.foldl (fun s l => s.setIfInBounds l true) u).size = u.size := by
  induction xs generalizing u with
  | nil => rfl
  | cons x xs ih => simp only [List.foldl_cons]; rw [ih]; simp

theorem size_entryCells (cb : Body) : cb.entryCells.size = cb.locals.size := by
  simp [Body.entryCells, size_foldl_set]

theorem size_entryInit (cb : Body) : cb.entryInit.size = cb.locals.size := by
  simp [Body.entryInit, size_entryCells]

theorem size_entryC (cb : Body) : (entryC cb).size = cb.locals.size := by
  rw [entryC, upClear_size, envClear_size, size_entryCells]

theorem size_entryI (cb : Body) : (entryI cb).size = cb.locals.size := by
  rw [entryI, upClear_size, envClear_size, size_entryInit]

theorem entryI_has (cb : Body) (j : LocalId) (h : (entryI cb).has j = true) :
    j ≠ cb.ret ∧ (entryC cb).has j = true := by
  rw [entryI, upClear_has, Bool.and_eq_true] at h
  obtain ⟨h, hnu⟩ := h
  have hne := envClear_noEnv h
  rw [envClear_has] at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := entryInit_has cb j h.1
  exact ⟨h1, by rw [entryC, upClear_has, envClear_has, h2, hne, hnu]; rfl⟩

theorem mem_zip_of_mem {α β} (xs : List α) (ys : List β) (h : xs.length = ys.length) (x : α)
    (hx : x ∈ xs) : ∃ y, (x, y) ∈ xs.zip ys := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
  refine ⟨ys[j]'(h ▸ hj), ?_⟩
  have : (xs.zip ys)[j]'(by rw [List.length_zip]; omega) = (xs[j], ys[j]'(h ▸ hj)) := List.getElem_zip
  rw [← this]
  exact List.getElem_mem _

/-- The value condition of a cell of a new frame: the result, or a local with a
value of its kind. -/
def ArgQ (tys : Tys) (cb : Body) (l : LocalId) (v : Val) : Prop :=
  (l = cb.ret ∧ v = .moved) ∨ ∃ k, kindOf tys cb l = some k ∧ ValOk k v


/-- A reference value for a reference parameter `l` of `cb`: it points to a cell `b`
of a frame of `s` with a value of the target shape of `l`. -/
def RefArg (tys : Tys) (cb : Body) (s : State) (l : LocalId) (v : Val) : Prop :=
  ∃ (k : VTy) (b : Addr) (ps : List Nat) (w : Val), refKindOf tys cb l = some k ∧
    v = .ref ⟨b, ps⟩ ∧ s.heap[b]? = some (some w) ∧ PartOk k ps w ∧
    ∃ g ∈ s.frames, ∃ x : LocalId, g.cellOf x = some b

/-- An item reference for a parameter `l` of `cb` that can hold one (stage C2): a
reference to an item of a buffer of cell `b` of a parent task at its `fork` mark. -/
def IRefArg (tys : Tys) (cb : Body) (s : State) (l : LocalId) (v : Val) : Prop :=
  ∃ (k : VTy) (b buf : Addr) (j : Nat) (xs : List Val) (y : Val), irefL tys cb l = true ∧
    refKindOf tys cb l = some k ∧ v = .ref ⟨buf, [j]⟩ ∧ buf ∈ bufsAt s.heap b ∧
    s.heap[buf]? = some (some (.list (some k) xs)) ∧ xs[j]? = some y ∧ ValOk k y ∧ ForkHeld s b

/-- A `Vec` value for a `Vec` parameter `l` of `cb` (M6 part 4). -/
def VecArg (tys : Tys) (cb : Body) (l : LocalId) (v : Val) : Prop :=
  ∃ e b, vecOf tys cb l = some e ∧ v = .vec b (some e)

/-- Cell `a` of field `j` of closure `c` in an argument (M7 part 4): a cell of a frame
of `s` or a capture cell, with a value of the shape of the field; a reference field
points to a cell of a frame of `s`. -/
def ArgCap (tys : Tys) (s : State) (c : ClosureId) (j : Nat) (a : Addr) : Prop :=
  (((∃ g ∈ s.frames, ∃ y : LocalId, g.cellOf y = some a) ∧ fieldCap (envField tys c j) = false) ∨
    s.capture.getD a false = true) ∧
  ∃ e : EnvF, envField tys c j = some e ∧ e.isVec = false ∧ e.isSref = false ∧ FieldVal s a e ∧
    ∀ (b : Addr) (ps : List Nat), e.isRef = true → s.heap[a]? = some (some (.ref ⟨b, ps⟩)) →
      ∃ g ∈ s.frames, ∃ y : LocalId, g.cellOf y = some b

/-- Each local of frame `f` with cell `a` is in `P`. -/
def Held (f : Frame) (P : List LocalId) (a : Addr) : Prop :=
  ∀ y : LocalId, f.cells[y]? = some (some a) → y ∈ P

/-- `ArgCap`, and the cells of frame `f` that it reads are cells of locals in `P`. -/
def ArgCapH (tys : Tys) (f : Frame) (P : List LocalId) (s : State) (c : ClosureId) (j : Nat)
    (a : Addr) : Prop :=
  (((∃ g ∈ s.frames, ∃ y : LocalId, g.cellOf y = some a) ∧ fieldCap (envField tys c j) = false) ∨
    s.capture.getD a false = true) ∧
  Held f P a ∧ ∃ e : EnvF, envField tys c j = some e ∧ e.isVec = false ∧ e.isSref = false ∧ FieldVal s a e ∧
    ∀ (b : Addr) (ps : List Nat), e.isRef = true → s.heap[a]? = some (some (.ref ⟨b, ps⟩)) →
      (∃ g ∈ s.frames, ∃ y : LocalId, g.cellOf y = some b) ∧ Held f P b

theorem ArgCapH.cap {tys : Tys} {f : Frame} {P : List LocalId} {s : State} {c : ClosureId}
    {j : Nat} {a : Addr} (h : ArgCapH tys f P s c j a) : ArgCap tys s c j a := by
  obtain ⟨h1, -, e, he, hnv, hns, hfv, hr⟩ := h
  exact ⟨h1, e, he, hnv, hns, hfv, fun b ps hi hb => (hr b ps hi hb).1⟩

/-- `ArgCapH` after a change that keeps the frames, the capture flags and the cells of
the locals in `P`. -/
theorem ArgCapH.pres {tys : Tys} {f : Frame} {P : List LocalId} {s s' : State}
    {c : ClosureId} {j : Nat} {a : Addr} (h : ArgCapH tys f P s c j a)
    (hp : ∀ b : Addr, (∀ y : LocalId, f.cells[y]? = some (some b) → y ∈ P) →
      s'.heap[b]? = s.heap[b]?)
    (hfr : s'.frames = s.frames) (hcp : s'.capture = s.capture) : ArgCapH tys f P s' c j a := by
  obtain ⟨h1, hH, e, he, hnv, hns, hfv, hr⟩ := h
  have ha := hp a hH
  refine ⟨by rw [hfr, hcp]; exact h1, hH, e, he, hnv, hns,
    hfv.keepBy hns (keeps_of_eq ha) (fun b ps hi hb => keeps_of_eq (hp b (hr b ps hi hb).2)),
    fun b ps hi hb => ?_⟩
  rw [ha] at hb
  rw [hfr]
  exact hr b ps hi hb

/-- The locals that a function argument `x` with a closure value can read through its
capture cells (M7 part 4): the targets of `x`, each kept local, and its targets. A
later argument does not move them. -/
def fnProt (tys : Tys) (bd : Body) (i : Cells) (x : LocalId) : List LocalId :=
  (targets tys bd).getD x [] ++
    ((List.range i.size).filter (keptL bd)).flatMap fun y => y :: (targets tys bd).getD y []

theorem mem_fnProt_kept {tys : Tys} {bd : Body} {i : Cells} {x y : LocalId}
    (hk : keptL bd y = true) (hy : y < i.size) : y ∈ fnProt tys bd i x := by
  simp only [fnProt, List.mem_append, List.mem_flatMap, List.mem_filter, List.mem_range,
    List.mem_cons]
  exact .inr ⟨y, ⟨hy, hk⟩, .inl rfl⟩

theorem mem_fnProt_ktgt {tys : Tys} {bd : Body} {i : Cells} {x y z : LocalId}
    (hk : keptL bd y = true) (hy : y < i.size) (hz : z ∈ (targets tys bd).getD y []) :
    z ∈ fnProt tys bd i x := by
  simp only [fnProt, List.mem_append, List.mem_flatMap, List.mem_filter, List.mem_range,
    List.mem_cons]
  exact .inr ⟨y, ⟨hy, hk⟩, .inr hz⟩

theorem mem_fnProt_tgt {tys : Tys} {bd : Body} {i : Cells} {x z : LocalId}
    (hz : z ∈ (targets tys bd).getD x []) : z ∈ fnProt tys bd i x := by
  simp only [fnProt, List.mem_append]
  exact .inl hz

/-- A function value for a function parameter `l` of `cb` in state `s` (M7 part 4): a
value of the sources of `l`, whose capture cells pass `ArgCap`. A closure has the handler
list `H` of the new frame (M9). -/
def FnArg (tys : Tys) (cb : Body) (s : State) (H : HEnv) (l : LocalId) (v : Val) : Prop :=
  fnOf tys cb l = true ∧ FnVal ((fnSrcs tys cb).getD l []) v ∧
    ∀ c cs os e, v = .closure c cs os e → os = [] ∧ cs.length = envSize tys c ∧
      (∀ (j : Nat) (hj : j < cs.length), ArgCap tys s c j cs[j]) ∧ e = H

/-- A linear struct value for a linear parameter `l` of `cb` (M8). -/
def LinArg (tys : Tys) (cb : Body) (s : State) (l : LocalId) (v : Val) : Prop :=
  ∃ k, ownOf tys cb l = some k ∧ ValOk k v ∧ LinLive s v

/-- A reference value for a parameter `l` of `cb` with a heavy target shape (stage O4): it
points to a part of that shape in a cell `b` of a frame of `s`. -/
def VRefArg (tys : Tys) (cb : Body) (s : State) (l : LocalId) (v : Val) : Prop :=
  ∃ (k : VTy) (b : Addr) (ps : List Nat), vrefOf tys cb l = some k ∧ v = .ref ⟨b, ps⟩ ∧
    VecIn s b ps k ∧ ∃ g ∈ s.frames, ∃ x : LocalId, g.cellOf x = some b

/-- The value of an argument for parameter `l` of `cb` in state `s`: a value of the
kind of `l`, a reference to a cell of a frame of `s`, a `Vec`, a function value, a
linear struct, or a reference to a part of a heavy shape. -/
def ArgV (tys : Tys) (cb : Body) (s : State) (H : HEnv) (l : LocalId) (v : Val) : Prop :=
  (∃ k, kindOf tys cb l = some k ∧ ValOk k v) ∨ RefArg tys cb s l v ∨ VecArg tys cb l v ∨
    FnArg tys cb s H l v ∨ LinArg tys cb s l v ∨ VRefArg tys cb s l v ∨ IRefArg tys cb s l v

/-- The value condition of a cell of the new frame of a call from state `s`. -/
def ArgR (tys : Tys) (cb : Body) (s : State) (H : HEnv) (l : LocalId) (v : Val) : Prop :=
  (l = cb.ret ∧ v = .moved) ∨ ArgV tys cb s H l v

/-- An argument value is not a continuation. -/
theorem ArgV.kontV {tys : Tys} {cb : Body} {s S : State} {H : HEnv} {l : LocalId} {v : Val}
    (h : ArgV tys cb s H l v) : KontV S v := by
  rcases h with ⟨k, hk, hv⟩ | ⟨k, b, ps, w, -, rfl, -⟩ | ⟨e, b, he, rfl⟩ | ⟨hfl, hv, -⟩ |
      ⟨k, hk, hv, -⟩ | ⟨k, b, ps, -, rfl, -⟩ | ⟨k, b, buf, j, xs, y, -, -, rfl, -⟩
  · exact kontV_of_valOk hv (kindOf_depth hk)
  · kont_ok
  · kont_ok
  · rcases hv with ⟨fn, rfl, -⟩ | ⟨c, cs, os, e, rfl, -⟩ <;> kont_ok
  · exact kontV_of_own hk hv
  · kont_ok
  · kont_ok

/-- An argument value is not `.kont n` (U5g.3). -/
theorem ArgV.noKont {tys : Tys} {cb : Body} {s : State} {H : HEnv} {l : LocalId} {v : Val}
    (h : ArgV tys cb s H l v) (n : Nat) : v ≠ .kont n := by
  rcases h with ⟨k, hk, hv⟩ | ⟨k, b, ps, w, -, rfl, -⟩ | ⟨e, b, he, rfl⟩ | ⟨hfl, hv, -⟩ |
      ⟨k, hk, hv, -⟩ | ⟨k, b, ps, -, rfl, -⟩ | ⟨k, b, buf, j, xs, y, -, -, rfl, -⟩
  · exact noKont_of_valOk hv (kindOf_depth hk) n
  · intro e; cases e
  · intro e; cases e
  · rcases hv with ⟨fn, rfl, -⟩ | ⟨c, cs, os, e, rfl, -⟩ <;> (intro e; cases e)
  · exact noKont_of_own hk hv n
  · intro e; cases e
  · intro e; cases e

/-- The value of a cell of a new frame is a cell value of its local. -/
theorem ArgR.cellVal {tys : Tys} {cb : Body} {s : State} {H : HEnv} {l : LocalId} {v : Val}
    (h : ArgR tys cb s H l v) : CellVal tys cb l v := by
  rcases h with ⟨-, rfl⟩ | ⟨k, hk, hv⟩ | ⟨k, b, ps, w, -, rfl, -⟩ | ⟨e, b, he, rfl⟩ | ⟨hfl, hv, -⟩ |
      ⟨k, hk, hv, -⟩ | ⟨k, b, ps, -, rfl, -⟩ | ⟨k, b, buf, j, xs, y, -, -, rfl, -⟩
  · exact cellVal_moved
  · exact cellVal_valOk hk hv
  · exact cellVal_ref _
  · exact .inr (.inl ⟨by rw [he]; rfl, b, _, rfl⟩)
  · rcases hv with ⟨fn, rfl, -⟩ | ⟨c, cs, os, e, rfl, -⟩
    · exact cellVal_of (by simp [NoLin, NoLinD]) (vrefOf_of_fn hfl)
    · exact .inr (.inr (.inr (.inl ⟨hfl, c, cs, os, e, rfl⟩)))
  · exact .inr (.inr (.inl ⟨k, hk, hv⟩))
  · exact cellVal_ref _
  · exact cellVal_ref _

/-- The value of a cell of a new frame is not a task handle (M10 part 3). -/
theorem ArgR.notTask {tys : Tys} {cb : Body} {s : State} {H : HEnv} {l : LocalId} {v : Val}
    (h : ArgR tys cb s H l v) : ∀ t, v ≠ .task t := by
  intro t e; subst e
  rcases h with ⟨-, h⟩ | ⟨k, hk, hv⟩ | ⟨k, b, ps, w, -, h, -⟩ | ⟨e, b, he, h⟩ | ⟨hfl, hv, -⟩ |
      ⟨k, hk, hv, -⟩ | ⟨k, b, ps, -, h, -⟩ | ⟨k, b, buf, j, xs, y, -, -, h, -⟩
  · cases h
  · exact (flat_of_valOk hv (kindOf_depth hk)).notTask t rfl
  · cases h
  · cases h
  · rcases hv with ⟨fn, h, -⟩ | ⟨c, cs, os, e, h, -⟩ <;> cases h
  · exact valOk_own_notTask hk hv t rfl
  · cases h
  · cases h

/-- The value of a cell of a new frame for a task handle local is flat (the result cell,
which holds `moved`): no parameter is a task handle local. -/
theorem ArgR.tskVal {tys : Tys} {cb : Body} {s : State} {H : HEnv} {l : LocalId} {v : Val}
    (h : ArgR tys cb s H l v) (htk : tskOf tys cb l = true) : Flat v ∨ ∃ t, v = .task t := by
  rcases h with ⟨-, rfl⟩ | ⟨k, hk, -⟩ | ⟨k, b, ps, w, hr, -⟩ | ⟨e, b, he, -⟩ | ⟨hfl, -⟩ |
      ⟨k, hk, -⟩ | ⟨k, b, ps, hk, -⟩ | ⟨k, b, buf, j, xs, y, -, hr, -⟩
  · exact .inl flat_moved
  · rw [tskOf_of_kind hk] at htk; cases htk
  · rw [tskOf_of_ref hr] at htk; cases htk
  · rw [tskOf_of_vec he] at htk; cases htk
  · rw [tskOf_of_fn hfl] at htk; cases htk
  · rw [tskOf_of_own hk] at htk; cases htk
  · rw [tskOf_of_vref hk] at htk; cases htk
  · rw [tskOf_of_ref hr] at htk; cases htk

/-- A parameter is no iterator over elements. -/
theorem ArgV.noItr {tys : Tys} {cb : Body} {s : State} {H : HEnv} {l : LocalId} {v : Val}
    (h : ArgV tys cb s H l v) : itrOf tys cb l = none := by
  rcases h with ⟨k, hk, -⟩ | ⟨k, -, -, -, hk, -⟩ | ⟨e, -, he, -⟩ | ⟨hf, -⟩ | ⟨k, hk, -⟩ |
      ⟨k, -, -, hk, -⟩ | ⟨k, b, buf, j, xs, y, -, hr, -⟩
  · exact itrOf_of_kind hk
  · exact itrOf_of_ref hk
  · exact itrOf_of_vec he
  · exact itrOf_of_fn hf
  · exact itrOf_of_own hk
  · exact itrOf_of_vref hk
  · exact itrOf_of_ref hr

/-- A parameter is no slice reference local (stage C2). -/
theorem ArgV.noSref {tys : Tys} {cb : Body} {s : State} {H : HEnv} {l : LocalId} {v : Val}
    (h : ArgV tys cb s H l v) : srefOf tys cb l = none := by
  rcases h with ⟨k, hk, -⟩ | ⟨k, -, -, -, hk, -⟩ | ⟨e, -, he, -⟩ | ⟨hf, -⟩ | ⟨k, hk, -⟩ |
      ⟨k, -, -, hk, -⟩ | ⟨k, b, buf, j, xs, y, -, hr, -⟩
  · exact srefOf_of_kind hk
  · exact srefOf_of_ref hk
  · exact srefOf_of_vec he
  · exact srefOf_of_fn hf
  · exact srefOf_of_own hk
  · exact srefOf_of_vref hk
  · exact srefOf_of_ref hr

/-- The value of a cell of a new frame of a local of a flat shape has no address. -/
theorem ArgR.flatv {tys : Tys} {cb : Body} {s : State} {H : HEnv} {l : LocalId} {v : Val}
    (h : ArgR tys cb s H l v) {k : VTy} (hk0 : kindOf tys cb l = some k) (hf : k.flat) :
    AddrFree flatDepth v := by
  rcases h with ⟨-, rfl⟩ | ⟨k', hk, hv⟩ | ⟨k', b, ps, w, hr, -⟩ | ⟨e, b, he, -⟩ | ⟨hfl, -⟩ |
      ⟨k', hk, -⟩ | ⟨k', b, ps, hvr, -⟩ | ⟨k', b, buf, j, xs, y, -, hir, -⟩
  · exact addrFree_moved _
  · rw [hk0] at hk; cases hk; exact addrFree_of_flat hf hv
  · rw [kindOf_of_ref hr] at hk0; cases hk0
  · rw [kindOf_of_vec he] at hk0; cases hk0
  · rw [kindOf_of_fn hfl] at hk0; cases hk0
  · rw [kindOf_of_own hk] at hk0; cases hk0
  · rw [kindOf_of_vref hvr] at hk0; cases hk0
  · rw [kindOf_of_ref hir] at hk0; cases hk0

/-- The new frame of a call of a body of the fragment keeps the frame invariant with
the cells and the values at the entry, and only new cells are its cells. The values of
the arguments are loose: the new cells own their buffers. -/
theorem entry_inv (env : Env) (tys : Tys) (b : BodyId) (cb : Body) (henv : HEnv) (f : Frame)
    (dest : Place) (next : Option BlockId) (vs : List Val) (s : State) (fs : List SFrame)
    (hfs : s.frames = .code f :: fs) (he : EntryBase env b cb)
    (hks : s.kept.size ≤ s.heap.size) (hlen : (parsOf cb).length = vs.length)
    (hty : ∀ x ∈ (parsOf cb).zip vs, ArgV tys cb s henv x.1 x.2) (hown : OwnInv s)
    (hL : Loose s vs) (hlt : ∀ a, IsCell s a → a < s.heap.size) (caps : Array Addr) :
    let s1 := withTop s { f with pending := some ⟨dest, next⟩ }
    let G := entryFrame b cb henv (argCells cb vs s1) caps
    let S := callState b cb henv f dest next vs s caps
    FrameInv tys cb S G (entryC cb) (entryI cb) ∧
    S.frames = .code G :: .code { f with pending := some ⟨dest, next⟩ } :: fs ∧
    s.heap.size ≤ S.heap.size ∧
    (∀ a : Addr, a < s.heap.size → S.heap[a]? = s.heap[a]? ∧ S.kept.getD a false = s.kept.getD a false ∧
      S.capture.getD a false = s.capture.getD a false) ∧
    (∀ (l : LocalId) (a : Addr), G.cells[l]? = some (some a) → s.heap.size ≤ a) := by
  intro s1 G S
  have hh1 : s1.heap = s.heap := heap_withTop _ _
  have hk1 : s1.kept = s.kept := kept_withTop _ _
  have hP := slotInv_args (F := fun _ => True) (s0 := s1) (n := cb.locals.size)
    (Q := ArgR tys cb s henv) _ (fun x hx => ⟨trivial, Or.inr (hty x hx)⟩) _
    (slotInv_init _ s1 _ _ (by rw [hh1, hk1]; exact hks)
      (by rw [hh1, show s1.capture = s.capture from capture_withTop _ _]; exact hown.csz))
  have hsz : (argCells cb vs s1).1.size = cb.locals.size := argCells_size cb vs s1
  have hP2 := slotInv_step hP cb.ret .moved (by rw [argCells] at hsz; rw [hsz]; exact he.ret)
    trivial (Or.inl ⟨rfl, rfl⟩)
  have hSh : S.heap = (allocState (argCells cb vs s1).2 .moved).heap := rfl
  have hSk : S.kept = (allocState (argCells cb vs s1).2 .moved).kept := rfl
  have hSl : S.lins = s.lins := by
    show (allocState (argCells cb vs s1).2 .moved).lins = s.lins
    simp only [allocState, argCells, foldl_argStep_lins]
    exact lins_withTop _ _
  have hGc : G.cells = (argCells cb vs s1).1.set! cb.ret (some (argCells cb vs s1).2.heap.size) := rfl
  have hcell : ∀ (l : LocalId) (a : Addr), G.cells[l]? = some (some a) → s1.heap.size ≤ a ∧
      ∃ v, S.heap[a]? = some (some v) ∧ True ∧ ArgR tys cb s henv l v := by
    intro l a h; rw [hGc] at h; rw [hSh]; exact hP2.cell l a h
  have hfr : S.frames = .code G :: .code { f with pending := some ⟨dest, next⟩ } :: fs := by
    show SFrame.code G :: (allocState (argCells cb vs s1).2 .moved).frames = _
    simp only [allocState]
    rw [frames_argCells]
    simp [s1, withTop, hfs]
  -- Each local with a cell at the entry has a cell.
  have hhas : ∀ l, (entryC cb).has l = true → ∃ a, G.cells[l]? = some (some a) := by
    intro l hl
    have hlt : l < cb.locals.size := size_entryC cb ▸ has_lt hl
    rw [hGc, cells_set _ _ _ _ (by rw [hsz]; exact he.ret)]
    by_cases e : cb.ret = l
    · simp [e]
    · simp only [e, ↓reduceIte]
      rcases entry_has env b cb he l hl with hp | hp
      · obtain ⟨v, hv⟩ := mem_zip_of_mem _ _ (by simpa using hlen) l hp
        exact args_cell _ _ l (by simpa using hlt) (Or.inl ⟨v, hv⟩)
      · exact absurd hp.symm e
  -- A local with a value at the entry is a parameter: its cell holds its argument.
  have hpar : ∀ l, (entryI cb).has l = true → ∃ a v, G.cells[l]? = some (some a) ∧
      S.heap[a]? = some (some v) ∧ ArgV tys cb s henv l v := by
    intro l hl
    obtain ⟨hne, hc⟩ := entryI_has cb l hl
    obtain ⟨a, ha⟩ := hhas l hc
    obtain ⟨-, v, hv, -, hq⟩ := hcell l a ha
    rcases hq with ⟨hq, -⟩ | hq
    · exact absurd hq hne
    · exact ⟨a, v, ha, hv, hq⟩
  -- The heap of `S`: the old heap, the arguments, and the result cell.
  have hzl : ((parsOf cb).zip vs).length = vs.length := by simp [hlen]
  obtain ⟨hA1, hA2, hA3⟩ := foldl_argStep_heap ((parsOf cb).zip vs)
    (Array.replicate cb.locals.size none, s1) (fun x hx => by
      obtain ⟨n, hn⟩ := parsOf_param (List.of_mem_zip hx).1
      simp only [Array.size_replicate]
      cases hl : cb.locals[x.1]? with
      | none => rw [hl] at hn; cases hn
      | some _ => exact lt_of_getElem? hl)
  have hPsz : (argCells cb vs s1).2.heap.size = s.heap.size + vs.length := by
    simp only [argCells]
    rw [hA1, hzl, hh1]
  have hSold : ∀ a, a < s.heap.size → S.heap[a]? = s.heap[a]? ∧
      S.capture.getD a false = s.capture.getD a false := by
    intro a ha
    have := hP2.old a (hh1 ▸ ha)
    rw [hh1] at this
    refine ⟨by rw [hSh]; exact this.1, ?_⟩
    have hc := hP2.oldc a (hh1 ▸ ha)
    rw [show s1.capture = s.capture from capture_withTop _ _] at hc
    exact hc
  -- A cell of a frame of `s` is a cell of a frame below `G` in `S`.
  have hbelowG : ∀ (b : Addr), (∃ g ∈ s.frames, ∃ y : LocalId, g.cellOf y = some b) →
      ∃ w ∈ S.frames.tail, ∃ y : LocalId, w.cellOf y = some b := by
    rintro b ⟨g, hg, y, hy⟩
    rw [hfr]
    rw [hfs] at hg
    rcases List.mem_cons.mp hg with rfl | hg
    · exact ⟨.code { f with pending := some ⟨dest, next⟩ }, List.mem_cons_self .., y,
        (cellOf_code _ y b).mpr ((cellOf_code f y b).mp hy)⟩
    · exact ⟨g, List.mem_cons_of_mem _ hg, y, hy⟩
  -- An old address is not a cell of `G`.
  have hnG : ∀ b, b < s.heap.size → ∀ y : LocalId, G.cells[y]? ≠ some (some b) := by
    intro b hb y hy
    have := (hcell y b hy).1
    rw [hh1] at this
    exact absurd (Nat.lt_of_lt_of_le hb this) (Nat.lt_irrefl _)
  refine ⟨⟨⟨_, hfr⟩, envOk_entry _ _ caps he (argCells_param cb vs s1) (by rw [hsz]; exact he.ret), ?_, ?_, hhas, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ⟨(by
      intro l hl htk
      exfalso
      obtain ⟨a, v, ha, hv, hq⟩ := hpar l hl
      rcases hq with ⟨k, hk, -⟩ | ⟨k, -, -, -, hk, -⟩ | ⟨e, -, he', -⟩ | ⟨hf, -⟩ | ⟨k, hk, -⟩ | ⟨k, b, ps, hk, hrv⟩ | ⟨ik, ib, ibuf, ij, ixs, iy, -, hik, -⟩
      · rw [tskOf_of_kind hk] at htk; cases htk
      · rw [tskOf_of_ref hk] at htk; cases htk
      · rw [tskOf_of_vec he'] at htk; cases htk
      · rw [tskOf_of_fn hf] at htk; cases htk
      · rw [tskOf_of_own hk] at htk; cases htk
      · rw [tskOf_of_vref hk] at htk; cases htk
      · rw [tskOf_of_ref hik] at htk; cases htk), (by
      intro l a t htk ha hv
      obtain ⟨-, v, hv', -, hq⟩ := hcell l a ha
      rw [hv] at hv'; cases hv'
      exact absurd rfl (hq.notTask t)), (by
      intro l a v htk ha hv
      obtain ⟨-, v', hv', -, hq⟩ := hcell l a ha
      rw [hv] at hv'; cases hv'
      exact hq.tskVal htk), (by
      intro l a t htk ha hv
      obtain ⟨-, v, hv', -, hq⟩ := hcell l a ha
      rw [hv] at hv'; cases hv'
      exact absurd rfl (hq.notTask t))⟩, (fun _ h => nomatch h),
    fun l a v k ha hv hk hf => by
      obtain ⟨-, v', hv', -, hq⟩ := hcell l a ha
      rw [hv] at hv'; cases hv'
      exact hq.flatv hk hf,
    (fun r hr hv => by
      obtain ⟨a, v, -, -, hq⟩ := hpar r hr
      rw [hq.noItr] at hv; cases hv),
    (fun r e hr hv => by
      obtain ⟨a, v, -, -, hq⟩ := hpar r hr
      rw [hq.noSref] at hv; cases hv),
    fun l a k ha hv => by
      obtain ⟨-, v, hv', -, hr⟩ := hcell l a ha
      rw [hv'] at hv; cases hv
      rcases hr with ⟨-, e⟩ | hr
      · cases e
      · exact absurd rfl (hr.noKont k)⟩, hfr, ?_, ?_, ?_⟩
  · intro l a h
    obtain ⟨hge, v, hv, -, hq⟩ := hcell l a h
    refine ⟨.inl ?_, v, hv, hq.cellVal⟩
    rw [hSk]
    exact hP2.newk a hge
  · intro l₁ l₂ a h₁ h₂; rw [hGc] at h₁ h₂; exact hP2.distinct l₁ l₂ a h₁ h₂
  · intro l hl hn hvn hvrn hon hfn _ _ _ _ _
    obtain ⟨a, v, ha, hv, hq⟩ := hpar l hl
    rcases hq with ⟨k, hk, hvk⟩ | ⟨k, -, -, -, hk, -⟩ | ⟨e, -, he', -⟩ | ⟨hf, -⟩ | ⟨k, hk, -⟩ | ⟨k, b, ps, hk, hrv⟩ | ⟨ik, ib, ibuf, ij, ixs, iy, -, hik, -⟩
    · exact ⟨a, v, k, ha, hv, hk, hvk⟩
    · rw [hn] at hk; cases hk
    · rw [hvn] at he'; cases he'
    · rw [hfn] at hf; cases hf
    · rw [hk] at hon; cases hon
    · rw [hvrn] at hk; cases hk
    · rw [hn] at hik; cases hik
  · -- A reference parameter points to a cell of a frame below the new frame.
    intro l hl hr
    obtain ⟨a, v, ha, hva, hq⟩ := hpar l hl
    rcases hq with ⟨k, hk, -⟩ | ⟨k, b, ps, w, hk, rfl, hw, ⟨k0, hwk, hpk, hu⟩, g, hg, x, hx⟩ |
        ⟨e, -, he', -⟩ | ⟨hf, -⟩ | ⟨k, hk, -⟩ | ⟨k, b, ps, hk, hrv⟩ |
        ⟨ik, ib, ibuf, ij, ixs, iy, hil, hik, rfl, hbuf, hxs, hy, hyk, hfh⟩
    · rw [refKindOf_of_kind hk] at hr; cases hr
    · have hb : b < s.heap.size := lt_of_getElem? hw
      have hold : S.heap[b]? = s1.heap[b]? := (hP2.old b (hh1 ▸ hb)).1
      refine ⟨a, _, ha, hva, .inl ⟨k, b, ps, w, k0, hk, rfl, ?_, hwk, hpk, hu, Or.inr ⟨?_, ?_⟩⟩⟩
      · rw [hold, hh1]; exact hw
      · intro y hy
        have := (hcell y b hy).1
        rw [hh1] at this
        exact absurd (Nat.lt_of_lt_of_le hb this) (Nat.lt_irrefl _)
      · rw [hfr]
        rw [hfs] at hg
        rcases List.mem_cons.mp hg with rfl | hg
        · exact ⟨.code { f with pending := some ⟨dest, next⟩ }, List.mem_cons_self .., x,
            (cellOf_code _ x b).mpr ((cellOf_code f x b).mp hx)⟩
        · exact ⟨g, List.mem_cons_of_mem _ hg, x, hx⟩
    · obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hr
      rw [vecOf_of_ref hk] at he'; cases he'
    · rw [refKindOf_of_fn hf] at hr; cases hr
    · rw [refKindOf_of_own hk] at hr; cases hr
    · rw [refKindOf_of_vref hk] at hr; cases hr
    · -- An item reference parameter (stage C2): the cell of the parent is an old cell.
      have hib : ib < s.heap.size := lt_of_mem_bufsAt hbuf
      have hbuf' : ibuf < s.heap.size := lt_of_getElem? hxs
      have hfh' : ForkHeld S ib := (calm_callState b cb henv f dest next vs s caps).forkHeld ib hfh
      refine ⟨a, _, ha, hva, .inr ⟨ik, ib, ibuf, ij, ixs, iy, .inr hil, hik, rfl, ?_, ?_, hy, hyk,
        ⟨.inr ⟨hnG ib hib, .inr hfh'⟩, fun _ => ⟨hnG ib hib, hfh'⟩⟩⟩⟩
      · rw [bufsAt_of_lt hown hfh.isCell hib (fun x hx => (hSold x hx).1)]; exact hbuf
      · rw [(hSold ibuf hbuf').1]; exact hxs
  · rw [hSk, hSh]; exact hP2.ksz
  · rw [hGc, size_entryI]; simp [hsz]
  · rw [size_entryC, size_entryI]
  · -- The new cells own the buffers of the arguments.
    have hL' : Loose s (vs ++ [.moved]) :=
      loose_moveOut hown hL (Or.inl ⟨rfl, flat_tree _ flat_moved, rfl⟩)
    have hc1 : s1.capture = s.capture := capture_withTop _ _
    refine own_extend_loose hown (vs ++ [.moved]) hL' ?_ (fun a ha => ?_) (fun j hj => ?_)
      (fun a ha => ?_) hlt (fun a ha => ?_) (fun a ha => ?_) hP2.csz
      (by first | (apply linsUp_of_eq; rw [hSl]; done) | (apply linsUp_of_eq; rw [hSl]; rfl) | (rw [hSl]; exact Nat.le_refl _))
      (fun j hj => by
        simp only [List.length_append, List.length_singleton] at hj
        rcases Nat.lt_or_ge j vs.length with hjv | hjv
        · rw [List.getElem_append_left hjv]
          have hm : ((parsOf cb)[j]'(by rw [hlen]; exact hjv), vs[j]) ∈ (parsOf cb).zip vs := by
            have := List.getElem_mem (by simp [hlen, hjv] : j < ((parsOf cb).zip vs).length)
            simpa [List.getElem_zip] using this
          exact ArgV.kontV (hty _ hm)
        · have hj' : j = vs.length := by omega
          subst hj'
          intro n e; simp at e)
      (ContsSame.le (calm_callState b cb henv f dest next vs s caps).conts)
    rotate_left 4
    · have := hP2.oldc a (hh1 ▸ ha); rw [hc1] at this; exact this
    · exact hP2.newc a (hh1 ▸ ha)
    · rw [hSh]; simp [allocState, hPsz]; omega
    · rw [hSh, hSk]
      have := hP2.old a (hh1 ▸ ha)
      rw [hh1, hk1] at this
      exact this
    · rw [hSh]
      simp only [allocState]
      rw [Array.getElem?_push]
      simp only [List.length_append, List.length_singleton] at hj
      rcases Nat.lt_or_ge j vs.length with hjv | hjv
      · have hne : s.heap.size + j ≠ (argCells cb vs s1).2.heap.size := by rw [hPsz]; omega
        simp only [hne, ↓reduceIte]
        have := hA3 j (by rw [hzl]; exact hjv)
        rw [hh1] at this
        simp only [argCells]
        rw [this, List.getElem_append_left hjv]
        simp [List.getElem_zip]
      · have hj' : j = vs.length := by omega
        subst hj'
        simp [hPsz]
    · rcases ha with ⟨w, hw, x, hx⟩ | hk
      · rw [hfr, List.mem_cons, List.mem_cons] at hw
        rcases hw with rfl | rfl | hw
        · right
          have := (hcell x a ((cellOf_code G x a).mp hx)).1
          rw [hh1] at this; exact this
        · left
          exact isCell_top ⟨fs, hfs⟩ (l := x) ((cellOf_code _ x a).mp hx)
        · left
          exact .inl ⟨w, by rw [hfs]; exact List.mem_cons_of_mem _ hw, x, hx⟩
      · exact .inl (isCell_cont (calm_callState b cb henv f dest next vs s caps).conts hk)
  · -- A `Vec` parameter with a value holds a `Vec`.
    intro l hl hv0
    obtain ⟨a, v, ha, hv, hq⟩ := hpar l hl
    rcases hq with ⟨k, hk, -⟩ | ⟨k, -, -, -, hk, -⟩ | ⟨e, b, he, rfl⟩ | ⟨hf, -⟩ | ⟨k, hk, -⟩ | ⟨k, b, ps, hk, hrv⟩ | ⟨ik, ib, ibuf, ij, ixs, iy, -, hik, -⟩
    · rw [vecOf_of_kind hk] at hv0; cases hv0
    · rw [vecOf_of_ref hk] at hv0; cases hv0
    · exact ⟨a, b, ha, by rw [he]; exact hv⟩
    · rw [vecOf_of_fn hf] at hv0; cases hv0
    · rw [vecOf_of_own hk] at hv0; cases hv0
    · rw [vecOf_of_vref hk] at hv0; cases hv0
    · rw [vecOf_of_ref hik] at hv0; cases hv0
  · -- A receiver parameter points to a cell of a frame below the new frame (stage O4).
    intro l hl hv0
    obtain ⟨a, v, ha, hv, hq⟩ := hpar l hl
    rcases hq with ⟨k, hk, -⟩ | ⟨k, -, -, -, hk, -⟩ | ⟨e, -, he', -⟩ | ⟨hf, -⟩ | ⟨k, hk, -⟩ | ⟨k, b, ps, hk, hrv⟩ | ⟨ik, ib, ibuf, ij, ixs, iy, -, hik, -⟩
    · rw [vrefOf_of_kind hk] at hv0; cases hv0
    · rw [vrefOf_of_ref hk] at hv0; cases hv0
    · rw [vrefOf_of_vec he'] at hv0; cases hv0
    · rw [vrefOf_of_fn hf] at hv0; cases hv0
    · rw [vrefOf_of_own hk] at hv0; cases hv0
    · obtain ⟨rfl, hin, hg⟩ := hrv
      exact ⟨a, _, ha, hv, .inr ⟨k, b, ps, hk, rfl, hin.of_eq (hSold b hin.lt).1,
        hnG b hin.lt, hbelowG b hg⟩⟩
    · rw [vrefOf_of_ref hik] at hv0; cases hv0
  · -- The owning parameters are linear parameters (M8): they hold a value of their
    -- shape.
    intro l k hl ho
    obtain ⟨a, v, ha, hv, hq⟩ := hpar l hl
    rcases hq with ⟨k', hk, -⟩ | ⟨k', -, -, -, hk, -⟩ | ⟨e, -, he', -⟩ | ⟨hf, -⟩ | ⟨k', hk, hvk, hlv⟩ |
        ⟨k', b, ps, hk, -⟩ | ⟨ik, ib, ibuf, ij, ixs, iy, -, hik, -⟩
    · rw [ownOf_of_kind hk] at ho; cases ho
    · rw [ownOf_of_ref hk] at ho; cases ho
    · rw [ownOf_of_vec he'] at ho; cases ho
    · rw [ownOf_of_fn hf] at ho; cases ho
    · rw [hk] at ho; cases ho; exact ⟨a, v, ha, hv, hvk, linLive_of_eq hSl hlv⟩
    · rw [ownOf_of_vref hk] at ho; cases ho
    · rw [ownOf_of_ref hik] at ho; cases ho
  · -- A function parameter holds a function value of its sources with no capture
    -- (M7 part 4).
    intro l hl ho
    obtain ⟨a, v, ha, hv, hq⟩ := hpar l hl
    rcases hq with ⟨k', hk, -⟩ | ⟨k', -, -, -, hk, -⟩ | ⟨e, -, he', -⟩ | ⟨-, hfv, hcs⟩ |
        ⟨k', hk, -⟩ | ⟨k', b, ps, hk, -⟩ | ⟨ik, ib, ibuf, ij, ixs, iy, -, hik, -⟩
    · rw [fnOf_of_kind hk] at ho; cases ho
    · rw [fnOf_of_ref hk] at ho; cases ho
    · rw [fnOf_of_vec he'] at ho; cases ho
    rotate_left
    · rw [fnOf_of_own hk] at ho; cases ho
    · rw [fnOf_of_vref hk] at ho; cases ho
    · rw [fnOf_of_ref hik] at ho; cases ho
    · refine ⟨a, v, ha, hv, hfv, ?_⟩
      cases v with
      | closure c cs os e =>
        obtain ⟨hos, hlen', hcap, hhe⟩ := hcs c cs os e rfl
        refine ⟨hlen', fun j hj => .inr (.inl ?_), fun _ => hos, hhe⟩
        obtain ⟨hwc, ef, hef, hnv, hns, hfvl, hrf⟩ := hcap j hj
        obtain ⟨w0, hw0⟩ := hfvl.has hnv
        have hal : cs[j] < s.heap.size := lt_of_getElem? hw0
        refine ⟨hnG _ hal, ?_, ef, hef, hnv, hns, hfvl.keepBy hns (keeps_of_eq (hSold _ hal).1)
          (fun b ps hi hb => ?_), fun b ps hi hb => ?_⟩
        · rcases hwc with ⟨hw, hnc⟩ | hcf
          · exact .inl ⟨hbelowG _ hw, hnc⟩
          · exact .inr (by rw [(hSold _ hal).2]; exact hcf)
        · obtain ⟨b', ps', w', hv', hw'⟩ := hfvl.refVal hi
          rw [hb] at hv'; cases hv'
          exact keeps_of_eq (hSold _ (lt_of_getElem? hw')).1
        · rw [(hSold _ hal).1] at hb
          obtain ⟨b', ps', w', hv', hw'⟩ := hfvl.refVal hi
          rw [hb] at hv'; cases hv'
          exact ⟨hnG _ (lt_of_getElem? hw'), hbelowG _ (hrf b ps hi hb)⟩
      | _ => trivial
  · -- A parameter is not a continuation local (M9).
    intro l hl hkt
    obtain ⟨a, v, ha, hv, hq⟩ := hpar l hl
    rcases hq with ⟨k', hk, -⟩ | ⟨k', -, -, -, hk, -⟩ | ⟨e, -, he', -⟩ | ⟨hf, -⟩ | ⟨k', hk, -⟩ | ⟨k', b, ps, hk, -⟩ | ⟨ik, ib, ibuf, ij, ixs, iy, -, hik, -⟩
    · rw [kontOf_of_kind hk] at hkt; cases hkt
    · rw [kontOf_of_ref hk] at hkt; cases hkt
    · rw [kontOf_of_vec he'] at hkt; cases hkt
    · rw [kontOf_of_fn hf] at hkt; cases hkt
    · rw [kontOf_of_own hk] at hkt; cases hkt
    · rw [kontOf_of_vref hk] at hkt; cases hkt
    · rw [kontOf_of_ref hik] at hkt; cases hkt
  · -- A parameter is not a scope capability local (M10 part 3).
    intro l hl hkt
    obtain ⟨a, v, ha, hv, hq⟩ := hpar l hl
    rcases hq with ⟨k', hk, -⟩ | ⟨k', -, -, -, hk, -⟩ | ⟨e, -, he', -⟩ | ⟨hf, -⟩ | ⟨k', hk, -⟩ | ⟨k', b, ps, hk, -⟩ | ⟨ik, ib, ibuf, ij, ixs, iy, -, hik, -⟩
    · rw [scpOf_of_kind hk] at hkt; cases hkt
    · rw [scpOf_of_ref hk] at hkt; cases hkt
    · rw [scpOf_of_vec he'] at hkt; cases hkt
    · rw [scpOf_of_fn hf] at hkt; cases hkt
    · rw [scpOf_of_own hk] at hkt; cases hkt
    · rw [scpOf_of_vref hk] at hkt; cases hkt
    · rw [scpOf_of_ref hik] at hkt; cases hkt
  · rw [hSh]; have := hP2.hsz; rw [hh1] at this; exact this
  · intro a ha
    rw [hSh, hSk]
    have := hP2.old a (hh1 ▸ ha)
    rw [hh1, hk1] at this
    refine ⟨this.1, this.2, ?_⟩
    have hc := hP2.oldc a (hh1 ▸ ha)
    rw [show s1.capture = s.capture from capture_withTop _ _] at hc
    exact hc
  · intro l a h; have := (hcell l a h).1; rw [hh1] at this; exact this

/-! ## A new frame with no caller (U5f.4c) -/

/-- The value of an argument of a new frame with no caller frame: a flat value with no
linear id, of the kind of its parameter or of the owning shape of its parameter (the
argument of an `on abort` function). -/
def ArgK (tys : Tys) (cb : Body) (l : LocalId) (v : Val) : Prop :=
  (∃ k, kindOf tys cb l = some k ∧ ValOk k v) ∨ ∃ k, ownOf tys cb l = some k ∧ ValOk k v

/-- A value of the shape of a parameter is not a continuation. -/
theorem ArgK.notKont {tys : Tys} {cb : Body} {l : LocalId} {v : Val} (h : ArgK tys cb l v)
    (n : Nat) : v ≠ .kont n := by
  intro e
  rcases h with ⟨k, hk, hv⟩ | ⟨k, hk, hv⟩
  · have := kindOf_depth hk
    subst e; cases k <;> simp [ValOk] at hv
    simp [VTy.flat, VTy.noVec] at this
  · subst e; have := (ownOf_spec hk).1; cases k <;> simp [ValOk] at hv; simp [VTy.isAgg] at this

/-- The state after the push of a new frame of body `b` with the arguments `vs` on the
frames of `s`, with no caller frame (the frame of `main`, of a new task, or of an
`on abort` function). -/
def pushState (b : BodyId) (cb : Body) (henv : HEnv) (vs : List Val) (s : State)
    (caps : Array Addr := #[]) : State :=
  { allocState (argCells cb vs s).2 .moved with
    frames := .code (entryFrame b cb henv (argCells cb vs s) caps) ::
      (allocState (argCells cb vs s).2 .moved).frames }

theorem flat_strct_id {a : AdtId} {fs : List Val} {l l' : Option Nat}
    (h : Flat (.strct a fs l)) : Flat (.strct a fs l') := by
  unfold Flat at *
  rw [show flatDepth = 31 + 1 from rfl] at *
  exact h

/-- The new frame of `pushState` keeps the frame invariant at its entry: each argument
is a flat value with no linear id (`start_inv` with arguments). -/
theorem push_inv (env : Env) (tys : Tys) (b : BodyId) (cb : Body) (henv : HEnv)
    (vs : List Val) (s : State)
    (he : EntryOk env b cb) (hks : s.kept.size ≤ s.heap.size)
    (hlen : (parsOf cb).length = vs.length)
    (hty : ∀ x ∈ (parsOf cb).zip vs, Flat x.2 ∧ linIdOf x.2 = none ∧ ArgK tys cb x.1 x.2)
    (hown : OwnInv s) (caps : Array Addr := #[]) :
    FrameInv tys cb (pushState b cb henv vs s caps) (entryFrame b cb henv (argCells cb vs s) caps)
      (entryC cb) (entryI cb) ∧
    s.heap.size ≤ (pushState b cb henv vs s caps).heap.size ∧
    (∀ a : Addr, a < s.heap.size → (pushState b cb henv vs s caps).heap[a]? = s.heap[a]? ∧
      (pushState b cb henv vs s caps).kept.getD a false = s.kept.getD a false ∧
      (pushState b cb henv vs s caps).capture.getD a false = s.capture.getD a false) ∧
    (∀ (l : LocalId) (a : Addr), (entryFrame b cb henv (argCells cb vs s) caps).cells[l]? = some (some a) →
      s.heap.size ≤ a) ∧
    (pushState b cb henv vs s caps).lins = s.lins := by
  let G := entryFrame b cb henv (argCells cb vs s) caps
  let S := pushState b cb henv vs s caps
  let F : Val → Prop := fun v => Flat v ∧ linIdOf v = none ∧ ∀ n, v ≠ .kont n
  let Q : LocalId → Val → Prop := fun l v => (l = cb.ret ∧ v = .moved) ∨ ArgK tys cb l v
  have hP := slotInv_args (F := F) (s0 := s) (n := cb.locals.size) (Q := Q)
    ((parsOf cb).zip vs) (fun x hx => ⟨⟨(hty x hx).1, (hty x hx).2.1, (hty x hx).2.2.notKont⟩,
      .inr (hty x hx).2.2⟩) _
    (slotInv_init F s _ _ hks hown.csz)
  have hsz : (argCells cb vs s).1.size = cb.locals.size := argCells_size cb vs s
  have hP2 := slotInv_step hP cb.ret .moved (by rw [argCells] at hsz; rw [hsz]; exact he.ret)
    ⟨flat_moved, rfl, fun _ e => by cases e⟩ (Or.inl ⟨rfl, rfl⟩)
  have hSh : S.heap = (allocState (argCells cb vs s).2 .moved).heap := rfl
  have hSk : S.kept = (allocState (argCells cb vs s).2 .moved).kept := rfl
  have hGc : G.cells = (argCells cb vs s).1.set! cb.ret (some (argCells cb vs s).2.heap.size) := rfl
  have hcell : ∀ (l : LocalId) (a : Addr), G.cells[l]? = some (some a) → s.heap.size ≤ a ∧
      ∃ v, S.heap[a]? = some (some v) ∧ F v ∧ Q l v := by
    intro l a h; rw [hGc] at h; rw [hSh]; exact hP2.cell l a h
  have hhas : ∀ l, (entryC cb).has l = true → ∃ a, G.cells[l]? = some (some a) := by
    intro l hl
    have hlt : l < cb.locals.size := size_entryC cb ▸ has_lt hl
    rw [hGc, cells_set _ _ _ _ (by rw [hsz]; exact he.ret)]
    by_cases e : cb.ret = l
    · simp [e]
    · simp only [e, ↓reduceIte]
      rcases entry_has env b cb he.base l hl with hp | hp
      · obtain ⟨v, hv⟩ := mem_zip_of_mem _ _ hlen l hp
        exact args_cell _ _ l (by simpa using hlt) (Or.inl ⟨v, hv⟩)
      · exact absurd hp.symm e
  -- A local with a value at the entry is a parameter: its cell holds its argument.
  have hpar : ∀ l, (entryI cb).has l = true → ∃ a v, G.cells[l]? = some (some a) ∧
      S.heap[a]? = some (some v) ∧ F v ∧ ArgK tys cb l v := by
    intro l hl
    obtain ⟨hne, hc⟩ := entryI_has cb l hl
    obtain ⟨a, ha⟩ := hhas l hc
    obtain ⟨-, v, hv, hf, hq⟩ := hcell l a ha
    rcases hq with ⟨hq, -⟩ | hq
    · exact absurd hq hne
    · exact ⟨a, v, ha, hv, hf, hq⟩
  refine ⟨?_, by rw [hSh]; exact hP2.hsz, fun a ha => ⟨by rw [hSh]; exact (hP2.old a ha).1,
    by rw [hSk]; exact (hP2.old a ha).2, hP2.oldc a ha⟩, fun l a h => (hcell l a h).1,
    by show (allocState (argCells cb vs s).2 .moved).lins = s.lins
       simp only [allocState, argCells, foldl_argStep_lins]⟩
  refine ⟨⟨_, rfl⟩, envOk_entry _ _ caps he.base (argCells_param cb vs s) (by rw [hsz]; exact he.ret), ?_, ?_, hhas, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, (fun _ h => nomatch h),
    fun l a v k ha hv hk hf => by
      obtain ⟨-, v', hv', -, hq⟩ := hcell l a ha
      rw [hv] at hv'; cases hv'
      rcases hq with ⟨-, rfl⟩ | ⟨k', hk', hvk⟩ | ⟨k', hk', -⟩
      · exact addrFree_moved _
      · rw [hk] at hk'; cases hk'; exact addrFree_of_flat hf hvk
      · rw [kindOf_of_own hk'] at hk; exact absurd hk (by simp),
    (fun r hr hv => by
      obtain ⟨a, v, -, -, -, hq⟩ := hpar r hr
      rcases hq with ⟨k, hk, -⟩ | ⟨k, hk, -⟩
      · rw [itrOf_of_kind hk] at hv; cases hv
      · rw [itrOf_of_own hk] at hv; cases hv),
    (fun r e hr hv => by
      obtain ⟨a, v, -, -, -, hq⟩ := hpar r hr
      rcases hq with ⟨k, hk, -⟩ | ⟨k, hk, -⟩
      · rw [srefOf_of_kind hk] at hv; cases hv
      · rw [srefOf_of_own hk] at hv; cases hv),
    fun l a k ha hv => by
      obtain ⟨-, v, hv', hf, -⟩ := hcell l a ha
      rw [hv'] at hv; cases hv
      exact absurd rfl (hf.2.2 k)⟩
  · intro l a h
    obtain ⟨hge, v, hv, hf, hq⟩ := hcell l a h
    refine ⟨.inl ?_, v, hv, ?_⟩
    · rw [hSk]; exact hP2.newk a hge
    · rcases hq with ⟨-, rfl⟩ | ⟨k, hk, hvk⟩ | ⟨k, hk, hvk⟩
      · exact cellVal_moved
      · exact cellVal_valOk hk hvk
      · exact .inr (.inr (.inl ⟨k, hk, hvk⟩))
  · intro l₁ l₂ a h₁ h₂; rw [hGc] at h₁ h₂; exact hP2.distinct l₁ l₂ a h₁ h₂
  · intro l hl _ _ _ hon _ _ _ _ _ _
    obtain ⟨a, v, ha, hv, -, hq⟩ := hpar l hl
    rcases hq with ⟨k, hk, hvk⟩ | ⟨k, hk, -⟩
    · exact ⟨a, v, k, ha, hv, hk, hvk⟩
    · rw [hk] at hon; cases hon
  · intro l hl hr
    obtain ⟨a, v, ha, hv, -, hq⟩ := hpar l hl
    rcases hq with ⟨k, hk, -⟩ | ⟨k, hk, -⟩
    · rw [refKindOf_of_kind hk] at hr; cases hr
    · rw [refKindOf_of_own hk] at hr; cases hr
  · rw [hSk, hSh]; exact hP2.ksz
  · show G.cells.size = _
    rw [hGc, size_entryI]; simp [hsz]
  · rw [size_entryC, size_entryI]
  · have hcS : ∀ a, IsCell S a → IsCell s a ∨ s.heap.size ≤ a := by
      intro a ha
      rcases ha with ⟨w, hw, x, hx⟩ | hk
      rotate_left
      · exact Or.inl (isCell_cont ((calm_argCells cb vs s).conts.eq_right rfl) hk)
      rcases List.mem_cons.mp hw with rfl | hw
      · exact Or.inr (hcell x a ((cellOf_code G x a).mp hx)).1
      · refine Or.inl (.inl ⟨w, ?_, x, hx⟩)
        have : (allocState (argCells cb vs s).2 .moved).frames = s.frames := by
          simp only [allocState]; exact hP2.frames
        rw [this] at hw; exact hw
    refine own_extend hown (by rw [hSh]; exact hP2.hsz) (fun a ha => by
        rw [hSh, hSk]; exact hP2.old a ha)
      (fun a ha v hv => by rw [hSh] at hv; exact (hP2.newflat a ha v hv).1) hcS (fun a ha => ?_)
      (fun a ha => hP2.oldc a ha) hP2.csz
      (fun a n _ hge hn => by
        rw [hSh] at hn
        cases hv : (allocState (argCells cb vs s).2 .moved).heap[a]? with
        | none => simp [cellId, hv] at hn
        | some o =>
          cases o with
          | none => simp [cellId, hv] at hn
          | some v =>
            rw [cellId_some hv, (hP2.newflat a hge v hv).2.1] at hn; cases hn)
      (by
        show LinsUp s (allocState (argCells cb vs s).2 .moved)
        apply linsUp_of_eq
        simp only [allocState, argCells, foldl_argStep_lins])
      (fun a k hge hv => by
        rw [hSh] at hv; exact absurd rfl ((hP2.newflat a hge _ hv).2.2 k))
      (ContsSame.le (calm_argCells cb vs s).conts)
    by_cases hlt : a < s.heap.size
    · rcases hcS a ha with hc | hc
      · rw [show S.capture.getD a false = s.capture.getD a false from hP2.oldc a hlt]
        exact hown.capC a hc
      · exact absurd hc (Nat.not_le_of_lt hlt)
    · exact hP2.newc a (Nat.le_of_not_lt hlt)
  · intro l hl hv0
    obtain ⟨a, v, ha, hv, -, hq⟩ := hpar l hl
    rcases hq with ⟨k, hk, -⟩ | ⟨k, hk, -⟩
    · rw [vecOf_of_kind hk] at hv0; cases hv0
    · rw [vecOf_of_own hk] at hv0; cases hv0
  · intro l hl hv0
    obtain ⟨a, v, ha, hv, -, hq⟩ := hpar l hl
    rcases hq with ⟨k, hk, -⟩ | ⟨k, hk, -⟩
    · rw [vrefOf_of_kind hk] at hv0; cases hv0
    · rw [vrefOf_of_own hk] at hv0; cases hv0
  · intro l k hl ho
    obtain ⟨a, v, ha, hv, hf, hq⟩ := hpar l hl
    rcases hq with ⟨k', hk, -⟩ | ⟨k', hk, hvk⟩
    · rw [ownOf_of_kind hk] at ho; cases ho
    · rw [hk] at ho; cases ho; exact ⟨a, v, ha, hv, hvk, linLive_none hf.2.1⟩
  · intro l hl hv0
    obtain ⟨a, v, ha, hv, -, hq⟩ := hpar l hl
    rcases hq with ⟨k, hk, -⟩ | ⟨k, hk, -⟩
    · rw [fnOf_of_kind hk] at hv0; cases hv0
    · rw [fnOf_of_own hk] at hv0; cases hv0
  · intro l hl hv0
    obtain ⟨a, v, ha, hv, -, hq⟩ := hpar l hl
    rcases hq with ⟨k, hk, -⟩ | ⟨k, hk, -⟩
    · rw [kontOf_of_kind hk] at hv0; cases hv0
    · rw [kontOf_of_own hk] at hv0; cases hv0
  · intro l hl hv0
    obtain ⟨a, v, ha, hv, -, hq⟩ := hpar l hl
    rcases hq with ⟨k, hk, -⟩ | ⟨k, hk, -⟩
    · rw [scpOf_of_kind hk] at hv0; cases hv0
    · rw [scpOf_of_own hk] at hv0; cases hv0
  · refine ⟨fun l hl hv0 => ?_, fun l a t hv0 ha hat => ?_, fun l a t hv0 ha hat => ?_,
      fun l a t hv0 ha hat => ?_⟩
    · obtain ⟨a, v, ha, hv, -, hq⟩ := hpar l hl
      rcases hq with ⟨k, hk, -⟩ | ⟨k, hk, -⟩
      · rw [tskOf_of_kind hk] at hv0; cases hv0
      · rw [tskOf_of_own hk] at hv0; cases hv0
    · obtain ⟨-, v, hv, hf, -⟩ := hcell l a ha
      rw [hv] at hat; cases hat
      exact (hf.1.notTask t rfl).elim
    · obtain ⟨-, v, hv, hf, -⟩ := hcell l a ha
      rw [hv] at hat; cases hat; exact .inl hf.1
    · obtain ⟨-, v, hv, hf, -⟩ := hcell l a ha
      rw [hv] at hat; cases hat
      exact (hf.1.notTask t rfl).elim

/-- From `s` to `s'`, each cell whose locals of frame `f` are all in `prot` keeps its
value. A cell that is not a cell of `f` is such a cell. -/
def Pres (f : Frame) (prot : List LocalId) (s s' : State) : Prop :=
  ∀ b : Addr, (∀ y : LocalId, f.cells[y]? = some (some b) → y ∈ prot) →
    s'.heap[b]? = s.heap[b]?

theorem pres_refl (f : Frame) (prot : List LocalId) (s : State) : Pres f prot s s :=
  fun _ _ => rfl

theorem pres_trans {f : Frame} {prot : List LocalId} {s1 s2 s3 : State}
    (h1 : Pres f prot s1 s2) (h2 : Pres f prot s2 s3) : Pres f prot s1 s3 :=
  fun b hb => (h2 b hb).trans (h1 b hb)

theorem pres_mono {f : Frame} {p p' : List LocalId} {s s' : State} (h : Pres f p' s s')
    (hp : ∀ y ∈ p, y ∈ p') : Pres f p s s' :=
  fun b hb => h b (fun y hy => hp y (hb y hy))

/-- A store to the cell of a local that is not in `prot`. -/
theorem pres_store {f : Frame} {prot : List LocalId} {s : State} {y : LocalId} {a : Addr}
    (x : Val) (ha : f.cells[y]? = some (some a)) (hy : y ∉ prot) (hasz : a < s.heap.size) :
    Pres f prot s (storeCell s a x) := by
  intro b hb
  have hne : a ≠ b := fun e => hy (hb y (e ▸ ha))
  rw [heap_storeCell s a b x hasz]; simp [hne]

theorem frames_of_foot {tys : Tys} {bd : Body} {s s' : State} {f : Frame} {c i c' i' : Cells}
    (h : FrameInv tys bd s f c i) (h' : FrameInv tys bd s' f c' i') (hft : Foot f O s s') :
    s'.frames = s.frames := by
  obtain ⟨fs, hfs⟩ := h.top
  obtain ⟨fs', hfs'⟩ := h'.top
  have := hft.2.2.1
  rw [hfs, hfs'] at this ⊢
  simp only [List.tail_cons] at this
  rw [this]

/-- The arguments of a call of the fragment, read from left to right from init state
`i`. Each is a value of the kind of its parameter (a copy, or a move of a whole local
that no reference with a value can point to and that is not a target of an earlier
reference argument), a copy or a move of a whole reference local for a parameter of
the same target shape, or a move of a whole `Vec` local for a `Vec` parameter of the same
element shape. A reference to a heavy shape (stage O4) is an argument only when all its
targets have a value. The targets of the reference arguments so far are `prot`. -/
def ArgsTyped (tys : Tys) (bd cb : Body) :
    List LocalId → Cells → List Operand → List LocalId → Prop
  | _, _, [], [] => True
  | prot, i, o :: os, l :: ls =>
    ((∃ k, opKindM tys bd i o = some k ∧ kindOf tys cb l = some k) ∧
        (∀ y ∈ o.moved, y ∉ prot) ∧ ArgsTyped tys bd cb prot (i.run o.initOps) os ls) ∨
    (∃ (r : LocalId) (k : VTy),
        (o = .Copy ⟨r, #[]⟩ ∨ (o = .Move ⟨r, #[]⟩ ∧ keptL bd r = false ∧ upvarL bd r = false)) ∧
        i.has r = true ∧ r ∉ prot ∧ (erefL bd r = false ∧ irefL tys bd r = false) ∧
        refKindOf tys bd r = some k ∧
        refKindOf tys cb l = some k ∧
        ArgsTyped tys bd cb (prot ++ (targets tys bd).getD r []) (i.run o.initOps) os ls) ∨
    (∃ (x : LocalId) (e : VTy), o = .Move ⟨x, #[]⟩ ∧ i.has x = true ∧ x ∉ prot ∧
        vecOf tys bd x = some e ∧ vecOf tys cb l = some e ∧ e.flat ∧
        freeOf (targets tys bd) i x = true ∧ upvarL bd x = false ∧ ArgsTyped tys bd cb prot (i.run o.initOps) os ls) ∨
    (∃ x : LocalId, (o = .Copy ⟨x, #[]⟩ ∨
        (o = .Move ⟨x, #[]⟩ ∧ freeOf (targets tys bd) i x = true ∧ upvarL bd x = false)) ∧
        i.has x = true ∧ x ∉ prot ++ fnProt tys bd i x ∧ fnOf tys bd x = true ∧
        fnOf tys cb l = true ∧ (∀ y ∈ (fnSrcs tys bd).getD x [], y ∈ (fnSrcs tys cb).getD l []) ∧
        (∀ z ∈ (targets tys bd).getD x [], i.has z = true) ∧
        (∀ y : LocalId, keptL bd y = true → (vrefOf tys bd y).isSome = true → y < i.size →
          ∀ z ∈ (targets tys bd).getD y [], i.has z = true) ∧
        noVecSrcs tys ((fnSrcs tys bd).getD x []) = true ∧
        ArgsTyped tys bd cb (prot ++ fnProt tys bd i x) (i.run o.initOps) os ls) ∨
    (∃ (x : LocalId) (k : VTy), o = .Move ⟨x, #[]⟩ ∧ i.has x = true ∧ x ∉ prot ∧
        ownOf tys bd x = some k ∧ ownOf tys cb l = some k ∧
        freeOf (targets tys bd) i x = true ∧ upvarL bd x = false ∧
        ArgsTyped tys bd cb prot (i.run o.initOps) os ls) ∨
    (∃ (r : LocalId) (k : VTy), (o = .Copy ⟨r, #[]⟩ ∨
        (o = .Move ⟨r, #[]⟩ ∧ freeOf (targets tys bd) i r = true ∧ keptL bd r = false ∧
          upvarL bd r = false)) ∧
        i.has r = true ∧ r ∉ prot ∧ vrefOf tys bd r = some k ∧ vrefOf tys cb l = some k ∧
        (∀ x ∈ (targets tys bd).getD r [], i.has x = true) ∧
        ArgsTyped tys bd cb (prot ++ (targets tys bd).getD r []) (i.run o.initOps) os ls) ∨
    (∃ (x : LocalId) (j : Nat) (k : VTy), o = .Copy ⟨x, #[.Field j]⟩ ∧ isEnvL bd x = true ∧
        envKindB tys bd j = some k ∧ kindOf tys cb l = some k ∧
        ArgsTyped tys bd cb prot (i.run o.initOps) os ls) ∨
    -- A copy of a local that can hold an item reference (stage C2), for a parameter that
    -- can hold one. No later argument moves `r`.
    (∃ (r : LocalId) (k : VTy), o = .Copy ⟨r, #[]⟩ ∧ i.has r = true ∧ irefL tys bd r = true ∧
        refKindOf tys bd r = some k ∧ refKindOf tys cb l = some k ∧ irefL tys cb l = true ∧
        ArgsTyped tys bd cb (prot ++ [r]) (i.run o.initOps) os ls)
  | _, _, _, _ => False

/-- A moved argument of a typed call is no slice reference local (stage C2). -/
theorem ArgsTyped.noSref1 {tys : Tys} {bd cb : Body} {prot : List LocalId} {i : Cells}
    {t : LocalId} {px : Array Proj} {ls : List LocalId}
    (h : ArgsTyped tys bd cb prot i [.Move ⟨t, px⟩] ls) : srefOf tys bd t = none := by
  cases ls with
  | nil => simp [ArgsTyped] at h
  | cons l ls =>
    simp only [ArgsTyped] at h
    rcases h with ⟨⟨k, hk, -⟩, -⟩ | ⟨r, k, ho, -, -, -, hk, -⟩ | ⟨x, e, ho, -, -, he, -⟩ |
        ⟨x, ho, -, -, hf, -⟩ | ⟨x, k, ho, -, -, hk, -⟩ | ⟨r, k, ho, -, -, hk, -⟩ | ⟨x, j, k, ho, -⟩ |
        ⟨r, k, ho, -⟩
    · simp only [opKindM] at hk
      split at hk
      · exact srefOf_of_kind hk
      · cases hk
    · rcases ho with ho | ⟨ho, -⟩ <;> cases ho; exact srefOf_of_ref hk
    · cases ho; exact srefOf_of_vec he
    · rcases ho with ho | ⟨ho, -⟩ <;> cases ho; exact srefOf_of_fn hf
    · cases ho; exact srefOf_of_own hk
    · rcases ho with ho | ⟨ho, -⟩ <;> cases ho; exact srefOf_of_vref hk
    · cases ho
    · cases ho

/-- A moved operand with a value shape is no slice reference local (stage C2). -/
theorem opsKindM_noSref1 {tys : Tys} {bd : Body} {i : Cells} {t : LocalId}
    {px : Array Proj} {ks : List VTy}
    (h : opsKindM tys bd i [.Move ⟨t, px⟩] = some ks) : srefOf tys bd t = none := by
  simp only [opsKindM] at h
  split at h
  · rename_i k _ hk _
    simp only [opKindM] at hk
    split at hk
    · exact srefOf_of_kind hk
    · cases hk
  · cases h

/-- A value argument: the value has the kind, and the cells of the locals in `prot`
keep their values. -/
theorem valArg_safe {tys : Tys} {bd : Body} {s : State} {f : Frame} {c i : Cells}
    (hinv : FrameInv tys bd s f c i) (prot : List LocalId) (o : Operand) (k : VTy)
    (hk : opKindM tys bd i o = some k) (hm : ∀ y ∈ o.moved, y ∉ prot) (hkf : k.flat) :
    Safe (readOperand o) s fun v s' =>
      (ValOk k v ∧ FrameInv tys bd s' f c (i.run o.initOps) ∧ Foot f O s s') ∧
        Pres f prot s s' ∧ MoveOut s v s' := by
  refine safe_and _ s _ _ (opKindM_step hinv o k hk) ?_
  cases o with
  | Move p =>
    obtain ⟨y, proj⟩ := p
    simp only [opKindM] at hk
    split at hk
    · rename_i hc
      simp only [Bool.and_eq_true] at hc
      obtain ⟨⟨⟨⟨hp, hi⟩, -⟩, -⟩, -⟩ := hc
      have hp' : proj = #[] := by simpa using hp
      subst hp'
      have hn : refKindOf tys bd y = none := refKindOf_of_kind hk
      obtain ⟨a, v, k', ha, hv, hk', hvk⟩ := hinv.init y hi hn (vecOf_of_kind hk) (vrefOf_of_kind hk) (ownOf_of_kind hk) (fnOf_of_kind hk) (kontOf_of_kind hk) (scpOf_of_kind hk) (tskOf_of_kind hk) (itrOf_of_kind hk) (srefOf_of_kind hk)
      unfold Safe
      rw [run_readOperand_move s f y a v hinv.top (plain_of_inv hinv ha) hv]
      exact ⟨pres_store _ ha (hm y (by simp [Operand.moved])) (lt_of_getElem? hv),
        Or.inr ⟨a, isCell_top hinv.top ha, lt_of_getElem? hv, hv, hinv.notTask ha hv (tskOf_of_kind hk), rfl,
          tagsFlat_data hv (flat_of_valOk hvk (kindOf_depth hk'))⟩⟩
    · cases hk
  | Copy p =>
    exact safe_mono _ s _ _ (opKind_safe hinv (.Copy p) k hk) (fun _ _ h => h.1 ▸
      ⟨pres_refl _ _ _, Or.inl ⟨rfl, flat_tree _ (flat_of_valOk h.2 hkf), linIdOf_flat hkf h.2⟩⟩)
  | Const x =>
    exact safe_mono _ s _ _ (opKind_safe hinv (.Const x) k hk) (fun _ _ h => h.1 ▸
      ⟨pres_refl _ _ _, Or.inl ⟨rfl, flat_tree _ (flat_of_valOk h.2 hkf), linIdOf_flat hkf h.2⟩⟩)

/-- The flat fields of the environment of frame `f` for the arguments of a call (M7
part 7): each environment local has a view of the size of the environment, and the
cell of a field of a flat kind holds a value of the kind, is not a cell of `f` and is
not in `O`. -/
def EnvArgVals (tys : Tys) (bd : Body) (s : State) (f : Frame) (O : Addr → Prop) : Prop :=
  ∀ l, isEnvL bd l = true → ∃ caps, f.views.lookup l = some caps ∧ caps.size = envSizeB tys bd ∧
    ∀ (j : Nat) (hj : j < caps.size) (k : VTy), envKindB tys bd j = some k →
      (∃ v, s.heap[caps[j]]? = some (some v) ∧ ValOk k v) ∧
      (∀ y : LocalId, y ∉ f.lent → f.cells[y]? ≠ some (some caps[j])) ∧ ¬ O caps[j]

/-- The kind of a flat field of an environment is flat. -/
theorem envKindB_flat {tys : Tys} {bd : Body} {j : Nat} {k : VTy}
    (h : envKindB tys bd j = some k) : k.flat := by
  unfold envKindB envKind at h
  split at h
  · split at h
    · split at h
      · split at h
        · rename_i hf; cases h; exact hf
        · cases h
      · cases h
    · cases h
  · cases h

/-- With no environment local, `EnvArgVals` holds. -/
theorem envArgVals_of_none {tys : Tys} {bd : Body} {s : State} {f : Frame} {O : Addr → Prop}
    (h : ∀ l, isEnvL bd l = false) : EnvArgVals tys bd s f O := fun l hl => by
  rw [h l] at hl; cases hl

/-- A step with a foot of `f` and `O` keeps `EnvArgVals`: the step keeps the shape of
each cell that is not a cell of `f` and not in `O`. -/
theorem EnvArgVals.keep {tys : Tys} {bd : Body} {s s' : State} {f : Frame}
    (h : EnvArgVals tys bd s f O) (hft : Foot f O s s') : EnvArgVals tys bd s' f O := by
  intro l hl
  obtain ⟨caps, hc, hsz, hj⟩ := h l hl
  refine ⟨caps, hc, hsz, fun j hjl k hk => ?_⟩
  obtain ⟨⟨w, hw, hwk⟩, hnc, hnO⟩ := hj j hjl k hk
  exact ⟨keeps_valOk (hft.2.1 caps[j] (lt_of_getElem? hw) hnc hnO).1 hw hwk, hnc, hnO⟩

/-- A flat field of the environment as an argument (M7 part 7): the copy reads the value
of the view cell and keeps the state. -/
theorem envArg_safe {tys : Tys} {bd : Body} {s : State} {f : Frame} {c i : Cells}
    (hinv : FrameInv tys bd s f c i) (hE : EnvArgVals tys bd s f O) (x : LocalId) (j : Nat)
    (k : VTy) (hx : isEnvL bd x = true) (hk : envKindB tys bd j = some k) (hkf : k.flat) :
    Safe (readOperand (.Copy ⟨x, #[.Field j]⟩)) s fun v s' => s' = s ∧ ValOk k v ∧
      MoveOut s v s' := by
  obtain ⟨caps, hc, hsz, hj⟩ := hE x hx
  have hjl : j < caps.size := hsz ▸ envKindB_lt hk
  obtain ⟨⟨w, hw, hwk⟩, -, -⟩ := hj j hjl k hk
  unfold Safe
  rw [run_readOperand_view s f x caps j hinv.top hinv.noEnv.1 hc hjl w hw]
  exact ⟨rfl, hwk, .inl ⟨rfl, flat_tree _ (flat_of_valOk hwk hkf), linIdOf_flat hkf hwk⟩⟩

/-- A reference argument: a copy or a move of a whole reference local `r`. The value
is a reference to a cell `b` that is a cell of a target of `r` in `f` (each local of
`f` with cell `b` is a target of `r`) or not a cell of `f`, with a value of the target
shape. -/
theorem refArg_safe {tys : Tys} {bd : Body} {s : State} {f : Frame} {c i : Cells}
    (hinv : FrameInv tys bd s f c i) (prot : List LocalId) (o : Operand) (r : LocalId)
    (k : VTy) (ho : o = .Copy ⟨r, #[]⟩ ∨ (o = .Move ⟨r, #[]⟩ ∧ keptL bd r = false ∧ upvarL bd r = false))
    (hr : i.has r = true)
    (hrp : r ∉ prot) (hre : erefL bd r = false ∧ irefL tys bd r = false)
    (hk : refKindOf tys bd r = some k) :
    Safe (readOperand o) s fun v s' =>
      (FrameInv tys bd s' f c (i.run o.initOps) ∧ Foot f O s s' ∧ Pres f prot s s' ∧
        MoveOut s v s') ∧
      ∃ (b : Addr) (ps : List Nat) (w : Val), v = .ref ⟨b, ps⟩ ∧ s'.heap[b]? = some (some w) ∧
        PartOk k ps w ∧
        (∃ g ∈ s'.frames, ∃ x : LocalId, g.cellOf x = some b) ∧
        ∀ y : LocalId, f.cells[y]? = some (some b) → y ∈ (targets tys bd).getD r [] := by
  have hrs : (refKindOf tys bd r).isSome = true := by rw [hk]; rfl
  have hkr : kindOf tys bd r = none := kindOf_of_ref hk
  obtain ⟨fs, hfs⟩ := hinv.top
  -- The facts of the reference in `s`.
  have key : ∀ (a : Addr) (v : Val), f.cells[r]? = some (some a) → s.heap[a]? = some (some v) →
      RefAt tys bd s f r v → ∃ (b : Addr) (ps : List Nat) (w : Val), v = .ref ⟨b, ps⟩ ∧
        s.heap[b]? = some (some w) ∧ PartOk k ps w ∧
        (∃ g ∈ s.frames, ∃ x : LocalId, g.cellOf x = some b) ∧
        (∀ y : LocalId, f.cells[y]? = some (some b) → y ∈ (targets tys bd).getD r []) ∧
        b ≠ a := by
    intro a v ha hv hra
    obtain ⟨k', b, ps, w, k0, hk', hvb, hw, hwk0, hpk, hu, hx⟩ := hra.cell hre.1 hre.2
    rw [hk] at hk'; cases hk'
    have hwk : PartOk k ps w := ⟨k0, hwk0, hpk, hu⟩
    rcases hx with ⟨x, hxt, hxb, hxk⟩ | ⟨hnot, g, hg, x, hgx⟩
    · refine ⟨b, ps, w, hvb, hw, hwk, ⟨.code f, by rw [hfs]; exact List.mem_cons_self .., x,
        (cellOf_code f x b).mpr hxb⟩, ?_, ?_⟩
      · intro y hy
        have := hinv.distinct y x b hy hxb
        rw [this]; exact hxt
      · intro e; subst e
        have := hinv.distinct r x b ha hxb
        subst this
        rw [hkr] at hxk; cases hxk
    · refine ⟨b, ps, w, hvb, hw, hwk, ⟨g, List.mem_of_mem_tail hg, x, hgx⟩, ?_, ?_⟩
      · intro y hy; exact absurd hy (hnot y)
      · intro e; subst e; exact hnot r ha
  rcases ho with rfl | ⟨rfl, hkl, hur⟩
  · obtain ⟨a, v, ha, hv, hra⟩ := hinv.refs r hr hrs
    unfold Safe
    rw [run_readOperand_copy s f r a v hinv.top (plain_of_inv hinv ha) hv]
    have hi : i.run (Operand.initOps (.Copy ⟨r, #[]⟩)) = i := by
      simp only [Operand.initOps]
      exact run_usesOnly i _ (usesOnly_readOps _)
    rw [hi]
    obtain ⟨b, ps, w, hvb, hw, hwk, hg, hown, -⟩ := key a v ha hv hra
    exact ⟨⟨hinv, foot_refl f s, pres_refl _ _ _, Or.inl ⟨rfl, by
      rw [hvb]; exact flat_tree _ (flat_ref _), by rw [hvb]; rfl⟩⟩, b, ps, w, hvb, hw, hwk, hg, hown⟩
  · obtain ⟨a, v, ha, hv, hra, hinv', hft⟩ := move_ref_inv hinv r hr hrs hkl hur
    unfold Safe
    rw [run_readOperand_move s f r a v hinv.top (plain_of_inv hinv ha) hv]
    have hi : i.run (Operand.initOps (.Move ⟨r, #[]⟩)) = i.run [.kill r] := by
      simp only [Operand.initOps, Cells.run, List.foldl_append]
      exact congrArg (fun u => Cells.run u [.kill r]) (run_usesOnly i _ (usesOnly_readOps _))
    rw [hi]
    have hasz : a < s.heap.size := lt_of_getElem? hv
    obtain ⟨b, ps, w, hvb, hw, hwk, hg, hown, hba⟩ := key a v ha hv hra
    refine ⟨⟨hinv', hft, pres_store _ ha hrp hasz,
      Or.inr ⟨a, isCell_top hinv.top ha, hasz, hv, hinv.notTask ha hv (tskOf_of_ref hk), rfl,
        tagsFlat_data hv (by rw [hvb]; exact flat_ref _)⟩⟩, b, ps, w, hvb, ?_, hwk, hg, hown⟩
    rw [heap_storeCell s a b .moved hasz]
    simp only [show ¬ a = b from fun e => hba e.symm, ↓reduceIte]
    exact hw

/-- A `Vec` argument: a move of a whole `Vec` local `x`. The value is a `Vec`, and the
cell of `x` holds `.moved` after it. -/
theorem vecArg_safe {tys : Tys} {bd : Body} {s : State} {f : Frame} {c i : Cells}
    (hinv : FrameInv tys bd s f c i) (prot : List LocalId) (x : LocalId) (e : VTy)
    (hx : i.has x = true) (hxp : x ∉ prot) (he : vecOf tys bd x = some e) (hef : e.flat)
    (hfree : freeOf (targets tys bd) i x = true) (hu : upvarL bd x = false) :
    Safe (readOperand (.Move ⟨x, #[]⟩)) s fun v s' =>
      (FrameInv tys bd s' f c (i.run (Operand.Move ⟨x, #[]⟩).initOps) ∧ Foot f O s s' ∧
        Pres f prot s s' ∧ MoveOut s v s') ∧ ∃ b, v = .vec b (some e) := by
  obtain ⟨a, b, ha, hb, hinv', hft⟩ := move_vec_inv (O := O) hinv x hx (by rw [he]; rfl) hfree hu
  rw [he] at hb
  unfold Safe
  rw [run_readOperand_move s f x a _ hinv.top (plain_of_inv hinv ha) hb]
  have hi : i.run (Operand.initOps (.Move ⟨x, #[]⟩)) = i.run [.kill x] := by
    simp only [Operand.initOps, Cells.run, List.foldl_append]
    exact congrArg (fun u => Cells.run u [.kill x]) (run_usesOnly i _ (usesOnly_readOps _))
  rw [hi]
  have hasz : a < s.heap.size := lt_of_getElem? hb
  exact ⟨⟨hinv', hft, pres_store _ ha hxp hasz, Or.inr ⟨a, isCell_top hinv.top ha, hasz, hb, hinv.notTask ha hb (tskOf_of_vec he), rfl,
    hinv.own.tagsFlat_vec (isCell_top hinv.top ha) hb hef⟩⟩,
    b, rfl⟩

/-- A linear argument (M8): a move of a whole linear local `x`. The value has the
shape of `x`, and the cell of `x` holds `.moved` after it. -/
theorem linArg_safe {tys : Tys} {bd : Body} {s : State} {f : Frame} {c i : Cells}
    (hinv : FrameInv tys bd s f c i) (prot : List LocalId) (x : LocalId) (k : VTy)
    (hx : i.has x = true) (hxp : x ∉ prot) (hk : ownOf tys bd x = some k)
    (hfree : freeOf (targets tys bd) i x = true) (hu : upvarL bd x = false) :
    Safe (readOperand (.Move ⟨x, #[]⟩)) s fun v s' =>
      (FrameInv tys bd s' f c (i.run (Operand.Move ⟨x, #[]⟩).initOps) ∧ Foot f O s s' ∧
        Pres f prot s s' ∧ MoveOut s v s') ∧ ValOk k v ∧ LinLive s' v := by
  obtain ⟨a, v, ha, hb, hvk, hlv, hinv', hft⟩ := move_own_inv (O := O) hinv x hx hk hfree hu
  unfold Safe
  rw [run_readOperand_move s f x a _ hinv.top (plain_of_inv hinv ha) hb]
  have hi : i.run (Operand.initOps (.Move ⟨x, #[]⟩)) = i.run [.kill x] := by
    simp only [Operand.initOps, Cells.run, List.foldl_append]
    exact congrArg (fun u => Cells.run u [.kill x]) (run_usesOnly i _ (usesOnly_readOps _))
  rw [hi]
  have hasz : a < s.heap.size := lt_of_getElem? hb
  exact ⟨⟨hinv', hft, pres_store _ ha hxp hasz, Or.inr ⟨a, isCell_top hinv.top ha, hasz, hb, hinv.notTask ha hb (tskOf_of_own hk), rfl,
    hinv.own.tagsFlat (isCell_top hinv.top ha) hb hvk (ownOf_spec hk).2.2.2⟩⟩,
    hvk, linLive_of_eq rfl hlv⟩

/-- An argument that is a reference to a heavy shape (stage O4): a copy or a move of a whole
receiver local `r` whose targets have a value. The value is a reference to a part of the
target shape in a cell `b`, which is a cell of a target of `r` in `f`, or not a cell of
`f`. -/
theorem vrefArg_safe {tys : Tys} {bd : Body} {s : State} {f : Frame} {c i : Cells}
    (hinv : FrameInv tys bd s f c i) (prot : List LocalId) (o : Operand) (r : LocalId)
    (k : VTy) (ho : o = .Copy ⟨r, #[]⟩ ∨ (o = .Move ⟨r, #[]⟩ ∧
      freeOf (targets tys bd) i r = true ∧ keptL bd r = false ∧ upvarL bd r = false))
    (hr : i.has r = true) (hrp : r ∉ prot) (hk : vrefOf tys bd r = some k)
    (ht : ∀ x ∈ (targets tys bd).getD r [], i.has x = true) :
    Safe (readOperand o) s fun v s' =>
      (FrameInv tys bd s' f c (i.run o.initOps) ∧ Foot f O s s' ∧ Pres f prot s s' ∧
        MoveOut s v s') ∧
      ∃ (b : Addr) (ps : List Nat), v = .ref ⟨b, ps⟩ ∧ VecIn s' b ps k ∧
        (∃ g ∈ s'.frames, ∃ x : LocalId, g.cellOf x = some b) ∧
        ∀ y : LocalId, f.cells[y]? = some (some b) → y ∈ (targets tys bd).getD r [] := by
  obtain ⟨a, v, ha, hv, hra⟩ := hinv.vrefs r hr (by rw [hk]; rfl)
  obtain ⟨fs, hfs⟩ := hinv.top
  have hasz : a < s.heap.size := lt_of_getElem? hv
  have key : ∃ (b : Addr) (ps : List Nat), v = .ref ⟨b, ps⟩ ∧ VecIn s b ps k ∧
      (∃ g ∈ s.frames, ∃ x : LocalId, g.cellOf x = some b) ∧
      (∀ y : LocalId, f.cells[y]? = some (some b) → y ∈ (targets tys bd).getD r []) ∧ b ≠ a := by
    rcases hra with ⟨k', x, b, ps, hk', hxt, hxe, rfl, hxc⟩ |
      ⟨k', b, ps, hk', rfl, hin, hnf, g, hg, y, hy⟩ <;> rw [hk] at hk' <;> cases hk'
    · obtain ⟨hxa, hin⟩ := vecIn_target hinv hxe (vrefOf_heavy hk) (ht x hxt) hxc
      refine ⟨b, ps, rfl, hin, ⟨.code f, by rw [hfs]; exact List.mem_cons_self .., x,
        (cellOf_code f x b).mpr hxa⟩, fun y hy => by rw [hinv.distinct y x b hy hxa]; exact hxt, ?_⟩
      intro e; subst e
      have := hinv.distinct r x b ha hxa
      subst this
      rcases hxe with ⟨-, e, he, -⟩ | ⟨k0, hk0, -⟩
      · rw [vecOf_of_vref hk] at he; cases he
      · rw [ownOf_of_vref hk] at hk0; cases hk0
    · exact ⟨b, ps, rfl, hin, ⟨g, List.mem_of_mem_tail hg, y, hy⟩, fun y' hy' => absurd hy' (hnf y'),
        fun e => hnf r (e ▸ ha)⟩
  obtain ⟨b, ps, rfl, hin, hg, hown, hba⟩ := key
  rcases ho with rfl | ⟨rfl, hfree, hkl, hur⟩
  · unfold Safe
    rw [run_readOperand_copy s f r a _ hinv.top (plain_of_inv hinv ha) hv]
    have hi : i.run (Operand.initOps (.Copy ⟨r, #[]⟩)) = i := by
      simp only [Operand.initOps]
      exact run_usesOnly i _ (usesOnly_readOps _)
    rw [hi]
    exact ⟨⟨hinv, foot_refl f s, pres_refl _ _ _, Or.inl ⟨rfl, flat_tree _ (flat_ref _), rfl⟩⟩,
      b, ps, rfl, hin, hg, hown⟩
  · obtain ⟨hinv', hft⟩ := kill_inv (O := O) hinv r hr a ha hfree (.inr hkl) hur
    unfold Safe
    rw [run_readOperand_move s f r a _ hinv.top (plain_of_inv hinv ha) hv]
    have hi : i.run (Operand.initOps (.Move ⟨r, #[]⟩)) = i.run [.kill r] := by
      simp only [Operand.initOps, Cells.run, List.foldl_append]
      exact congrArg (fun u => Cells.run u [.kill r]) (run_usesOnly i _ (usesOnly_readOps _))
    rw [hi]
    refine ⟨⟨hinv', hft, pres_store _ ha hrp hasz, Or.inr ⟨a, isCell_top hinv.top ha, hasz, hv,
      hinv.notTask ha hv (tskOf_of_vref hk), rfl, tagsFlat_data hv (flat_ref _)⟩⟩, b, ps, rfl, hin.of_eq ?_, hg, hown⟩
    rw [heap_storeCell s a b .moved hasz]
    simp only [show ¬ a = b from fun e => hba e.symm, ↓reduceIte]

/-- The capture cells of a closure value of a function local `x` with a value pass
`ArgCapH` (M7 part 4). -/
theorem fnCaps {tys : Tys} {bd : Body} {s : State} {f : Frame} {c i : Cells}
    (hinv : FrameInv tys bd s f c i) (prot : List LocalId) (x : LocalId) (v : Val)
    (hko : KeptOk tys bd f i (CapOk tys bd s f i x) v)
    (htx : ∀ z ∈ (targets tys bd).getD x [], i.has z = true)
    (hkv : ∀ y : LocalId, keptL bd y = true → (vrefOf tys bd y).isSome = true → y < i.size →
      ∀ z ∈ (targets tys bd).getD y [], i.has z = true)
    (hfv : FnVal ((fnSrcs tys bd).getD x []) v)
    (hnv : noVecSrcs tys ((fnSrcs tys bd).getD x []) = true) :
    ∀ cl cs os e, v = .closure cl cs os e → cs.length = envSize tys cl ∧
      ∀ (j : Nat) (hj : j < cs.length), ArgCapH tys f (prot ++ fnProt tys bd i x) s cl j cs[j] := by
  intro cl cs os e hve
  subst hve
  have hnvc : vecEnv tys cl = false := noVecSrcs_clo hnv (fnVal_clo hfv ⟨cs, os, e, rfl⟩)
  obtain ⟨hl, hj, -⟩ := hko
  obtain ⟨fs, hfs⟩ := hinv.top
  have hfm : SFrame.code f ∈ s.frames := by rw [hfs]; exact List.mem_cons_self ..
  have htl : ∀ g ∈ s.frames.tail, g ∈ s.frames := fun g hg => List.mem_of_mem_tail hg
  -- A cell of a local `x'` that is protected.
  have hheld : ∀ (x' : LocalId) (b : Addr), f.cells[x']? = some (some b) →
      x' ∈ prot ++ fnProt tys bd i x → Held f (prot ++ fnProt tys bd i x) b :=
    fun x' b hx hm y hy => by rw [hinv.distinct y x' b hy hx]; exact hm
  have hnoh : ∀ b, (∀ y : LocalId, f.cells[y]? ≠ some (some b)) →
      Held f (prot ++ fnProt tys bd i x) b := fun b hnf y hy => absurd hy (hnf y)
  refine ⟨hl, fun j hjl => ?_⟩
  rcases hj j hjl with ⟨y, ef, hcy, hya, hyi, hyf, hef, hnc⟩ | hK |
    ⟨hcf, k, r, v0, hfk, hrk, hsub, -, hv0, hra⟩ | ⟨ev, hev⟩
  rotate_right
  · rw [vecEnv_of hev (hl ▸ hjl)] at hnvc; cases hnvc
  · have hky := keptL_of_capL hcy
    have hyl := lt_of_has hyi
    refine ⟨.inl ⟨⟨_, hfm, y, (cellOf_code f y _).mpr hya⟩, hnc⟩,
      hheld y _ hya (List.mem_append_right _ (mem_fnProt_kept hky hyl)), ef, hef,
      by cases ef <;> first | rfl | exact hyf.elim, by cases ef <;> first | rfl | exact hyf.elim, ?_⟩
    cases ef with
    | val k =>
      have hyk : kindOf tys bd y = some k := hyf
      obtain ⟨a', v', k', ha', hv', hk', hvk⟩ := hinv.init y hyi (refKindOf_of_kind hyk)
        (vecOf_of_kind hyk) (vrefOf_of_kind hyk) (ownOf_of_kind hyk) (fnOf_of_kind hyk) (kontOf_of_kind hyk) (scpOf_of_kind hyk) (tskOf_of_kind hyk) (itrOf_of_kind hyk) (srefOf_of_kind hyk)
      rw [hya] at ha'; cases ha'
      rw [hyk] at hk'; cases hk'
      exact ⟨⟨v', hv', hvk⟩, fun _ _ hr => by cases hr⟩
    | ref k =>
      have hyk : refKindOf tys bd y = some k := hyf
      obtain ⟨a', v', ha', hv', hra⟩ := hinv.refs y hyi (by simp [hyk])
      rw [hya] at ha'; cases ha'
      obtain ⟨k', b, ps, w, k0, hk', hvb, hw, hwk, hpk, hu, hx⟩ := hra.cell (erefL_kept hky) (irefL_kept hky)
      rw [hyk] at hk'; cases hk'
      subst hvb
      refine ⟨⟨b, ps, w, hv', hw, k0, hwk, hpk, hu⟩, fun b2 ps2 _ hb2 => ?_⟩
      rw [hv'] at hb2; cases hb2
      rcases hx with ⟨x', hxt, hxb, -⟩ | ⟨hnf, g, hg, x', hgx⟩
      · exact ⟨⟨_, hfm, x', (cellOf_code f x' _).mpr hxb⟩,
          hheld x' _ hxb (List.mem_append_right _ (mem_fnProt_ktgt hky hyl hxt))⟩
      · exact ⟨⟨g, htl g hg, x', hgx⟩, hnoh _ hnf⟩
    | vref k =>
      have hyk : vrefOf tys bd y = some k := hyf
      obtain ⟨a', v', ha', hv', hra⟩ := hinv.vrefs y hyi (by simp [hyk])
      rw [hya] at ha'; cases ha'
      rcases hra with ⟨k', x', b, ps, hk', hxt, hxe, rfl, hxc⟩ |
        ⟨k', b, ps, hk', rfl, hbu, hnf, g, hg, y', hgy⟩ <;> rw [hyk] at hk' <;> cases hk'
      · have hxi := hkv y hky (by simp [hyk]) hyl x' hxt
        obtain ⟨hxa, hau⟩ := vecIn_target hinv hxe (vrefOf_heavy hyk) hxi hxc
        refine ⟨⟨b, ps, hv', hau⟩, fun b2 ps2 _ hb2 => ?_⟩
        rw [hv'] at hb2; cases hb2
        exact ⟨⟨_, hfm, x', (cellOf_code f x' _).mpr hxa⟩,
          hheld x' _ hxa (List.mem_append_right _ (mem_fnProt_ktgt hky hyl hxt))⟩
      · refine ⟨⟨b, ps, hv', hbu⟩, fun b2 ps2 _ hb2 => ?_⟩
        rw [hv'] at hb2; cases hb2
        exact ⟨⟨g, htl g hg, y', hgy⟩, hnoh _ hnf⟩
    | vec k => exact hyf.elim
    | sref k => exact hyf.elim
  · obtain ⟨hnf, hwc, e, he, hnv, hns, hfvl, hrf⟩ := hK
    refine ⟨hwc.imp (fun ⟨⟨g, hg, y, hy⟩, hnc⟩ => ⟨⟨g, htl g hg, y, hy⟩, hnc⟩) id, hnoh _ hnf, e, he,
      hnv, hns, hfvl,
      fun b ps hi hb => ?_⟩
    obtain ⟨hnb, g, hg, y, hy⟩ := hrf b ps hi hb
    exact ⟨⟨g, htl g hg, y, hy⟩, hnoh _ hnb⟩
  · have hnf : ∀ y : LocalId, f.cells[y]? ≠ some (some cs[j]) := fun y hy => by
      rw [hinv.own.capC _ (isCell_top hinv.top hy)] at hcf; cases hcf
    refine ⟨.inr hcf, hnoh _ hnf, .vref k, hfk, rfl, rfl, ?_⟩
    rcases hra with ⟨k', x', b, ps, hk', hxt, hxe, rfl, hxc⟩ |
      ⟨k', b, ps, hk', rfl, hbu, hnb, g, hg, y', hgy⟩ <;> rw [hrk] at hk' <;> cases hk'
    · have hxt' := hsub x' hxt
      obtain ⟨hxa, hau⟩ := vecIn_target hinv hxe (vrefOf_heavy hrk) (htx x' hxt') hxc
      refine ⟨⟨b, ps, hv0, hau⟩, fun b2 ps2 _ hb2 => ?_⟩
      rw [hv0] at hb2; cases hb2
      exact ⟨⟨_, hfm, x', (cellOf_code f x' _).mpr hxa⟩,
        hheld x' _ hxa (List.mem_append_right _ (mem_fnProt_tgt hxt'))⟩
    · refine ⟨⟨b, ps, hv0, hbu⟩, fun b2 ps2 _ hb2 => ?_⟩
      rw [hv0] at hb2; cases hb2
      exact ⟨⟨g, htl g hg, y', hgy⟩, hnoh _ hnb⟩

/-- A function argument (M7 part 4): a copy or a move of a whole function local `x`
whose sources are in `S`. The cells that its capture cells read are protected. -/
theorem fnArg_safe {tys : Tys} {bd : Body} {s : State} {f : Frame} {c i : Cells}
    (hinv : FrameInv tys bd s f c i) (prot : List LocalId) (o : Operand) (x : LocalId)
    (ho : o = .Copy ⟨x, #[]⟩ ∨ (o = .Move ⟨x, #[]⟩ ∧ freeOf (targets tys bd) i x = true ∧
      upvarL bd x = false))
    (hi : i.has x = true) (hxp : x ∉ prot ++ fnProt tys bd i x) (hfx : fnOf tys bd x = true)
    (S : List FnSrc) (hsub : ∀ y ∈ (fnSrcs tys bd).getD x [], y ∈ S)
    (htx : ∀ z ∈ (targets tys bd).getD x [], i.has z = true)
    (hkv : ∀ y : LocalId, keptL bd y = true → (vrefOf tys bd y).isSome = true → y < i.size →
      ∀ z ∈ (targets tys bd).getD y [], i.has z = true)
    (hnv : noVecSrcs tys ((fnSrcs tys bd).getD x []) = true) :
    Safe (readOperand o) s fun v s' =>
      (FrameInv tys bd s' f c (i.run o.initOps) ∧ Foot f O s s' ∧
        Pres f (prot ++ fnProt tys bd i x) s s' ∧ MoveOut s v s') ∧ FnVal S v ∧
        ∀ cl cs os e, v = .closure cl cs os e → os = [] ∧ cs.length = envSize tys cl ∧
          (∀ (j : Nat) (hj : j < cs.length), ArgCapH tys f (prot ++ fnProt tys bd i x) s' cl j cs[j]) ∧
          e = f.henv := by
  obtain ⟨a, v, ha, hv, hfv, hko⟩ := hinv.fns x hi hfx
  have hcs := fnCaps hinv prot x v hko htx hkv hfv hnv
  have hos : ∀ cl cs os e, v = .closure cl cs os e → os = [] := fun cl cs os e hve => by
    rcases hfv.own_nil hko hnv with ⟨fn, hfn'⟩ | ⟨c'', cs', e', hce⟩
    · rw [hfn'] at hve; cases hve
    · rw [hce] at hve; cases hve; rfl
  have hasz : a < s.heap.size := lt_of_getElem? hv
  rcases ho with rfl | ⟨rfl, hfree, hux⟩
  · unfold Safe
    rw [run_readOperand_copy s f x a v hinv.top (plain_of_inv hinv ha) hv]
    have hops : i.run (Operand.Copy ⟨x, #[]⟩).initOps = i :=
      run_usesOnly i _ (by
        intro op hop
        simp [Operand.initOps, Place.readOps] at hop
        exact ⟨x, hop⟩)
    rw [hops]
    exact ⟨⟨hinv, foot_refl f s, pres_refl _ _ _, Or.inl ⟨rfl, flat_tree _ (hfv.flat hko hnv), hfv.linId⟩⟩,
      hfv.mono hsub, fun cl cs os e hve => ⟨hos cl cs os e hve, (hcs cl cs os e hve).1,
        (hcs cl cs os e hve).2, hko.henv hve⟩⟩
  · obtain ⟨hinv', hfoot⟩ := kill_inv (O := O) hinv x hi a ha hfree (.inl (notFits_of_fn hfx)) hux
    unfold Safe
    rw [run_readOperand_move s f x a v hinv.top (plain_of_inv hinv ha) hv]
    have hops : i.run (Operand.Move ⟨x, #[]⟩).initOps = i.run [.kill x] := by
      simp only [Operand.initOps, Cells.run, List.foldl_append]
      exact congrArg (fun u => Cells.run u [.kill x]) (run_usesOnly i _ (usesOnly_readOps _))
    rw [hops]
    have hp := pres_store (prot := prot ++ fnProt tys bd i x) .moved ha hxp hasz
    refine ⟨⟨hinv', hfoot, hp, Or.inr ⟨a, isCell_top hinv.top ha, hasz, hv, hinv.notTask ha hv (tskOf_of_fn hfx), rfl,
      tagsFlat_data hv (hfv.flat hko hnv)⟩⟩,
      hfv.mono hsub, fun cl cs os e hve => ?_⟩
    obtain ⟨hl, hj⟩ := hcs cl cs os e hve
    exact ⟨hos cl cs os e hve, hl, fun j hj' => (hj j hj').pres hp rfl rfl, hko.henv hve⟩

/-- A read of an operand keeps the capture flags. -/
theorem capture_moveOut {s s' : State} {v : Val} (h : MoveOut s v s') : s'.capture = s.capture := by
  rcases h with ⟨rfl, -⟩ | ⟨c, -, -, -, -, rfl, -⟩
  · rfl
  · rfl

/-- A copy of a whole reference local with a value: the value of its cell, and no change. -/
theorem irefArg_safe {tys : Tys} {bd : Body} {s : State} {f : Frame} {c i : Cells}
    (hinv : FrameInv tys bd s f c i) (r : LocalId) (hr : i.has r = true)
    (hrs : (refKindOf tys bd r).isSome = true) :
    Safe (readOperand (.Copy ⟨r, #[]⟩)) s fun v s' =>
      s' = s ∧ ∃ a, f.cells[r]? = some (some a) ∧ s.heap[a]? = some (some v) ∧ MoveOut s v s' := by
  obtain ⟨a, v, ha, hv, hra⟩ := hinv.refs r hr hrs
  have hvr : ∃ q, v = .ref q := by
    rcases hra with ⟨-, b, ps, -, -, -, hvb, -⟩ | ⟨-, -, buf, j, -, -, -, -, hvb, -⟩
    · exact ⟨_, hvb⟩
    · exact ⟨_, hvb⟩
  obtain ⟨q, rfl⟩ := hvr
  unfold Safe
  rw [run_readOperand_copy s f r a _ hinv.top (plain_of_inv hinv ha) hv]
  exact ⟨rfl, a, ha, hv, Or.inl ⟨rfl, flat_tree _ (flat_ref _), rfl⟩⟩

/-- One operand keeps a local that it does not move. -/
theorem has_initOps1 {o : Operand} {i : Cells} {y : LocalId} (hm : y ∉ o.moved)
    (h : i.has y = true) : (i.run o.initOps).has y = true := by
  cases o with
  | Copy p => rw [Operand.initOps, run_usesOnly _ _ (usesOnly_readOps p)]; exact h
  | Move p =>
    rw [Operand.initOps, show ∀ (u : Cells) (x y : List CellOp), u.run (x ++ y) = (u.run x).run y from
      fun u x y => by simp only [Cells.run, List.foldl_append], run_usesOnly _ _ (usesOnly_readOps p)]
    have hne : p.local ≠ y := fun e => hm (by simp [Operand.moved, e])
    simp only [Cells.run, List.foldl]
    rw [Cells.has_step]
    simp [hne, h]
  | Const _ => exact h

/-- No argument of a typed call moves a local of `prot`: such a local keeps its value. -/
theorem ArgsTyped.has {tys : Tys} {bd cb : Body} :
    ∀ (os : List Operand) (ls prot : List LocalId) (i : Cells),
    ArgsTyped tys bd cb prot i os ls → ∀ y ∈ prot, i.has y = true →
      (i.run (os.flatMap Operand.initOps)).has y = true
  | [], _, _, _, _, _, _, h => by simpa [Cells.run] using h
  | _ :: _, [], _, _, hty, _, _, _ => hty.elim
  | o :: os, l :: ls, prot, i, hty, y, hy, h => by
    rw [List.flatMap_cons, show ∀ (u : Cells) (x y : List CellOp), u.run (x ++ y) = (u.run x).run y from
      fun u x y => by simp only [Cells.run, List.foldl_append]]
    have hpm : ∀ x, x ∉ prot → y ∉ [x] := fun x hx e => hx (by simp at e; exact e ▸ hy)
    have hcp : ∀ x : Place, y ∉ (Operand.Copy x).moved := fun _ e => by simp [Operand.moved] at e
    have hmv : ∀ (x : LocalId) (p : Array Proj), x ∉ prot → y ∉ (Operand.Move ⟨x, p⟩).moved :=
      fun x p hx => by simpa [Operand.moved] using hpm x hx
    have hap : ∀ q, y ∈ prot ++ q := fun q => List.mem_append_left _ hy
    rcases hty with ⟨-, hm, hty⟩ | ⟨r, k, ho, -, hrp, -, -, -, hty⟩ |
        ⟨x, e, rfl, -, hxp, -, -, -, -, -, hty⟩ |
        ⟨x, ho, -, hxp, -, -, -, -, -, -, hty⟩ |
        ⟨x, k, rfl, -, hxp, -, -, -, -, hty⟩ | ⟨r, k, ho, -, hrp, -, -, -, hty⟩ |
        ⟨x, j, k, rfl, -, -, -, hty⟩ | ⟨r, k, rfl, -, -, -, -, -, hty⟩
    · exact ArgsTyped.has os ls _ _ hty y hy (has_initOps1 (fun e => hm y e hy) h)
    · refine ArgsTyped.has os ls _ _ hty y (hap _) (has_initOps1 ?_ h)
      rcases ho with rfl | ⟨rfl, -⟩
      · exact hcp _
      · exact hmv _ _ hrp
    · exact ArgsTyped.has os ls _ _ hty y hy (has_initOps1 (hmv _ _ hxp) h)
    · refine ArgsTyped.has os ls _ _ hty y (hap _) (has_initOps1 ?_ h)
      rcases ho with rfl | ⟨rfl, -⟩
      · exact hcp _
      · exact hmv _ _ (fun e => hxp (List.mem_append_left _ e))
    · exact ArgsTyped.has os ls _ _ hty y hy (has_initOps1 (hmv _ _ hxp) h)
    · refine ArgsTyped.has os ls _ _ hty y (hap _) (has_initOps1 ?_ h)
      rcases ho with rfl | ⟨rfl, -, -⟩
      · exact hcp _
      · exact hmv _ _ hrp
    · exact ArgsTyped.has os ls _ _ hty y hy (has_initOps1 (hcp _) h)
    · exact ArgsTyped.has os ls _ _ hty y (hap _) (has_initOps1 (hcp _) h)

theorem mapM_read {tys : Tys} {bd cb : Body} {f : Frame} {c : Cells} :
    ∀ (os : List Operand) (ls : List LocalId) (prot : List LocalId) (i : Cells) (s : State)
    (pre : List Val),
    FrameInv tys bd s f c i → EnvArgVals tys bd s f O → ArgsTyped tys bd cb prot i os ls →
    Loose s pre →
    Safe (os.mapM readOperand) s fun vs s' =>
      FrameInv tys bd s' f c (i.run (os.flatMap Operand.initOps)) ∧ Foot f O s s' ∧
      Pres f prot s s' ∧ ls.length = vs.length ∧
      (∀ x ∈ ls.zip vs, ArgV tys cb s' f.henv x.1 x.2) ∧ Loose s' (pre ++ vs) ∧ s'.capture = s.capture ∧
      s'.lins = s.lins
  | [], [], prot, i, s, pre, hinv, _, _, hL => by
    refine safe_pure _ _ _ ⟨by rw [List.flatMap_nil]; exact hinv, foot_refl f s, pres_refl _ _ _,
      by simp, ?_, by simpa using hL, rfl, rfl⟩
    intro x hx; simp at hx
  | [], _ :: _, _, _, _, _, _, _, hty, _ => hty.elim
  | _ :: _, [], _, _, _, _, _, _, hty, _ => hty.elim
  | o :: os, l :: ls, prot, i, s, pre, hinv, hE, hty, hL => by
    rw [List.mapM_cons]
    rcases hty with ⟨⟨k, hk, hl⟩, hm, hty⟩ | ⟨r, k, ho, hr, hrp, hre, hk, hl, hty⟩ |
        ⟨x, e, rfl, hx, hxp, he, hel, hef, hfree, hux, hty⟩ |
        ⟨x, ho, hx, hxp, hfx, hfl, hsub, htx, hkv, hnv, hty⟩ |
        ⟨x, k, rfl, hx, hxp, hk, hkl, hfree, hux, hty⟩ | ⟨r, k, ho, hr, hrp, hk, hl, ht, hty⟩ |
        ⟨x, j, k, rfl, hx, hk, hl, hty⟩ | ⟨r, k, rfl, hr, hir, hk, hl, hil, hty⟩
    · refine safe_bind _ _ s _ _ (valArg_safe (O := O) hinv prot o k hk hm (kindOf_depth hl)) ?_
      rintro v s1 ⟨⟨hv, hinv1, hft1⟩, hp1, hmo⟩
      refine safe_bind _ _ s1 _ _ (mapM_read os ls prot _ s1 (pre ++ [v]) hinv1 (hE.keep hft1) hty
        (loose_moveOut hinv.own hL hmo)) ?_
      rintro vs s2 ⟨hinv2, hft2, hp2, hlen, hall, hL2, hcp2, hl2⟩
      refine safe_pure _ _ _ ⟨by simpa [Cells.run, List.foldl_append] using hinv2,
        foot_trans hft1 hft2, pres_trans hp1 hp2, by simp [hlen], ?_, by simpa using hL2,
        hcp2.trans (capture_moveOut hmo), hl2.trans (lins_moveOut hmo)⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact Or.inl ⟨k, hl, hv⟩
      · exact hall x hx
    · refine safe_bind _ _ s _ _ (refArg_safe (O := O) hinv prot o r k ho hr hrp hre hk) ?_
      rintro v s1 ⟨⟨hinv1, hft1, hp1, hmo⟩, b, ps, w, hvb, hw, hwk, hg, hown⟩
      refine safe_bind _ _ s1 _ _ (mapM_read os ls _ _ s1 (pre ++ [v]) hinv1 (hE.keep hft1) hty
        (loose_moveOut hinv.own hL hmo)) ?_
      rintro vs s2 ⟨hinv2, hft2, hp2, hlen, hall, hL2, hcp2, hl2⟩
      refine safe_pure _ _ _ ⟨by simpa [Cells.run, List.foldl_append] using hinv2,
        foot_trans hft1 hft2,
        pres_trans hp1 (pres_mono hp2 (fun y hy => List.mem_append_left _ hy)),
        by simp [hlen], ?_, by simpa using hL2,
        hcp2.trans (capture_moveOut hmo), hl2.trans (lins_moveOut hmo)⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · refine Or.inr (Or.inl ⟨k, b, ps, w, hl, hvb, ?_, hwk, ?_⟩)
        · rw [hp2 b (fun y hy => List.mem_append_right _ (hown y hy))]; exact hw
        · rw [frames_of_foot hinv1 hinv2 hft2]; exact hg
      · exact hall x hx
    · refine safe_bind _ _ s _ _ (vecArg_safe (O := O) hinv prot x e hx hxp he hef hfree hux) ?_
      rintro v s1 ⟨⟨hinv1, hft1, hp1, hmo⟩, b, rfl⟩
      refine safe_bind _ _ s1 _ _ (mapM_read os ls prot _ s1 (pre ++ [.vec b _]) hinv1 (hE.keep hft1) hty
        (loose_moveOut hinv.own hL hmo)) ?_
      rintro vs s2 ⟨hinv2, hft2, hp2, hlen, hall, hL2, hcp2, hl2⟩
      refine safe_pure _ _ _ ⟨by simpa [Cells.run, List.foldl_append] using hinv2,
        foot_trans hft1 hft2, pres_trans hp1 hp2, by simp [hlen], ?_, by simpa using hL2,
        hcp2.trans (capture_moveOut hmo), hl2.trans (lins_moveOut hmo)⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact Or.inr (Or.inr (Or.inl ⟨e, b, hel, rfl⟩))
      · exact hall y hy
    · refine safe_bind _ _ s _ _ (fnArg_safe (O := O) hinv prot o x ho hx hxp hfx _ hsub htx hkv hnv) ?_
      rintro v s1 ⟨⟨hinv1, hft1, hp1, hmo⟩, hfv, hcs⟩
      refine safe_bind _ _ s1 _ _ (mapM_read os ls _ _ s1 (pre ++ [v]) hinv1 (hE.keep hft1) hty
        (loose_moveOut hinv.own hL hmo)) ?_
      rintro vs s2 ⟨hinv2, hft2, hp2, hlen, hall, hL2, hcp2, hl2⟩
      refine safe_pure _ _ _ ⟨by simpa [Cells.run, List.foldl_append] using hinv2,
        foot_trans hft1 hft2,
        pres_trans (pres_mono hp1 (fun y hy => List.mem_append_left _ hy))
          (pres_mono hp2 (fun y hy => List.mem_append_left _ hy)),
        by simp [hlen], ?_, by simpa using hL2, hcp2.trans (capture_moveOut hmo), hl2.trans (lins_moveOut hmo)⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨hfl, hfv, fun cl cs os e hve => ?_⟩)))
        obtain ⟨hos, hl', hj, hhe⟩ := hcs cl cs os e hve
        exact ⟨hos, hl', fun j hj' => ((hj j hj').pres hp2 (frames_of_foot hinv1 hinv2 hft2) hcp2).cap,
          hhe⟩
      · exact hall y hy
    · refine safe_bind _ _ s _ _ (linArg_safe (O := O) hinv prot x k hx hxp hk hfree hux) ?_
      rintro v s1 ⟨⟨hinv1, hft1, hp1, hmo⟩, hvk, hlv⟩
      refine safe_bind _ _ s1 _ _ (mapM_read os ls prot _ s1 (pre ++ [v]) hinv1 (hE.keep hft1) hty
        (loose_moveOut hinv.own hL hmo)) ?_
      rintro vs s2 ⟨hinv2, hft2, hp2, hlen, hall, hL2, hcp2, hl2⟩
      refine safe_pure _ _ _ ⟨by simpa [Cells.run, List.foldl_append] using hinv2,
        foot_trans hft1 hft2, pres_trans hp1 hp2, by simp [hlen], ?_, by simpa using hL2,
        hcp2.trans (capture_moveOut hmo), hl2.trans (lins_moveOut hmo)⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨k, hkl, hvk, linLive_of_eq hl2 hlv⟩))))
      · exact hall y hy
    · refine safe_bind _ _ s _ _ (vrefArg_safe (O := O) hinv prot o r k ho hr hrp hk ht) ?_
      rintro v s1 ⟨⟨hinv1, hft1, hp1, hmo⟩, b, ps, hvb, hin, hg, hown⟩
      refine safe_bind _ _ s1 _ _ (mapM_read os ls _ _ s1 (pre ++ [v]) hinv1 (hE.keep hft1) hty
        (loose_moveOut hinv.own hL hmo)) ?_
      rintro vs s2 ⟨hinv2, hft2, hp2, hlen, hall, hL2, hcp2, hl2⟩
      refine safe_pure _ _ _ ⟨by simpa [Cells.run, List.foldl_append] using hinv2,
        foot_trans hft1 hft2,
        pres_trans hp1 (pres_mono hp2 (fun y hy => List.mem_append_left _ hy)),
        by simp [hlen], ?_, by simpa using hL2,
        hcp2.trans (capture_moveOut hmo), hl2.trans (lins_moveOut hmo)⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨k, b, ps, hl, hvb, hin.of_eq ?_, ?_⟩)))))
        · exact hp2 b (fun y hy => List.mem_append_right _ (hown y hy))
        · rw [frames_of_foot hinv1 hinv2 hft2]; exact hg
      · exact hall x hx
    · refine safe_bind _ _ s _ _ (envArg_safe hinv hE x j k hx hk (kindOf_depth hl)) ?_
      rintro v s1 ⟨hs1, hv, hmo⟩
      rw [hs1] at hmo ⊢
      have hops : i.run (Operand.Copy ⟨x, #[.Field j]⟩).initOps = i :=
        run_usesOnly i _ (usesOnly_readOps _)
      rw [hops] at hty
      refine safe_bind _ _ s _ _ (mapM_read os ls prot i s (pre ++ [v]) hinv hE hty
        (loose_moveOut hinv.own hL hmo)) ?_
      rintro vs s2 ⟨hinv2, hft2, hp2, hlen, hall, hL2, hcp2, hl2⟩
      have hops' : List.foldl Cells.step i (Operand.Copy ⟨x, #[.Field j]⟩).initOps = i := hops
      refine safe_pure _ _ _ ⟨by simpa [Cells.run, List.foldl_append, hops'] using hinv2,
        hft2, hp2, by simp [hlen], ?_, by simpa using hL2, hcp2, hl2⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact Or.inl ⟨k, hl, hv⟩
      · exact hall y hy
    · -- A copy of a local that can hold an item reference (stage C2). The facts of the
      -- value come from the frame invariant after the last argument: no argument moves `r`.
      refine safe_bind _ _ s _ _ (irefArg_safe hinv r hr (by rw [hk]; rfl)) ?_
      rintro v s1 ⟨rfl, a, ha, hv, hmo⟩
      have hops : i.run (Operand.Copy ⟨r, #[]⟩).initOps = i :=
        run_usesOnly i _ (usesOnly_readOps _)
      rw [hops] at hty
      refine safe_bind _ _ s1 _ _ (mapM_read os ls _ i s1 (pre ++ [v]) hinv hE hty
        (loose_moveOut hinv.own hL hmo)) ?_
      rintro vs s2 ⟨hinv2, hft2, hp2, hlen, hall, hL2, hcp2, hl2⟩
      have hops' : List.foldl Cells.step i (Operand.Copy ⟨r, #[]⟩).initOps = i := hops
      refine safe_pure _ _ _ ⟨by simpa [Cells.run, List.foldl_append, hops'] using hinv2,
        hft2, pres_mono hp2 (fun y hy => List.mem_append_left _ hy), by simp [hlen], ?_,
        by simpa using hL2, hcp2, hl2⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · have hfin := ArgsTyped.has os ls _ i hty r (List.mem_append_right _ (List.mem_singleton_self _)) hr
        obtain ⟨a', v', ha', hv', hra⟩ := hinv2.refs r hfin (by rw [hk]; rfl)
        rw [ha] at ha'; cases ha'
        have hsame : s2.heap[a]? = s1.heap[a]? := hp2 a fun y hy =>
          List.mem_append_right _ (by rw [hinv.distinct y r a hy ha]; exact List.mem_singleton_self _)
        rw [hsame, hv] at hv'; cases hv'
        rcases hra with ⟨k', b, ps, w, k0, hk', hvb, hw, hwk0, hpk, hu, hx⟩ |
            ⟨k', b, buf, j, xs, y, -, hk', hvb, hbuf, hxs, hy, hyk, hlc⟩
        · rw [hk] at hk'; cases hk'
          refine Or.inr (Or.inl ⟨k, b, ps, w, hl, hvb, hw, ⟨k0, hwk0, hpk, hu⟩, ?_⟩)
          obtain ⟨fs2, hfs2⟩ := hinv2.top
          rcases hx with ⟨x, -, hxb, -⟩ | ⟨-, g, hg, x, hgx⟩
          · exact ⟨.code f, by rw [hfs2]; exact List.mem_cons_self .., x, (cellOf_code f x b).mpr hxb⟩
          · exact ⟨g, List.mem_of_mem_tail hg, x, hgx⟩
        · rw [hk] at hk'; cases hk'
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            ⟨k, b, buf, j, xs, y, hil, hl, hvb, hbuf, hxs, hy, hyk, (hlc.2 hir).2⟩)))))
      · exact hall y hy

/-- A step at a call of a function item of the fragment reads the arguments (state
`s1`) and pushes a frame of the callee at its entry with the frame invariant. The
caller waits with the cells it had. -/
theorem call_step (env : Env) (tys : Tys) (bd : Body) (ca ia : CellAnn) (s : State)
    (f : Frame) (hat : At env tys bd ca ia s f) (blk : Block) (c0 i0 : Cells)
    (hblk : bd.blocks[f.block]? = some blk) (hc0 : ca[f.block]? = some (some c0))
    (hi0 : ia[f.block]? = some (some i0)) (hend : f.stmt = blk.stmts.size)
    (fn : FnId) (ty : Array TyId) (args : Array Operand) (dest : Place) (caps : CapArgs)
    (n : BlockId) (u : Option BlockId)
    (hk : blk.term.kind = .Call (.Fn fn ty) args dest caps (some n) u)
    (d : FnDecl) (b : BodyId) (cb : Body) (hd : env.prog.fns[fn]? = some d)
    (hdb : d.body = some b) (he : EntryOk env b cb)
    (hrd : Safe (args.toList.mapM readOperand) s fun vs s1 =>
      FrameInv tys bd s1 f (c0.run (stmtsOps bd blk blk.stmts.size))
        ((i0.run (stmtsInit blk blk.stmts.size)).run (args.toList.flatMap Operand.initOps)) ∧
      Foot f O s s1 ∧ (parsOf cb).length = vs.length ∧
      (∀ x ∈ (parsOf cb).zip vs, ArgV tys cb s1 f.henv x.1 x.2) ∧ Loose s1 vs)
    (hlt : ∀ a, IsCell s a → a < s.heap.size) :
    Safe (step env) s fun _ s' => ∃ vs s1 fs, s.frames = .code f :: fs ∧
      s1.frames = .code f :: fs ∧
      FrameInv tys bd s1 f (c0.run (stmtsOps bd blk blk.stmts.size))
        ((i0.run (stmtsInit blk blk.stmts.size)).run (args.toList.flatMap Operand.initOps)) ∧
      Foot f O s s1 ∧
      s' = callState b cb f.henv f dest (some n) vs s1 ∧
      FrameInv tys cb s' (entryFrame b cb f.henv
        (argCells cb vs (withTop s1 { f with pending := some ⟨dest, some n⟩ }))) (entryC cb) (entryI cb) ∧
      s'.frames = .code (entryFrame b cb f.henv
        (argCells cb vs (withTop s1 { f with pending := some ⟨dest, some n⟩ }))) ::
        .code { f with pending := some ⟨dest, some n⟩ } :: fs ∧
      s1.heap.size ≤ s'.heap.size ∧
      (∀ a : Addr, a < s1.heap.size → s'.heap[a]? = s1.heap[a]? ∧ s'.kept.getD a false = s1.kept.getD a false ∧
        s'.capture.getD a false = s1.capture.getD a false) ∧
      (∀ (l : LocalId) (a : Addr), (entryFrame b cb f.henv
        (argCells cb vs (withTop s1 { f with pending := some ⟨dest, some n⟩ }))).cells[l]? = some (some a) →
        s1.heap.size ≤ a) := by
  obtain ⟨hb, hr, ⟨blk', c0', i0', hblk', hc0', hi0', -, hle, hinv⟩, -⟩ := hat
  rw [hblk] at hblk'; cases hblk'
  rw [hc0] at hc0'; cases hc0'
  rw [hi0] at hi0'; cases hi0'
  rw [hend] at hinv
  obtain ⟨fs, hfr⟩ := hinv.top
  refine (safe_congr _ _ s _ (run_step_code env s f fs bd blk hfr hb hblk)).mpr ?_
  simp only [show ¬ f.stmt < blk.stmts.size by omega, ↓reduceDIte, hk]
  show Safe (args.toList.mapM readOperand >>= fun vs => callFn env fn vs dest (some n)) s _
  refine safe_bind _ _ s _ _ hrd ?_
  rintro vs s1 ⟨hinv1, hft, hlen, hall, hL⟩
  have hfr1 : s1.frames = .code f :: fs := by rw [frames_of_foot hinv hinv1 hft, hfr]
  have hlt1 : ∀ a, IsCell s1 a → a < s1.heap.size := by
    intro a ha
    exact Nat.lt_of_lt_of_le (hlt a (isCell_frames (by rw [hfr1, hfr]) hft.2.2.2.1.conts ha)) hft.1
  unfold Safe
  rw [run_callFn env fn d b cb vs dest (some n) s1 f ⟨fs, hfr1⟩ hd hdb he (by simpa using hlen)]
  dsimp only
  obtain ⟨h1, h2, h3, h4, h5⟩ := entry_inv env tys b cb f.henv f dest (some n) vs s1 fs hfr1 he.base hinv1.ksz
    (by simpa using hlen) hall hinv1.own (by simpa using hL) hlt1 #[]
  exact ⟨vs, s1, fs, hfr, hfr1, hinv1, hft, rfl, h1, h2, h3, h4, h5⟩

/-- A function value `v` calls body `b` with the handlers `h`: an item with a body (the
handlers `fh` of the caller, no view cells), or a closure with no owned capture (its own
handlers; its capture cells `caps` are the views of the env local). -/
def ValCall (env : Env) (fh : HEnv) (v : Val) (b : BodyId) (h : HEnv) (caps : Array Addr) :
    Prop :=
  (∃ fn d, v = .fnItem fn ∧ env.prog.fns[fn]? = some d ∧ d.body = some b ∧ h = fh ∧
    caps = #[]) ∨
  (∃ c cs d, v = .closure c cs [] h ∧ env.prog.closures[c]? = some d ∧ d.body = b ∧
    caps = cs.toArray ∧ h = fh)

/-- The part of a `Call` of a value after the arguments (`execTerm`). -/
def callMatch (env : Env) (cv : Val) (vs : List Val) (dest : Place) (next : Option BlockId) :
    M Unit :=
  derefVal cv >>= fun w => match w with
    | .fnItem f => callFn env f vs dest next
    | v@(.closure ..) => callClosure env v vs dest next
    | .kont k => await dest next >>= fun _ => resume env k (vs.headD .unit)
    | .moved => ub "a call of a moved value"
    | _ => ub "a call of a value that is not a function"

theorem run_callMatch (env : Env) (cv : Val) (b : BodyId) (cb : Body) (h : HEnv) (vs : List Val)
    (dest : Place) (next : Option BlockId) (s : State) (f : Frame) (ht : TopIs s f)
    (caps : Array Addr) (hc : ValCall env f.henv cv b h caps) (he : EntryOk env b cb)
    (hlen : (parsOf cb).length = vs.length) :
    StateT.run (ExceptT.run (callMatch env cv vs dest next)) s =
      (.ok (), callState b cb h f dest next vs s caps) := by
  rcases hc with ⟨fn, d, rfl, hd, hdb, rfl, rfl⟩ | ⟨c, cs, d, rfl, hd, hdb, rfl, -⟩
  · exact run_callFn env fn d b cb vs dest next s f ht hd hdb he hlen
  · exact run_callClosure env c d h b cb cs vs dest next s f ht hd hdb he hlen

theorem call_step_value (env : Env) (tys : Tys) (bd : Body) (ca ia : CellAnn) (s : State)
    (f : Frame) (hat : At env tys bd ca ia s f) (blk : Block) (c0 i0 : Cells)
    (hblk : bd.blocks[f.block]? = some blk) (hc0 : ca[f.block]? = some (some c0))
    (hi0 : ia[f.block]? = some (some i0)) (hend : f.stmt = blk.stmts.size)
    (x : LocalId) (args : Array Operand) (dest : Place) (caps : CapArgs)
    (n : BlockId) (u : Option BlockId)
    (hk : blk.term.kind = .Call (.Value (.Copy ⟨x, #[]⟩)) args dest caps (some n) u)
    (cv : Val) (hx : ∃ a, f.cells[x]? = some (some a) ∧ s.heap[a]? = some (some cv))
    (b : BodyId) (cb : Body) (h : HEnv) (vcaps : Array Addr) (hc : ValCall env f.henv cv b h vcaps)
    (he : EntryOk env b cb)
    (hty : ArgsTyped tys bd cb [] (i0.run (stmtsInit blk blk.stmts.size)) args.toList
      (parsOf cb)) (hlt : ∀ a, IsCell s a → a < s.heap.size)
    (hE : EnvArgVals tys bd s f O) :
    Safe (step env) s fun _ s' => ∃ vs s1 fs, s.frames = .code f :: fs ∧
      s1.frames = .code f :: fs ∧
      FrameInv tys bd s1 f (c0.run (stmtsOps bd blk blk.stmts.size))
        ((i0.run (stmtsInit blk blk.stmts.size)).run (args.toList.flatMap Operand.initOps)) ∧
      Foot f O s s1 ∧
      s' = callState b cb h f dest (some n) vs s1 vcaps ∧
      FrameInv tys cb s' (entryFrame b cb h
        (argCells cb vs (withTop s1 { f with pending := some ⟨dest, some n⟩ })) vcaps) (entryC cb) (entryI cb) ∧
      s'.frames = .code (entryFrame b cb h
        (argCells cb vs (withTop s1 { f with pending := some ⟨dest, some n⟩ })) vcaps) ::
        .code { f with pending := some ⟨dest, some n⟩ } :: fs ∧
      s1.heap.size ≤ s'.heap.size ∧
      (∀ a : Addr, a < s1.heap.size → s'.heap[a]? = s1.heap[a]? ∧ s'.kept.getD a false = s1.kept.getD a false ∧
        s'.capture.getD a false = s1.capture.getD a false) ∧
      (∀ (l : LocalId) (a : Addr), (entryFrame b cb h
        (argCells cb vs (withTop s1 { f with pending := some ⟨dest, some n⟩ })) vcaps).cells[l]? = some (some a) →
        s1.heap.size ≤ a) := by
  obtain ⟨hb, hr, ⟨blk', c0', i0', hblk', hc0', hi0', -, hle, hinv⟩, -⟩ := hat
  rw [hblk] at hblk'; cases hblk'
  rw [hc0] at hc0'; cases hc0'
  rw [hi0] at hi0'; cases hi0'
  rw [hend] at hinv
  obtain ⟨fs, hfr⟩ := hinv.top
  refine (safe_congr _ _ s _ (run_step_code env s f fs bd blk hfr hb hblk)).mpr ?_
  simp only [show ¬ f.stmt < blk.stmts.size by omega, ↓reduceDIte, hk]
  obtain ⟨a, ha, hv⟩ := hx
  have e : StateT.run (ExceptT.run (execTerm env bd
      (.Call (.Value (.Copy ⟨x, #[]⟩)) args dest caps (some n) u))) s =
      StateT.run (ExceptT.run (args.toList.mapM readOperand >>= fun vs =>
        callMatch env cv vs dest (some n))) s := by
    have e1 : execTerm env bd (.Call (.Value (.Copy ⟨x, #[]⟩)) args dest caps (some n) u) =
        (readOperand (.Copy ⟨x, #[]⟩) >>= fun cv => args.toList.mapM readOperand >>= fun vs =>
          derefVal cv >>= fun w => match w with
          | .fnItem f => callFn env f vs dest (some n)
          | v@(.closure ..) => callClosure env v vs dest (some n)
          | .kont k => await dest (some n) >>= fun _ => resume env k (vs.headD .unit)
          | .moved => ub "a call of a moved value"
          | _ => ub "a call of a value that is not a function") := rfl
    rw [e1, run_bind, run_readOperand_copy s f x a _ hinv.top (plain_of_inv hinv ha) hv]
    rfl
  refine (safe_congr _ _ s _ e).mpr ?_
  refine safe_bind _ _ s _ _ (mapM_read (O := O) _ _ _ _ s [] hinv hE hty (loose_nil s)) ?_
  rintro vs s1 ⟨hinv1, hft, -, hlen, hall, hL, -⟩
  have hfr1 : s1.frames = .code f :: fs := by rw [frames_of_foot hinv hinv1 hft, hfr]
  have hlt1 : ∀ a, IsCell s1 a → a < s1.heap.size := by
    intro a ha
    exact Nat.lt_of_lt_of_le (hlt a (isCell_frames (by rw [hfr1, hfr]) hft.2.2.2.1.conts ha)) hft.1
  unfold Safe
  rw [run_callMatch env cv b cb h vs dest (some n) s1 f ⟨fs, hfr1⟩ vcaps hc he (by simpa using hlen)]
  dsimp only
  have hhe : h = f.henv := by
    rcases hc with ⟨-, -, -, -, -, he', -⟩ | ⟨-, -, -, -, -, -, -, he'⟩ <;> exact he'
  subst hhe
  obtain ⟨h1, h2, h3, h4, h5⟩ := entry_inv env tys b cb f.henv f dest (some n) vs s1 fs hfr1 he.base hinv1.ksz
    (by simpa using hlen) hall hinv1.own (by simpa using hL) hlt1 vcaps
  exact ⟨vs, s1, fs, hfr, hfr1, hinv1, hft, rfl, h1, h2, h3, h4, h5⟩

end Weft.Safety
