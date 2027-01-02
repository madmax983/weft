/-
The frame invariant of the scalar fragment (Track M, stage M5).

A frame of a body whose values are integers and bools keeps `FrameInv` with the
cell state `c` of `Weft.IR.Wf` and the init state `i` of `Weft.IR.Init`: each cell
is a live allocation of its own with a flat value, each local with a cell in `c`
has a cell, and each local with a value in `i` holds a value of its kind. A
reference local (stage M6) with a value holds a reference to a cell with a value of
the shape of its target (`RefAt`). The theorems below show that the statements of
the fragment keep it.
-/
import Weft.Safety.ItrOf
import Weft.Safety.Own
import Weft.Safety.Drop
import Weft.IR.Init

namespace Weft.Safety

open Weft.Sem Weft.IR

variable {O : Addr → Prop}

mutual
/-- A shape whose values have this shape only: scalars, tuples and structs of them
(no enum: an enum shape does not fix its variant list). -/
def VTy.uniq : VTy → Bool
  | .int | .bool | .unit | .str | .dur => true
  | .tuple ks | .strct _ ks => uniqs ks
  | .enm _ _ | .vec _ | .lin _ _ | .cap _ | .kont | .scp | .tsk _ | .rng => false
def uniqs : List VTy → Bool
  | [] => true
  | k :: ks => k.uniq && uniqs ks
end

/-- The shape of the part at path `ps` (field indexes) of a value of shape `k`: field
steps into tuples and structs only (M6 part 5). -/
def pathKind : VTy → List Nat → Option VTy
  | k, [] => some k
  | .tuple ks, j :: ps | .strct _ ks, j :: ps =>
    match ks[j]? with
    | some k => pathKind k ps
    | none => none
  | _, _ :: _ => none

/-- Reference local `r` holds `v`: a reference `⟨b, ps⟩` to the part at path `ps` of
the value of cell `b`. The value has a root shape `k0`, and the part has shape `k`,
the target shape of `r` (`pathKind`). The path is empty, or the root shape is unique
and flat (a write through the reference keeps the shape of the root, `Keeps`).
Cell `b` is the cell of a target `x` of `r` in frame `f`, where `x` has shape `k0`; or
it is not a cell of `f` but a cell of a frame below `f` (the target of a reference
argument). -/
def RefAtC (tys : Tys) (bd : Body) (s : State) (f : Frame) (r : LocalId) (v : Val) : Prop :=
  ∃ (k : VTy) (b : Addr) (ps : List Nat) (w : Val) (k0 : VTy), refKindOf tys bd r = some k ∧
    v = .ref ⟨b, ps⟩ ∧ s.heap[b]? = some (some w) ∧ ValOk k0 w ∧ pathKind k0 ps = some k ∧
    (ps = [] ∨ (k0.uniq = true ∧ k0.flat)) ∧
    ((∃ x : LocalId, x ∈ (targets tys bd).getD r [] ∧ f.cells[x]? = some (some b) ∧
        kindOf tys bd x = some k0) ∨
      ((∀ x : LocalId, f.cells[x]? ≠ some (some b)) ∧
        ∃ w ∈ s.frames.tail, ∃ l : LocalId, w.cellOf l = some b))

/-- The stack `fs` of a task waits at a fork of scope `sid` that has task `t` in its list
(stage C2): the fork mark is on top, or it is the first frame of the unwinding on top
(an interrupt at the fork starts an unwinding, and the unwinding waits for the children
of the fork before it drops a frame). The unwinding has no abort value, it did not
drop a frame, and it has no list of children (`unwindStep` waits for the children). -/
inductive ForkTopP (t sid : Nat) : List SFrame → Prop
  | top {ts : List Nat} {h : HEnv} {rest : List SFrame} (ht : t ∈ ts) :
      ForkTopP t sid (.fork sid ts h :: rest)
  | unw {ts : List Nat} {h : HEnv} {more : List SFrame} {after : After} {rest : List SFrame}
      (ht : t ∈ ts) : ForkTopP t sid (.unwind (.fork sid ts h :: more) [] after false [] :: rest)

/-- Cell `b` is a cell of a task `j` that is not the running task, and the stack of `j`
waits at a fork that has the running task in its list (stage C2). While the running task
is not done, `j` does not go past its fork, so the steps keep the cells of `j` and their
buffers. -/
def ForkHeld (s : State) (b : Addr) : Prop :=
  ∃ (j sid : Nat) (x : Weft.Sem.Task), j ≠ s.cur ∧ s.tasks[j]? = some x ∧
    ForkTopP s.cur sid x.frames ∧
    (∃ sc : Weft.Sem.ScopeRec, s.scopes[sid]? = some sc ∧ sc.owner = j ∧ s.cur ∈ sc.children) ∧
    ∃ w ∈ flatU x.frames, ∃ l : LocalId, w.cellOf l = some b

/-- Each scope stays a scope with the same owner and with the old children (stage C2). -/
def ScopesGrow (s s' : State) : Prop :=
  ∀ (x : Nat) (sc : Weft.Sem.ScopeRec), s.scopes[x]? = some sc →
    ∃ sc' : Weft.Sem.ScopeRec, s'.scopes[x]? = some sc' ∧ sc'.owner = sc.owner ∧
      ∀ c ∈ sc.children, c ∈ sc'.children

theorem ScopesGrow.of_eq {s s' : State} (h : s'.scopes = s.scopes) : ScopesGrow s s' :=
  fun _ sc hx => ⟨sc, by rw [h]; exact hx, rfl, fun _ hc => hc⟩

theorem ScopesGrow.trans {s s' s'' : State} (h1 : ScopesGrow s s') (h2 : ScopesGrow s' s'') :
    ScopesGrow s s'' := by
  intro x sc hx
  obtain ⟨sc1, e1, o1, c1⟩ := h1 x sc hx
  obtain ⟨sc2, e2, o2, c2⟩ := h2 x sc1 e1
  exact ⟨sc2, e2, o2.trans o1, fun c hc => c2 c (c1 c hc)⟩

/-- The default proof of `ScopesGrow`: the scopes do not change. -/
syntax "scopes_grow" : tactic
macro_rules
  | `(tactic| scopes_grow) => `(tactic| exact ScopesGrow.of_eq (by first | rfl | (unfold withTop; split <;> rfl)))

/-- A step that keeps the running task, the frames of each other task and the scopes
keeps `ForkHeld`. -/
theorem ForkHeld.of_tasks {s s' : State} {b : Addr} (h : ForkHeld s b) (hcur : s'.cur = s.cur)
    (htk : ∀ (j : Nat) (x : Weft.Sem.Task), j ≠ s.cur → s.tasks[j]? = some x →
      ∃ x' : Weft.Sem.Task, s'.tasks[j]? = some x' ∧ x'.frames = x.frames)
    (hsg : ScopesGrow s s' := by scopes_grow) :
    ForkHeld s' b := by
  obtain ⟨j, sid, x, hj, hx, hf, ⟨sc, hsc, ho, hc⟩, w, hw, l, hl⟩ := h
  obtain ⟨x', hx', hfr⟩ := htk j x hj hx
  obtain ⟨sc', hsc', ho', hc'⟩ := hsg sid sc hsc
  exact ⟨j, sid, x', hcur ▸ hj, hx', by rw [hfr, hcur]; exact hf,
    ⟨sc', hsc', ho'.trans ho, by rw [hcur]; exact hc' _ hc⟩, w, by rw [hfr]; exact hw, l, hl⟩

/-- A state with the same running task, the same frames of each task and the same
scopes keeps `ForkHeld`. -/
theorem ForkHeld.of_frames {s s' : State} {b : Addr} (h : ForkHeld s b) (hcur : s'.cur = s.cur)
    (hfr : ∀ k : Nat, (s'.tasks[k]?).map (fun x : Weft.Sem.Task => x.frames) =
      (s.tasks[k]?).map (fun x : Weft.Sem.Task => x.frames))
    (hsg : ScopesGrow s s' := by scopes_grow) : ForkHeld s' b := by
  refine h.of_tasks hcur (fun j x _ hx => ?_) hsg
  have e := hfr j
  rw [hx] at e
  cases hx' : s'.tasks[j]? with
  | none => rw [hx'] at e; cases e
  | some x' => rw [hx'] at e; exact ⟨x', rfl, Option.some.inj e⟩

/-- A state with the same running task, the same tasks and the same scopes keeps
`ForkHeld`. -/
theorem ForkHeld.congr {s s' : State} {b : Addr} (h : ForkHeld s b) (hcur : s'.cur = s.cur)
    (htk : s'.tasks = s.tasks) (hsg : ScopesGrow s s' := by scopes_grow) : ForkHeld s' b :=
  h.of_tasks hcur (fun _ x _ hx => ⟨x, by rw [htk]; exact hx, rfl⟩) hsg

/-- The default proof that a step keeps `ForkHeld`: it keeps the running task, the
tasks and the scopes. -/
syntax "fork_held" : tactic
macro_rules
  | `(tactic| fork_held) => `(tactic| exact fun _ h => h)
macro_rules
  | `(tactic| fork_held) => `(tactic| exact fun _ h => ForkHeld.congr h
      (by first | rfl | (unfold withTop; split <;> rfl))
      (by first | rfl | (unfold withTop; split <;> rfl)))

theorem forkHeld_withTop {s : State} {g : Frame} {b : Addr} :
    ForkHeld (withTop s g) b ↔ ForkHeld s b := by
  unfold withTop; split <;> rfl

theorem forkHeld_dropState {h : Array (Option Val)} {t : State} {a b : Addr} :
    ForkHeld (dropState h t a) b ↔ ForkHeld t b := by
  rw [dropState_eq]; rfl

theorem forkHeld_endState {t : State} {xs : List Addr} {b : Addr} :
    ForkHeld (endState t xs) b ↔ ForkHeld t b := by
  rw [endState_eq]; rfl

theorem forkHeld_dropBufs {h : Array (Option Val)} {t : State} {a b : Addr} :
    ForkHeld (dropBufs h t a) b ↔ ForkHeld t b := by
  rw [(freed_dropBufs h t a).1]; rfl

theorem forkHeld_storeCell {t : State} {a b : Addr} {v : Val} :
    ForkHeld (storeCell t a v) b ↔ ForkHeld t b := Iff.rfl

theorem forkHeld_allocState {t : State} {b : Addr} {v : Val} :
    ForkHeld (allocState t v) b ↔ ForkHeld t b := Iff.rfl

macro_rules
  | `(tactic| fork_held) => `(tactic| exact fun _ h => by
      simpa (config := { zetaDelta := true }) only [forkHeld_withTop, forkHeld_dropState, forkHeld_endState, forkHeld_dropBufs,
        forkHeld_storeCell, forkHeld_allocState] using h)

/-- A cell of `ForkHeld` is a cell of a frame of another task. -/
theorem ForkHeld.task {s : State} {b : Addr} (h : ForkHeld s b) :
    ∃ w ∈ taskFrames s, ∃ l : LocalId, w.cellOf l = some b := by
  obtain ⟨j, -, x, hj, hx, -, -, w, hw, l, hl⟩ := h
  refine ⟨w, List.mem_append_left _ (List.mem_append_left _ ?_), l, hl⟩
  unfold stackFrames
  simp only [List.mem_flatMap, List.mem_range]
  have hlt : j < s.tasks.size := by
    rcases Nat.lt_or_ge j s.tasks.size with h | h
    · exact h
    · rw [Array.getElem?_eq_none h] at hx; cases hx
  exact ⟨j, hlt, by simp [hj, hx, hw]⟩

/-- A cell of `ForkHeld` is a cell of a frame of another task. -/
theorem ForkHeld.other {s : State} {b : Addr} (h : ForkHeld s b) :
    ∃ w ∈ otherTaskFrames s, ∃ l : LocalId, w.cellOf l = some b := by
  obtain ⟨j, -, x, hj, hx, -, -, w, hw, l, hl⟩ := h
  refine ⟨w, List.mem_append_left _ ?_, l, hl⟩
  unfold stackFrames
  simp only [List.mem_flatMap, List.mem_range]
  have hlt : j < s.tasks.size := by
    rcases Nat.lt_or_ge j s.tasks.size with h | h
    · exact h
    · rw [Array.getElem?_eq_none h] at hx; cases hx
  exact ⟨j, hlt, by simp [hj, hx, hw]⟩

/-- Cell `b` can own the buffer of an element reference of local `r` (stage EL): the cell
of a target of `r` with a heavy shape, a cell of a frame below `f`, or a cell of another
task that waits at its fork for the running task (stage C2: the parent of an item of a
parallel chain, `ForkHeld`). -/
def ELoc (tys : Tys) (bd : Body) (s : State) (f : Frame) (r : LocalId) (b : Addr) : Prop :=
  (∃ x : LocalId, x ∈ (targets tys bd).getD r [] ∧ f.cells[x]? = some (some b) ∧
      ((vecOf tys bd x).isSome = true ∨ (ownOf tys bd x).isSome = true)) ∨
    ((∀ x : LocalId, f.cells[x]? ≠ some (some b)) ∧
      ((∃ w ∈ s.frames.tail, ∃ l : LocalId, w.cellOf l = some b) ∨ ForkHeld s b))

/-- The cell `b` of an element reference of local `r` (`ELoc`). If `r` can hold an item
reference (`irefL`, stage C2), `b` is a cell of a parent task at its `fork` mark only. -/
def ELocI (tys : Tys) (bd : Body) (s : State) (f : Frame) (r : LocalId) (b : Addr) : Prop :=
  ELoc tys bd s f r b ∧
    (irefL tys bd r = true → (∀ x : LocalId, f.cells[x]? ≠ some (some b)) ∧ ForkHeld s b)

/-- A cell with a buffer is an address of the heap. -/
theorem lt_of_mem_bufsAt {h : Array (Option Val)} {b y : Addr} (hy : y ∈ bufsAt h b) :
    b < h.size := by
  unfold bufsAt at hy
  cases e : h[b]? with
  | none => rw [e] at hy; cases hy
  | some o =>
    rcases Nat.lt_or_ge b h.size with hl | hl
    · exact hl
    · rw [Array.getElem?_eq_none hl] at e; cases e

/-- Cell `b` keeps its buffers and their values from `s` to `s'` (stage EL). -/
def BufKeep (s s' : State) (b : Addr) : Prop :=
  bufsAt s'.heap b = bufsAt s.heap b ∧ ∀ y ∈ bufsAt s.heap b, s'.heap[y]? = s.heap[y]?

/-- Reference local `r` holds an element reference `v` (stage EL): the next step of an
iterator gives `⟨buf, [j]⟩`, the element at index `j` of the buffer `buf`. The buffer is
a buffer of cell `b`, it holds a list with the tag `k`, the target shape of `r`, and its
element at `j` has shape `k`. Cell `b` is the cell of a target `x` of `r` in frame `f` with
a heavy shape (a `Vec` local or an owning local), or a cell of a frame below `f` (as for an
iterator, `ItrAt`). Only a local that the next step of an iterator sets holds one
(`erefL`), or a local that can hold an item reference (`irefL`, stage C2). -/
def ERefAt (tys : Tys) (bd : Body) (s : State) (f : Frame) (r : LocalId) (v : Val) : Prop :=
  ∃ (k : VTy) (b buf : Addr) (j : Nat) (xs : List Val) (y : Val),
    (erefL bd r = true ∨ irefL tys bd r = true) ∧
    refKindOf tys bd r = some k ∧ v = .ref ⟨buf, [j]⟩ ∧ buf ∈ bufsAt s.heap b ∧
    s.heap[buf]? = some (some (.list (some k) xs)) ∧ xs[j]? = some y ∧ ValOk k y ∧
    ELocI tys bd s f r b

/-- Reference local `r` holds a good reference: a reference to a part of a cell
(`RefAtC`), or an element reference (`ERefAt`, stage EL). -/
def RefAt (tys : Tys) (bd : Body) (s : State) (f : Frame) (r : LocalId) (v : Val) : Prop :=
  RefAtC tys bd s f r v ∨ ERefAt tys bd s f r v

/-- A reference local that no next step of an iterator sets holds a reference to a part of
a cell. -/
theorem RefAt.cell {tys : Tys} {bd : Body} {s : State} {f : Frame} {r : LocalId} {v : Val}
    (h : RefAt tys bd s f r v) (he : erefL bd r = false) (hi : irefL tys bd r = false) :
    RefAtC tys bd s f r v :=
  h.resolve_right fun ⟨_, _, _, _, _, _, h1, _⟩ => by
    rcases h1 with h1 | h1
    · rw [he] at h1; cases h1
    · rw [hi] at h1; cases h1

theorem refAt_congr {tys : Tys} {bd : Body} {s s' : State} {f g : Frame} {r : LocalId} {v : Val}
    (hh : s'.heap = s.heap) (htl : s'.frames.tail = s.frames.tail) (hc : g.cells = f.cells)
    (hfh : (erefL bd r = true ∨ irefL tys bd r = true) → ∀ b, ForkHeld s b → ForkHeld s' b)
    (h : RefAt tys bd s f r v) : RefAt tys bd s' g r v := by
  rcases h with h | ⟨k, b, buf, j, xs, y, he, hk, hv, hbuf, hxs, hy, hyk, hl⟩
  · left; unfold RefAtC at h ⊢; rw [hh, hc, htl]; exact h
  · refine .inr ⟨k, b, buf, j, xs, y, he, hk, hv, by rw [hh]; exact hbuf, by rw [hh]; exact hxs,
      hy, hyk, ?_⟩
    obtain ⟨hl, hli⟩ := hl
    refine ⟨?_, fun hi => ⟨fun x => by rw [hc]; exact (hli hi).1 x, hfh he b (hli hi).2⟩⟩
    rcases hl with ⟨x, hxt, hxb, hxh⟩ | ⟨hl1, hl⟩
    · exact .inl ⟨x, hxt, by rw [hc]; exact hxb, hxh⟩
    · exact .inr ⟨fun x => by rw [hc]; exact hl1 x, hl.imp (fun h => by rw [htl]; exact h) (hfh he b)⟩

/-- Each cell of a frame below the top frame of `s` is a cell of a frame below the top
frame of `s'` (M9: a `handle` mark has no cell). -/
def TailSub (s s' : State) : Prop :=
  ∀ b : Addr, (∃ w ∈ s.frames.tail, ∃ y : LocalId, w.cellOf y = some b) →
    ∃ w ∈ s'.frames.tail, ∃ y : LocalId, w.cellOf y = some b

theorem TailSub.of_eq {s s' : State} (h : s'.frames.tail = s.frames.tail) : TailSub s s' :=
  fun _ hb => by rw [h]; exact hb

/-- The shape of the part at path `ps` of a value of shape `k`, with field steps into
tuples, structs and linear structs (stage O4). -/
def heavyPath : VTy → List Nat → Option VTy
  | k, [] => some k
  | .tuple ks, j :: ps | .strct _ ks, j :: ps | .lin _ ks, j :: ps =>
    match ks[j]? with
    | some k => heavyPath k ps
    | none => none
  | _, _ :: _ => none

/-- Local `x` has a part of shape `k` at path `ps` of its value: `x` is a `Vec` local, the
path is empty and `k` is its shape, or `x` has an owning shape with a part `k` at `ps`
(stages O4 and O5). -/
def VecPath (tys : Tys) (bd : Body) (x : LocalId) (ps : List Nat) (k : VTy) : Prop :=
  (ps = [] ∧ ∃ e, vecOf tys bd x = some e ∧ k = .vec e) ∨
    (∃ k0, ownOf tys bd x = some k0 ∧ heavyPath k0 ps = some k)

theorem vecPart_of_get : ∀ (ks : List VTy) (j : Nat) (k : VTy), ks[j]? = some k →
    k.vecPart = true → vecParts ks = true
  | [], _, _, h, _ => by simp at h
  | k' :: ks, 0, k, h, hk => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    simp [vecParts, h, hk]
  | k' :: ks, j + 1, k, h, hk => by
    simp only [List.getElem?_cons_succ] at h
    simp [vecParts, vecPart_of_get ks j k h hk]

/-- A shape with a part that has a `Vec` part has a `Vec` part. -/
theorem vecPart_of_path : ∀ (ps : List Nat) (k0 k : VTy), heavyPath k0 ps = some k →
    k.vecPart = true → k0.vecPart = true
  | [], k0, k, h, hk => by
    simp only [heavyPath, Option.some.injEq] at h
    rw [h]; exact hk
  | j :: ps, k0, k, h, hk => by
    cases k0 <;> simp only [heavyPath, reduceCtorEq] at h <;>
    · split at h
      · rename_i k1 hk1
        exact vecPart_of_get _ j k1 hk1 (vecPart_of_path ps k1 k h hk)
      · cases h

/-- The shape of an owning local with a part that has a `Vec` part is heavy. -/
theorem heavy_of_own {tys : Tys} {bd : Body} {x : LocalId} {ps : List Nat} {k0 k : VTy}
    (h : ownOf tys bd x = some k0) (hp : heavyPath k0 ps = some k) (hk : k.vecPart = true) :
    k0.heavy :=
  have hs := ownOf_spec h
  .inr (.inr ⟨hs.1, hs.2.2.1, hs.2.2.2, vecPart_of_path ps k0 k hp hk⟩)

/-- Value `w` has a part of the shape `k` at path `ps`: `w` has a heavy root shape with
this part, and `k` has a `Vec` part (stages O4 and O5). -/
def HeavyPart (w : Val) (ps : List Nat) (k : VTy) : Prop :=
  k.vecPart = true ∧ ∃ k0, k0.heavy ∧ ValOk k0 w ∧ heavyPath k0 ps = some k

/-- Cell `b` holds a value with a part of the shape `k` at path `ps` (`HeavyPart`). -/
def VecIn (s : State) (b : Addr) (ps : List Nat) (k : VTy) : Prop :=
  ∃ w, s.heap[b]? = some (some w) ∧ HeavyPart w ps k

theorem vecIn_nil {s : State} {b : Addr} {e : VTy} (he : (VTy.vec e).heavy) :
    VecIn s b [] (.vec e) ↔ ∃ a, s.heap[b]? = some (some (.vec a (some e))) := by
  constructor
  · rintro ⟨w, hw, -, k0, -, hv, hp⟩
    simp only [heavyPath, Option.some.injEq] at hp
    subst hp
    cases w <;> simp [ValOk] at hv
    subst hv
    exact ⟨_, hw⟩
  · rintro ⟨a, ha⟩; exact ⟨_, ha, rfl, _, he, rfl, rfl⟩

theorem VecPath.isSome {tys : Tys} {bd : Body} {x : LocalId} {ps : List Nat} {e : VTy}
    (h : VecPath tys bd x ps e) : (vecOf tys bd x).isSome = true ∨ (ownOf tys bd x).isSome = true := by
  rcases h with ⟨-, k, h, -⟩ | ⟨k, h, -⟩
  · exact .inl (by simp [h])
  · exact .inr (by simp [h])

/-- A local that is not a `Vec` local and has no owning shape has no `Vec` path. -/
theorem vecPath_none {tys : Tys} {bd : Body} {x : LocalId} {ps : List Nat} {e : VTy}
    (hv : vecOf tys bd x = none) (ho : ownOf tys bd x = none) : ¬ VecPath tys bd x ps e := by
  intro h; rcases h.isSome with h | h <;> simp_all

/-- The path of a local with no owning shape is empty, and its part is its `Vec`. -/
theorem VecPath.nil {tys : Tys} {bd : Body} {x : LocalId} {ps : List Nat} {k : VTy}
    (h : VecPath tys bd x ps k) (ho : ownOf tys bd x = none) :
    ps = [] ∧ ∃ e, vecOf tys bd x = some e ∧ k = .vec e := by
  rcases h with h | ⟨k, h, -⟩
  · exact h
  · rw [ho] at h; cases h

/-- Value `v` of receiver local `r` (type `&T`, where `T` has the heavy shape `vrefOf`) is
good: a reference to the part at path `ps` of the cell `b` of a target `x` of `r`, where
`x` has a part of the same shape at `ps` (`VecPath`: a `Vec` local, or a part of an
owning local, stages O4 and O5). Either `x` has no cell now (a `Dead x` came after the
reference was made), or `b` is the cell of `x` in frame `f` and has a value of the shape
at `ps` when `x` has a value in init state `i` (M6 part 4). -/
def VRefAt (tys : Tys) (bd : Body) (s : State) (f : Frame) (i : Cells) (r : LocalId) (v : Val) :
    Prop :=
  ∃ (e : VTy) (x : LocalId) (b : Addr) (ps : List Nat), vrefOf tys bd r = some e ∧
    x ∈ (targets tys bd).getD r [] ∧ VecPath tys bd x ps e ∧ v = .ref ⟨b, ps⟩ ∧
    (f.cells[x]? = some none ∨ (f.cells[x]? = some (some b) ∧
      (i.has x = true → VecIn s b ps e)))

/-- Value `v` of receiver local `r` is a reference to a part of the cell `b` of a frame
below `f`, with a value of the shape of `r` (a receiver that a closure body makes from a
field of its environment, M7 part 3, or a parameter, stage O4). -/
def VRefBelow (tys : Tys) (bd : Body) (s : State) (f : Frame) (r : LocalId) (v : Val) : Prop :=
  ∃ (e : VTy) (b : Addr) (ps : List Nat), vrefOf tys bd r = some e ∧ v = .ref ⟨b, ps⟩ ∧
    VecIn s b ps e ∧ (∀ x : LocalId, f.cells[x]? ≠ some (some b)) ∧
    ∃ w ∈ s.frames.tail, ∃ y : LocalId, w.cellOf y = some b

/-- Value `w` of a cell has a part of shape `k` at path `ps`: `w` has a root shape
`k0`, and the path is empty, or `k0` is unique and flat (as in `RefAt`). -/
def PartOk (k : VTy) (ps : List Nat) (w : Val) : Prop :=
  ∃ k0, ValOk k0 w ∧ pathKind k0 ps = some k ∧ (ps = [] ∨ (k0.uniq = true ∧ k0.flat))

/-- Cell `c` is a capture cell that holds a slice of a buffer of cell `b` of a parent
task at its `fork` mark (stage C2): the slice `.slice buf lo hi` of the list buffer `buf`
of `b` with the tag `e`, `hi` at most its length, each element of shape `e`. Cell `b` is a
cell of `ForkHeld`. -/
def SliceC (s : State) (c : Addr) (e : VTy) (b : Addr) : Prop :=
  s.capture.getD c false = true ∧
    ∃ (buf lo hi : Addr) (xs : List Val), s.heap[c]? = some (some (.slice buf lo hi)) ∧
      buf ∈ bufsAt s.heap b ∧ ForkHeld s b ∧ s.heap[buf]? = some (some (.list (some e) xs)) ∧
      hi ≤ xs.length ∧ ∀ y ∈ xs, ValOk e y

/-- The value of view cell `a` for a field of shape `e` (M7 part 3): a value of the
kind, or a reference to a cell with a part of the target kind. -/
def FieldVal (s : State) (a : Addr) : EnvF → Prop
  | .val k => ∃ v, s.heap[a]? = some (some v) ∧ ValOk k v
  | .ref k => ∃ (b : Addr) (ps : List Nat) (w : Val), s.heap[a]? = some (some (.ref ⟨b, ps⟩)) ∧
      s.heap[b]? = some (some w) ∧ PartOk k ps w
  | .vref k => ∃ (b : Addr) (ps : List Nat), s.heap[a]? = some (some (.ref ⟨b, ps⟩)) ∧
      VecIn s b ps k
  | .vec _ => True
  | .sref e => ∃ c b : Addr, s.heap[a]? = some (some (.ref ⟨c, []⟩)) ∧ SliceC s c e b

/-- The view cell of a field that is not a `Vec` field has a value. -/
theorem FieldVal.has {s : State} {a : Addr} {e : EnvF} (h : FieldVal s a e)
    (hn : e.isVec = false) : ∃ v, s.heap[a]? = some (some v) := by
  cases e with
  | val k => obtain ⟨v, hv, -⟩ := h; exact ⟨v, hv⟩
  | ref k => obtain ⟨b, ps, w, hv, -⟩ := h; exact ⟨_, hv⟩
  | vref k => obtain ⟨b, ps, hv, -⟩ := h; exact ⟨_, hv⟩
  | vec k => cases hn
  | sref k => obtain ⟨c, b, hv, -⟩ := h; exact ⟨_, hv⟩

/-- The view cell of a reference field holds a reference to a cell with a value. -/
theorem FieldVal.refVal {s : State} {a : Addr} {e : EnvF} (h : FieldVal s a e)
    (hr : e.isRef = true) : ∃ (b : Addr) (ps : List Nat) (w : Val),
      s.heap[a]? = some (some (.ref ⟨b, ps⟩)) ∧ s.heap[b]? = some (some w) := by
  cases e with
  | val k => cases hr
  | ref k => obtain ⟨b, ps, w, hv, hw, -⟩ := h; exact ⟨b, ps, w, hv, hw⟩
  | vref k => obtain ⟨b, ps, hv, w, hw, -⟩ := h; exact ⟨b, ps, w, hv, hw⟩
  | vec k => cases hr
  | sref k => cases hr

/-- `SliceC` depends only on the heap, the capture flags and `ForkHeld`. -/
theorem SliceC.congr {s s' : State} {c b : Addr} {e : VTy} (h : SliceC s c e b)
    (hh : s'.heap = s.heap) (hcp : s'.capture = s.capture)
    (hfh : ForkHeld s b → ForkHeld s' b) : SliceC s' c e b := by
  obtain ⟨h1, buf, lo, hi, xs, h2, h3, h4, h5, h6, h7⟩ := h
  exact ⟨by rw [hcp]; exact h1, buf, lo, hi, xs, by rw [hh]; exact h2, by rw [hh]; exact h3,
    hfh h4, by rw [hh]; exact h5, h6, h7⟩

/-- `FieldVal` depends only on the heap, the capture flags and `ForkHeld`. -/
theorem FieldVal.congr {s s' : State} {a : Addr} {e : EnvF} (h : FieldVal s a e)
    (hh : s'.heap = s.heap) (hcp : s'.capture = s.capture := by
      first | rfl | (unfold withTop; split <;> rfl))
    (hfh : ∀ b, ForkHeld s b → ForkHeld s' b := by fork_held) : FieldVal s' a e := by
  cases e with
  | sref k =>
    obtain ⟨c, b, hv, hs⟩ := h
    exact ⟨c, b, by rw [hh]; exact hv, hs.congr hh hcp (hfh b)⟩
  | _ => first | trivial | simpa only [FieldVal, VecIn, hh] using h

/-- Cell `a` is a capture cell of field `j` of closure `c` that a frame below `f` keeps
(M7 part 4): a closure value that a caller gives as an argument. The cell is not a cell
of `f`; it is a cell of a frame below `f` (not for a capability field, stage SK), or a
capture cell; it holds a value of the
shape of the field, and a reference field points to a cell of a frame below `f`. -/
def KeptBelow (tys : Tys) (s : State) (f : Frame) (c : ClosureId) (j : Nat) (a : Addr) : Prop :=
  (∀ x : LocalId, f.cells[x]? ≠ some (some a)) ∧
  (((∃ w ∈ s.frames.tail, ∃ y : LocalId, w.cellOf y = some a) ∧
    fieldCap (envField tys c j) = false) ∨ s.capture.getD a false = true) ∧
  ∃ e : EnvF, envField tys c j = some e ∧ e.isVec = false ∧ e.isSref = false ∧ FieldVal s a e ∧
    ∀ (b : Addr) (ps : List Nat), e.isRef = true → s.heap[a]? = some (some (.ref ⟨b, ps⟩)) →
      (∀ x : LocalId, f.cells[x]? ≠ some (some b)) ∧
        ∃ w ∈ s.frames.tail, ∃ y : LocalId, w.cellOf y = some b

/-- Cell `a` of field `j` of closure `c`, in the value of function local `l` of frame
`f`, is a cell that a frame below keeps (`KeptBelow`, M7 part 4), or the `ByRef` capture
cell of the field (M7 part 3): a capture cell that holds a reference to a
`Vec`, the value of a receiver local `r` when the closure was made (`VRefAt` or
`VRefBelow`), each target of `r` is a target of `l` and has no owning shape (so the
reference has an empty path, stage O5). Or field `j` holds a `Vec`: the
closure owns the cell (a `ByMove` capture, M7 part 5). -/
def CapOk (tys : Tys) (bd : Body) (s : State) (f : Frame) (i : Cells) (l : LocalId)
    (c : ClosureId) (j : Nat) (a : Addr) : Prop :=
  KeptBelow tys s f c j a ∨ (s.capture.getD a false = true ∧ ∃ (e : VTy) (r : LocalId) (v : Val),
    envField tys c j = some (.vref e) ∧ vrefOf tys bd r = some e ∧
    (∀ x ∈ (targets tys bd).getD r [], x ∈ (targets tys bd).getD l []) ∧
    (∀ x ∈ (targets tys bd).getD r [], ownOf tys bd x = none) ∧
    s.heap[a]? = some (some v) ∧ (VRefAt tys bd s f i r v ∨ VRefBelow tys bd s f r v)) ∨
  (∃ e, envField tys c j = some (.vec e))

/-- `VRefAt` holds for an init state with fewer values. -/
theorem VRefAt.mono {tys : Tys} {bd : Body} {s : State} {f : Frame} {i i' : Cells} {r : LocalId}
    {v : Val} (h : VRefAt tys bd s f i r v) (hi : ∀ y, i'.has y = true → i.has y = true) :
    VRefAt tys bd s f i' r v := by
  obtain ⟨e, x, b, ps, hre, hxt, hxe, hv, hc | ⟨hc, hb⟩⟩ := h
  · exact ⟨e, x, b, ps, hre, hxt, hxe, hv, .inl hc⟩
  · exact ⟨e, x, b, ps, hre, hxt, hxe, hv, .inr ⟨hc, fun hx => hb (hi x hx)⟩⟩

/-- A value that the cell of local `l` can hold: data with no linear id (`NoLin`, M9
step D), the `Vec` of a `Vec` local
(M6 part 4), data or a value of the shape in a local of an owning shape (M6 part 6;
M8: a linear struct is data; stage O2: a value of the shape can hold `Vec` parts), a
function value of a function local, or a task
handle of a task handle local (M10 part 3). -/
def CellVal (tys : Tys) (bd : Body) (l : LocalId) (v : Val) : Prop :=
  (NoLin v ∧ ((vrefOf tys bd l).isSome = true → v = .moved ∨ ∃ p, v = .ref p)) ∨
    ((vecOf tys bd l).isSome = true ∧ ∃ b t, v = .vec b t) ∨
    (∃ k, ownOf tys bd l = some k ∧ ValOk k v) ∨
    (fnOf tys bd l = true ∧ ∃ c cs os h, v = .closure c cs os h) ∨
    (tskOf tys bd l = true ∧ ∃ t, v = .task t)

/-- Local `l` of body `bd` is not a `Vec`, has no owning shape and is not a function
local: the value of its cell has no linear id (M9 step D). -/
def plainL (tys : Tys) (bd : Body) (l : LocalId) : Bool :=
  (vecOf tys bd l).isNone && (ownOf tys bd l).isNone && !fnOf tys bd l && !tskOf tys bd l

mutual
/-- A shape with no linear struct and no task handle in it (stage U1). A `Vec` part is
allowed: the elements of a `Vec` have a flat shape, which has no linear struct. -/
def VTy.linFree : VTy → Bool
  | .tuple ks | .strct _ ks => linFrees ks
  | .enm _ kss => linFreess kss
  | .lin _ _ | .tsk _ => false
  | _ => true
def linFrees : List VTy → Bool
  | [] => true
  | k :: ks => k.linFree && linFrees ks
def linFreess : List (List VTy) → Bool
  | [] => true
  | ks :: kss => linFrees ks && linFreess kss
end

/-- The cell value of local `l` of body `bd` has no linear id outside the buffers of its
`Vec` parts (stage U1): `l` is not a task handle local, and its owning shape has no
linear struct. The unwinder drops such a cell. -/
def unwL (tys : Tys) (bd : Body) (l : LocalId) : Bool :=
  !tskOf tys bd l && (match ownOf tys bd l with
    | some k => k.linFree
    | none => true)

/-- A plain local is a local that the unwinder drops. -/
theorem unwL_of_plainL {tys : Tys} {bd : Body} {l : LocalId} (h : plainL tys bd l = true) :
    unwL tys bd l = true := by
  simp only [plainL, Bool.and_eq_true, Option.isNone_iff_eq_none, Bool.not_eq_true'] at h
  simp [unwL, h.1.1.2, h.2]

/-- A local with a scalar kind is plain. -/
theorem plainL_of_kind {tys : Tys} {bd : Body} {l : LocalId} {k : VTy}
    (h : kindOf tys bd l = some k) : plainL tys bd l = true := by
  simp [plainL, vecOf_of_kind h, ownOf_of_kind h, fnOf_of_kind h, tskOf_of_kind h]

/-- No value of a shape is `.moved` or a reference. -/
theorem valOk_not_moved {k : VTy} {v : Val} (h : ValOk k v) :
    v ≠ .moved ∧ ∀ p, v ≠ .ref p := by
  refine ⟨fun e => ?_, fun p e => ?_⟩ <;> subst e <;> cases k <;> simp [ValOk] at h

/-- `CellVal` of a value with no linear id, for a local that is not a receiver. -/
theorem cellVal_of {tys : Tys} {bd : Body} {l : LocalId} {v : Val} (h : NoLin v)
    (hv : vrefOf tys bd l = none) : CellVal tys bd l v :=
  .inl ⟨h, fun h' => by rw [hv] at h'; cases h'⟩

/-- A cell of a new local holds `.moved`. -/
theorem cellVal_moved {tys : Tys} {bd : Body} {l : LocalId} : CellVal tys bd l .moved :=
  .inl ⟨noLin_moved, fun _ => .inl rfl⟩

/-- A cell can hold a reference. -/
theorem cellVal_ref {tys : Tys} {bd : Body} {l : LocalId} (p : Ptr) : CellVal tys bd l (.ref p) :=
  .inl ⟨by unfold NoLin; cases flatDepth <;> trivial, fun _ => .inr ⟨p, rfl⟩⟩

/-- A cell value of a local with a kind. -/
theorem cellVal_valOk {tys : Tys} {bd : Body} {l : LocalId} {k : VTy} {v : Val}
    (hk : kindOf tys bd l = some k) (hr : ValOk k v) : CellVal tys bd l v :=
  cellVal_of (noLin_of_valOk' hr (kindOf_depth hk)) (vrefOf_of_kind hk)

/-- A cell value of a local that is not a task handle local is not a task handle. -/
theorem CellVal.notTask {tys : Tys} {bd : Body} {l : LocalId} {v : Val}
    (h : CellVal tys bd l v) (ht : tskOf tys bd l = false) : ∀ t, v ≠ .task t := by
  intro t e
  subst e
  rcases h with ⟨h, -⟩ | ⟨_, b, _, hb⟩ | ⟨k, hk, h⟩ | ⟨_, c, cs, os, e, he⟩ | ⟨h, -⟩
  · simp [NoLin, NoLinD] at h
  · cases hb
  · have := (ownOf_spec hk).1
    cases k <;> simp [ValOk, VTy.isAgg] at h this
  · cases he
  · rw [ht] at h; cases h

/-- A cell value of a local that is not a `Vec`, has no owning shape and is not a
function local is data. -/
theorem CellVal.flat {tys : Tys} {bd : Body} {l : LocalId} {v : Val}
    (h : CellVal tys bd l v) (hn : vecOf tys bd l = none) (_ho : ownOf tys bd l = none)
    (hf : fnOf tys bd l = false) (ht : tskOf tys bd l = false) : Flat v := by
  rcases h with ⟨h, -⟩ | ⟨h, _⟩ | ⟨k, hk, -⟩ | ⟨h, _⟩ | ⟨h, _⟩
  · exact h.flat
  · rw [hn] at h; cases h
  · rw [_ho] at hk; cases hk
  · rw [hf] at h; cases h
  · rw [ht] at h; cases h

/-- A cell value of a local that is not a `Vec`, has no owning shape and is not a
function local has no linear id (M9 step D). -/
theorem CellVal.noLin {tys : Tys} {bd : Body} {l : LocalId} {v : Val}
    (h : CellVal tys bd l v) (hn : vecOf tys bd l = none) (ho : ownOf tys bd l = none)
    (hf : fnOf tys bd l = false) (ht : tskOf tys bd l = false) : NoLin v := by
  rcases h with ⟨h, -⟩ | ⟨h, _⟩ | h | ⟨h, _⟩ | ⟨h, _⟩
  · exact h
  · rw [hn] at h; cases h
  · obtain ⟨k, hk, -⟩ := h; rw [ho] at hk; cases hk
  · rw [hf] at h; cases h
  · rw [ht] at h; cases h

/-- A cell value of a linear struct local is data (M8): the shape of the local has no
`Vec` part. -/
theorem CellVal.flat' {tys : Tys} {bd : Body} {l : LocalId} {v : Val} {k : VTy}
    (h : CellVal tys bd l v) (hl : linOf tys bd l = some k) : Flat v := by
  have ho := (linOf_own hl).1
  rcases h with ⟨h, -⟩ | ⟨h, _⟩ | ⟨k', hk, h⟩ | ⟨h, _⟩ | ⟨h, _⟩
  · exact h.flat
  · rw [vecOf_of_own ho] at h; cases h
  · rw [ho] at hk; cases hk; exact flat_of_linOf hl h
  · rw [fnOf_of_own ho] at h; cases h
  · rw [tskOf_of_own ho] at h; cases h

theorem keptL_of_capL {bd : Body} {c : ClosureId} {x : LocalId} (h : capL bd c x = true) :
    keptL bd x = true := by
  simp only [capL, keptL, Array.any_eq_true] at h ⊢
  obtain ⟨k, hk, j, hj, h⟩ := h
  refine ⟨k, hk, j, hj, ?_⟩
  split at h
  · rename_i heq
    rw [heq]; simp only [Bool.and_eq_true] at h; exact h.2
  · cases h

/-- No local with a value in init state `i` can hold a closure that captures `x` (M7
part 2): the check of `Live x` and `Dead x`, which end the cell or the value of `x`. -/
def capFree (tys : Tys) (bd : Body) (i : Cells) (x : LocalId) : Bool :=
  (List.range i.size).all fun l => !(i.has l && fnOf tys bd l) ||
    ((fnSrcs tys bd).getD l []).all fun src => match src with
      | .clo c => !capL bd c x
      | .item _ => true

theorem lt_of_has {u : Cells} {l : LocalId} (h : u.has l = true) : l < u.size := by
  rcases Nat.lt_or_ge l u.size with h' | h'
  · exact h'
  · rw [Cells.has] at h; simp [Array.getD, Nat.not_lt.mpr h'] at h

/-- Init state `i` keeps the captured locals of its closure values (M7 part 2): if a
local with a value can hold closure `c`, each local that a closure aggregate of `c`
captures has a value. The check of the init annotation of each block. -/
def keptClosed (tys : Tys) (bd : Body) (i : Cells) : Bool :=
  (List.range i.size).all fun l => !(i.has l && fnOf tys bd l) ||
    ((fnSrcs tys bd).getD l []).all fun src => match src with
      | .clo c => (List.range i.size).all fun x => !capL bd c x || i.has x
      | .item _ => true

theorem fnVal_clo {S : List FnSrc} {v : Val} {c : ClosureId} (hv : FnVal S v)
    (hex : ∃ cs os e, v = .closure c cs os e) : FnSrc.clo c ∈ S := by
  obtain ⟨cs, os, e, rfl⟩ := hex
  rcases hv with ⟨f, hf, -⟩ | ⟨c', cs', os', e', he, hm⟩
  · cases hf
  · cases he; exact hm

theorem keptClosed_has {tys : Tys} {bd : Body} {i : Cells} {l x : LocalId} {c : ClosureId}
    (h : keptClosed tys bd i = true) (hl : i.has l = true) (hfl : fnOf tys bd l = true)
    (hm : FnSrc.clo c ∈ (fnSrcs tys bd).getD l []) (hc : capL bd c x = true) (hx : x < i.size) :
    i.has x = true := by
  simp only [keptClosed, List.all_eq_true, List.mem_range] at h
  have h1 := h l (lt_of_has hl)
  simp only [hl, hfl, Bool.and_self, Bool.not_true, Bool.false_or, List.all_eq_true] at h1
  have h2 := h1 _ hm
  simp only [List.all_eq_true, List.mem_range] at h2
  have h3 := h2 x hx
  simpa [hc] using h3

/-- A closure value of a local with a value does not capture a local of `capFree`. -/
theorem capFree_ne {tys : Tys} {bd : Body} {i : Cells} {x l y : LocalId} {c : ClosureId}
    {v : Val} (hcf : capFree tys bd i x = true) (hl : i.has l = true)
    (hfl : fnOf tys bd l = true) (hv : FnVal ((fnSrcs tys bd).getD l []) v)
    (hex : ∃ cs os e, v = .closure c cs os e) (hc : capL bd c y = true) : y ≠ x := by
  rintro rfl
  obtain ⟨cs, os, e, rfl⟩ := hex
  rcases hv with ⟨f, hf, -⟩ | ⟨c', cs', os', e', he, hm⟩
  · cases hf
  · cases he
    simp only [capFree, List.all_eq_true, List.mem_range] at hcf
    have h := hcf l (lt_of_has hl)
    simp only [hl, hfl, Bool.and_self, Bool.not_true, Bool.false_or, List.all_eq_true] at h
    have := h _ hm
    simp [hc] at this

/-- Local `l` of body `bd` is the environment local of a closure body. -/
def isEnvL (bd : Body) (l : LocalId) : Bool :=
  match bd.locals[l]?.map (·.kind) with
  | some LocalKind.Env => true
  | _ => false

/-- The cell state `c` with no environment local (M7 part 1: the frame of a closure body
has a view, not a cell, for its environment local). -/
def envClear (bd : Body) (c : Cells) : Cells := c.mapIdx fun l x => x && !isEnvL bd l

theorem envClear_size (bd : Body) (c : Cells) : (envClear bd c).size = c.size := by
  simp [envClear]

theorem envClear_has (bd : Body) (c : Cells) (l : LocalId) :
    (envClear bd c).has l = (c.has l && !isEnvL bd l) := by
  simp only [envClear, Cells.has, Array.getD_eq_getD_getElem?, Array.getElem?_mapIdx]
  cases c[l]? <;> simp

theorem envClear_noEnv {bd : Body} {c : Cells} {l : LocalId} (h : (envClear bd c).has l = true) :
    isEnvL bd l = false := by
  rw [envClear_has] at h; simp at h; exact h.2

theorem sub_envClear {bd : Body} {t c : Cells} (h : Cells.Sub t c)
    (hn : ∀ l, t.has l = true → isEnvL bd l = false) : Cells.Sub t (envClear bd c) := by
  refine ⟨by rw [envClear_size]; exact h.1, fun i hi ht => ?_⟩
  rw [envClear_has, h.2 i hi ht]
  have : t.has i = true := by simp [Cells.has, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi, ht]
  simp [hn i this]

theorem envClear_sub (bd : Body) (c : Cells) : Cells.Sub (envClear bd c) c := by
  refine ⟨envClear_size bd c, fun i hi ht => ?_⟩
  have : (envClear bd c).has i = true := by
    simp [Cells.has, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi, ht]
  rw [envClear_has] at this; simp at this; exact this.1

/-- Each upvar local of frame `f` of body `bd` with a cell is lent (`Frame.lent`): its cell
is a cell of the site (stage MM-g). Only a lend gives a cell to an upvar local. -/
def UpLent (bd : Body) (f : Frame) : Prop :=
  ∀ (l : LocalId) (a : Addr), upvarL bd l = true → f.cells[l]? = some (some a) → l ∈ f.lent

/-- The environments of frame `f` of body `bd`: no copy environment, and a local with a
view is an environment local with no cell (M7 part 1: the frame of a closure body with
no capture has a view with no cell for its environment local). Each upvar local with a
cell is lent (`UpLent`, stage MM-g). -/
def EnvOk (bd : Body) (f : Frame) : Prop :=
  f.copyEnvs = [] ∧ (∀ l, f.views.lookup l ≠ none → isEnvL bd l = true ∧
    ∀ a, f.cells[l]? ≠ some (some a)) ∧ UpLent bd f

theorem EnvOk.nil {bd : Body} {f : Frame} (hc : f.copyEnvs = []) (hv : f.views = [])
    (hu : UpLent bd f) : EnvOk bd f :=
  ⟨hc, fun l h => by rw [hv] at h; exact absurd rfl h, hu⟩

/-- A change of the cells that gives no cell to a local with a view, and no new cell to
an upvar local, keeps `EnvOk`. -/
theorem EnvOk.cells {bd : Body} {f g : Frame} (h : EnvOk bd f) (hc : g.copyEnvs = f.copyEnvs)
    (hv : g.views = f.views)
    (hn : ∀ l a, g.cells[l]? = some (some a) → f.views.lookup l ≠ none →
      f.cells[l]? = some (some a) ∨ isEnvL bd l = false)
    (hup : ∀ l a, g.cells[l]? = some (some a) → upvarL bd l = true → f.cells[l]? = some (some a))
    (hle : ∀ l ∈ f.lent, l ∈ g.lent) : EnvOk bd g := by
  refine ⟨hc ▸ h.1, fun l hl => ?_, fun l a hu ha => hle l (h.2.2 l a hu (hup l a ha hu))⟩
  rw [hv] at hl
  obtain ⟨he, hna⟩ := h.2.1 l hl
  refine ⟨he, fun a ha => ?_⟩
  rcases hn l a ha hl with h' | h'
  · exact hna a h'
  · rw [he] at h'; cases h'

/-- The number of fields of the environment of body `bd`: of its closure, for a closure
body (M7 part 2). -/
def envSizeB (tys : Tys) (bd : Body) : Nat :=
  match bd.kind with
  | .Closure c => envSize tys c
  | _ => 0

/-- The kind of field `j` of the environment of body `bd` (M7 part 2). -/
def envKindB (tys : Tys) (bd : Body) (j : Nat) : Option VTy :=
  match bd.kind with
  | .Closure c => envKind tys c j
  | _ => none

/-- The shape of field `j` of the environment of body `bd` (M7 part 3). -/
def envFieldB (tys : Tys) (bd : Body) (j : Nat) : Option EnvF :=
  match bd.kind with
  | .Closure c => envField tys c j
  | _ => none

/-- A field with a flat kind has that value shape. -/
theorem envFieldB_of_kindB {tys : Tys} {bd : Body} {j : Nat} {k : VTy}
    (h : envKindB tys bd j = some k) : envFieldB tys bd j = some (.val k) := by
  unfold envKindB at h
  unfold envFieldB
  split at h
  · simp [envField, h]
  · cases h

/-- The target kind of field `j` of the environment of body `bd`, for a reference field
(M7 part 3). -/
def envRefB (tys : Tys) (bd : Body) (j : Nat) : Option VTy :=
  match envFieldB tys bd j with
  | some (.ref k) => some k
  | _ => none

/-- The views of frame `f` of body `bd` in state `s` (M7 part 2): each environment local
has a view, with one cell for each field of the environment, and the cell of field `j`
holds a value of the shape of the field (`FieldVal`). -/
structure ViewVals (tys : Tys) (bd : Body) (s : State) (f : Frame) : Prop where
  has : ∀ l, isEnvL bd l = true → f.views.lookup l ≠ none
  /-- Only an environment local has a view (an upvar local of the fragment has a cell). -/
  keys : ∀ l caps, f.views.lookup l = some caps → isEnvL bd l = true
  vals : ∀ l caps, f.views.lookup l = some caps → caps.size = envSizeB tys bd ∧
    ∀ (j : Nat) (hj : j < caps.size), ∃ e : EnvF, envFieldB tys bd j = some e ∧
      FieldVal s caps[j] e

/-- Each continuation local of frame `f` with a value holds `.kont k`, and `k` is a
continuation of state `s` (M9). -/
def KontsAt (tys : Tys) (bd : Body) (s : State) (f : Frame) (i : Cells) : Prop :=
  ∀ l : LocalId, i.has l = true → kontOf tys bd l = true →
    ∃ (a : Addr) (k : Nat), f.cells[l]? = some (some a) ∧ s.heap[a]? = some (some (.kont k)) ∧
      k < s.conts.size ∧ KMine s k

/-- Task `t` comes after the current task, and its record is the record of a child of a
scope (M10 part 3, step 3f). -/
def ChildT (s : State) (t : Nat) : Prop :=
  s.cur < t ∧ ∃ x : Weft.Sem.Task, s.tasks[t]? = some x ∧ x.scope ≠ none

/-- The task that a handle names: a child (`ChildT`) of a scope of the current task (stage
X4: a `join` of a child that failed marks this scope). -/
def ResT (s : State) (t : Nat) : Prop :=
  ChildT s t ∧ ∃ (x : Weft.Sem.Task) (sid : Nat) (sc : Weft.Sem.ScopeRec),
    s.tasks[t]? = some x ∧ x.scope = some sid ∧ s.scopes[sid]? = some sc ∧ sc.owner = s.cur

/-- The record of task `t` has the ghost shape `k` (stage SR): a handle of a local of shape
`tsk k'` names a task whose body gives a result of shape `k'`. -/
def ShapeT (s : State) (t : Nat) (k : Option VTy) : Prop :=
  ∃ x : Weft.Sem.Task, s.tasks[t]? = some x ∧ x.shape = k

/-- `ResT`, and the record has the ghost shape `k` (stage SR). -/
def ResTS (s : State) (t : Nat) (k : Option VTy) : Prop := ResT s t ∧ ShapeT s t k

/-- The task handle locals of frame `f` (M10 part 3): each one with a value holds a task
handle, and a cell of a task handle local that holds a task handle is a cell of the cell
state `c` (so a `Return`, where only the result has a cell in `c`, drops no handle). The
cell of a task handle local holds a flat value or a task handle (so a store to it drops
no buffer). -/
structure TsksAt (tys : Tys) (bd : Body) (s : State) (f : Frame) (c i : Cells) : Prop where
  held : ∀ l : LocalId, i.has l = true → tskOf tys bd l = true →
    ∃ (a : Addr) (t : Nat), f.cells[l]? = some (some a) ∧ s.heap[a]? = some (some (.task t))
  cell : ∀ (l : LocalId) (a : Addr) (t : Nat), tskOf tys bd l = true → f.cells[l]? = some (some a) →
    s.heap[a]? = some (some (.task t)) → c.has l = true
  val : ∀ (l : LocalId) (a : Addr) (v : Val), tskOf tys bd l = true →
    f.cells[l]? = some (some a) → s.heap[a]? = some (some v) → Flat v ∨ ∃ t, v = .task t
  /-- A task handle names a task after the current task, with a record of a child of a
  scope (step 3f). -/
  res : ∀ (l : LocalId) (a : Addr) (t : Nat), tskOf tys bd l = true → f.cells[l]? = some (some a) →
    s.heap[a]? = some (some (.task t)) → ResTS s t (tskShape tys bd l)

/-- Each task record of `s` stays in `s'` with its scope and its ghost shape (M10 part 3,
step 3f; stage SR). -/
def TasksOld (s s' : State) : Prop :=
  ∀ (t : Nat) (x : Weft.Sem.Task), s.tasks[t]? = some x →
    ∃ x' : Weft.Sem.Task, s'.tasks[t]? = some x' ∧ x'.scope = x.scope ∧ x'.shape = x.shape

/-- Each task record of `s` stays in `s'` with its scope, and `s'` has no new task
record (M10 part 3, step 3f). -/
def TasksKeep (s s' : State) : Prop :=
  TasksOld s s' ∧ ∀ t : Nat, s.tasks.size ≤ t → s'.tasks[t]? = none

theorem TasksOld.trans {s1 s2 s3 : State} (h1 : TasksOld s1 s2) (h2 : TasksOld s2 s3) :
    TasksOld s1 s3 := fun t x h => by
  obtain ⟨x2, e2, o2, p2⟩ := h1 t x h
  obtain ⟨x3, e3, o3, p3⟩ := h2 t x2 e2
  exact ⟨x3, e3, o3.trans o2, p3.trans p2⟩

theorem TasksKeep.of_eq {s s' : State} (ht : s'.tasks = s.tasks) : TasksKeep s s' :=
  ⟨fun _ x h => ⟨x, by rw [ht]; exact h, rfl, rfl⟩, fun t ht' => by rw [ht]; simp [ht']⟩

theorem TasksKeep.of_map {s s' : State}
    (h : ∀ k : Nat, (s'.tasks[k]?).map (fun x : Weft.Sem.Task => (x.scope, x.shape)) =
      (s.tasks[k]?).map (fun x : Weft.Sem.Task => (x.scope, x.shape))) : TasksKeep s s' := by
  refine ⟨fun t x hx => ?_, fun t ht => ?_⟩
  · have e := h t
    rw [hx] at e
    cases h' : s'.tasks[t]? with
    | none => rw [h'] at e; cases e
    | some x' =>
      rw [h'] at e; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at e
      exact ⟨x', rfl, e.1, e.2⟩
  · have e := h t
    have hn : s.tasks[t]? = none := by simp [ht]
    rw [hn] at e
    cases h' : s'.tasks[t]? with
    | none => rfl
    | some x' => rw [h'] at e; cases e

theorem TasksKeep.trans {s1 s2 s3 : State} (h1 : TasksKeep s1 s2) (h2 : TasksKeep s2 s3) :
    TasksKeep s1 s3 := by
  refine ⟨h1.1.trans h2.1, fun t ht => ?_⟩
  cases e : s2.tasks[t]? with
  | none =>
    have hsz : s2.tasks.size ≤ t := by
      cases Nat.lt_or_ge t s2.tasks.size with
      | inl hl => simp [hl] at e
      | inr hl => exact hl
    exact h2.2 t hsz
  | some x => rw [h1.2 t ht] at e; cases e

/-- The default proof that the task records stay. -/
syntax "tasks_same" : tactic
macro_rules
  | `(tactic| tasks_same) => `(tactic| first
    | rfl
    | (simp (config := { zetaDelta := true }) [tasks_withTop, tasks_dropBufs, allocState, freeState, storeCell]; done)
    | (simp_all [tasks_withTop, tasks_dropBufs]; done))

theorem TasksKeep.of_scopes {s s' : State}
    (h : s'.tasks.map (fun x : Weft.Sem.Task => (x.scope, x.shape)) =
      s.tasks.map (fun x : Weft.Sem.Task => (x.scope, x.shape))) : TasksKeep s s' :=
  TasksKeep.of_map fun k => by
    have e := congrArg (fun a => a[k]?) h
    simp only [Array.getElem?_map] at e
    exact e

/-- The default proof that the task records stay with their scopes. -/
syntax "tasks_keep" : tactic
macro_rules
  | `(tactic| tasks_keep) => `(tactic| first
    | exact TasksKeep.of_eq (by tasks_same)
    | exact TasksKeep.of_scopes (by simp_all; done)
    | exact TasksKeep.of_map (fun k => by simp_all [Array.getElem?_modify]; done))

theorem TasksKeep.old {s s' : State} (h : TasksKeep s s') : TasksOld s s' := h.1

/-- The scopes of `s` stay in `s'` with their owners and their handlers, the current task stays, and the task
records stay with their scopes (M10 part 3). -/
def ScopesKeep (s s' : State) : Prop :=
  s.scopes.size ≤ s'.scopes.size ∧ s'.cur = s.cur ∧
    (∀ (x : Nat) (sc : Weft.Sem.ScopeRec), s.scopes[x]? = some sc →
      ∃ sc' : Weft.Sem.ScopeRec, s'.scopes[x]? = some sc' ∧ sc'.owner = sc.owner ∧ sc'.henv = sc.henv) ∧
    TasksOld s s'

theorem ScopesKeep.refl (s : State) : ScopesKeep s s :=
  ⟨Nat.le_refl _, rfl, fun _ sc h => ⟨sc, h, rfl, rfl⟩, (TasksKeep.of_eq rfl).old⟩

theorem ScopesKeep.of_eq {s s' : State} (hs : s'.scopes = s.scopes) (hc : s'.cur = s.cur)
    (ht : TasksKeep s s' := by tasks_keep) : ScopesKeep s s' :=
  ⟨by rw [hs]; exact Nat.le_refl _, hc, fun _ sc h => ⟨sc, by rw [hs]; exact h, rfl, rfl⟩, ht.old⟩

theorem ScopesKeep.of_eqT {s s' : State} (hs : s'.scopes = s.scopes) (hc : s'.cur = s.cur)
    (ht : TasksKeep s s') : ScopesKeep s s' :=
  ⟨by rw [hs]; exact Nat.le_refl _, hc, fun _ sc h => ⟨sc, by rw [hs]; exact h, rfl, rfl⟩, ht.old⟩

/-- The default proof of `ScopesKeep` (its rules are below). -/
syntax "scopes_le" : tactic

theorem ScopesKeep.trans {s1 s2 s3 : State} (h1 : ScopesKeep s1 s2) (h2 : ScopesKeep s2 s3) :
    ScopesKeep s1 s3 := by
  refine ⟨Nat.le_trans h1.1 h2.1, h2.2.1.trans h1.2.1, fun x sc h => ?_, h1.2.2.2.trans h2.2.2.2⟩
  obtain ⟨sc2, e2, o2, p2⟩ := h1.2.2.1 x sc h
  obtain ⟨sc3, e3, o3, p3⟩ := h2.2.2.1 x sc2 e2
  exact ⟨sc3, e3, o3.trans o2, p3.trans p2⟩

/-- A new scope at the end of the table keeps the scopes. -/
theorem ScopesKeep.push {s s' : State} {r : Weft.Sem.ScopeRec} (hs : s'.scopes = s.scopes.push r)
    (hc : s'.cur = s.cur) (ht : s'.tasks = s.tasks := by tasks_same) : ScopesKeep s s' := by
  refine ⟨by rw [hs]; simp, hc, fun x sc h => ⟨sc, ?_, rfl, rfl⟩, (TasksKeep.of_eq ht).old⟩
  rw [hs, Array.getElem?_push]
  have : x ≠ s.scopes.size := fun e => by subst e; simp at h
  simp [this, h]

/-- `ResT` stays when the scopes and the task records stay. -/
theorem ResT.keep {s s' : State} {t : Nat} (h : ResT s t) (hsc : ScopesKeep s s') : ResT s' t := by
  obtain ⟨⟨hlt, x, hx, hs⟩, x1, sid, sc, hx1, hs1, hsc1, ho⟩ := h
  rw [hx] at hx1; cases hx1
  obtain ⟨x', hx', hs', -⟩ := hsc.2.2.2 t x hx
  obtain ⟨sc', h1, h2, -⟩ := hsc.2.2.1 sid sc hsc1
  exact ⟨⟨by rw [hsc.2.1]; exact hlt, x', hx', by rw [hs']; exact hs⟩, x', sid, sc', hx',
    hs'.trans hs1, h1, by rw [h2, hsc.2.1]; exact ho⟩

/-- A task record has one shape. -/
theorem ShapeT.uniq {s : State} {t : Nat} {k k' : Option VTy} (h : ShapeT s t k)
    (h' : ShapeT s t k') : k = k' := by
  obtain ⟨x, hx, rfl⟩ := h
  obtain ⟨x', hx', rfl⟩ := h'
  rw [hx] at hx'; cases hx'; rfl

theorem ShapeT.old {s s' : State} {t : Nat} {k : Option VTy} (h : ShapeT s t k) (ho : TasksOld s s') :
    ShapeT s' t k := by
  obtain ⟨x, hx, hk⟩ := h
  obtain ⟨x', hx', -, hk'⟩ := ho t x hx
  exact ⟨x', hx', hk'.trans hk⟩

theorem ShapeT.keep {s s' : State} {t : Nat} {k : Option VTy} (h : ShapeT s t k)
    (hsc : ScopesKeep s s') : ShapeT s' t k := h.old hsc.2.2.2

theorem ResTS.keep {s s' : State} {t : Nat} {k : Option VTy} (h : ResTS s t k)
    (hsc : ScopesKeep s s') : ResTS s' t k := ⟨h.1.keep hsc, h.2.keep hsc⟩

/-- Each scope capability local with a value holds a scope of the state whose owner is
the current task (M10 part 3), with the handlers of the frame (stage X4: a child that failed
fails with these handlers). -/
def ScpsAt (tys : Tys) (bd : Body) (s : State) (f : Frame) (i : Cells) : Prop :=
  ∀ l : LocalId, i.has l = true → scpOf tys bd l = true →
    ∃ (a : Addr) (sid : Nat), f.cells[l]? = some (some a) ∧
      s.heap[a]? = some (some (.scope sid)) ∧
      ∃ sc : Weft.Sem.ScopeRec, s.scopes[sid]? = some sc ∧ sc.owner = s.cur ∧ sc.henv = f.henv


/-- The state `c` with no upvar local: an upvar local gets its cell from the site after
the frame is made (`bindsFor`, M10). -/
def upClear (bd : Body) (c : Cells) : Cells := c.mapIdx fun l x => x && !upvarL bd l

theorem upClear_size (bd : Body) (c : Cells) : (upClear bd c).size = c.size := by
  simp [upClear]

theorem upClear_has (bd : Body) (c : Cells) (l : LocalId) :
    (upClear bd c).has l = (c.has l && !upvarL bd l) := by
  simp only [upClear, Cells.has, Array.getD_eq_getD_getElem?, Array.getElem?_mapIdx]
  cases c[l]? <;> simp

theorem sub_upClear {bd : Body} {t c : Cells} (h : Cells.Sub t c)
    (hn : ∀ l, t.has l = true → upvarL bd l = false) : Cells.Sub t (upClear bd c) := by
  refine ⟨by rw [upClear_size]; exact h.1, fun i hi ht => ?_⟩
  have hti : t.has i = true := by
    simp [Cells.has, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi, ht]
  have hc : c.has i = true := h.2 i hi ht
  have : (upClear bd c).has i = true := by rw [upClear_has, hc, hn i hti]; rfl
  have hci : i < (upClear bd c).size := by rw [upClear_size]; exact h.1 ▸ hi
  simpa [Cells.has, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hci] using this

/-- With no upvar local, `upClear` changes nothing. -/
theorem upClear_noUp {bd : Body} (h : ∀ l, upvarL bd l = false) (c : Cells) : upClear bd c = c := by
  apply Array.ext
  · simp [upClear]
  · intro j h1 h2
    simp [upClear, h j]

/-- A local that keeps its cell at `Dead` (`Body.foreign`) is not an upvar local. -/
theorem upvarL_of_foreign {bd : Body} {l : LocalId} (h : bd.foreign l = false) :
    upvarL bd l = false := by
  unfold Body.foreign Body.localKind? at h
  unfold upvarL
  revert h
  generalize bd.locals[l]?.map (·.kind) = k
  intro h
  rcases k with _ | k
  · rfl
  · cases k <;> simp_all

theorem upvarL_of_lentOf {bd : Body} {binds : List (LocalId × Bind)} {l : LocalId}
    (h : l ∈ lentOf bd binds) : upvarL bd l = true := by
  simp only [lentOf, List.mem_filter, Bool.and_eq_true] at h
  obtain ⟨-, h1, -⟩ := h
  unfold upvarL
  revert h1
  generalize bd.locals[l]?.map (·.kind) = k
  rcases k with _ | k
  · simp
  · cases k <;> simp

/-- A lent local `l` of frame `f` (`Frame.lent`) holds a cell of a frame below `f`: the
cell of the source local of the upvar local in the site. -/
def LentOk (s : State) (f : Frame) (l : LocalId) : Prop :=
  ∃ a, f.cells[l]? = some (some a) ∧ ∃ w ∈ s.frames.tail, ∃ l', w.cellOf l' = some a

theorem lent_mono {bd : Body} {s s' : State} {f g : Frame}
    (h : ∀ l ∈ f.lent, upvarL bd l = true ∧ LentOk s f l) (ht : TailSub s s')
    (hl : g.lent = f.lent) (hc : ∀ l ∈ f.lent, g.cells[l]? = f.cells[l]?) :
    ∀ l ∈ g.lent, upvarL bd l = true ∧ LentOk s' g l := by
  intro l hm
  rw [hl] at hm
  obtain ⟨hu, a, ha, hw⟩ := h l hm
  exact ⟨hu, a, by rw [hc l hm]; exact ha, ht a hw⟩

/-- Local `x` has a shape with a `Vec` part: a `Vec` local or an owning local. -/
def HeavyL (tys : Tys) (bd : Body) (x : LocalId) : Prop :=
  (vecOf tys bd x).isSome = true ∨ (ownOf tys bd x).isSome = true

theorem not_heavyL {tys : Tys} {bd : Body} {x : LocalId} (hv : vecOf tys bd x = none)
    (ho : ownOf tys bd x = none) : ¬ HeavyL tys bd x := by
  rintro (h | h) <;> simp_all

/-- Value `v` of iterator local `r` over the elements of shape `itrOf` is good (stage E2):
an iterator over the buffer `buf` of the `Vec` at path `ps` of cell `b`. The value of `b`
has a heavy shape. Cell `b` is the cell of a target `x` of `r` in frame `f`, or a cell of a
frame below `f`. So the buffer is not free. The fact has no bound for the index: the machine
reads the length at each step. -/
def ItrAt (tys : Tys) (bd : Body) (s : State) (f : Frame) (r : LocalId) (v : Val) : Prop :=
  ∃ (e : VTy) (b buf : Addr) (ps : List Nat) (w : Val) (j hi : Nat), itrOf tys bd r = some e ∧
    v = .iter (.elems buf j hi) ∧ s.heap[b]? = some (some w) ∧
    (∃ k0 : VTy, k0.heavy ∧ ValOk k0 w) ∧ w.get? ps = some (.vec buf (some e)) ∧
    ((∃ x : LocalId, x ∈ (targets tys bd).getD r [] ∧ f.cells[x]? = some (some b) ∧
        HeavyL tys bd x) ∨
      ((∀ x : LocalId, f.cells[x]? ≠ some (some b)) ∧
        ∃ w ∈ s.frames.tail, ∃ l : LocalId, w.cellOf l = some b))

/-- Each iterator local over elements with a value holds a good iterator (`ItrAt`). -/
def ItrsAt (tys : Tys) (bd : Body) (s : State) (f : Frame) (i : Cells) : Prop :=
  ∀ r : LocalId, i.has r = true → (itrOf tys bd r).isSome = true →
    ∃ (a : Addr) (v : Val), f.cells[r]? = some (some a) ∧ s.heap[a]? = some (some v) ∧
      ItrAt tys bd s f r v

/-- Cell `c` of frame `f` holds a slice of a buffer of the cell `b` of a parent task
(`SliceC`), and `b` is not a cell of frame `f` (stage C2). -/
def SliceAt (s : State) (f : Frame) (c : Addr) (e : VTy) : Prop :=
  ∃ b : Addr, SliceC s c e b ∧ ∀ x : LocalId, f.cells[x]? ≠ some (some b)

/-- Each slice reference local with a value holds a reference to a capture cell with a
slice of a buffer of a parent task (`SliceAt`, stage C2). -/
def SRefsAt (tys : Tys) (bd : Body) (s : State) (f : Frame) (i : Cells) : Prop :=
  ∀ (r : LocalId) (e : VTy), i.has r = true → srefOf tys bd r = some e →
    ∃ (a c : Addr), f.cells[r]? = some (some a) ∧ s.heap[a]? = some (some (.ref ⟨c, []⟩)) ∧
      SliceAt s f c e

/-- The frame invariant. -/
structure FrameInv (tys : Tys) (bd : Body) (s : State) (f : Frame) (c i : Cells) : Prop where
  top : TopIs s f
  noEnv : EnvOk bd f
  /-- Each cell has a value that the local can hold. A cell with a `kept` mark is the
  cell of a local that a closure of the body keeps, or of a plain local (`plainL`, step
  K1): a closure of a scope body can keep a lent cell of the site, and the value of a
  plain local has no linear id, so a cell that stays in the heap is not a fault. -/
  live : ∀ (l : LocalId) (a : Addr), f.cells[l]? = some (some a) →
    (s.kept.getD a false = false ∨ keptL bd l = true ∨ plainL tys bd l = true) ∧
      ∃ v, s.heap[a]? = some (some v) ∧ CellVal tys bd l v
  distinct : ∀ (l₁ l₂ : LocalId) (a : Addr), f.cells[l₁]? = some (some a) → f.cells[l₂]? = some (some a) → l₁ = l₂
  cell : ∀ l : LocalId, c.has l = true → ∃ a : Addr, f.cells[l]? = some (some a)
  init : ∀ l : LocalId, i.has l = true → refKindOf tys bd l = none → vecOf tys bd l = none →
    vrefOf tys bd l = none → ownOf tys bd l = none → fnOf tys bd l = false →
    kontOf tys bd l = false → scpOf tys bd l = false → tskOf tys bd l = false →
    itrOf tys bd l = none → srefOf tys bd l = none →
    ∃ (a : Addr) (v : Val) (k : VTy), f.cells[l]? = some (some a) ∧
    s.heap[a]? = some (some v) ∧ kindOf tys bd l = some k ∧ ValOk k v
  /-- Each reference local with a value holds a good reference (`RefAt`). -/
  refs : ∀ l : LocalId, i.has l = true → (refKindOf tys bd l).isSome = true →
    ∃ (a : Addr) (v : Val), f.cells[l]? = some (some a) ∧ s.heap[a]? = some (some v) ∧
      RefAt tys bd s f l v
  /-- The `kept` table is not longer than the heap, so a new cell is not kept. -/
  ksz : s.kept.size ≤ s.heap.size
  /-- The frame, the cell state and the init state have a slot for each local. -/
  fsz : f.cells.size = i.size
  csz : c.size = i.size
  /-- The buffers of the cells of all frames (M6 part 4). -/
  own : OwnInv s
  /-- Each `Vec` local with a value holds a `Vec` (M6 part 4) with the ghost tag of its
  element shape (stage E1). -/
  vecs : ∀ l : LocalId, i.has l = true → (vecOf tys bd l).isSome = true →
    ∃ (a b : Addr), f.cells[l]? = some (some a) ∧
      s.heap[a]? = some (some (.vec b (vecOf tys bd l)))
  /-- Each receiver local with a value holds a good reference (`VRefAt`, M6 part 4). -/
  vrefs : ∀ r : LocalId, i.has r = true → (vrefOf tys bd r).isSome = true →
    ∃ (a : Addr) (v : Val), f.cells[r]? = some (some a) ∧ s.heap[a]? = some (some v) ∧
      (VRefAt tys bd s f i r v ∨ VRefBelow tys bd s f r v)
  /-- Each local with a value and an owning shape holds a value of the shape (M6 part
  6). Its linear id (if it has one) is live (M8). -/
  owns : ∀ (l : LocalId) (k : VTy), i.has l = true → ownOf tys bd l = some k →
    ∃ (a : Addr) (v : Val), f.cells[l]? = some (some a) ∧ s.heap[a]? = some (some v) ∧
      ValOk k v ∧ LinLive s v
  /-- Each function local with a value holds a function value of its sources (M7
  part 1), with its kept cells (M7 part 2). -/
  fns : ∀ l : LocalId, i.has l = true → fnOf tys bd l = true →
    ∃ (a : Addr) (v : Val), f.cells[l]? = some (some a) ∧ s.heap[a]? = some (some v) ∧
      FnVal ((fnSrcs tys bd).getD l []) v ∧ KeptOk tys bd f i (CapOk tys bd s f i l) v
  /-- Each continuation local with a value holds a continuation of the state (M9). -/
  konts : KontsAt tys bd s f i
  /-- Each scope capability local with a value holds a scope of the state (M10 part 3). -/
  scps : ScpsAt tys bd s f i
  /-- The task handle locals (M10 part 3). -/
  tsks : TsksAt tys bd s f c i
  /-- Each local with a cell of the site is an upvar local (`Frame.lent`), and a frame
  below owns its cell. -/
  lent : ∀ l ∈ f.lent, upvarL bd l = true ∧ LentOk s f l
  /-- Each cell of a local of a flat shape holds a value with no address (stage MM): a
  copy of a template keeps the value. -/
  flatv : ∀ (l : LocalId) (a : Addr) (v : Val) (k : VTy), f.cells[l]? = some (some a) →
    s.heap[a]? = some (some v) → kindOf tys bd l = some k → k.flat → AddrFree flatDepth v
  /-- The iterator locals over the elements of a `Vec` (stage E2). -/
  itrs : ItrsAt tys bd s f i
  /-- The slice reference locals (stage C2). -/
  srefs : SRefsAt tys bd s f i
  /-- A continuation value in a cell of the frame names no fresh record of another task
  (U5g.3): the running task made it, and a record does not change its owner. -/
  kmall : ∀ (l : LocalId) (a : Addr) (k : Nat), f.cells[l]? = some (some a) →
    s.heap[a]? = some (some (.kont k)) → kontOf tys bd l = true ∧ KMine s k

/-- A local that is not an upvar local is not lent: the frame owns its cell. -/
theorem FrameInv.notLent {tys : Tys} {bd : Body} {s : State} {f : Frame} {c i : Cells}
    (h : FrameInv tys bd s f c i) {l : LocalId} (hu : upvarL bd l = false) : l ∉ f.lent :=
  fun hl => by rw [(h.lent l hl).1] at hu; cases hu

/-- Proves that a local of a frame is not lent (`Frame.lent`): a written local is not an
upvar local. -/
macro "lent_ok" : tactic =>
  `(tactic| first | assumption | (apply FrameInv.notLent <;> assumption))

/-- Each local with a value has a cell with a value. -/
theorem FrameInv.val {tys : Tys} {bd : Body} {s : State} {f : Frame} {c i : Cells}
    (h : FrameInv tys bd s f c i) (l : LocalId) (hl : i.has l = true) :
    ∃ (a : Addr) (v : Val), f.cells[l]? = some (some a) ∧ s.heap[a]? = some (some v) := by
  cases hr : refKindOf tys bd l with
  | none =>
    cases hvn : vecOf tys bd l with
    | none =>
      cases hvr : vrefOf tys bd l with
      | none =>
        cases ho : ownOf tys bd l with
        | none =>
          cases hf : fnOf tys bd l with
          | false =>
            cases hk : kontOf tys bd l with
            | false =>
              cases hs : scpOf tys bd l with
              | false =>
                cases ht : tskOf tys bd l with
                | false =>
                  cases hi : itrOf tys bd l with
                  | none =>
                    cases hsr : srefOf tys bd l with
                    | none =>
                      obtain ⟨a, v, -, ha, hv, -, -⟩ := h.init l hl hr hvn hvr ho hf hk hs ht hi hsr
                      exact ⟨a, v, ha, hv⟩
                    | some e =>
                      obtain ⟨a, c', ha, hv, -⟩ := h.srefs l e hl hsr; exact ⟨a, _, ha, hv⟩
                  | some _ =>
                    obtain ⟨a, v, ha, hv, -⟩ := h.itrs l hl (by simp [hi]); exact ⟨a, v, ha, hv⟩
                | true => obtain ⟨a, t, ha, hv⟩ := h.tsks.1 l hl ht; exact ⟨a, _, ha, hv⟩
              | true => obtain ⟨a, k, ha, hv, -⟩ := h.scps l hl hs; exact ⟨a, _, ha, hv⟩
            | true => obtain ⟨a, k, ha, hv, -⟩ := h.konts l hl hk; exact ⟨a, _, ha, hv⟩
          | true => obtain ⟨a, v, ha, hv, -⟩ := h.fns l hl hf; exact ⟨a, v, ha, hv⟩
        | some k => obtain ⟨a, v, ha, hv, -⟩ := h.owns l k hl ho; exact ⟨a, v, ha, hv⟩
      | some _ =>
        obtain ⟨a, v, ha, hv, -⟩ := h.vrefs l hl (by simp [hvr]); exact ⟨a, v, ha, hv⟩
    | some _ => obtain ⟨a, b, ha, hv⟩ := h.vecs l hl (by simp [hvn]); exact ⟨a, _, ha, hv⟩
  | some _ => obtain ⟨a, v, ha, hv, -⟩ := h.refs l hl (by simp [hr]); exact ⟨a, v, ha, hv⟩

theorem plain_of_inv {tys : Tys} {bd : Body} {s : State} {f : Frame} {c i : Cells}
    (h : FrameInv tys bd s f c i) {l : LocalId} {a : Addr}
    (hc : f.cells[l]? = some (some a)) : PlainLocal f l a :=
  ⟨by rw [h.noEnv.1]; rfl, by
    cases hv : f.views.lookup l with
    | none => rfl
    | some _ => exact absurd hc ((h.noEnv.2.1 l (by rw [hv]; simp)).2 a), hc⟩

theorem topIs_storeCell (s : State) (f : Frame) (a : Addr) (x : Val) (ht : TopIs s f) :
    TopIs (storeCell s a x) f := ht

/-- A local of a value shape is not a reference local. -/
theorem ne_of_ref_val {tys : Tys} {bd : Body} {l r : LocalId} {k : VTy}
    (hk : kindOf tys bd l = some k) (hr : (refKindOf tys bd r).isSome = true) : l ≠ r := by
  intro e; subst e
  rw [refKindOf_of_kind hk] at hr; cases hr

theorem lt_of_getElem? {α} {xs : Array α} {a : Nat} {x : α} (h : xs[a]? = some x) :
    a < xs.size := by
  rcases Nat.lt_or_ge a xs.size with h' | h'
  · exact h'
  · rw [Array.getElem?_eq_none h'] at h; cases h

/-- A new scope keeps `ScopesGrow` (stage C2). -/
theorem ScopesGrow.of_push {s s' : State} {r : Weft.Sem.ScopeRec}
    (h : s'.scopes = s.scopes.push r) : ScopesGrow s s' :=
  fun _ sc hx => ⟨sc, by rw [h, Array.getElem?_push, ite_eq_right (Nat.ne_of_lt (lt_of_getElem? hx))]; exact hx,
    rfl, fun _ hc => hc⟩

/-- A `Vec` field of the environment of closure `c` is a field of it. -/
theorem envField_vec_lt {tys : Tys} {c : ClosureId} {j : Nat} {e : VTy}
    (h : envField tys c j = some (.vec e)) : j < envSize tys c := by
  unfold envField at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · split at h
        rotate_left
        · simp at h
        rename_i k hk
        unfold envVecKind at hk
        split at hk
        · rename_i t ht
          unfold envSize
          cases hc : tys.envs[c]? with
          | none => simp [hc] at ht
          | some fs =>
            simp only [hc, Option.bind_some] at ht
            simpa using lt_of_getElem? ht
        · cases hk

/-- A `Vec` field of an environment has flat elements (stage NB). -/
theorem envField_vec_flat {tys : Tys} {c : ClosureId} {j : Nat} {e : VTy}
    (h : envField tys c j = some (.vec e)) : e.flat := by
  unfold envField at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · split at h
        rotate_left
        · simp at h
        rename_i k hk
        cases h
        unfold envVecKind at hk
        split at hk
        · split at hk
          · split at hk
            · cases hk; assumption
            · cases hk
          · cases hk
        · cases hk

/-- A closure with a `Vec` field has `vecEnv`. -/
theorem vecEnv_of_field {tys : Tys} {c : ClosureId} {j : Nat} {e : VTy}
    (h : envField tys c j = some (.vec e)) : vecEnv tys c = true :=
  vecEnv_of h (envField_vec_lt h)

mutual
theorem valOk_uniq_unique : ∀ (k k' : VTy) (w : Val), k.uniq = true → k'.uniq = true →
    ValOk k w → ValOk k' w → k' = k
  | .int, k', w, _, _, h, h' => by
    obtain ⟨_, rfl⟩ := valOk_int.mp h; cases k' <;> first | rfl | exact h'.elim
  | .bool, k', w, _, _, h, h' => by
    obtain ⟨_, rfl⟩ := valOk_bool.mp h; cases k' <;> first | rfl | exact h'.elim
  | .unit, k', w, _, _, h, h' => by
    rw [valOk_unit.mp h] at h'; cases k' <;> first | rfl | exact h'.elim
  | .str, k', w, _, _, h, h' => by
    obtain ⟨_, rfl⟩ := valOk_str.mp h; cases k' <;> first | rfl | exact h'.elim
  | .dur, k', w, _, _, h, h' => by
    obtain ⟨_, rfl⟩ := valOk_dur.mp h; cases k' <;> first | rfl | exact h'.elim
  | .tuple ks, k', w, hu, hu', h, h' => by
    cases w with
    | tuple vs =>
      cases k' with
      | tuple ks' =>
        have := valOks_uniq_unique ks ks' vs hu hu' h h'
        rw [this]
      | _ => exact h'.elim
    | _ => exact h.elim
  | .strct a ks, k', w, hu, hu', h, h' => by
    cases w with
    | strct a' vs l =>
      cases k' with
      | strct b ks' =>
        obtain ⟨_, ha, hv⟩ := h
        obtain ⟨_, hb, hv'⟩ := h'
        have := valOks_uniq_unique ks ks' vs hu hu' hv hv'
        rw [this, ← hb, ha]
      | lin b ks' => simp [VTy.uniq] at hu'
      | _ => exact h'.elim
    | _ => exact h.elim
  | .enm _ _, _, _, hu, _, _, _ | .vec _, _, _, hu, _, _, _ | .lin _ _, _, _, hu, _, _, _
  | .cap _, _, _, hu, _, _, _ | .kont, _, _, hu, _, _, _ | .scp, _, _, hu, _, _, _
  | .tsk _, _, _, hu, _, _, _ | .rng, _, _, hu, _, _, _ => by
    simp [VTy.uniq] at hu
theorem valOks_uniq_unique : ∀ (ks ks' : List VTy) (vs : List Val), uniqs ks = true →
    uniqs ks' = true → ValOks ks vs → ValOks ks' vs → ks' = ks
  | [], ks', vs, _, _, h, h' => by
    cases vs with
    | nil => cases ks' with
      | nil => rfl
      | cons => exact h'.elim
    | cons => exact h.elim
  | k :: ks, ks', vs, hu, hu', h, h' => by
    cases vs with
    | nil => exact h.elim
    | cons v vs =>
      cases ks' with
      | nil => exact h'.elim
      | cons k' ks' =>
        simp only [uniqs, Bool.and_eq_true] at hu hu'
        rw [valOk_uniq_unique k k' v hu.1 hu'.1 h.1 h'.1,
          valOks_uniq_unique ks ks' vs hu.2 hu'.2 h.2 h'.2]
end

mutual
/-- A value of a unique shape `k` that also has shape `k'`: each value of shape `k` has
shape `k'` (U5f). `k'` can be a linear struct shape where `k` is a struct shape. -/
theorem valOk_uniq_to : ∀ (k k' : VTy) (w : Val), k.uniq = true → ValOk k w → ValOk k' w →
    ∀ w', ValOk k w' → ValOk k' w'
  | .int, k', w, _, h, h', w', h1 => by
    obtain ⟨_, rfl⟩ := valOk_int.mp h; cases k' <;> first | exact h1 | exact h'.elim
  | .bool, k', w, _, h, h', w', h1 => by
    obtain ⟨_, rfl⟩ := valOk_bool.mp h; cases k' <;> first | exact h1 | exact h'.elim
  | .unit, k', w, _, h, h', w', h1 => by
    rw [valOk_unit.mp h] at h'; cases k' <;> first | exact h1 | exact h'.elim
  | .str, k', w, _, h, h', w', h1 => by
    obtain ⟨_, rfl⟩ := valOk_str.mp h; cases k' <;> first | exact h1 | exact h'.elim
  | .dur, k', w, _, h, h', w', h1 => by
    obtain ⟨_, rfl⟩ := valOk_dur.mp h; cases k' <;> first | exact h1 | exact h'.elim
  | .tuple ks, k', w, hu, h, h', w', h1 => by
    cases w with
    | tuple vs =>
      cases k' with
      | tuple ks' =>
        cases w' with
        | tuple vs' => exact valOks_uniq_to ks ks' vs hu h h' vs' h1
        | _ => exact h1.elim
      | _ => exact h'.elim
    | _ => exact h.elim
  | .strct a ks, k', w, hu, h, h', w', h1 => by
    cases w with
    | strct a' vs l =>
      cases w' with
      | strct a2 vs2 l2 =>
        obtain ⟨hl2, ha2, hv2⟩ := h1
        obtain ⟨-, ha, hv⟩ := h
        cases k' with
        | strct b ks' =>
          obtain ⟨-, hb, hv'⟩ := h'
          exact ⟨hl2, by rw [ha2, ← ha, hb], valOks_uniq_to ks ks' vs hu hv hv' vs2 hv2⟩
        | lin b ks' =>
          obtain ⟨hb, hv'⟩ := h'
          exact ⟨by rw [ha2, ← ha, hb], valOks_uniq_to ks ks' vs hu hv hv' vs2 hv2⟩
        | _ => exact h'.elim
      | _ => exact h1.elim
    | _ => exact h.elim
  | .enm _ _, _, _, hu, _, _, _, _ | .vec _, _, _, hu, _, _, _, _ | .lin _ _, _, _, hu, _, _, _, _
  | .cap _, _, _, hu, _, _, _, _ | .kont, _, _, hu, _, _, _, _ | .scp, _, _, hu, _, _, _, _
  | .tsk _, _, _, hu, _, _, _, _ | .rng, _, _, hu, _, _, _, _ => by
    simp [VTy.uniq] at hu
theorem valOks_uniq_to : ∀ (ks ks' : List VTy) (vs : List Val), uniqs ks = true →
    ValOks ks vs → ValOks ks' vs → ∀ vs', ValOks ks vs' → ValOks ks' vs'
  | [], ks', vs, _, h, h', vs', h1 => by
    cases vs with
    | nil => cases ks' with
      | nil => exact h1
      | cons => exact h'.elim
    | cons => exact h.elim
  | k :: ks, ks', vs, hu, h, h', vs', h1 => by
    cases vs with
    | nil => exact h.elim
    | cons v vs =>
      cases ks' with
      | nil => exact h'.elim
      | cons k' ks' =>
        cases vs' with
        | nil => exact h1.elim
        | cons v' vs' =>
          simp only [uniqs, Bool.and_eq_true] at hu
          exact ⟨valOk_uniq_to k k' v hu.1 h.1 h'.1 v' h1.1,
            valOks_uniq_to ks ks' vs hu.2 h.2 h'.2 vs' h1.2⟩
end

theorem uniqs_get : ∀ (ks : List VTy) (j : Nat) (k : VTy), uniqs ks = true → ks[j]? = some k →
    k.uniq = true
  | [], _, _, _, h => by simp at h
  | k0 :: ks, 0, k, hu, h => by
    simp only [uniqs, Bool.and_eq_true] at hu
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    exact h ▸ hu.1
  | _ :: ks, j + 1, k, hu, h => by
    simp only [uniqs, Bool.and_eq_true] at hu
    simp only [List.getElem?_cons_succ] at h
    exact uniqs_get ks j k hu.2 h

theorem valOks_getv : ∀ (ks : List VTy) (vs : List Val) (j : Nat) (v : Val), ValOks ks vs →
    vs[j]? = some v → ∃ k, ks[j]? = some k ∧ ValOk k v
  | [], [], _, _, _, h => by simp at h
  | k :: ks, v0 :: vs, 0, v, h, hv => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hv
    exact ⟨k, rfl, hv ▸ h.1⟩
  | _ :: ks, _ :: vs, j + 1, v, h, hv => by
    simp only [List.getElem?_cons_succ] at hv ⊢
    exact valOks_getv ks vs j v h.2 hv
  | [], _ :: _, _, _, h, _ => h.elim
  | _ :: _, [], _, _, h, _ => h.elim

theorem valOks_set : ∀ (ks : List VTy) (vs : List Val) (j : Nat) (k : VTy) (x : Val),
    ValOks ks vs → ks[j]? = some k → ValOk k x → ValOks ks (vs.set j x)
  | [], [], _, _, _, _, hk, _ => by simp at hk
  | k0 :: ks, v0 :: vs, 0, k, x, h, hk, hx => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
    subst hk
    exact ⟨hx, h.2⟩
  | _ :: ks, _ :: vs, j + 1, k, x, h, hk, hx => by
    simp only [List.getElem?_cons_succ] at hk
    exact ⟨h.1, valOks_set ks vs j k x h.2 hk hx⟩
  | [], _ :: _, _, _, _, h, _, _ => h.elim
  | _ :: _, [], _, _, _, h, _, _ => h.elim

theorem valOks_length : ∀ (ks : List VTy) (vs : List Val), ValOks ks vs → ks.length = vs.length
  | [], [], _ => rfl
  | _ :: ks, _ :: vs, h => by simp [valOks_length ks vs h.2]
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

/-- A write at a path of a value of a unique shape `k0`, of a value of the shape of
the old part, keeps the shape `k0`. -/
theorem valOk_set : ∀ (p : List Nat) (k0 : VTy) (w x v : Val) (kf : VTy), k0.uniq = true →
    kf.uniq = true → ValOk k0 w → w.get? p = some x → ValOk kf x → ValOk kf v →
    ∃ w', w.set? p v = some w' ∧ ValOk k0 w'
  | [], k0, w, x, v, kf, hu, huf, hw, hx, hxk, hv => by
    simp only [Val.get?, Option.some.injEq] at hx
    subst hx
    have e := valOk_uniq_unique k0 kf w hu huf hw hxk
    subst e
    exact ⟨v, rfl, hv⟩
  | j :: p, k0, w, x, v, kf, hu, huf, hw, hx, hxk, hv => by
    cases k0 with
    | tuple ks =>
      cases w with
      | tuple vs =>
        simp only [Val.get?, Val.part?, Option.bind_eq_bind, Option.bind_eq_some_iff] at hx
        obtain ⟨y, hy, hyx⟩ := hx
        obtain ⟨ky, hky, hyk⟩ := valOks_getv ks vs j y hw hy
        obtain ⟨y', hy', hyk'⟩ := valOk_set p ky y x v kf (uniqs_get ks j ky hu hky) huf hyk hyx hxk hv
        obtain ⟨hj, hyj⟩ := List.getElem?_eq_some_iff.mp hy
        refine ⟨.tuple (vs.set j y'), ?_, valOks_set ks vs j ky y' hw hky hyk'⟩
        simp [Val.set?, Val.part?, Val.setPart?, hj, hyj, hy']
      | _ => exact hw.elim
    | strct a ks =>
      cases w with
      | strct a' vs l =>
        obtain ⟨hl, ha, hvs⟩ := hw
        simp only [Val.get?, Val.part?, Option.bind_eq_bind, Option.bind_eq_some_iff] at hx
        obtain ⟨y, hy, hyx⟩ := hx
        obtain ⟨ky, hky, hyk⟩ := valOks_getv ks vs j y hvs hy
        obtain ⟨y', hy', hyk'⟩ := valOk_set p ky y x v kf (uniqs_get ks j ky hu hky) huf hyk hyx hxk hv
        obtain ⟨hj, hyj⟩ := List.getElem?_eq_some_iff.mp hy
        refine ⟨.strct a' (vs.set j y') l, ?_, hl, ha, valOks_set ks vs j ky y' hvs hky hyk'⟩
        simp [Val.set?, Val.part?, Val.setPart?, hj, hyj, hy']
      | _ => exact hw.elim
    | enm _ _ | vec _ | lin _ _ | cap _ | kont | scp | tsk _ | rng => simp [VTy.uniq] at hu
    | int => obtain ⟨_, rfl⟩ := valOk_int.mp hw; simp [Val.get?, Val.part?] at hx
    | bool => obtain ⟨_, rfl⟩ := valOk_bool.mp hw; simp [Val.get?, Val.part?] at hx
    | unit => rw [valOk_unit.mp hw] at hx; simp [Val.get?, Val.part?] at hx
    | str => obtain ⟨_, rfl⟩ := valOk_str.mp hw; simp [Val.get?, Val.part?] at hx
    | dur => obtain ⟨_, rfl⟩ := valOk_dur.mp hw; simp [Val.get?, Val.part?] at hx

/-- A part of a value of depth `n` has depth `n`. -/
theorem data_get : ∀ (p : List Nat) (n : Nat) (v x : Val), Data n v → v.get? p = some x →
    Data n x
  | [], n, v, x, h, hx => by
    simp only [Val.get?, Option.some.injEq] at hx; exact hx ▸ h
  | j :: p, n, v, x, h, hx => by
    simp only [Val.get?, Option.bind_eq_bind, Option.bind_eq_some_iff] at hx
    obtain ⟨y, hy, hyx⟩ := hx
    refine data_get p n y x ?_ hyx
    cases n with
    | zero => cases v <;> simp_all [Data, Val.part?]
    | succ m =>
      have hmem : ∀ vs : List Val, vs[j]? = some y → y ∈ vs := fun vs h =>
        List.mem_of_getElem? h
      cases v with
      | tuple vs => exact data_mono m (m + 1) y (h y (hmem vs hy)) (Nat.le_succ m)
      | strct a vs l => exact data_mono m (m + 1) y (h y (hmem vs hy)) (Nat.le_succ m)
      | enm a k vs => exact data_mono m (m + 1) y (h y (hmem vs hy)) (Nat.le_succ m)
      | _ => simp_all [Data, Val.part?]

/-- Cell `b` from `s` to `s'`: it keeps its value, or it keeps a value of one unique
flat shape (a write through a reference). -/
def Keeps (s s' : State) (b : Addr) : Prop :=
  s'.heap[b]? = s.heap[b]? ∨
    ∃ (k : VTy) (w w' : Val), (k.uniq = true ∧ k.flat) ∧
      s.heap[b]? = some (some w) ∧ s'.heap[b]? = some (some w') ∧ ValOk k w ∧ ValOk k w'

theorem keeps_refl (s : State) (b : Addr) : Keeps s s b := Or.inl rfl

theorem keeps_of_eq {s s' : State} {b : Addr} (h : s'.heap[b]? = s.heap[b]?) : Keeps s s' b :=
  Or.inl h

/-- Each cell of `ForkHeld` stays a cell of `ForkHeld` and keeps its value (stage C2: the
facts that an element reference into a buffer of another task needs). -/
def OthersHold (s s' : State) : Prop :=
  ∀ b, ForkHeld s b → ForkHeld s' b ∧ (b < s.heap.size → Keeps s s' b)

theorem othersHold_refl (s : State) : OthersHold s s :=
  fun _ h => ⟨h, fun _ => keeps_of_eq rfl⟩

/-- A step that keeps `ForkHeld` and each old address of the heap keeps `OthersHold`. -/
theorem othersHold_of_heap {s s' : State} (hfh : ∀ b, ForkHeld s b → ForkHeld s' b)
    (he : ∀ y, y < s.heap.size → s'.heap[y]? = s.heap[y]?) : OthersHold s s' :=
  fun b h => ⟨hfh b h, fun hb => keeps_of_eq (he b hb)⟩

/-- The default proof of `OthersHold` for a step that keeps the heap and the tasks. -/
syntax "others_same" : tactic
macro_rules
  | `(tactic| others_same) => `(tactic| exact fun _ => othersHold_refl _)
macro_rules
  | `(tactic| others_same) => `(tactic| exact fun _ => othersHold_of_heap (by fork_held) (fun y hy => by
      first
        | (simp only [allocState]; rw [Array.getElem?_push]; simp [Nat.ne_of_lt hy])
        | (simp only [allocState, Array.getElem?_push]; simp [Nat.ne_of_lt hy])))

/-- A cell that keeps its value or its shape keeps each shape of its value. -/
theorem keeps_valOk {s s' : State} {b : Addr} {k : VTy} {w : Val} (h : Keeps s s' b)
    (hw : s.heap[b]? = some (some w)) (hk : ValOk k w) :
    ∃ w', s'.heap[b]? = some (some w') ∧ ValOk k w' := by
  rcases h with h | ⟨k0, w0, w1, hs, h0, h1, hk0, hk1⟩
  · exact ⟨w, by rw [h]; exact hw, hk⟩
  · rw [hw] at h0; cases h0
    exact ⟨w1, h1, valOk_uniq_to k0 k w hs.1 hk0 hk w1 hk1⟩

/-- A cell that keeps its value or its shape, and its live linear id, keeps a value of
the shape with a live linear id. -/
theorem keeps_valLive {s s' : State} {b : Addr} {k : VTy} {w : Val} (h : Keeps s s' b)
    (hl : LinKeepAt s s' b) (hw : s.heap[b]? = some (some w)) (hk : ValOk k w)
    (hlw : LinLive s w) : ∃ w', s'.heap[b]? = some (some w') ∧ ValOk k w' ∧ LinLive s' w' := by
  rcases h with h | ⟨k0, w0, w1, hs, h0, h1, hk0, hk1⟩
  · exact ⟨w, by rw [h]; exact hw, hk, hl.live hw hlw⟩
  · rw [hw] at h0; cases h0
    exact ⟨w1, h1, valOk_uniq_to k0 k w hs.1 hk0 hk w1 hk1, linLive_none (linIdOf_flat hs.2 hk1)⟩

/-- A cell that keeps its value or its shape keeps a flat value. -/
theorem keeps_flat {s s' : State} {b : Addr} {w : Val} (h : Keeps s s' b)
    (hw : s.heap[b]? = some (some w)) (hf : Flat w) :
    ∃ w', s'.heap[b]? = some (some w') ∧ Flat w' := by
  rcases h with h | ⟨k0, w0, w1, hs, h0, h1, hk0, hk1⟩
  · exact ⟨w, by rw [h]; exact hw, hf⟩
  · exact ⟨w1, h1, flat_of_valOk hk1 hs.2⟩

/-- A cell that keeps its value or its shape keeps a cell value. -/
theorem keeps_cellVal {tys : Tys} {bd : Body} {l : LocalId} {s s' : State} {b : Addr} {w : Val}
    (h : Keeps s s' b) (hw : s.heap[b]? = some (some w)) (hf : CellVal tys bd l w) :
    ∃ w', s'.heap[b]? = some (some w') ∧ CellVal tys bd l w' := by
  rcases h with h | ⟨k0, w0, w1, hs, h0, h1, hk0, hk1⟩
  · exact ⟨w, by rw [h]; exact hw, hf⟩
  · rw [hw] at h0; cases h0
    rcases hf with ⟨-, hf⟩ | hf
    · refine ⟨w1, h1, .inl ⟨noLin_of_valOk' hk1 hs.2, fun hr => ?_⟩⟩
      rcases hf hr with e | ⟨p, e⟩
      · exact absurd e (valOk_not_moved hk0).1
      · exact absurd e ((valOk_not_moved hk0).2 p)
    · refine ⟨w1, h1, .inl ⟨noLin_of_valOk' hk1 hs.2, fun hr => ?_⟩⟩
      obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp hr
      rcases hf with ⟨hv, -⟩ | ⟨⟨k, hk, -⟩ | ⟨hfn, -⟩ | ⟨ht, -⟩⟩
      · obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hv; rw [vrefOf_of_vec hk] at he; cases he
      · rw [vrefOf_of_own hk] at he; cases he
      · rw [vrefOf_of_fn hfn] at he; cases he
      · rw [tskOf_of_vref he] at ht; cases ht

/-- A cell with a continuation keeps its value: a continuation has no flat shape. -/
theorem keeps_kont {s s' : State} {b : Addr} {k : Nat} (h : Keeps s s' b)
    (hw : s.heap[b]? = some (some (.kont k))) : s'.heap[b]? = some (some (.kont k)) := by
  rcases h with h | ⟨k0, w0, w1, hs, h0, h1, hk0, hk1⟩
  · rw [h]; exact hw
  · rw [hw] at h0; cases h0
    cases k0 <;> simp_all [ValOk, VTy.uniq]

theorem keeps_scope {s s' : State} {b : Addr} {k : Nat} (h : Keeps s s' b)
    (hw : s.heap[b]? = some (some (.scope k))) : s'.heap[b]? = some (some (.scope k)) := by
  rcases h with h | ⟨k0, w0, w1, hs, h0, h1, hk0, hk1⟩
  · rw [h]; exact hw
  · rw [hw] at h0; cases h0
    cases k0 <;> simp_all [ValOk, VTy.uniq]

theorem keeps_task {s s' : State} {b : Addr} {t : Nat} (h : Keeps s s' b)
    (hw : s.heap[b]? = some (some (.task t))) : s'.heap[b]? = some (some (.task t)) := by
  rcases h with h | ⟨k0, w0, w1, hs, h0, h1, hk0, hk1⟩
  · rw [h]; exact hw
  · rw [hw] at h0; cases h0
    cases k0 <;> simp_all [ValOk, VTy.uniq]

/-- A cell that holds a task handle after a step that keeps it held the same handle
before it. -/
theorem keeps_task_back {s s' : State} {b : Addr} {t : Nat} (h : Keeps s s' b)
    (hw : s'.heap[b]? = some (some (.task t))) : s.heap[b]? = some (some (.task t)) := by
  rcases h with h | ⟨k0, w0, w1, hs, h0, h1, hk0, hk1⟩
  · rw [← h]; exact hw
  · rw [hw] at h1; cases h1
    cases k0 <;> simp_all [ValOk, VTy.uniq, VTy.flat]

/-- The task handle locals of frame `f` stay (M10 part 3): a step keeps (`Keeps`) the
cells of the task handle locals, keeps their cells, and keeps them in the cell state. -/
theorem TsksAt.keep {tys : Tys} {bd : Body} {s s' : State} {f f' : Frame} {c c' i i' : Cells}
    (h : TsksAt tys bd s f c i)
    (hi : ∀ l, i'.has l = true → tskOf tys bd l = true → i.has l = true)
    (hc : ∀ l, tskOf tys bd l = true → f'.cells[l]? = f.cells[l]?)
    (hk : ∀ l a, tskOf tys bd l = true → f.cells[l]? = some (some a) → Keeps s s' a)
    (hcc : ∀ l, tskOf tys bd l = true → c.has l = true → c'.has l = true)
    (hsc : ScopesKeep s s') :
    TsksAt tys bd s' f' c' i' := by
  refine ⟨fun l hl hkl => ?_, fun l a t hkl ha hv => ?_, fun l a v hkl ha hv => ?_,
    fun l a t hkl ha hv => ?_⟩
  · obtain ⟨a, t, ha, hv⟩ := h.1 l (hi l hl hkl) hkl
    exact ⟨a, t, by rw [hc l hkl]; exact ha, keeps_task (hk l a hkl ha) hv⟩
  · rw [hc l hkl] at ha
    exact hcc l hkl (h.2 l a t hkl ha (keeps_task_back (hk l a hkl ha) hv))
  · rw [hc l hkl] at ha
    rcases hk l a hkl ha with e | ⟨k0, w0, w1, ⟨-, hfl⟩, -, h1, -, hk1⟩
    · rw [e] at hv; exact h.val l a v hkl ha hv
    · rw [h1] at hv; cases hv; exact .inl (flat_of_valOk hk1 hfl)
  · rw [hc l hkl] at ha
    exact (h.res l a t hkl ha (keeps_task_back (hk l a hkl ha) hv)).keep hsc

/-- `TsksAt` reads only the heap of the state, and the tasks and the scopes. -/
theorem TsksAt.of_heap {tys : Tys} {bd : Body} {s s' : State} {f : Frame} {c i : Cells}
    (h : TsksAt tys bd s f c i) (e : s'.heap = s.heap) (hsc : ScopesKeep s s' := by scopes_le) :
    TsksAt tys bd s' f c i := by
  refine ⟨fun l hl hk => ?_, fun l a t hk ha hv => ?_, fun l a v hk ha hv => ?_,
    fun l a t hk ha hv => ?_⟩
  · rw [e]; exact h.1 l hl hk
  · rw [e] at hv; exact h.2 l a t hk ha hv
  · rw [e] at hv; exact h.3 l a v hk ha hv
  · rw [e] at hv; exact (h.res l a t hk ha hv).keep hsc

theorem tskOf_locals {tys : Tys} {bd bd' : Body} (e : bd'.locals = bd.locals) (l : LocalId) :
    tskOf tys bd' l = tskOf tys bd l := by
  simp only [tskOf, e]

/-- `TsksAt` reads only the heap of the state and the locals of the body. -/
theorem TsksAt.cast {tys : Tys} {bd bd' : Body} {s s' : State} {f : Frame} {c i : Cells}
    (h : TsksAt tys bd s f c i) (eb : bd'.locals = bd.locals) (e : s'.heap = s.heap)
    (hsc : ScopesKeep s s' := by scopes_le) : TsksAt tys bd' s' f c i := by
  refine ⟨fun l hl hk => ?_, fun l a t hk ha hv => ?_, fun l a v hk ha hv => ?_,
    fun l a t hk ha hv => ?_⟩
  · rw [tskOf_locals eb] at hk; rw [e]; exact h.1 l hl hk
  · rw [tskOf_locals eb] at hk; rw [e] at hv; exact h.2 l a t hk ha hv
  · rw [tskOf_locals eb] at hk; rw [e] at hv; exact h.3 l a v hk ha hv
  · have hsh : tskShape tys bd' l = tskShape tys bd l := by simp only [tskShape, eb]
    rw [tskOf_locals eb] at hk; rw [e] at hv; rw [hsh]; exact (h.res l a t hk ha hv).keep hsc

/-- The scopes of frame `f` stay (M10 part 3): as `KontsAt.keep`. -/
theorem ScpsAt.keep {tys : Tys} {bd : Body} {s s' : State} {f f' : Frame} {i i' : Cells}
    (h : ScpsAt tys bd s f i)
    (hi : ∀ l, i'.has l = true → scpOf tys bd l = true → i.has l = true)
    (hc : ∀ l, i'.has l = true → scpOf tys bd l = true → f'.cells[l]? = f.cells[l]?)
    (hk : ∀ l a, i'.has l = true → scpOf tys bd l = true → f.cells[l]? = some (some a) →
      Keeps s s' a)
    (hsz : ScopesKeep s s') (hhv : f'.henv = f.henv := by rfl) : ScpsAt tys bd s' f' i' := by
  intro l hl hkl
  obtain ⟨a, k, ha, hv, sc, hsc, how, hhe⟩ := h l (hi l hl hkl) hkl
  obtain ⟨sc', hsc', how', hhe'⟩ := hsz.2.2.1 k sc hsc
  exact ⟨a, k, by rw [hc l hl hkl]; exact ha, keeps_scope (hk l a hl hkl ha) hv,
    sc', hsc', by rw [how', how, hsz.2.1], by rw [hhe', hhe, hhv]⟩

/-- The continuations of frame `f` stay: a step keeps (`Keeps`) the cells of the
continuation locals, keeps their cells, does not start their values, and does not
take continuations away. -/
theorem KontsAt.keep {tys : Tys} {bd : Body} {s s' : State} {f f' : Frame} {i i' : Cells}
    (h : KontsAt tys bd s f i)
    (hi : ∀ l, i'.has l = true → kontOf tys bd l = true → i.has l = true)
    (hc : ∀ l, i'.has l = true → kontOf tys bd l = true → f'.cells[l]? = f.cells[l]?)
    (hk : ∀ l a, i'.has l = true → kontOf tys bd l = true → f.cells[l]? = some (some a) →
      Keeps s s' a)
    (hsz : s.conts.size ≤ s'.conts.size) (hkm : KMineUp s s' := by kmine) :
    KontsAt tys bd s' f' i' := by
  intro l hl hkl
  obtain ⟨a, k, ha, hv, hlt, hm⟩ := h l (hi l hl hkl) hkl
  exact ⟨a, k, by rw [hc l hl hkl]; exact ha, keeps_kont (hk l a hl hkl ha) hv,
    Nat.lt_of_lt_of_le hlt hsz, hkm k hlt hm⟩

/-- A cell with a function value keeps its value: a function value has no shape. -/
theorem keeps_fnVal {s s' : State} {b : Addr} {w : Val} {S : List FnSrc} (h : Keeps s s' b)
    (hw : s.heap[b]? = some (some w)) (hf : FnVal S w) : s'.heap[b]? = some (some w) := by
  rcases h with h | ⟨k0, w0, w1, hs, h0, h1, hk0, hk1⟩
  · rw [h]; exact hw
  · rw [hw] at h0; cases h0
    exact absurd hk0 (hf.not_valOk k0)

/-- A cell that keeps its value or its shape keeps a `Vec` value: a `Vec` has no
flat shape. -/
theorem keeps_vec {s s' : State} {b x : Addr} {t : Option VTy} (h : Keeps s s' b)
    (hw : s.heap[b]? = some (some (.vec x t))) : s'.heap[b]? = some (some (.vec x t)) := by
  rcases h with h | ⟨k0, w0, w1, hs, h0, h1, hk0, hk1⟩
  · rw [h]; exact hw
  · rw [hw] at h0; cases h0
    exact absurd (flat_of_valOk hk0 hs.2) (by simp [Flat, Data, flatDepth])

mutual
/-- A value of a shape with a `Vec` part is not data. -/
theorem not_data_of_vecPart : ∀ (k : VTy) (n : Nat) (v : Val), k.vecPart = true → ValOk k v →
    ¬ Data n v
  | .vec _, n, v, _, hv, hd => by
    cases v <;> simp [ValOk] at hv
    cases n <;> simp [Data] at hd
  | .tuple ks, n, v, hk, hv, hd => by
    cases v <;> simp only [ValOk] at hv
    cases n with
    | zero => simp [Data] at hd
    | succ n => exact not_data_of_vecParts ks n _ hk hv (by simpa only [Data] using hd)
  | .strct _ ks, n, v, hk, hv, hd => by
    cases v <;> simp only [ValOk] at hv
    cases n with
    | zero => simp [Data] at hd
    | succ n => exact not_data_of_vecParts ks n _ hk hv.2.2 (by simpa only [Data] using hd)
  | .lin _ ks, n, v, hk, hv, hd => by
    cases v <;> simp only [ValOk] at hv
    cases n with
    | zero => simp [Data] at hd
    | succ n => exact not_data_of_vecParts ks n _ hk hv.2 (by simpa only [Data] using hd)
  | .int, _, _, h, _, _ | .bool, _, _, h, _, _ | .unit, _, _, h, _, _ | .str, _, _, h, _, _
  | .dur, _, _, h, _, _ | .cap _, _, _, h, _, _ | .kont, _, _, h, _, _ | .scp, _, _, h, _, _
  | .tsk _, _, _, h, _, _ | .enm _ _, _, _, h, _, _ | .rng, _, _, h, _, _ => by simp [VTy.vecPart] at h
theorem not_data_of_vecParts : ∀ (ks : List VTy) (n : Nat) (vs : List Val), vecParts ks = true →
    ValOks ks vs → ¬ ∀ x ∈ vs, Data n x
  | [], _, _, h, _, _ => by simp [vecParts] at h
  | k :: ks, n, vs, hk, hv, hd => by
    cases vs with
    | nil => simp [ValOks] at hv
    | cons v vs =>
      simp only [vecParts, Bool.or_eq_true] at hk
      rcases hk with hk | hk
      · exact not_data_of_vecPart k n v hk hv.1 (hd v (by simp))
      · exact not_data_of_vecParts ks n vs hk hv.2 fun x hx => hd x (by simp [hx])
end

/-- A cell that keeps its value or its shape keeps a part with a `Vec` at a path. -/
theorem keeps_vecIn {s s' : State} {b : Addr} {ps : List Nat} {k : VTy} (h : Keeps s s' b)
    (hw : VecIn s b ps k) : VecIn s' b ps k := by
  obtain ⟨w, hw, hvp, k1, hh, hv, hp⟩ := hw
  rcases h with h | ⟨k0, w0, w1, hs, h0, h1, hk0, hk1⟩
  · exact ⟨w, by rw [h]; exact hw, hvp, k1, hh, hv, hp⟩
  · rw [hw] at h0; cases h0
    exact absurd (flat_of_valOk hk0 hs.2) (not_data_of_vecPart k1 _ w hh.vecPart hv)

theorem VecIn.val {s : State} {b : Addr} {ps : List Nat} {k : VTy} (h : VecIn s b ps k) :
    ∃ w, s.heap[b]? = some (some w) := by obtain ⟨w, hw, -⟩ := h; exact ⟨w, hw⟩

theorem VecIn.lt {s : State} {b : Addr} {ps : List Nat} {k : VTy} (h : VecIn s b ps k) :
    b < s.heap.size := by obtain ⟨w, hw⟩ := h.val; exact lt_of_getElem? hw

/-- `VecIn` depends only on the value of the cell. -/
theorem VecIn.of_eq {s s' : State} {b : Addr} {ps : List Nat} {k : VTy} (h : VecIn s b ps k)
    (he : s'.heap[b]? = s.heap[b]?) : VecIn s' b ps k := by
  unfold VecIn; rw [he]; exact h

/-- `VRefBelow` after a change that keeps the cells of the frames below and adds no cell
of the frame at a cell below. -/
theorem VRefBelow.keep {tys : Tys} {bd : Body} {s s' : State} {f g : Frame} {r : LocalId}
    {v : Val} (h : VRefBelow tys bd s f r v) (htl : TailSub s s')
    (hc : ∀ (x : LocalId) (b : Addr), g.cells[x]? = some (some b) →
      f.cells[x]? = some (some b) ∨ s.heap.size ≤ b)
    (hout : ∀ w ∈ s.frames.tail, ∀ (y : LocalId) (b : Addr), w.cellOf y = some b →
      Keeps s s' b) : VRefBelow tys bd s' g r v := by
  obtain ⟨e, b, ps, hre, hv, hb, hnf, w, hw, y, hy⟩ := h
  refine ⟨e, b, ps, hre, hv, keeps_vecIn (hout w hw y b hy) hb, fun x hx => ?_,
    htl _ ⟨w, hw, y, hy⟩⟩
  rcases hc x b hx with h1 | h1
  · exact hnf x h1
  · exact absurd hb.lt (Nat.not_lt.mpr h1)

/-- `VRefBelow` after a change that keeps the frames below, adds no cell of the frame
at an old address, and keeps the value of the target cell. -/
theorem VRefBelow.keepAt {tys : Tys} {bd : Body} {s s' : State} {f g : Frame} {r : LocalId}
    {v : Val} (h : VRefBelow tys bd s f r v) (htl : TailSub s s')
    (hc : ∀ (x : LocalId) (b : Addr), g.cells[x]? = some (some b) →
      f.cells[x]? = some (some b) ∨ s.heap.size ≤ b)
    (hb : ∀ (b : Addr) (u : Val), (∀ x : LocalId, f.cells[x]? ≠ some (some b)) →
      s.heap[b]? = some (some u) → (∃ w ∈ s.frames.tail, ∃ y : LocalId,
        w.cellOf y = some b) → s'.heap[b]? = s.heap[b]?) : VRefBelow tys bd s' g r v := by
  obtain ⟨e, b, ps, hre, hv, hbv, hnf, hw⟩ := h
  obtain ⟨u, hu⟩ := hbv.val
  refine ⟨e, b, ps, hre, hv, hbv.of_eq (hb b u hnf hu hw), fun x hx => ?_, htl _ hw⟩
  rcases hc x b hx with h1 | h1
  · exact hnf x h1
  · exact absurd hbv.lt (Nat.not_lt.mpr h1)

/-- A cell with a reference value keeps its value. -/
theorem keeps_ref {s s' : State} {b : Addr} {p : Ptr} (h : Keeps s s' b)
    (hw : s.heap[b]? = some (some (.ref p))) : s'.heap[b]? = s.heap[b]? := by
  rcases h with h | ⟨k0, w0, w1, hs, h0, h1, hk0, hk1⟩
  · exact h
  · rw [hw] at h0; cases h0
    cases k0 <;> exact hk0.elim

/-- `VRefBelow` after a change that keeps each cell with a value of a frame below that
is not a cell of the frame, and adds no cell of the frame at an old address. -/
theorem VRefBelow.keepOut {tys : Tys} {bd : Body} {s s' : State} {f g : Frame} {r : LocalId}
    {v : Val} (h : VRefBelow tys bd s f r v) (htl : TailSub s s')
    (hc : ∀ (x : LocalId) (b : Addr), g.cells[x]? = some (some b) →
      f.cells[x]? = some (some b) ∨ s.heap.size ≤ b)
    (hout : ∀ b : Addr, (∀ x : LocalId, f.cells[x]? ≠ some (some b)) →
      (∃ w ∈ s.frames.tail, ∃ y : LocalId, w.cellOf y = some b) →
      (∃ w, s.heap[b]? = some (some w)) → Keeps s s' b) : VRefBelow tys bd s' g r v := by
  obtain ⟨e, b, ps, hre, hv, hb, hnf, hw⟩ := h
  refine ⟨e, b, ps, hre, hv, keeps_vecIn (hout b hnf hw hb.val) hb, fun x hx => ?_,
    htl _ hw⟩
  rcases hc x b hx with h1 | h1
  · exact hnf x h1
  · exact absurd hb.lt (Nat.not_lt.mpr h1)

/-- `KeptBelow` after a change that keeps each cell with a value of a frame below that
is not a cell of the frame, keeps the capture cells, and adds no cell of the frame at an
old address. -/
theorem KeptBelow.keep {tys : Tys} {s s' : State} {f g : Frame} {c : ClosureId} {j : Nat}
    {a : Addr} (h : KeptBelow tys s f c j a) (htl : TailSub s s')
    (hc : ∀ (x : LocalId) (b : Addr), g.cells[x]? = some (some b) →
      f.cells[x]? = some (some b) ∨ s.heap.size ≤ b)
    (hout : ∀ b : Addr, (∀ x : LocalId, f.cells[x]? ≠ some (some b)) →
      (∃ w ∈ s.frames.tail, ∃ y : LocalId, w.cellOf y = some b) →
      (∃ w, s.heap[b]? = some (some w)) → Keeps s s' b)
    (hcap : s.capture.getD a false = true → Keeps s s' a ∧ s'.capture.getD a false = true) :
    KeptBelow tys s' g c j a := by
  obtain ⟨hnf, hwc, e, he, hnv, hns, hfv, hrf⟩ := h
  have hav := hfv.has hnv
  have ha : a < s.heap.size := by obtain ⟨v, hv⟩ := hav; exact lt_of_getElem? hv
  have hka : Keeps s s' a := by
    rcases hwc with ⟨hw, -⟩ | hcf
    · exact hout a hnf hw hav
    · exact (hcap hcf).1
  refine ⟨fun x hx => ?_, ?_, e, he, hnv, hns, ?_, fun b ps hr hb => ?_⟩
  · rcases hc x a hx with h1 | h1
    · exact hnf x h1
    · exact absurd ha (Nat.not_lt.mpr h1)
  · rcases hwc with ⟨hw, hnc⟩ | hcf
    · exact .inl ⟨htl _ hw, hnc⟩
    · exact .inr (hcap hcf).2
  · cases e with
    | val k => obtain ⟨v, hv, hvk⟩ := hfv; exact keeps_valOk hka hv hvk
    | ref k =>
      obtain ⟨b, ps, w, hv, hw, k0, hk0, hpk, hu⟩ := hfv
      obtain ⟨hnb, hwb⟩ := hrf b ps rfl hv
      obtain ⟨w', hw', hk0'⟩ := keeps_valOk (hout b hnb hwb ⟨w, hw⟩) hw hk0
      exact ⟨b, ps, w', by rw [keeps_ref hka hv]; exact hv, hw', k0, hk0', hpk, hu⟩
    | vref k =>
      obtain ⟨b, ps, hv, hb⟩ := hfv
      obtain ⟨hnb, hwb⟩ := hrf b ps rfl hv
      exact ⟨b, ps, by rw [keeps_ref hka hv]; exact hv, keeps_vecIn (hout b hnb hwb hb.val) hb⟩
    | vec k => trivial
    | sref k => cases hns
  · obtain ⟨b', ps', w', hv', hw'⟩ := hfv.refVal hr
    have hb0 : s.heap[a]? = some (some (.ref ⟨b, ps⟩)) := by
      rw [← keeps_ref hka hv']; exact hb
    rw [hb0] at hv'; cases hv'
    obtain ⟨hnb, hwb⟩ := hrf b ps hr hb0
    refine ⟨fun x hx => ?_, htl _ hwb⟩
    rcases hc x b hx with h1 | h1
    · exact hnb x h1
    · exact absurd (lt_of_getElem? hw') (Nat.not_lt.mpr h1)

/-- `FieldVal` after a change that keeps the cell and the target cell of a reference. -/
theorem FieldVal.keepBy {s s' : State} {a : Addr} {e : EnvF} (hfv : FieldVal s a e)
    (hns : e.isSref = false) (hka : Keeps s s' a)
    (htg : ∀ (b : Addr) (ps : List Nat), e.isRef = true →
      s.heap[a]? = some (some (.ref ⟨b, ps⟩)) → Keeps s s' b) : FieldVal s' a e := by
  cases e with
  | val k => obtain ⟨v, hv, hvk⟩ := hfv; exact keeps_valOk hka hv hvk
  | ref k =>
    obtain ⟨b, ps, w, hv, hw, k0, hk0, hpk, hu⟩ := hfv
    obtain ⟨w', hw', hk0'⟩ := keeps_valOk (htg b ps rfl hv) hw hk0
    exact ⟨b, ps, w', by rw [keeps_ref hka hv]; exact hv, hw', k0, hk0', hpk, hu⟩
  | vref k =>
    obtain ⟨b, ps, hv, hb⟩ := hfv
    exact ⟨b, ps, by rw [keeps_ref hka hv]; exact hv, keeps_vecIn (htg b ps rfl hv) hb⟩
  | vec k => trivial
  | sref k => cases hns

/-- `CapOk` for a function local whose targets include the targets of `l`. -/
theorem CapOk.retarget {tys : Tys} {bd : Body} {s : State} {f : Frame} {i : Cells}
    {l l' : LocalId} {c : ClosureId} {j : Nat} {a : Addr} (h : CapOk tys bd s f i l c j a)
    (hsub : ∀ x ∈ (targets tys bd).getD l [], x ∈ (targets tys bd).getD l' []) :
    CapOk tys bd s f i l' c j a := by
  rcases h with hK | ⟨hcf, e, r, v, hf, hre, hs, hv, hra⟩ | hV
  · exact .inl hK
  · exact .inr (.inl ⟨hcf, e, r, v, hf, hre, fun x hx => hsub x (hs x hx), hv, hra⟩)
  · exact .inr (.inr hV)

/-- `CapOk` after a change that keeps the capture cells, keeps the cells of the targets
of `l` (and gives a `Vec` target with a value a `Vec`), keeps each cell with a value of a
frame below that is not a cell of the frame, and adds no cell of the frame at an old
address. -/
theorem CapOk.keep {tys : Tys} {bd : Body} {s s' : State} {f g : Frame} {i i' : Cells}
    {l : LocalId} {c : ClosureId} {j : Nat} {a : Addr} (h : CapOk tys bd s f i l c j a)
    (hcap : s.capture.getD a false = true → Keeps s s' a ∧ s'.capture.getD a false = true)
    (hx : ∀ x, x ∈ (targets tys bd).getD l [] → (vecOf tys bd x).isSome = true →
      g.cells[x]? = f.cells[x]? ∧ ∀ b, f.cells[x]? = some (some b) → i'.has x = true →
        (i.has x = true → ∃ u, s.heap[b]? = some (some (.vec u (vecOf tys bd x)))) →
        ∃ u, s'.heap[b]? = some (some (.vec u (vecOf tys bd x))))
    (htl : TailSub s s')
    (hc : ∀ (x : LocalId) (b : Addr), g.cells[x]? = some (some b) →
      f.cells[x]? = some (some b) ∨ s.heap.size ≤ b)
    (hout : ∀ b : Addr, (∀ x : LocalId, f.cells[x]? ≠ some (some b)) →
      (∃ w ∈ s.frames.tail, ∃ y : LocalId, w.cellOf y = some b) →
      (∃ w, s.heap[b]? = some (some w)) → Keeps s s' b) :
    CapOk tys bd s' g i' l c j a := by
  rcases h with hK | ⟨hcf, e, r, v, hf, hre, hsub, hno, hv, hra⟩ | hV
  · exact .inl (hK.keep htl hc hout hcap)
  rotate_left
  · exact .inr (.inr hV)
  obtain ⟨hk, hc'⟩ := hcap hcf
  have hvr : ∃ p, v = .ref p := by
    rcases hra with ⟨e', x, b, ps, -, -, -, hv', -⟩ | ⟨e', b, ps, -, hv', -⟩
    · exact ⟨_, hv'⟩
    · exact ⟨_, hv'⟩
  obtain ⟨p, rfl⟩ := hvr
  refine .inr (.inl ⟨hc', e, r, _, hf, hre, hsub, hno, by rw [keeps_ref hk hv]; exact hv, ?_⟩)
  rcases hra with ⟨e', x, b, ps, hre', hxt, hxe, hv', hxc⟩ | hbl
  · obtain ⟨rfl, e2, hxe', rfl⟩ := hxe.nil (hno x hxt)
    obtain ⟨hgx, hval⟩ := hx x (hsub x hxt) (by simp [hxe'])
    rw [hxe'] at hval
    have hh := vrefOf_heavy hre'
    refine .inl ⟨_, x, b, [], hre', hxt, hxe, hv', ?_⟩
    rw [hgx]
    rcases hxc with hn | ⟨hs, hb⟩
    · exact .inl hn
    · exact .inr ⟨hs, fun hxi => (vecIn_nil hh).mpr (hval b hs hxi fun h => (vecIn_nil hh).mp (hb h))⟩
  · exact .inr (hbl.keepOut htl hc hout)

theorem keeps_trans {s s1 s2 : State} {b : Addr} (h1 : Keeps s s1 b) (h2 : Keeps s1 s2 b) :
    Keeps s s2 b := by
  rcases h1 with h1 | ⟨k, w, w1, hs, h0, hw1, hk, hk1⟩
  · rcases h2 with h2 | ⟨k', w', w2, hs', h0', hw2, hk', hk2⟩
    · exact Or.inl (h2.trans h1)
    · exact Or.inr ⟨k', w', w2, hs', by rw [← h1]; exact h0', hw2, hk', hk2⟩
  · rcases h2 with h2 | ⟨k', w', w2, hs', h0', hw2, hk', hk2⟩
    · exact Or.inr ⟨k, w, w1, hs, h0, by rw [h2]; exact hw1, hk, hk1⟩
    · rw [hw1] at h0'; cases h0'
      have e := valOk_uniq_unique k k' w1 hs.1 hs'.1 hk1 hk'
      subst e
      exact Or.inr ⟨k', w, w2, hs, h0, hw2, hk, hk2⟩

/-- `RefAt` after a change of the heap that keeps each cell that is not a cell of the
frame, and that keeps a value of the shape of the local in each cell of a target. -/
theorem refAt_heap {tys : Tys} {bd : Body} {s s' : State} {f : Frame} {r : LocalId} {v : Val}
    (h : RefAt tys bd s f r v) (htl : TailSub s s')
    (hout : ∀ b : Addr, (∃ ps, v = .ref ⟨b, ps⟩) → b < s.heap.size →
      (∀ x : LocalId, f.cells[x]? ≠ some (some b)) →
      (∃ w ∈ s.frames.tail, ∃ l : LocalId, w.cellOf l = some b) → Keeps s s' b)
    (hin : ∀ x ∈ (targets tys bd).getD r [], ∀ (a : Addr) (k : VTy) (w : Val),
      f.cells[x]? = some (some a) → kindOf tys bd x = some k → s.heap[a]? = some (some w) →
      ValOk k w → ∃ w', s'.heap[a]? = some (some w') ∧ ValOk k w')
    (hbk : (erefL bd r = true ∨ irefL tys bd r = true) → ∀ b, ELocI tys bd s f r b →
      b < s.heap.size → BufKeep s s' b)
    (hfh : (erefL bd r = true ∨ irefL tys bd r = true) → ∀ b, ForkHeld s b → ForkHeld s' b := by
      intro _; fork_held) :
    RefAt tys bd s' f r v := by
  rcases h with ⟨k, b, ps, w, k0, hk, hv, hw, hwk, hpk, hu, hx | hx⟩ |
    ⟨k, b, buf, j, xs, y, he, hk, hv, hbuf, hxs, hy, hyk, hl⟩
  · obtain ⟨x, hxt, hxb, hxk⟩ := hx
    obtain ⟨w', hw', hwk'⟩ := hin x hxt b k0 w hxb hxk hw hwk
    exact .inl ⟨k, b, ps, w', k0, hk, hv, hw', hwk', hpk, hu, Or.inl ⟨x, hxt, hxb, hxk⟩⟩
  · obtain ⟨w', hw', hwk'⟩ := keeps_valOk (hout b ⟨ps, hv⟩ (lt_of_getElem? hw) hx.1 hx.2) hw hwk
    exact .inl ⟨k, b, ps, w', k0, hk, hv, hw', hwk', hpk, hu, Or.inr ⟨hx.1, htl _ hx.2⟩⟩
  · obtain ⟨e1, e2⟩ := hbk he b hl (lt_of_mem_bufsAt hbuf)
    obtain ⟨hl, hli⟩ := hl
    refine .inr ⟨k, b, buf, j, xs, y, he, hk, hv, by rw [e1]; exact hbuf, by rw [e2 buf hbuf]; exact hxs,
      hy, hyk, ?_, fun hi => ⟨(hli hi).1, hfh he b (hli hi).2⟩⟩
    rcases hl with hl | ⟨hl1, hl | hl⟩
    · exact .inl hl
    · exact .inr ⟨hl1, .inl (htl _ hl)⟩
    · exact .inr ⟨hl1, .inr (hfh he b hl)⟩

theorem heap_storeCell (s : State) (a b : Addr) (x : Val) (ha : a < s.heap.size) :
    (storeCell s a x).heap[b]? = if a = b then some (some x) else s.heap[b]? := by
  simp only [storeCell, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds, ha,
    ↓reduceIte]

/-- A cell of `ELoc` is a cell of the state. -/
theorem ELoc.isCell {tys : Tys} {bd : Body} {s : State} {f : Frame} {r : LocalId} {b : Addr}
    (h : ELoc tys bd s f r b) (ht : TopIs s f) : IsCell s b := by
  rcases h with ⟨x, -, hxb, -⟩ | ⟨-, ⟨w, hw, l, hl⟩ | hf⟩
  · exact isCell_top ht hxb
  · exact .inl ⟨w, List.mem_of_mem_tail hw, l, hl⟩
  · obtain ⟨w, hw, l, hl⟩ := hf.task
    exact .inr ⟨w, List.mem_append_right _ hw, l, hl⟩

/-- A store to cell `a` keeps the buffers of each other cell `b` (stage EL). -/
theorem bufKeep_storeCell {s : State} {a b : Addr} {x : Val} (h : OwnInv s) (ha : IsCell s a)
    (hb : IsCell s b) (ne : a ≠ b) : BufKeep s (storeCell s a x) b := by
  refine ⟨bufsAt_store_other h hb ha (Ne.symm ne), fun y hy => ?_⟩
  rw [storeCell_heap]
  have : a ≠ y := fun e => (h.out b y hb hy).1 (e ▸ ha)
  simp [this]

theorem bufKeep_refl (s : State) (b : Addr) : BufKeep s s b := ⟨rfl, fun _ _ => rfl⟩

/-- A change of the heap that keeps a cell and its buffers keeps the buffers of the cell. -/
theorem bufKeep_of_same {s s' : State} {b : Addr} (h : OwnInv s) (hb : IsCell s b)
    (e1 : s'.heap[b]? = s.heap[b]?) (he : ∀ y ∈ bufsAt s.heap b, s'.heap[y]? = s.heap[y]?) :
    BufKeep s s' b := by
  cases hv : s.heap[b]? with
  | none => exact ⟨by simp only [bufsAt, e1, hv], fun y hy => by simp [bufsAt, hv] at hy⟩
  | some o =>
    cases o with
    | none => exact ⟨by simp only [bufsAt, e1, hv], fun y hy => by simp [bufsAt, hv] at hy⟩
    | some v =>
      rcases h.tree b hb v hv with hbs' | ⟨tk, htk⟩
      · obtain ⟨bs, hbs'⟩ := Option.isSome_iff_exists.mp hbs'
        have hb0 : bufsAt s.heap b = bs := bufsAt_some hv hbs'
        refine ⟨?_, he⟩
        rw [hb0]
        exact bufsAt_some (by rw [e1]; exact hv)
          (treeBufs_congr _ _ _ _ _ hbs' fun y hy => he y (hb0 ▸ hy))
      · subst htk
        refine ⟨?_, he⟩
        simp [bufsAt, e1, hv, treeDepth, treeBufs]

/-- A change of the heap that keeps each old address keeps the buffers of each cell. -/
theorem bufKeep_of_heap {s s' : State} {b : Addr} (h : OwnInv s) (hb : IsCell s b)
    (hbs : b < s.heap.size) (he : ∀ y, y < s.heap.size → s'.heap[y]? = s.heap[y]?) :
    BufKeep s s' b :=
  bufKeep_of_same h hb (he b hbs) fun y hy => he y (h.out b y hb hy).2.1

/-- A cell that keeps its value or its shape, with each of its buffers, keeps its
buffers. -/
theorem keeps_bufKeep {s s' : State} {b : Addr} (h : OwnInv s) (hb : IsCell s b)
    (hk : Keeps s s' b) (he : ∀ y ∈ bufsAt s.heap b, s'.heap[y]? = s.heap[y]?) :
    BufKeep s s' b := by
  rcases hk with hk | ⟨k, w, w', hs, h0, h1, hk0, hk1⟩
  · exact bufKeep_of_same h hb hk he
  · have e0 : bufsAt s.heap b = [] := by
      unfold bufsAt; simp only [h0, flat_tree _ (flat_of_valOk hk0 hs.2), Option.getD_some]
    have e1 : bufsAt s'.heap b = [] := by
      unfold bufsAt; simp only [h1, flat_tree _ (flat_of_valOk hk1 hs.2), Option.getD_some]
    exact ⟨e1.trans e0.symm, fun _ hy => by rw [e0] at hy; cases hy⟩

/-- `OthersHold` with the buffers (stage C2): each cell of `ForkHeld` stays a cell of
`ForkHeld`, and it keeps its value or its shape and its buffers. The switch rules give
it: a task that waits at its fork does not change its cells. -/
def OthersHoldB (s s' : State) : Prop :=
  ∀ b, ForkHeld s b → ForkHeld s' b ∧ (b < s.heap.size → Keeps s s' b ∧ BufKeep s s' b)

/-- `OthersHoldB` does not read the frames of the new state. -/
theorem OthersHoldB.frames {s s' : State} (h : OthersHoldB s s') {W : List SFrame} :
    OthersHoldB s { s' with frames := W } :=
  fun b hb => ⟨(h b hb).1.congr rfl rfl, fun hlt => (h b hb).2 hlt⟩

/-- A buffer of a cell holds a list or a `Vec` (stage C2). -/
theorem bufV_of_mem_bufsAt {h : Array (Option Val)} {a y : Addr} (hy : y ∈ bufsAt h a) :
    BufV h y := by
  unfold bufsAt at hy
  split at hy
  · rename_i v _
    cases ht : treeBufs h treeDepth v with
    | none => rw [ht] at hy; cases hy
    | some bs => rw [ht] at hy; exact treeBufs_bufV h treeDepth v bs ht y hy
  · cases hy

/-- A buffer that keeps its value or its flat shape keeps its value: a flat value is not
a list or a `Vec` (stage C2). -/
theorem keeps_eq_of_bufV {s s' : State} {y : Addr} (hk : Keeps s s' y) (hb : BufV s.heap y) :
    s'.heap[y]? = s.heap[y]? := by
  rcases hk with hk | ⟨k, w, w', hs, h0, -, hk0, -⟩
  · exact hk
  · have hf := flat_of_valOk hk0 hs.2
    exfalso
    rcases hb with ⟨t, xs, hb⟩ | ⟨b, t, hb⟩
    · rw [hb] at h0; cases h0; simp [Flat, Data] at hf
    · rw [hb] at h0; cases h0; simp [Flat, Data] at hf

/-- A step that keeps `ForkHeld` and the heap keeps `OthersHoldB`. -/
theorem othersHoldB_of_eq {s s' : State} (hfh : ∀ b, ForkHeld s b → ForkHeld s' b)
    (he : s'.heap = s.heap) : OthersHoldB s s' :=
  fun b hb => ⟨hfh b hb, fun _ => ⟨keeps_of_eq (by rw [he]),
    by unfold BufKeep; rw [he]; exact ⟨rfl, fun _ _ => rfl⟩⟩⟩

/-- The environment of body `bd` has a slice field (stage C2). -/
def SrefEnv (tys : Tys) (bd : Body) : Prop := ∃ (j : Nat) (e : VTy), envFieldB tys bd j = some (.sref e)

/-- The default proof of `P → OthersHoldB` for a step that keeps the heap and
`ForkHeld`. -/
syntax "others_sameB" : tactic
macro_rules
  | `(tactic| others_sameB) => `(tactic| exact fun _ => othersHoldB_of_eq (by fork_held) rfl)
macro_rules
  | `(tactic| others_sameB) =>
    `(tactic| exact fun _ => othersHoldB_of_eq (by fork_held) (by assumption))

/-- `OthersHoldB` holds for a state with the same heap and `ForkHeld`. -/
theorem OthersHoldB.right {s s1 s2 : State} (h : OthersHoldB s s1) (hh : s2.heap = s1.heap)
    (hfh : ∀ b, ForkHeld s1 b → ForkHeld s2 b) : OthersHoldB s s2 := by
  intro b hb
  obtain ⟨h1, h2⟩ := h b hb
  refine ⟨hfh b h1, fun hlt => ?_⟩
  obtain ⟨k, bk⟩ := h2 hlt
  unfold Keeps at k ⊢; unfold BufKeep at bk ⊢; rw [hh]; exact ⟨k, bk⟩

/-- The default proof of `OthersHoldB` for a step that keeps the heap and `ForkHeld`. -/
syntax "others_heapB" : tactic
macro_rules
  | `(tactic| others_heapB) => `(tactic| exact othersHoldB_of_eq (by fork_held) rfl)
macro_rules
  | `(tactic| others_heapB) => `(tactic| exact othersHoldB_of_eq (by fork_held) (by assumption))

/-- `OthersHold` and the same buffers at each cell give `OthersHoldB`. -/
theorem OthersHold.withBufs {s s' : State} (h : OthersHold s s') (hown : OwnInv s)
    (hbs : ∀ (a y : Addr), IsCell s a → y ∈ bufsAt s.heap a → s'.heap[y]? = s.heap[y]?) :
    OthersHoldB s s' := by
  intro b hb
  have hbc : IsCell s b := by
    obtain ⟨w, hw, l, hl⟩ := hb.task
    exact .inr ⟨w, List.mem_append_right _ hw, l, hl⟩
  exact ⟨(h b hb).1, fun hlt => ⟨(h b hb).2 hlt,
    keeps_bufKeep hown hbc ((h b hb).2 hlt) fun y hy => hbs b y hbc hy⟩⟩

/-- A step that keeps `ForkHeld` and the heap below its size keeps `OthersHoldB`. -/
theorem othersHoldB_of_hold {s s' : State} (hown : OwnInv s)
    (hfh : ∀ b, ForkHeld s b → ForkHeld s' b)
    (hold : ∀ y, y < s.heap.size → s'.heap[y]? = s.heap[y]?) : OthersHoldB s s' :=
  OthersHold.withBufs (fun b hb => ⟨hfh b hb, fun hlt => keeps_of_eq (hold b hlt)⟩) hown
    fun a y ha hy => hold y (hown.out a y ha hy).2.1

/-- A drop of cell `a` keeps the buffers of each other cell `b`. -/
theorem bufKeep_drop {s s' : State} {a b : Addr} (h : OwnInv s) (ha : IsCell s a)
    (hb : IsCell s b) (ne : b ≠ a)
    (he : ∀ y, y ≠ a → y ∉ bufsAt s.heap a → s'.heap[y]? = s.heap[y]?) : BufKeep s s' b :=
  bufKeep_of_same h hb (he b ne fun hm => (h.out a b ha hm).1 hb) fun y hy =>
    he y (fun e => (h.out b y hb hy).1 (e ▸ ha)) (h.disj b a hb ha ne y hy)

/-- A cell of `ELoc` is not the cell of a local `l` of `f` that is not a target of `r` with a
heavy shape. -/
theorem ELoc.ne {tys : Tys} {bd : Body} {s : State} {f : Frame} {r l : LocalId} {a b : Addr}
    (h : ELoc tys bd s f r b) (ha : f.cells[l]? = some (some a)) (hd : ∀ x y, f.cells[x]? = some (some y) → f.cells[l]? = some (some y) → x = l)
    (hl : l ∈ (targets tys bd).getD r [] → (vecOf tys bd l).isSome = true ∨ (ownOf tys bd l).isSome = true → False) :
    a ≠ b := by
  rintro rfl
  rcases h with ⟨x, hxt, hxb, hxh⟩ | ⟨hn, -⟩
  · have := hd x a hxb ha
    subst this
    exact hl hxt hxh
  · exact hn l ha

theorem ELocI.ne {tys : Tys} {bd : Body} {s : State} {f : Frame} {r l : LocalId} {a b : Addr}
    (h : ELocI tys bd s f r b) (ha : f.cells[l]? = some (some a))
    (hd : ∀ x y, f.cells[x]? = some (some y) → f.cells[l]? = some (some y) → x = l)
    (hl : l ∈ (targets tys bd).getD r [] → (vecOf tys bd l).isSome = true ∨ (ownOf tys bd l).isSome = true → False) :
    a ≠ b :=
  h.1.ne ha hd hl

theorem ELocI.isCell {tys : Tys} {bd : Body} {s : State} {f : Frame} {r : LocalId} {b : Addr}
    (h : ELocI tys bd s f r b) (ht : TopIs s f) : IsCell s b :=
  h.1.isCell ht

/-- A store to the cell of a local that is not a `Vec` keeps the `Vec` locals. -/
theorem vecs_storeCell {tys : Tys} {bd : Body} {s : State} {f : Frame} {c i i' : Cells}
    {l : LocalId} {a : Addr} {r : Val}
    (hinv : FrameInv tys bd s f c i) (ha : f.cells[l]? = some (some a)) (hasz : a < s.heap.size)
    (hvn : vecOf tys bd l = none ∨ i'.has l = false)
    (hi : ∀ l' : LocalId, i'.has l' = true → l' ≠ l → i.has l' = true) :
    ∀ l' : LocalId, i'.has l' = true → (vecOf tys bd l').isSome = true →
      ∃ (a' b : Addr), f.cells[l']? = some (some a') ∧
        (storeCell s a r).heap[a']? = some (some (.vec b (vecOf tys bd l'))) := by
  intro l' hl' hv'
  have hne : l' ≠ l := fun e => by
    subst e
    rcases hvn with hvn | hvn
    · rw [hvn] at hv'; cases hv'
    · rw [hvn] at hl'; cases hl'
  obtain ⟨a', b, ha', hb⟩ := hinv.vecs l' (hi l' hl' hne) hv'
  refine ⟨a', b, ha', ?_⟩
  rw [heap_storeCell s a a' r hasz]
  have : a ≠ a' := fun e => hne (hinv.distinct l' l a' ha' (by rw [← e]; exact ha))
  simp only [this, ↓reduceIte]; exact hb

/-- A store to the cell `a` of local `l` keeps the values of the other owning locals. -/
theorem owns_storeCell {tys : Tys} {bd : Body} {s : State} {f : Frame} {c i i' : Cells}
    {l : LocalId} {a : Addr} {r : Val}
    (hinv : FrameInv tys bd s f c i) (ha : f.cells[l]? = some (some a)) (hasz : a < s.heap.size)
    (hvn : ownOf tys bd l = none ∨ i'.has l = false)
    (hi : ∀ l' : LocalId, i'.has l' = true → l' ≠ l → i.has l' = true) :
    ∀ (l' : LocalId) (k : VTy), i'.has l' = true → ownOf tys bd l' = some k →
      ∃ (a' : Addr) (v : Val), f.cells[l']? = some (some a') ∧
        (storeCell s a r).heap[a']? = some (some v) ∧ ValOk k v ∧
          LinLive (storeCell s a r) v := by
  intro l' k hl' hv'
  have hne : l' ≠ l := fun e => by
    subst e
    rcases hvn with hvn | hvn
    · rw [hvn] at hv'; cases hv'
    · rw [hvn] at hl'; cases hl'
  obtain ⟨a', v, ha', hb, hvk, hlv⟩ := hinv.owns l' k (hi l' hl' hne) hv'
  refine ⟨a', v, ha', ?_, hvk, linLive_of_eq rfl hlv⟩
  rw [heap_storeCell s a a' r hasz]
  have : a ≠ a' := fun e => hne (hinv.distinct l' l a' ha' (by rw [← e]; exact ha))
  simp only [this, ↓reduceIte]; exact hb

/-- The cells of a frame of a flat shape hold values with no address (`FrameInv.flatv`). -/
def FlatV (tys : Tys) (bd : Body) (s : State) (f : Frame) : Prop :=
  ∀ (l : LocalId) (a : Addr) (v : Val) (k : VTy), f.cells[l]? = some (some a) →
    s.heap[a]? = some (some v) → kindOf tys bd l = some k → k.flat → AddrFree flatDepth v

theorem addrFree_moved (n : Nat) : AddrFree n .moved := by cases n <;> trivial

/-- A store into the cell of local `l` of a value with no address (if the shape of `l`
is flat) keeps `FlatV`. -/
theorem flatv_storeCell {tys : Tys} {bd : Body} {s : State} {f : Frame} {c i : Cells}
    {l : LocalId} {a : Addr} {r : Val}
    (hinv : FrameInv tys bd s f c i) (ha : f.cells[l]? = some (some a)) (hasz : a < s.heap.size)
    (hr : ∀ k : VTy, kindOf tys bd l = some k → k.flat → AddrFree flatDepth r) :
    FlatV tys bd (storeCell s a r) f := by
  intro l' a' v k ha' hv hk hf
  rw [heap_storeCell s a a' r hasz] at hv
  by_cases e : a = a'
  · subst e
    have := hinv.distinct l' l a ha' ha
    subst this
    simp only [↓reduceIte, Option.some.injEq] at hv
    subst hv
    exact hr k hk hf
  · simp only [e, ↓reduceIte] at hv
    exact hinv.flatv l' a' v k ha' hv hk hf

/-- A value of a heavy shape is not a value of a unique flat shape. -/
theorem not_uniq_of_heavy {k0 : VTy} {w : Val} (h : k0.heavy) (hw : ValOk k0 w) (k : VTy)
    (hk : k.uniq = true ∧ k.flat) (hkw : ValOk k w) : False :=
  not_data_of_vecPart k0 _ w h.vecPart hw (flat_of_valOk hkw hk.2)

/-- `ItrAt` after a change of the frame and of the heap that keeps the targets, adds only new
cells, and keeps the cells of the heavy targets and of the frames below. -/
theorem itrAt_frame {tys : Tys} {bd : Body} {s s' : State} {f f' : Frame} {r : LocalId}
    {v : Val} (h : ItrAt tys bd s f r v) (htl : TailSub s s')
    (htg : ∀ x ∈ (targets tys bd).getD r [], f'.cells[x]? = f.cells[x]?)
    (hnew : ∀ (x : LocalId) (b : Addr), f'.cells[x]? = some (some b) →
      f.cells[x]? = some (some b) ∨ s.heap.size ≤ b)
    (hout : ∀ b : Addr, b < s.heap.size → (∀ x : LocalId, f.cells[x]? ≠ some (some b)) →
      (∃ w ∈ s.frames.tail, ∃ l : LocalId, w.cellOf l = some b) → Keeps s s' b)
    (hin : ∀ x ∈ (targets tys bd).getD r [], ∀ a : Addr, f.cells[x]? = some (some a) →
      HeavyL tys bd x → Keeps s s' a) : ItrAt tys bd s' f' r v := by
  obtain ⟨e, b, buf, ps, w, j, hi, he, hv, hw, ⟨k0, hk0, hwk⟩, hp, hx⟩ := h
  have hkeep : ∀ (_ : Keeps s s' b), s'.heap[b]? = some (some w) := by
    rintro (h | ⟨k, w1, w2, hk, h1, -, h2, -⟩)
    · rw [h]; exact hw
    · rw [hw] at h1; cases h1
      exact (not_uniq_of_heavy hk0 hwk k hk h2).elim
  rcases hx with ⟨x, hxt, hxb, hxh⟩ | ⟨hnf, hbl⟩
  · exact ⟨e, b, buf, ps, w, j, hi, he, hv, hkeep (hin x hxt b hxb hxh), ⟨k0, hk0, hwk⟩, hp,
      .inl ⟨x, hxt, by rw [htg x hxt]; exact hxb, hxh⟩⟩
  · refine ⟨e, b, buf, ps, w, j, hi, he, hv, hkeep (hout b (lt_of_getElem? hw) hnf hbl),
      ⟨k0, hk0, hwk⟩, hp, .inr ⟨fun x hxb => ?_, htl _ hbl⟩⟩
    rcases hnew x b hxb with h1 | h1
    · exact hnf x h1
    · exact absurd (lt_of_getElem? hw) (Nat.not_lt.mpr h1)

/-- A store to the cell `a` of local `l` keeps the iterators over elements, when `l` is no
such iterator with a value after the store, and is no target with a `Vec` part of one. -/
theorem itrs_storeCell {tys : Tys} {bd : Body} {s : State} {f : Frame} {c i i' : Cells}
    {l : LocalId} {a : Addr} {r : Val}
    (hinv : FrameInv tys bd s f c i) (ha : f.cells[l]? = some (some a)) (hasz : a < s.heap.size)
    (hl : itrOf tys bd l = none ∨ i'.has l = false)
    (hi : ∀ l' : LocalId, i'.has l' = true → l' ≠ l → i.has l' = true)
    (hx : ∀ r : LocalId, i'.has r = true → (itrOf tys bd r).isSome = true →
      l ∈ (targets tys bd).getD r [] → ¬ HeavyL tys bd l) :
    ItrsAt tys bd (storeCell s a r) f i' := by
  intro l' hl' hv
  have hne : l' ≠ l := fun e => by
    subst e
    rcases hl with hl | hl
    · rw [hl] at hv; cases hv
    · rw [hl] at hl'; cases hl'
  obtain ⟨b, v, hb, hv', hra⟩ := hinv.itrs l' (hi l' hl' hne) hv
  have hab : a ≠ b := fun e => hne (hinv.distinct l' l b hb (e ▸ ha))
  refine ⟨b, v, hb, by rw [heap_storeCell s a b r hasz]; simp [hab, hv'],
    itrAt_frame hra (.of_eq rfl) (fun _ _ => rfl) (fun _ _ h => .inl h) ?_ ?_⟩
  · intro b' _ hnf _
    refine keeps_of_eq ?_
    rw [heap_storeCell s a b' r hasz]
    simp [show a ≠ b' from fun e => hnf l (e ▸ ha)]
  · intro x hxt b' hxb hxh
    refine keeps_of_eq ?_
    have hne' : a ≠ b' := fun e => by
      have := hinv.distinct x l b' hxb (e ▸ ha)
      subst this; exact hx l' hl' hv hxt hxh
    rw [heap_storeCell s a b' r hasz]; simp [hne']

theorem keeps_elems {s s' : State} {a buf : Addr} {j hi : Nat} (h : Keeps s s' a)
    (hv : s.heap[a]? = some (some (.iter (.elems buf j hi)))) :
    s'.heap[a]? = some (some (.iter (.elems buf j hi))) := by
  rcases h with h | ⟨k, w, w', hk, h1, -, h2, -⟩
  · rw [h]; exact hv
  · rw [hv] at h1; cases h1
    obtain ⟨hk, -⟩ := hk
    cases k <;> first | exact h2.elim | cases hk

/-- The iterators over elements after a change of the frame and of the heap. -/
theorem itrs_frame {tys : Tys} {bd : Body} {s s' : State} {f f' : Frame} {c i i' : Cells}
    (hinv : FrameInv tys bd s f c i) (htl : TailSub s s')
    (hr : ∀ r : LocalId, i'.has r = true → (itrOf tys bd r).isSome = true → i.has r = true ∧
      f'.cells[r]? = f.cells[r]? ∧ (∀ a : Addr, f.cells[r]? = some (some a) → Keeps s s' a) ∧
      ∀ x ∈ (targets tys bd).getD r [], f'.cells[x]? = f.cells[x]? ∧
        ∀ a : Addr, f.cells[x]? = some (some a) → HeavyL tys bd x → Keeps s s' a)
    (hnew : ∀ (x : LocalId) (b : Addr), f'.cells[x]? = some (some b) →
      f.cells[x]? = some (some b) ∨ s.heap.size ≤ b)
    (hout : ∀ b : Addr, b < s.heap.size → (∀ x : LocalId, f.cells[x]? ≠ some (some b)) →
      (∃ w ∈ s.frames.tail, ∃ l : LocalId, w.cellOf l = some b) → Keeps s s' b) :
    ItrsAt tys bd s' f' i' := by
  intro r hr' hv
  obtain ⟨h1, h2, h3, h4⟩ := hr r hr' hv
  obtain ⟨a, v, ha, hv', hra⟩ := hinv.itrs r h1 hv
  refine ⟨a, v, by rw [h2]; exact ha, ?_, itrAt_frame hra htl (fun x hx => (h4 x hx).1) hnew hout
    fun x hx => (h4 x hx).2⟩
  obtain ⟨_, _, _, _, _, _, _, _, rfl, _⟩ := hra
  exact keeps_elems (h3 a ha) hv'

/-- A state where the cells of a frame are the same and all cells keep their values or their
flat shapes keeps the iterators over elements. -/
theorem itrs_keep {tys : Tys} {bd : Body} {s s' : State} {f f' : Frame} {c i i' : Cells}
    (hinv : FrameInv tys bd s f c i) (hc : f'.cells = f.cells)
    (hi : ∀ r, i'.has r = true → i.has r = true)
    (hh : ∀ (l : LocalId) (a : Addr), f.cells[l]? = some (some a) → Keeps s s' a)
    (htl : TailSub s s')
    (hout : ∀ w ∈ s.frames.tail, ∀ (l : LocalId) (b : Addr), w.cellOf l = some b →
      Keeps s s' b) : ItrsAt tys bd s' f' i' :=
  itrs_frame hinv htl (fun r h _ => ⟨hi r h, by rw [hc], hh r, fun x _ => ⟨by rw [hc],
    fun a ha _ => hh x a ha⟩⟩) (fun _ _ h => .inl (by rw [← hc]; exact h))
    fun b _ _ ⟨w, hw, l, hl⟩ => hout w hw l b hl

/-- A local of `i` can hold a reference into a buffer of a cell that is not a target: it is
an element reference local or an item reference local with a reference shape, or a slice
reference local (stage C2). -/
def ERefIn (tys : Tys) (bd : Body) (i : Cells) : Prop :=
  ∃ r, i.has r = true ∧ (((refKindOf tys bd r).isSome = true ∧
    (erefL bd r = true ∨ irefL tys bd r = true)) ∨ (srefOf tys bd r).isSome = true)

/-- A local of init state `i` can hold an element reference that is no item reference
(stage C2): a reference into a buffer of a cell of this task. -/
def ERefInL (tys : Tys) (bd : Body) (i : Cells) : Prop :=
  ∃ r, i.has r = true ∧ (refKindOf tys bd r).isSome = true ∧ erefL bd r = true ∧
    irefL tys bd r = false

theorem ERefInL.toIn {tys : Tys} {bd : Body} {i : Cells} (h : ERefInL tys bd i) :
    ERefIn tys bd i := by
  obtain ⟨r, hr, hk, he, -⟩ := h
  exact ⟨r, hr, .inl ⟨hk, .inl he⟩⟩

/-- A cell of `ForkHeld` is a cell of the state. -/
theorem ForkHeld.isCell {s : State} {b : Addr} (h : ForkHeld s b) : IsCell s b := by
  obtain ⟨w, hw, l, hl⟩ := h.task
  exact .inr ⟨w, List.mem_append_right _ hw, l, hl⟩

theorem keeps_slice {s s' : State} {a buf : Addr} {lo hi : Nat} (h : Keeps s s' a)
    (hv : s.heap[a]? = some (some (.slice buf lo hi))) :
    s'.heap[a]? = some (some (.slice buf lo hi)) := by
  rcases h with h | ⟨k, w, w', hk, h1, -, h2, -⟩
  · rw [h]; exact hv
  · rw [hv] at h1; cases h1
    obtain ⟨hk, -⟩ := hk
    cases k <;> first | exact h2.elim | cases hk

/-- `SliceAt` after a change that keeps the capture cell, the buffers of each cell of
`ForkHeld` that is not a cell of the frame, and `ForkHeld`. The new cells of the frame are
old cells of the frame or new addresses. -/
theorem sliceC_heap {s s' : State} {c b : Addr} {e : VTy} (h : SliceC s c e b)
    (hc : Keeps s s' c ∧ s'.capture.getD c false = true) (hbk : BufKeep s s' b)
    (hfh : ForkHeld s b → ForkHeld s' b) : SliceC s' c e b := by
  obtain ⟨-, buf, lo, hi, xs, hcv, hbuf, hf, hxs, hle, hok⟩ := h
  obtain ⟨e1, e2⟩ := hbk
  exact ⟨hc.2, buf, lo, hi, xs, keeps_slice hc.1 hcv, by rw [e1]; exact hbuf, hfh hf,
    by rw [e2 buf hbuf]; exact hxs, hle, hok⟩

/-- A cell of `SliceC` is an address of the heap. -/
theorem SliceC.lt {s : State} {c b : Addr} {e : VTy} (h : SliceC s c e b) : b < s.heap.size := by
  obtain ⟨-, buf, -, -, -, -, hbuf, -⟩ := h
  exact lt_of_mem_bufsAt hbuf

theorem SliceC.forkHeld {s : State} {c b : Addr} {e : VTy} (h : SliceC s c e b) : ForkHeld s b := by
  obtain ⟨-, -, -, -, -, -, -, hf, -⟩ := h
  exact hf

/-- `SliceAt` after a change that keeps the capture cell, the buffers of each cell of
`ForkHeld` that is not a cell of the frame, and `ForkHeld`. The new cells of the frame are
old cells of the frame or new addresses. -/
theorem sliceAt_heap {s s' : State} {f f' : Frame} {c : Addr} {e : VTy} (h : SliceAt s f c e)
    (hc : Keeps s s' c ∧ s'.capture.getD c false = true)
    (hnew : ∀ (x : LocalId) (b : Addr), f'.cells[x]? = some (some b) →
      f.cells[x]? = some (some b) ∨ s.heap.size ≤ b)
    (hbk : ∀ b, ForkHeld s b → (∀ x : LocalId, f.cells[x]? ≠ some (some b)) →
      b < s.heap.size → BufKeep s s' b)
    (hfh : ∀ b, ForkHeld s b → ForkHeld s' b) : SliceAt s' f' c e := by
  obtain ⟨b, hs, hnf⟩ := h
  refine ⟨b, sliceC_heap hs hc (hbk b hs.forkHeld hnf hs.lt) (hfh b), fun x hx => ?_⟩
  rcases hnew x b hx with h1 | h1
  · exact hnf x h1
  · exact absurd hs.lt (Nat.not_lt.mpr h1)

/-- The slice reference locals after a change of the frame and of the heap (stage C2). -/
theorem srefs_frame {tys : Tys} {bd : Body} {s s' : State} {f f' : Frame} {c i i' : Cells}
    (hinv : FrameInv tys bd s f c i)
    (hr : ∀ r : LocalId, i'.has r = true → (srefOf tys bd r).isSome = true → i.has r = true ∧
      f'.cells[r]? = f.cells[r]? ∧ ∀ a : Addr, f.cells[r]? = some (some a) → Keeps s s' a)
    (hnew : ∀ (x : LocalId) (b : Addr), f'.cells[x]? = some (some b) →
      f.cells[x]? = some (some b) ∨ s.heap.size ≤ b)
    (hkc : ∀ a : Addr, s.capture.getD a false = true →
      Keeps s s' a ∧ s'.capture.getD a false = true)
    (hbk : ERefIn tys bd i → ∀ b, ForkHeld s b → (∀ x : LocalId, f.cells[x]? ≠ some (some b)) →
      b < s.heap.size → BufKeep s s' b)
    (hfh : ERefIn tys bd i → ∀ b, ForkHeld s b → ForkHeld s' b) : SRefsAt tys bd s' f' i' := by
  intro r e hr' he
  obtain ⟨h1, h2, h3⟩ := hr r hr' (by simp [he])
  have hin : ERefIn tys bd i := ⟨r, h1, .inr (by simp [he])⟩
  obtain ⟨a, c', ha, hv, hs⟩ := hinv.srefs r e h1 he
  exact ⟨a, c', by rw [h2]; exact ha, by rw [keeps_ref (h3 a ha) hv]; exact hv,
    sliceAt_heap hs (hkc c' (by obtain ⟨_, h1, _⟩ := hs; exact h1.1)) hnew (hbk hin) (hfh hin)⟩

/-- The slice reference locals after a change that keeps each old address and its capture
flag (stage C2). -/
theorem srefs_grow {tys : Tys} {bd : Body} {s s' : State} {f f' : Frame} {c i i' : Cells}
    (hinv : FrameInv tys bd s f c i)
    (hr : ∀ r : LocalId, i'.has r = true → (srefOf tys bd r).isSome = true → i.has r = true ∧
      f'.cells[r]? = f.cells[r]?)
    (hnew : ∀ (x : LocalId) (b : Addr), f'.cells[x]? = some (some b) →
      f.cells[x]? = some (some b) ∨ s.heap.size ≤ b)
    (hhp : ∀ y, y < s.heap.size → s'.heap[y]? = s.heap[y]?)
    (hcp : ∀ y, y < s.heap.size → s'.capture.getD y false = s.capture.getD y false)
    (hfh : ∀ b, ForkHeld s b → ForkHeld s' b) : SRefsAt tys bd s' f' i' :=
  srefs_frame hinv (fun r h hs => ⟨(hr r h hs).1, (hr r h hs).2,
      fun a ha => keeps_of_eq (hhp a (by
        obtain ⟨_, v, hv, _⟩ := hinv.live _ a ha
        exact lt_of_getElem? hv))⟩) hnew
    (fun x hx => have hlt := lt_of_capture hinv.own hx
      ⟨keeps_of_eq (hhp x hlt), by rw [hcp x hlt]; exact hx⟩)
    (fun _ b hb _ hlt => bufKeep_of_heap hinv.own hb.isCell hlt hhp) fun _ => hfh

/-- A state where the cells of the frame are the same and keep their values keeps the slice
reference locals (stage C2). -/
theorem srefs_keep {tys : Tys} {bd : Body} {s s' : State} {f f' : Frame} {c i i' : Cells}
    (hinv : FrameInv tys bd s f c i) (hc : f'.cells = f.cells)
    (hi : ∀ r, i'.has r = true → i.has r = true)
    (hh : ∀ (l : LocalId) (a : Addr), f.cells[l]? = some (some a) → Keeps s s' a)
    (hkc : ∀ a : Addr, s.capture.getD a false = true →
      Keeps s s' a ∧ s'.capture.getD a false = true)
    (hbk : ERefIn tys bd i → ∀ b, ForkHeld s b → (∀ x : LocalId, f.cells[x]? ≠ some (some b)) →
      b < s.heap.size → BufKeep s s' b)
    (hfh : ERefIn tys bd i → ∀ b, ForkHeld s b → ForkHeld s' b) : SRefsAt tys bd s' f' i' :=
  srefs_frame hinv (fun r h _ => ⟨hi r h, by rw [hc], hh r⟩)
    (fun _ _ h => .inl (by rw [← hc]; exact h)) hkc hbk hfh

/-- A store to the cell `a` of local `l` keeps the slice reference locals, when `l` is no
such local with a value after the store (stage C2). -/
theorem srefs_storeCell {tys : Tys} {bd : Body} {s : State} {f : Frame} {c i i' : Cells}
    {l : LocalId} {a : Addr} {r : Val}
    (hinv : FrameInv tys bd s f c i) (ha : f.cells[l]? = some (some a)) (hasz : a < s.heap.size)
    (hl : srefOf tys bd l = none ∨ i'.has l = false)
    (hi : ∀ l' : LocalId, i'.has l' = true → l' ≠ l → i.has l' = true) :
    SRefsAt tys bd (storeCell s a r) f i' := by
  have hca : IsCell s a := isCell_top hinv.top ha
  refine srefs_frame hinv (fun l' hl' hv => ?_) (fun _ _ h => .inl h) (fun x hx => ?_)
    (fun _ b hb hnf _ => bufKeep_storeCell hinv.own hca hb.isCell fun e => hnf l (e ▸ ha))
    (fun _ b h => h)
  · have hne : l' ≠ l := fun e => by
      subst e
      rcases hl with hl | hl
      · rw [hl] at hv; cases hv
      · rw [hl] at hl'; cases hl'
    refine ⟨hi l' hl' hne, rfl, fun b hb => keeps_of_eq ?_⟩
    have hab : a ≠ b := fun e => hne (hinv.distinct l' l b hb (e ▸ ha))
    rw [heap_storeCell s a b r hasz]; simp [hab]
  · have hax : a ≠ x := fun e => by
      rw [← e, hinv.own.capC a hca] at hx; cases hx
    exact ⟨keeps_of_eq (by rw [heap_storeCell s a x r hasz]; simp [hax]), hx⟩

/-- A state where the cells of the frame keep their values or their flat shapes keeps
`FlatV`. -/
theorem flatv_keep {tys : Tys} {bd : Body} {s s' : State} {f : Frame} {c i : Cells}
    (hinv : FrameInv tys bd s f c i)
    (hh : ∀ (l : LocalId) (a : Addr), f.cells[l]? = some (some a) → Keeps s s' a) :
    FlatV tys bd s' f := by
  intro l a v k ha hv hk hf
  rcases hh l a ha with e | ⟨k', w, w', ⟨-, hf'⟩, -, h2, -, hv'⟩
  · exact hinv.flatv l a v k ha (e ▸ hv) hk hf
  · rw [h2] at hv; cases hv; exact addrFree_of_flat hf' hv'

/-- A value of a flat shape is no continuation value. -/
theorem noKont_of_valOk {k : VTy} {v : Val} (h : ValOk k v) (hd : k.flat) (n : Nat) :
    v ≠ .kont n := by
  intro e; subst e
  cases k <;> simp [ValOk] at h
  simp [VTy.flat, VTy.noVec] at hd

/-- The continuation values of the cells of a frame stay of the running task (U5g.3):
each cell of `f'` is the cell of the same local in `f`, the step keeps (`Keeps`) it, and
it makes no old record fresh. -/
theorem kmall_keep {tys : Tys} {bd : Body} {s s' : State} {f f' : Frame}
    (H : ∀ (l : LocalId) (a : Addr) (k : Nat), f.cells[l]? = some (some a) →
      s.heap[a]? = some (some (.kont k)) → kontOf tys bd l = true ∧ KMine s k)
    (hlt : ∀ (l : LocalId) (a : Addr) (k : Nat), f.cells[l]? = some (some a) →
      s.heap[a]? = some (some (.kont k)) → k < s.conts.size)
    (hc : ∀ (l : LocalId) (a : Addr), f'.cells[l]? = some (some a) → f.cells[l]? = some (some a))
    (hk : ∀ (l : LocalId) (a : Addr), f.cells[l]? = some (some a) → Keeps s s' a)
    (hkm : KMineUp s s') :
    ∀ (l : LocalId) (a : Addr) (k : Nat), f'.cells[l]? = some (some a) →
      s'.heap[a]? = some (some (.kont k)) → kontOf tys bd l = true ∧ KMine s' k := by
  intro l a k ha hv
  have ha0 := hc l a ha
  rcases hk l a ha0 with e | ⟨kk, w, w', ⟨-, hfl⟩, -, hw', -, hok'⟩
  · rw [e] at hv
    exact ⟨(H l a k ha0 hv).1, hkm k (hlt l a k ha0 hv) (H l a k ha0 hv).2⟩
  · rw [hv] at hw'; cases hw'
    exact absurd rfl (noKont_of_valOk hok' hfl k)

/-- The stored value is no continuation value (U5g.3). -/
syntax "kont_no" : tactic
macro_rules
  | `(tactic| kont_no) => `(tactic| (intro _ e; cases e; done))
macro_rules
  | `(tactic| kont_no) => `(tactic| (intro _ e; simp at e; done))
macro_rules
  | `(tactic| kont_no) => `(tactic|
      (exact fun n e => absurd e (noKont_of_valOk (by assumption) (kindOf_depth (by assumption)) n)))
macro_rules
  | `(tactic| kont_no) => `(tactic|
      (exact fun n e => absurd e (noKont_of_valOk (by assumption) (by assumption) n)))

/-- `kmall` in a state with the same records and running task, where each continuation
value of a cell of `f'` is the value of the cell of the same local in `f`. -/
theorem kmall_of {tys : Tys} {bd : Body} {s s' : State} {f f' : Frame}
    (H : ∀ (l : LocalId) (a : Addr) (k : Nat), f.cells[l]? = some (some a) →
      s.heap[a]? = some (some (.kont k)) → kontOf tys bd l = true ∧ KMine s k)
    (hcs : s'.conts = s.conts) (hcur : s'.cur = s.cur)
    (hc : ∀ (l : LocalId) (a : Addr) (k : Nat), f'.cells[l]? = some (some a) →
      s'.heap[a]? = some (some (.kont k)) →
      f.cells[l]? = some (some a) ∧ s.heap[a]? = some (some (.kont k))) :
    ∀ (l : LocalId) (a : Addr) (k : Nat), f'.cells[l]? = some (some a) →
      s'.heap[a]? = some (some (.kont k)) → kontOf tys bd l = true ∧ KMine s' k := by
  intro l a k ha hv
  obtain ⟨h0, h1⟩ := hc l a k ha hv
  refine ⟨(H l a k h0 h1).1, fun r hr hst => ?_⟩
  rw [hcs] at hr; rw [hcur]
  exact (H l a k h0 h1).2 r hr hst

theorem FrameInv.kmall_lt {tys : Tys} {bd : Body} {s : State} {f : Frame} {c i : Cells}
    (h : FrameInv tys bd s f c i) :
    ∀ (l : LocalId) (a : Addr) (k : Nat), f.cells[l]? = some (some a) →
      s.heap[a]? = some (some (.kont k)) → k < s.conts.size :=
  fun _ a k ha hv => h.own.kont a k (isCell_top h.top ha) hv

/-- A store to the cell `a` of local `l0` of a value that is no continuation value, or a
continuation value of the running task in a continuation local, keeps `kmall`. -/
theorem kmall_storeCell {tys : Tys} {bd : Body} {s : State} {f : Frame} {a : Addr} {r : Val}
    {l0 : LocalId}
    (H : ∀ (l : LocalId) (a' : Addr) (k : Nat), f.cells[l]? = some (some a') →
      s.heap[a']? = some (some (.kont k)) → kontOf tys bd l = true ∧ KMine s k)
    (hasz : a < s.heap.size) (hla : f.cells[l0]? = some (some a))
    (hd : ∀ (l₁ l₂ : LocalId) (a : Addr), f.cells[l₁]? = some (some a) →
      f.cells[l₂]? = some (some a) → l₁ = l₂)
    (hr : ∀ n, r = .kont n → kontOf tys bd l0 = true ∧ KMine s n) :
    ∀ (l : LocalId) (a' : Addr) (k : Nat), f.cells[l]? = some (some a') →
      (storeCell s a r).heap[a']? = some (some (.kont k)) →
        kontOf tys bd l = true ∧ KMine (storeCell s a r) k := by
  intro l a' k ha' hv
  rw [heap_storeCell s a a' r hasz] at hv
  split at hv
  · rename_i e; subst e; cases hv
    rw [hd l l0 a ha' hla]; exact hr k rfl
  · exact H l a' k ha' hv

/-- A store to the cell `a` of local `l` keeps the continuation locals (M9). -/
theorem kontsAt_storeCell {tys : Tys} {bd : Body} {s : State} {f : Frame} {c i i' : Cells}
    {l : LocalId} {a : Addr} {r : Val}
    (hinv : FrameInv tys bd s f c i) (ha : f.cells[l]? = some (some a)) (hasz : a < s.heap.size)
    (hvn : kontOf tys bd l = false ∨ i'.has l = false)
    (hi : ∀ l' : LocalId, i'.has l' = true → l' ≠ l → i.has l' = true) :
    KontsAt tys bd (storeCell s a r) f i' := by
  intro l' hl' hv'
  have hne : l' ≠ l := fun e => by
    subst e
    rcases hvn with hvn | hvn
    · rw [hvn] at hv'; cases hv'
    · rw [hvn] at hl'; cases hl'
  obtain ⟨a', k, ha', hb, hlt, hm⟩ := hinv.konts l' (hi l' hl' hne) hv'
  refine ⟨a', k, ha', ?_, hlt, hm⟩
  rw [heap_storeCell s a a' r hasz]
  have : a ≠ a' := fun e => hne (hinv.distinct l' l a' ha' (by rw [← e]; exact ha))
  simp only [this, ↓reduceIte]; exact hb

/-- A store to the cell `a` of local `l` keeps the scope capability locals (M10 part 3). -/
theorem scpsAt_storeCell {tys : Tys} {bd : Body} {s : State} {f : Frame} {c i i' : Cells}
    {l : LocalId} {a : Addr} {r : Val}
    (hinv : FrameInv tys bd s f c i) (ha : f.cells[l]? = some (some a)) (hasz : a < s.heap.size)
    (hvn : scpOf tys bd l = false ∨ i'.has l = false)
    (hi : ∀ l' : LocalId, i'.has l' = true → l' ≠ l → i.has l' = true) :
    ScpsAt tys bd (storeCell s a r) f i' := by
  intro l' hl' hv'
  have hne : l' ≠ l := fun e => by
    subst e
    rcases hvn with hvn | hvn
    · rw [hvn] at hv'; cases hv'
    · rw [hvn] at hl'; cases hl'
  obtain ⟨a', k, ha', hb, hlt⟩ := hinv.scps l' (hi l' hl' hne) hv'
  refine ⟨a', k, ha', ?_, hlt⟩
  rw [heap_storeCell s a a' r hasz]
  have : a ≠ a' := fun e => hne (hinv.distinct l' l a' ha' (by rw [← e]; exact ha))
  simp only [this, ↓reduceIte]; exact hb

/-- A store of a value that is not a task handle to the cell `a` of local `l` keeps the
task handle locals (M10 part 3). -/
theorem tsksAt_storeCell {tys : Tys} {bd : Body} {s : State} {f : Frame} {c i i' : Cells}
    {l : LocalId} {a : Addr} {r : Val}
    (hinv : FrameInv tys bd s f c i) (ha : f.cells[l]? = some (some a)) (hasz : a < s.heap.size)
    (hvn : tskOf tys bd l = false ∨ i'.has l = false)
    (hi : ∀ l' : LocalId, i'.has l' = true → l' ≠ l → i.has l' = true)
    (hr : ∀ t, r ≠ .task t) (hrf : tskOf tys bd l = false ∨ Flat r) :
    TsksAt tys bd (storeCell s a r) f c i' := by
  refine ⟨fun l' hl' hv' => ?_, fun l' a' t hv' ha' hb => ?_, fun l' a' w hv' ha' hb => ?_,
    fun l' a' t hv' ha' hb => ?_⟩
  · have hne : l' ≠ l := fun e => by
      subst e
      rcases hvn with hvn | hvn
      · rw [hvn] at hv'; cases hv'
      · rw [hvn] at hl'; cases hl'
    obtain ⟨a', k, ha', hb⟩ := hinv.tsks.1 l' (hi l' hl' hne) hv'
    refine ⟨a', k, ha', ?_⟩
    rw [heap_storeCell s a a' r hasz]
    have : a ≠ a' := fun e => hne (hinv.distinct l' l a' ha' (by rw [← e]; exact ha))
    simp only [this, ↓reduceIte]; exact hb
  · rw [heap_storeCell s a a' r hasz] at hb
    split at hb
    · cases hb; exact absurd rfl (hr t)
    · exact hinv.tsks.2 l' a' t hv' ha' hb
  · rw [heap_storeCell s a a' r hasz] at hb
    split at hb
    · cases hb
      rename_i e
      have hl : l' = l := hinv.distinct l' l a' ha' (by rw [← e]; exact ha)
      subst hl
      rcases hrf with hrf | hrf
      · rw [hrf] at hv'; cases hv'
      · exact .inl hrf
    · exact hinv.tsks.val l' a' w hv' ha' hb
  · rw [heap_storeCell s a a' r hasz] at hb
    split at hb
    · cases hb; exact absurd rfl (hr t)
    · exact hinv.tsks.res l' a' t hv' ha' hb

/-- A store to a cell of the frame keeps `VRefBelow`. -/
theorem VRefBelow.storeCell {tys : Tys} {bd : Body} {s : State} {f : Frame} {r l : LocalId}
    {a : Addr} {w x : Val} (h : VRefBelow tys bd s f r w) (ha : f.cells[l]? = some (some a))
    (hasz : a < s.heap.size) : VRefBelow tys bd (storeCell s a x) f r w := by
  obtain ⟨e, b, ps, hre, rfl, hb, hnf, hw⟩ := h
  have hab : a ≠ b := fun hh => hnf l (hh ▸ ha)
  exact ⟨e, b, ps, hre, rfl, hb.of_eq (by rw [heap_storeCell s a b x hasz]; simp [hab]), hnf, hw⟩

/-- A store to the cell `a` of local `l` keeps `CapOk`, when a store to a `Vec` local
with a value after it stores a `Vec`. -/
theorem CapOk.storeCell {tys : Tys} {bd : Body} {s : State} {f : Frame} {c i i' : Cells}
    {l l' : LocalId} {a : Addr} {r : Val} {cl : ClosureId} {j : Nat} {a0 : Addr}
    (hinv : FrameInv tys bd s f c i) (ha : f.cells[l]? = some (some a)) (hasz : a < s.heap.size)
    (hi : ∀ x : LocalId, i'.has x = true → x ≠ l → i.has x = true)
    (hvx : (vecOf tys bd l).isSome = true → i'.has l = true → ∃ u, r = .vec u (vecOf tys bd l))
    (h : CapOk tys bd s f i l' cl j a0) : CapOk tys bd (storeCell s a r) f i' l' cl j a0 := by
  refine h.keep (fun hcf => ?_) (fun x _ hxv => ⟨rfl, fun b hb hxi hold => ?_⟩) (.of_eq rfl)
    (fun _ _ hb => .inl hb) (fun b hnf _ _ => keeps_of_eq ?_)
  · have hne : a ≠ a0 := fun e => by
      rw [← e, hinv.own.capC a (isCell_top hinv.top ha)] at hcf; cases hcf
    exact ⟨keeps_of_eq (by rw [heap_storeCell s a a0 r hasz]; simp [hne]), hcf⟩
  · by_cases hab : a = b
    · subst hab
      have hxl : x = l := hinv.distinct x l a hb ha
      subst hxl
      obtain ⟨u, rfl⟩ := hvx hxv hxi
      exact ⟨u, by rw [heap_storeCell s a a _ hasz]; simp⟩
    · have hxl : x ≠ l := fun e => hab (by subst e; rw [ha] at hb; cases hb; rfl)
      obtain ⟨u, hu⟩ := hold (hi x hxi hxl)
      exact ⟨u, by rw [heap_storeCell s a b r hasz]; simp [hab, hu]⟩
  · have hab : a ≠ b := fun e => hnf l (e ▸ ha)
    rw [heap_storeCell s a b r hasz]; simp [hab]

/-- A store to the cell `a` of local `l` keeps the values of the other function
locals. -/
theorem fns_storeCell {tys : Tys} {bd : Body} {s : State} {f : Frame} {c i i' : Cells}
    {l : LocalId} {a : Addr} {r : Val}
    (hinv : FrameInv tys bd s f c i) (ha : f.cells[l]? = some (some a)) (hasz : a < s.heap.size)
    (hvn : fnOf tys bd l = false ∨ i'.has l = false)
    (hi : ∀ l' : LocalId, i'.has l' = true → l' ≠ l → i.has l' = true)
    (hki : ∀ x : LocalId, i.has x = true → i'.has x = true)
    (hvx : (vecOf tys bd l).isSome = true → i'.has l = true → ∃ u, r = .vec u (vecOf tys bd l)) :
    ∀ l' : LocalId, i'.has l' = true → fnOf tys bd l' = true →
      ∃ (a' : Addr) (v : Val), f.cells[l']? = some (some a') ∧
        (storeCell s a r).heap[a']? = some (some v) ∧ FnVal ((fnSrcs tys bd).getD l' []) v ∧
        KeptOk tys bd f i' (CapOk tys bd (storeCell s a r) f i' l') v := by
  intro l' hl' hv'
  have hne : l' ≠ l := fun e => by
    subst e
    rcases hvn with hvn | hvn
    · rw [hvn] at hv'; cases hv'
    · rw [hvn] at hl'; cases hl'
  obtain ⟨a', v, ha', hb, hvk, hko⟩ := hinv.fns l' (hi l' hl' hne) hv'
  refine ⟨a', v, ha', ?_, hvk, hko.mono (fun _ x _ _ _ _ hx hxa => ⟨hxa, hki x hx⟩)
    fun _ _ _ hc => hc.storeCell hinv ha hasz hi hvx⟩
  rw [heap_storeCell s a a' r hasz]
  have : a ≠ a' := fun e => hne (hinv.distinct l' l a' ha' (by rw [← e]; exact ha))
  simp only [this, ↓reduceIte]; exact hb

/-- The receivers keep their references when each cell of the frame keeps its value or
its shape (`Keeps`), and the init state has fewer values. The frame `g` has the
cells of `f`. -/
theorem vrefs_keep {tys : Tys} {bd : Body} {s s' : State} {f g : Frame} {c i i' : Cells}
    (hinv : FrameInv tys bd s f c i) (hg : g.cells = f.cells)
    (hi : ∀ y : LocalId, i'.has y = true → i.has y = true)
    (hh : ∀ (l : LocalId) (a : Addr), f.cells[l]? = some (some a) → Keeps s s' a)
    (htl : TailSub s s')
    (hout : ∀ w ∈ s.frames.tail, ∀ (y : LocalId) (b : Addr), w.cellOf y = some b →
      Keeps s s' b) :
    ∀ r : LocalId, i'.has r = true → (vrefOf tys bd r).isSome = true →
      ∃ (a : Addr) (v : Val), g.cells[r]? = some (some a) ∧ s'.heap[a]? = some (some v) ∧
        (VRefAt tys bd s' g i' r v ∨ VRefBelow tys bd s' g r v) := by
  intro r hr hv
  obtain ⟨ar, v, har, hv', hra⟩ := hinv.vrefs r (hi r hr) hv
  rcases hra with ⟨e, x, b, ps, hre, hxt, hxe, rfl, hx⟩ | hbl
  · refine ⟨ar, _, by rw [hg]; exact har, by rw [keeps_ref (hh r ar har) hv']; exact hv',
      .inl ⟨e, x, b, ps, hre, hxt, hxe, rfl, ?_⟩⟩
    rw [hg]
    rcases hx with hc | ⟨hc, hb⟩
    · exact .inl hc
    · exact .inr ⟨hc, fun hxi => keeps_vecIn (hh x b hc) (hb (hi x hxi))⟩
  · obtain ⟨e, b, ps, -, rfl, -⟩ := id hbl
    exact ⟨ar, _, by rw [hg]; exact har, by rw [keeps_ref (hh r ar har) hv']; exact hv',
      .inr (hbl.keep htl (fun x b hb => .inl (hg ▸ hb)) hout)⟩

/-- The receivers keep their references after a store to the cell of local `l`, when
`l` is not a receiver with a value after the store, and a store to a target of a
receiver with a value stores a `Vec` when the target has a value after it. -/
theorem vrefs_storeCell {tys : Tys} {bd : Body} {s : State} {f : Frame} {c i i' : Cells}
    {l : LocalId} {a : Addr} {rv : Val}
    (hinv : FrameInv tys bd s f c i) (ha : f.cells[l]? = some (some a)) (hasz : a < s.heap.size)
    (hl : vrefOf tys bd l = none ∨ i'.has l = false)
    (hi : ∀ r : LocalId, i'.has r = true → r ≠ l → i.has r = true)
    (hx : ∀ r : LocalId, i'.has r = true → (vrefOf tys bd r).isSome = true →
      l ∈ (targets tys bd).getD r [] → ∀ (ps : List Nat) (e : VTy), VecPath tys bd l ps e →
        e.vecPart = true → i'.has l = true → HeavyPart rv ps e) :
    ∀ r : LocalId, i'.has r = true → (vrefOf tys bd r).isSome = true →
      ∃ (a' : Addr) (v : Val), f.cells[r]? = some (some a') ∧
        (storeCell s a rv).heap[a']? = some (some v) ∧
        (VRefAt tys bd (storeCell s a rv) f i' r v ∨ VRefBelow tys bd (storeCell s a rv) f r v) := by
  intro r hr hv
  have hne : r ≠ l := fun e => by
    subst e
    rcases hl with hl | hl
    · rw [hl] at hv; cases hv
    · rw [hl] at hr; cases hr
  obtain ⟨ar, v, har, hv', hra⟩ := hinv.vrefs r (hi r hr hne) hv
  have har' : a ≠ ar := fun h => hne (hinv.distinct r l ar har (h ▸ ha))
  rcases hra with ⟨e, x, b, ps, hre, hxt, hxe, rfl, hxc⟩ | ⟨e, b, ps, hre, rfl, hb, hnf, hw⟩
  rotate_left
  · have hab : a ≠ b := fun h => hnf l (h ▸ ha)
    exact ⟨ar, _, har, by rw [heap_storeCell s a ar rv hasz]; simp [har', hv'],
      .inr ⟨e, b, ps, hre, rfl, hb.of_eq (by rw [heap_storeCell s a b rv hasz]; simp [hab]),
        hnf, hw⟩⟩
  refine ⟨ar, .ref ⟨b, ps⟩, har, by rw [heap_storeCell s a ar rv hasz]; simp [har', hv'],
    .inl ⟨e, x, b, ps, hre, hxt, hxe, rfl, ?_⟩⟩
  rcases hxc with hc | ⟨hc, hb⟩
  · exact .inl hc
  · refine .inr ⟨hc, fun hxi => ?_⟩
    by_cases hab : a = b
    · subst hab
      have hxl : x = l := hinv.distinct x l a hc ha
      subst hxl
      exact ⟨rv, by rw [heap_storeCell s a a _ hasz]; simp,
        hx r hr hv hxt ps e hxe (vrefOf_heavy hre).vecPart hxi⟩
    · have hxl : x ≠ l := fun e' => hab (by subst e'; rw [ha] at hc; cases hc; rfl)
      exact (hb (hi x hxi hxl)).of_eq (by rw [heap_storeCell s a b rv hasz]; simp [hab])

/-- The value of a receiver is a reference. -/
theorem vref_val {tys : Tys} {bd : Body} {s : State} {f : Frame} {i : Cells} {r : LocalId}
    {v : Val} (h : VRefAt tys bd s f i r v ∨ VRefBelow tys bd s f r v) :
    ∃ (e : VTy) (b : Addr) (ps : List Nat), vrefOf tys bd r = some e ∧ v = .ref ⟨b, ps⟩ := by
  rcases h with ⟨e, -, b, ps, hre, -, -, hv, -⟩ | ⟨e, b, ps, hre, hv, -⟩
  · exact ⟨e, b, ps, hre, hv⟩
  · exact ⟨e, b, ps, hre, hv⟩

theorem has_setOps (u : Cells) (l j : LocalId) (hl : l < u.size) :
    (u.run (setOps l)).has j = if l = j then true else u.has j := by
  simp only [setOps, Cells.run, List.foldl]
  rw [Cells.has_step, Cells.has_step]
  by_cases h : l = j
  · subst h; simp [Cells.size_step, hl]
  · simp [h]

theorem has_setOps_mono {u : Cells} {l j : LocalId} (hl : l < u.size) (h : u.has j = true) :
    (u.run (setOps l)).has j = true := by
  rw [has_setOps u l j hl]; split <;> simp_all

theorem size_run (u : Cells) (ops : List CellOp) : (u.run ops).size = u.size := by
  induction ops generalizing u with
  | nil => rfl
  | cons op ops ih => simp only [Cells.run, List.foldl] at *; rw [ih, Cells.size_step]

end Weft.Safety

namespace Weft.Safety
open Weft.Sem Weft.IR

/-- The assignment of a safe rvalue that keeps the state to a whole plain local with a
flat value: no UB, and the cell gets the value. -/
theorem execStmt_assign_flat (env : Env) (bd : Body) (s : State) (f : Frame)
    (l : LocalId) (rv : Rvalue) (a : Addr) (old : Val) (P : Val → Prop)
    (ht : TopIs s f) (hl : PlainLocal f l a) (ho : s.heap[a]? = some (some old))
    (hs : Flat old) (hrv : Safe (evalRvalue env rv) s fun v s' => s' = s ∧ P v) :
    Safe (execStmt env bd (.Assign ⟨l, #[]⟩ rv)) s
      fun _ s' => ∃ r, P r ∧ s' = storeCell s a r := by
  have e : StateT.run (ExceptT.run (execStmt env bd (.Assign ⟨l, #[]⟩ rv))) s =
      StateT.run (ExceptT.run (evalRvalue env rv >>= fun v =>
        evalPlace ⟨l, #[]⟩ >>= fun p => load p >>= fun old => dropVal old >>= fun _ =>
          store p v)) s := rfl
  refine (safe_congr _ _ s _ e).mpr ?_
  refine safe_bind _ _ s _ (fun v s' => s' = s ∧ P v) hrv ?_
  rintro v s' ⟨hss, hv⟩
  rw [hss]
  unfold Safe
  simp only [run_bind, evalPlace, deepFuel_succ, run_evalPlace_local s f l a 99999 ht hl,
    run_load s a old ho, run_dropVal_flat old s hs, run_store_cell s a old v ho]
  exact ⟨v, hv, rfl⟩

/-- `RefAt` after a change of the cells of the frame that keeps the cells of the targets
and adds only new cells, and a change of the heap that keeps the cells it can point
to. -/
theorem refAt_frame {tys : Tys} {bd : Body} {s s' : State} {f f' : Frame} {r : LocalId}
    {v : Val} (h : RefAt tys bd s f r v) (htl : TailSub s s')
    (htg : ∀ x ∈ (targets tys bd).getD r [], f'.cells[x]? = f.cells[x]?)
    (hnew : ∀ (x : LocalId) (b : Addr), f'.cells[x]? = some (some b) →
      f.cells[x]? = some (some b) ∨ s.heap.size ≤ b)
    (hout : ∀ b : Addr, (∃ ps, v = .ref ⟨b, ps⟩) → b < s.heap.size →
      (∀ x : LocalId, f.cells[x]? ≠ some (some b)) →
      (∃ w ∈ s.frames.tail, ∃ l : LocalId, w.cellOf l = some b) → Keeps s s' b)
    (hin : ∀ x ∈ (targets tys bd).getD r [], ∀ (a : Addr) (k : VTy),
      f.cells[x]? = some (some a) → kindOf tys bd x = some k → Keeps s s' a)
    (hbk : (erefL bd r = true ∨ irefL tys bd r = true) → ∀ b, ELocI tys bd s f r b →
      b < s.heap.size → BufKeep s s' b)
    (hfh : (erefL bd r = true ∨ irefL tys bd r = true) → ∀ b, ForkHeld s b → ForkHeld s' b := by
      intro _; fork_held) :
    RefAt tys bd s' f' r v := by
  rcases h with ⟨k, b, ps, w, k0, hk, hv, hw, hwk, hpk, hu, hx | hx⟩ |
    ⟨k, b, buf, j, xs, y, he, hk, hv, hbuf, hxs, hy, hyk, hl⟩
  · obtain ⟨x, hxt, hxb, hxk⟩ := hx
    obtain ⟨w', hw', hwk'⟩ := keeps_valOk (hin x hxt b k0 hxb hxk) hw hwk
    exact .inl ⟨k, b, ps, w', k0, hk, hv, hw', hwk', hpk, hu,
      Or.inl ⟨x, hxt, by rw [htg x hxt]; exact hxb, hxk⟩⟩
  · obtain ⟨w', hw', hwk'⟩ := keeps_valOk (hout b ⟨ps, hv⟩ (lt_of_getElem? hw) hx.1 hx.2) hw hwk
    refine .inl ⟨k, b, ps, w', k0, hk, hv, hw', hwk', hpk, hu, Or.inr ⟨?_, htl _ hx.2⟩⟩
    intro x hxb
    rcases hnew x b hxb with h1 | h1
    · exact hx.1 x h1
    · exact absurd (lt_of_getElem? hw) (Nat.not_lt.mpr h1)
  · obtain ⟨e1, e2⟩ := hbk he b hl (lt_of_mem_bufsAt hbuf)
    obtain ⟨hl, hli⟩ := hl
    refine .inr ⟨k, b, buf, j, xs, y, he, hk, hv, by rw [e1]; exact hbuf, by rw [e2 buf hbuf]; exact hxs,
      hy, hyk, ?_, fun hi => ⟨fun x hxb => ?_, hfh he b (hli hi).2⟩⟩
    rotate_right
    · rcases hnew x b hxb with h1 | h1
      · exact (hli hi).1 x h1
      · exact absurd (lt_of_mem_bufsAt hbuf) (Nat.not_lt.mpr h1)
    rcases hl with ⟨x, hxt, hxb, hxh⟩ | hl
    · exact .inl ⟨x, hxt, by rw [htg x hxt]; exact hxb, hxh⟩
    · refine .inr ⟨fun x hxb => ?_, hl.2.imp (htl _) (hfh he b)⟩
      rcases hnew x b hxb with h1 | h1
      · exact hl.1 x h1
      · exact absurd (lt_of_mem_bufsAt hbuf) (Nat.not_lt.mpr h1)

/-- No iterator over elements and no element reference that can point to `l` has a value
in init state `i` (stages E2 and EL): the check of an assignment to a whole `Vec` or a whole
owning local. A receiver can keep a value (`freeOfR`), but an iterator or an element
reference holds the address of the old buffer. -/
def itrFree (tys : Tys) (bd : Body) (i : Cells) (l : LocalId) : Bool :=
  (List.range i.size).all fun r => !(i.has r && ((itrOf tys bd r).isSome || erefL bd r) &&
    ((targets tys bd).getD r []).contains l)

theorem itrFree_spec' {tys : Tys} {bd : Body} {i : Cells} {l : LocalId}
    (h : itrFree tys bd i l = true) (r : LocalId) (hr : i.has r = true)
    (hv : ((itrOf tys bd r).isSome || erefL bd r) = true)
    (hm : l ∈ (targets tys bd).getD r []) : False := by
  simp only [itrFree, List.all_eq_true, List.mem_range] at h
  have := h r (lt_of_has hr)
  rw [hr, hv, List.contains_iff_mem.mpr hm] at this
  cases this

theorem itrFree_spec {tys : Tys} {bd : Body} {i : Cells} {l : LocalId}
    (h : itrFree tys bd i l = true) (r : LocalId) (hr : i.has r = true)
    (hv : (itrOf tys bd r).isSome = true) (hm : l ∈ (targets tys bd).getD r []) : False :=
  itrFree_spec' h r hr (by simp [hv]) hm

/-- No element reference with a value can point to a local of `itrFree`. -/
theorem itrFree_eref {tys : Tys} {bd : Body} {i : Cells} {l : LocalId}
    (h : itrFree tys bd i l = true) (r : LocalId) (hr : i.has r = true)
    (hv : erefL bd r = true) (hm : l ∈ (targets tys bd).getD r []) : False :=
  itrFree_spec' h r hr (by simp [hv]) hm

/-- The cell of an element reference of `r` is not the cell of `l`, if no iterator and no
element reference that can point to `l` has a value (stages EL and C2). -/
theorem ELocI.ne_itr {tys : Tys} {bd : Body} {s : State} {f : Frame} {i : Cells} {r l : LocalId}
    {a b : Addr} (h : ELocI tys bd s f r b) (ha : f.cells[l]? = some (some a))
    (hd : ∀ x y, f.cells[x]? = some (some y) → f.cells[l]? = some (some y) → x = l)
    (hit : itrFree tys bd i l = true) (hr : i.has r = true)
    (hre : erefL bd r = true ∨ irefL tys bd r = true) : a ≠ b := by
  cases hi : irefL tys bd r
  · exact h.ne ha hd fun hm _ =>
      itrFree_eref hit r hr (hre.resolve_right (by rw [hi]; simp)) hm
  · rintro rfl
    exact (h.2 hi).1 l ha

theorem itrFree_mono {tys : Tys} {bd : Body} {i i' : Cells} {l : LocalId}
    (h : itrFree tys bd i l = true) (hi : ∀ r, i'.has r = true → i.has r = true) :
    itrFree tys bd i' l = true := by
  simp only [itrFree, List.all_eq_true, List.mem_range, Bool.not_eq_true']
  intro r _
  cases hc : i'.has r && ((itrOf tys bd r).isSome || erefL bd r) &&
      ((targets tys bd).getD r []).contains l with
  | false => rfl
  | true =>
    simp only [Bool.and_eq_true] at hc
    exact (itrFree_spec' h r (hi r hc.1.1) hc.1.2 (List.contains_iff_mem.mp hc.2)).elim

/-- No element reference and no item reference has a value in init state `i` (stages EL
and C2): the check of a change of a buffer (by `Vec.push` or `Vec.clear`), and of a
terminator that is not flat (`flatTerm`), such as a call. -/
def erefFree (tys : Tys) (bd : Body) (i : Cells) : Bool :=
  (List.range i.size).all fun r =>
    !(i.has r && (erefL bd r || irefL tys bd r) && (refKindOf tys bd r).isSome) &&
      !(i.has r && (srefOf tys bd r).isSome)

theorem erefFree_spec2 {tys : Tys} {bd : Body} {i : Cells} (h : erefFree tys bd i = true)
    (r : LocalId) (hr : i.has r = true) (hk : (refKindOf tys bd r).isSome = true) :
    erefL bd r = false ∧ irefL tys bd r = false := by
  simp only [erefFree, List.all_eq_true, List.mem_range] at h
  have := h r (lt_of_has hr)
  rw [hr, hk] at this
  revert this
  cases erefL bd r <;> cases irefL tys bd r <;> simp

/-- With no element reference in `i`, no local of `i` is a slice reference local (stage C2). -/
theorem erefFree_sref {tys : Tys} {bd : Body} {i : Cells} (h : erefFree tys bd i = true)
    {r : LocalId} (hr : i.has r = true) : srefOf tys bd r = none := by
  simp only [erefFree, List.all_eq_true, List.mem_range] at h
  have := h r (lt_of_has hr)
  rw [hr] at this
  cases e : srefOf tys bd r with
  | none => rfl
  | some _ => rw [e] at this; simp at this

theorem erefFree_spec {tys : Tys} {bd : Body} {i : Cells} (h : erefFree tys bd i = true)
    (r : LocalId) (hr : i.has r = true) (hk : (refKindOf tys bd r).isSome = true) :
    erefL bd r = false :=
  (erefFree_spec2 h r hr hk).1

/-- With no element reference in `i`, no local of `i` can hold a reference into a buffer of
a cell that is not a target (`ERefIn`). -/
theorem erefFree_none {tys : Tys} {bd : Body} {i : Cells} (h : erefFree tys bd i = true) :
    ¬ ERefIn tys bd i :=
  fun ⟨r, hr, he⟩ => by
    rcases he with ⟨hk, he⟩ | hs
    · obtain ⟨h1, h2⟩ := erefFree_spec2 h r hr hk
      rcases he with he | he
      · rw [h1] at he; cases he
      · rw [h2] at he; cases he
    · rw [erefFree_sref h hr] at hs; cases hs

theorem erefFree_mono {tys : Tys} {bd : Body} {i i' : Cells} (h : erefFree tys bd i = true)
    (hi : ∀ r, i'.has r = true → i.has r = true) : erefFree tys bd i' = true := by
  simp only [erefFree, List.all_eq_true, List.mem_range]
  intro r _
  cases hc : i'.has r with
  | false => simp
  | true =>
    have hr := hi r hc
    rw [erefFree_sref h hr]
    cases hk : (refKindOf tys bd r).isSome with
    | false => simp
    | true =>
      obtain ⟨h1, h2⟩ := erefFree_spec2 h r hr hk
      simp [h1, h2]

/-- No element reference that is no item reference has a value in init state `i` (stage
C2): the check of a terminator where the frame waits with an item reference. -/
def erefFreeL (tys : Tys) (bd : Body) (i : Cells) : Bool :=
  (List.range i.size).all fun r =>
    !(i.has r && erefL bd r && !irefL tys bd r && (refKindOf tys bd r).isSome)

theorem erefFreeL_none {tys : Tys} {bd : Body} {i : Cells} (h : erefFreeL tys bd i = true) :
    ¬ ERefInL tys bd i := by
  rintro ⟨r, hr, hk, he, hi⟩
  simp only [erefFreeL, List.all_eq_true, List.mem_range] at h
  have := h r (lt_of_has hr)
  rw [hr, hk, he, hi] at this
  cases this

theorem erefFreeL_spec {tys : Tys} {bd : Body} {i : Cells} (h : erefFreeL tys bd i = true)
    {r : LocalId} (hr : i.has r = true) (hk : (refKindOf tys bd r).isSome = true)
    (hi : irefL tys bd r = false) : erefL bd r = false := by
  simp only [erefFreeL, List.all_eq_true, List.mem_range] at h
  have := h r (lt_of_has hr)
  rw [hr, hk, hi] at this
  simpa using this

theorem erefFreeL_of {tys : Tys} {bd : Body} {i : Cells} (h : erefFree tys bd i = true) :
    erefFreeL tys bd i = true := by
  simp only [erefFreeL, List.all_eq_true, List.mem_range]
  intro r _
  cases hc : i.has r with
  | false => simp
  | true =>
    cases hk : (refKindOf tys bd r).isSome with
    | false => simp
    | true => simp [(erefFree_spec2 h r hc hk).1]

theorem erefFreeL_mono {tys : Tys} {bd : Body} {i i' : Cells} (h : erefFreeL tys bd i = true)
    (hi : ∀ r, i'.has r = true → i.has r = true) : erefFreeL tys bd i' = true := by
  simp only [erefFreeL, List.all_eq_true, List.mem_range] at h ⊢
  intro r _
  cases hc : i'.has r with
  | false => simp
  | true =>
    have := h r (lt_of_has (hi r hc))
    rw [hi r hc] at this
    simpa using this

theorem has_kill_of {u : Cells} {l j : LocalId} (h : (u.run [.kill l]).has j = true) :
    u.has j = true := by
  simp only [Cells.run, List.foldl] at h
  rw [Cells.has_step] at h
  by_cases e : l = j ∧ j < u.size
  · simp [e] at h
  · simpa only [e, ↓reduceIte] using h

/-- The iterators over elements after a store to the cell of a local `l` that gets a value:
`l` is no such iterator, and no target with a `Vec` part of an iterator with a value. -/
theorem itrs_set {tys : Tys} {bd : Body} {s : State} {f : Frame} {c i : Cells} {l : LocalId}
    {a : Addr} {v : Val} (hinv : FrameInv tys bd s f c i) (ha : f.cells[l]? = some (some a))
    (hasz : a < s.heap.size) (hsz : l < i.size) (hl : itrOf tys bd l = none)
    (hx : ∀ r : LocalId, i.has r = true → (itrOf tys bd r).isSome = true →
      l ∈ (targets tys bd).getD r [] → ¬ HeavyL tys bd l) :
    ItrsAt tys bd (storeCell s a v) f (i.run (setOps l)) := by
  have h : ∀ l' : LocalId, (i.run (setOps l)).has l' = true → l' ≠ l → i.has l' = true :=
    fun l' hl' hne => by rw [has_setOps i l l' hsz] at hl'; simpa [Ne.symm hne] using hl'
  exact itrs_storeCell hinv ha hasz (.inl hl) h fun r hr hv =>
    hx r (h r hr fun e => by subst e; rw [hl] at hv; cases hv) hv

/-- The slice reference locals after a store to the cell of a local `l` that is no slice
reference local and gets a value (stage C2). -/
theorem srefs_set {tys : Tys} {bd : Body} {s : State} {f : Frame} {c i : Cells} {l : LocalId}
    {a : Addr} {v : Val} (hinv : FrameInv tys bd s f c i) (ha : f.cells[l]? = some (some a))
    (hasz : a < s.heap.size) (hsz : l < i.size) (hl : srefOf tys bd l = none) :
    SRefsAt tys bd (storeCell s a v) f (i.run (setOps l)) :=
  srefs_storeCell hinv ha hasz (.inl hl)
    fun l' hl' hne => by rw [has_setOps i l l' hsz] at hl'; simpa [Ne.symm hne] using hl'

/-- The `refs` field after a store of a value of the shape of a local of a value shape
to its cell, when the local gets a value. -/
theorem refs_store {tys : Tys} {bd : Body} {s : State} {f : Frame} {c i : Cells} {l : LocalId}
    {a : Addr} {k : VTy} {new : Val} (hinv : FrameInv tys bd s f c i)
    (ha : f.cells[l]? = some (some a)) (hk : kindOf tys bd l = some k) (hnew : ValOk k new)
    (hasz : a < s.heap.size) (hsz : l < i.size) :
    ∀ r, (i.run (setOps l)).has r = true → (refKindOf tys bd r).isSome = true →
      ∃ (b : Addr) (v : Val), f.cells[r]? = some (some b) ∧
        (storeCell s a new).heap[b]? = some (some v) ∧ RefAt tys bd (storeCell s a new) f r v := by
  intro r hr hrk
  have hne : l ≠ r := ne_of_ref_val hk hrk
  rw [has_setOps i l r hsz] at hr
  simp only [hne, ↓reduceIte] at hr
  obtain ⟨b, v, hb, hv, hra⟩ := hinv.refs r hr hrk
  have hab : a ≠ b := fun hh => hne (hinv.distinct l r a ha (hh ▸ hb))
  refine ⟨b, v, hb, by rw [heap_storeCell s a b new hasz]; simp [hab, hv], refAt_heap hra (.of_eq rfl) ?_ ?_ ?_⟩
  · intro b' _ _ hb' _
    have : a ≠ b' := fun hh => hb' l (hh ▸ ha)
    refine keeps_of_eq ?_; rw [heap_storeCell s a b' new hasz]; simp [this]
  · intro x _ a' k' w hxa hxk hw hwk
    rw [heap_storeCell s a a' new hasz]
    by_cases he : a = a'
    · subst he
      have : x = l := hinv.distinct x l a hxa ha
      subst this
      rw [hk] at hxk; cases hxk
      exact ⟨new, by simp, hnew⟩
    · simp only [he, ↓reduceIte]; exact ⟨w, hw, hwk⟩
  · intro _ b' hl _
    exact bufKeep_storeCell hinv.own (isCell_top hinv.top ha) (hl.isCell hinv.top)
      (hl.ne ha (fun x y h1 h2 => hinv.distinct x l y h1 h2) fun _ hh => by
        rw [vecOf_of_kind hk, ownOf_of_kind hk] at hh; simp at hh)

/-- An assignment of a scalar rvalue to a local with a cell keeps the invariant, and
the local has a value after it. The rvalue must keep the state, give a value of
the kind of the local, and keep the init state (its reads are copies). -/
theorem assign_inv (env : Env) (tys : Tys) (bd : Body) (s : State) (f : Frame) (c i : Cells)
    (l : LocalId) (rv : Rvalue) (k : VTy)
    (hinv : FrameInv tys bd s f c i) (hcl : c.has l = true) (hk : kindOf tys bd l = some k)
    (hsz : l < i.size) (hrvops : i.run rv.initOps = i)
    (hrv : Safe (evalRvalue env rv) s fun v s' => s' = s ∧ ValOk k v) :
    Safe (execStmt env bd (.Assign ⟨l, #[]⟩ rv)) s fun _ s' =>
      FrameInv tys bd s' f c (i.run (StmtKind.initOps (.Assign ⟨l, #[]⟩ rv))) := by
  obtain ⟨a, ha⟩ := hinv.cell l hcl
  obtain ⟨hkept, old, ho, hflat⟩ := hinv.live l a ha
  have h := execStmt_assign_flat env bd s f l rv a old (ValOk k) hinv.top
    (plain_of_inv hinv ha) ho (hflat.flat (vecOf_of_kind hk) (ownOf_of_kind hk) (fnOf_of_kind hk) (tskOf_of_kind hk)) hrv
  refine safe_mono _ s _ _ h ?_
  rintro _ _ ⟨r, hr, rfl⟩
  have hasz : a < s.heap.size := lt_of_getElem? ho
  have hops : StmtKind.initOps (.Assign ⟨l, #[]⟩ rv) = rv.initOps ++ setOps l := by
    simp [StmtKind.initOps, Place.writeOps]
  have hr2 : List.foldl Cells.step i rv.initOps = i := hrvops
  rw [hops, Cells.run, List.foldl_append, hr2, ← Cells.run]
  refine ⟨topIs_storeCell s f a r hinv.top, hinv.noEnv, ?_, hinv.distinct, hinv.cell, ?_, ?_,
    by simpa [storeCell] using hinv.ksz, by rw [size_run]; exact hinv.fsz,
    by rw [size_run]; exact hinv.csz,
    own_store_flat hinv.own (isCell_top hinv.top ha) hasz (flat_of_valOk hr (kindOf_depth hk))
      (linOk_none (linIdOf_flat (kindOf_depth hk) hr)),
    vecs_storeCell hinv ha hasz (.inl (vecOf_of_kind hk)) (fun l' hl' hne => by
      rw [has_setOps i l l' hsz] at hl'; simpa [Ne.symm hne] using hl'),
    vrefs_storeCell hinv ha hasz (.inl (vrefOf_of_kind hk)) (fun l' hl' hne => by
      rw [has_setOps i l l' hsz] at hl'; simpa [Ne.symm hne] using hl')
      (fun _ _ _ _ _ _ hp => absurd hp (vecPath_none (vecOf_of_kind hk) (ownOf_of_kind hk))),
    owns_storeCell hinv ha hasz (.inl (ownOf_of_kind hk)) (fun l' hl' hne => by
      rw [has_setOps i l l' hsz] at hl'; simpa [Ne.symm hne] using hl'),
    fns_storeCell hinv ha hasz (.inl (fnOf_of_kind hk)) (fun l' hl' hne => by
      rw [has_setOps i l l' hsz] at hl'; simpa [Ne.symm hne] using hl')
      (fun _ hx => has_setOps_mono hsz hx) (fun hv => by rw [vecOf_of_kind hk] at hv; cases hv),
    kontsAt_storeCell hinv ha hasz (.inl (kontOf_of_kind hk)) (fun l' hl' hne => by
      rw [has_setOps i l l' hsz] at hl'; simpa [Ne.symm hne] using hl'),
    scpsAt_storeCell hinv ha hasz (.inl (scpOf_of_kind hk)) (fun l' hl' hne => by
      rw [has_setOps i l l' hsz] at hl'; simpa [Ne.symm hne] using hl'),
    tsksAt_storeCell hinv ha hasz (.inl (tskOf_of_kind hk)) (fun l' hl' hne => by
      rw [has_setOps i l l' hsz] at hl'; simpa [Ne.symm hne] using hl')
      (flat_of_valOk hr (kindOf_depth hk)).notTask (.inl (tskOf_of_kind hk)), hinv.lent,
    flatv_storeCell hinv ha hasz fun k' hk' hf' => by
      rw [hk] at hk'; cases hk'; exact addrFree_of_flat hf' hr,
    itrs_set hinv ha hasz hsz (itrOf_of_kind hk)
      fun _ _ _ _ => not_heavyL (vecOf_of_kind hk) (ownOf_of_kind hk),
    srefs_set hinv ha hasz hsz (srefOf_of_kind hk),
    kmall_storeCell hinv.kmall hasz ha hinv.distinct fun n e => absurd e (noKont_of_valOk hr (kindOf_depth hk) n)⟩
  · intro l' a' ha'
    obtain ⟨hk', v', hv', hf'⟩ := hinv.live l' a' ha'
    refine ⟨hk', ?_⟩
    rw [heap_storeCell s a a' r hasz]
    by_cases he : a = a'
    · subst he; obtain rfl := hinv.distinct l l' a ha ha'; exact ⟨r, by simp, cellVal_valOk hk hr⟩
    · simp only [he, ↓reduceIte]; exact ⟨v', hv', hf'⟩
  · intro l' hl' hn hvn hvr ho hf hkt hsct htkt hitr hsr
    rw [has_setOps i l l' hsz] at hl'
    by_cases he : l = l'
    · subst he
      refine ⟨a, r, k, ha, ?_, hk, hr⟩
      simp [heap_storeCell s a a r hasz]
    · simp only [he, ↓reduceIte] at hl'
      obtain ⟨a', v', k', ha', hv', hk', hvk⟩ := hinv.init l' hl' hn hvn hvr ho hf hkt hsct htkt hitr hsr
      refine ⟨a', v', k', ha', ?_, hk', hvk⟩
      rw [heap_storeCell s a a' r hasz]
      have : a ≠ a' := fun hh => he (hinv.distinct l l' a ha (hh ▸ ha'))
      simp only [this, ↓reduceIte]; exact hv'
  · exact refs_store hinv ha hk hr hasz hsz

end Weft.Safety

namespace Weft.Safety
open Weft.Sem Weft.IR

theorem tail_withTop' (s : State) (g : Frame) : (withTop s g).frames.tail = s.frames.tail := by
  unfold withTop; split <;> simp_all

theorem heap_withTop (s : State) (g : Frame) : (withTop s g).heap = s.heap := by
  unfold withTop; split <;> rfl

theorem kept_withTop (s : State) (g : Frame) : (withTop s g).kept = s.kept := by
  unfold withTop; split <;> rfl

theorem capture_withTop (s : State) (g : Frame) : (withTop s g).capture = s.capture := by
  unfold withTop; split <;> rfl

theorem cells_set (xs : Array (Option Addr)) (l j : LocalId) (x : Option Addr)
    (hl : l < xs.size) :
    (xs.set! l x)[j]? = if l = j then some x else xs[j]? := by
  simp only [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds, hl, ↓reduceIte]

theorem has_kill (u : Cells) (l j : LocalId) (hl : l < u.size) :
    (u.run [.kill l]).has j = if l = j then false else u.has j := by
  simp only [Cells.run, List.foldl]
  rw [Cells.has_step]
  by_cases h : l = j
  · subst h; simp [hl]
  · simp [h]

theorem has_live_mono (u : Cells) (l j : LocalId) (h : u.has j = true) :
    (u.run [.live l]).has j = true := by
  simp only [Cells.run, List.foldl]
  rw [Cells.has_step]
  split <;> simp_all

theorem addr_lt {tys : Tys} {bd : Body} {s : State} {f : Frame} {c i : Cells}
    (h : FrameInv tys bd s f c i) {l : LocalId} {a : Addr}
    (ha : f.cells[l]? = some (some a)) : a < s.heap.size := by
  obtain ⟨_, v, hv, _⟩ := h.live l a ha
  exact lt_of_getElem? hv

/-- A new cell with no value for local `l` of the top frame keeps the frame invariant
(`Live l`). -/
theorem live_inv_st (tys : Tys) (bd : Body) (s : State) (f : Frame) (c i : Cells)
    (l : LocalId) (hinv : FrameInv tys bd s f c i) (hi : l < i.size)
    (hfree : freeOf (targets tys bd) i l = true) (henv : isEnvL bd l = false)
    (hcf : capFree tys bd i l = true) (hnl : l ∉ f.lent) (hu : upvarL bd l = false) :
    FrameInv tys bd (withTop (allocState s .moved) { f with cells := f.cells.set! l (some s.heap.size) })
      { f with cells := f.cells.set! l (some s.heap.size) } (c.run [.live l]) (i.run [.kill l]) := by
  have hl : l < f.cells.size := hinv.fsz ▸ hi
  have hN : ∀ (j : LocalId) (b : Addr), f.cells[j]? = some (some b) → b < s.heap.size :=
    fun j b hb => addr_lt hinv hb
  refine ⟨topIs_withTop _ f _ (topIs_alloc s f _ hinv.top), hinv.noEnv.cells rfl rfl
    (fun l' a' ha' _ => by
      change (f.cells.set! l (some s.heap.size))[l']? = some (some a') at ha'
      rw [cells_set _ _ _ _ hl] at ha'
      by_cases he : l = l'
      · subst he; exact .inr henv
      · simp only [he, ↓reduceIte] at ha'; exact .inl ha')
    (fun l' a' ha' hu' => by
      change (f.cells.set! l (some s.heap.size))[l']? = some (some a') at ha'
      rw [cells_set _ _ _ _ hl] at ha'
      by_cases he : l = l'
      · subst he; rw [hu] at hu'; cases hu'
      · simp only [he, ↓reduceIte] at ha'; exact ha') (fun _ h => h), ?_, ?_, ?_, ?_, ?_, ?_,
    by simp [size_run, hinv.fsz], by simp [size_run, hinv.csz], own_live hinv.own hinv.top, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, lent_mono hinv.lent (TailSub.of_eq (by
      rw [tail_withTop']; simp [allocState])) rfl (fun j hj => by
        have hne : l ≠ j := fun e => hnl (e ▸ hj)
        simp only [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds, hne, ↓reduceIte]), ?_,
    itrs_frame hinv (.of_eq (tail_withTop' _ _)) (fun r hr hv => by
      have hpush : ∀ b' : Addr, b' < s.heap.size → Keeps s (withTop (allocState s .moved)
          { f with cells := f.cells.set! l (some s.heap.size) }) b' := fun b' hb' => keeps_of_eq (by
        rw [heap_withTop]; simp only [allocState]
        rw [Array.getElem?_push]; simp [Nat.ne_of_lt hb'])
      have hcs : ∀ x, l ≠ x → (f.cells.set! l (some s.heap.size))[x]? = f.cells[x]? := fun x hx => by
        rw [cells_set _ _ _ _ hl]; simp [hx]
      rw [has_kill i l r hi] at hr
      by_cases he : l = r
      · simp [he] at hr
      · simp only [he, ↓reduceIte] at hr
        exact ⟨hr, hcs r he, fun a ha => hpush a (addr_lt hinv ha), fun x hx =>
          ⟨hcs x fun e => not_target hfree hr (e ▸ hx), fun a ha _ => hpush a (addr_lt hinv ha)⟩⟩)
      (fun x b hxb => by
        change (f.cells.set! l (some s.heap.size))[x]? = some (some b) at hxb
        rw [cells_set _ _ _ _ hl] at hxb
        by_cases hxl : l = x
        · simp only [hxl, ↓reduceIte, Option.some.injEq] at hxb
          exact .inr (Nat.le_of_eq hxb)
        · simp only [hxl, ↓reduceIte] at hxb; exact .inl hxb)
      (fun b hb _ _ => keeps_of_eq (by
        rw [heap_withTop]; simp only [allocState]
        rw [Array.getElem?_push]; simp [Nat.ne_of_lt hb])),
    srefs_grow hinv (fun r hr _ => by
        rw [has_kill i l r hi] at hr
        by_cases he : l = r
        · simp [he] at hr
        · simp only [he, ↓reduceIte] at hr
          refine ⟨hr, ?_⟩
          show (f.cells.set! l (some s.heap.size))[r]? = f.cells[r]?
          rw [cells_set _ _ _ _ hl]; simp [he])
      (fun x b hxb => by
        change (f.cells.set! l (some s.heap.size))[x]? = some (some b) at hxb
        rw [cells_set _ _ _ _ hl] at hxb
        by_cases hxl : l = x
        · simp only [hxl, ↓reduceIte, Option.some.injEq] at hxb
          exact .inr (Nat.le_of_eq hxb)
        · simp only [hxl, ↓reduceIte] at hxb; exact .inl hxb)
      (fun y hy => by
        rw [heap_withTop]; simp only [allocState]
        rw [Array.getElem?_push]; simp [Nat.ne_of_lt hy])
      (fun y _ => by rw [capture_withTop]; exact getD_push_false _ _)
      (fun b h => forkHeld_withTop.mpr h),
    kmall_of hinv.kmall (by simp [conts_withTop, allocState]) (by simp [cur_withTop, allocState])
      fun l' a' k ha' hv' => by
      change (f.cells.set! l (some s.heap.size))[l']? = some (some a') at ha'
      rw [cells_set _ _ _ _ hl] at ha'
      rw [heap_withTop] at hv'; simp only [allocState] at hv'
      by_cases he : l = l'
      · simp only [he, ↓reduceIte, Option.some.injEq] at ha'
        subst ha'; simp at hv'
      · simp only [he, ↓reduceIte] at ha'
        refine ⟨ha', ?_⟩
        rw [Array.getElem?_push] at hv'; simpa [Nat.ne_of_lt (hN l' a' ha')] using hv'⟩
  · intro l' a' ha'
    rw [cells_set _ _ _ _ hl] at ha'
    rw [heap_withTop, kept_withTop]
    simp only [allocState]
    by_cases he : l = l'
    · simp only [he, ↓reduceIte, Option.some.injEq] at ha'
      subst ha'
      refine ⟨?_, .moved, by simp, cellVal_moved⟩
      rw [getD_push_false]
      simp only [Array.getD]
      have := hinv.ksz
      have : ¬ s.heap.size < s.kept.size := by omega
      simp [this]
    · simp only [he, ↓reduceIte] at ha'
      have hlt := hN l' a' ha'
      obtain ⟨hk, v, hv, hf⟩ := hinv.live l' a' ha'
      refine ⟨?_, v, ?_, hf⟩
      · rw [getD_push_false]; exact hk
      · rw [Array.getElem?_push]; simp [Nat.ne_of_lt hlt, hv]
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
      exact hinv.distinct l₁ l₂ a h₁ h₂
  · intro l' hl'
    rw [cells_set _ _ _ _ hl]
    simp only [Cells.run, List.foldl] at hl'
    rw [Cells.has_step] at hl'
    by_cases he : l = l'
    · simp [he]
    · simp only [he, false_and, ↓reduceIte] at hl'
      simp only [he, ↓reduceIte]
      exact hinv.cell l' hl'
  · intro l' hl' hn hvn hvr ho hf hkt hsct htkt hitr hsr
    rw [has_kill i l l' hi] at hl'
    by_cases he : l = l'
    · simp [he] at hl'
    · simp only [he, ↓reduceIte] at hl'
      obtain ⟨a', v', k', ha', hv', hk', hvk⟩ := hinv.init l' hl' hn hvn hvr ho hf hkt hsct htkt hitr hsr
      refine ⟨a', v', k', ?_, ?_, hk', hvk⟩
      · rw [cells_set _ _ _ _ hl]; simp [he, ha']
      · rw [heap_withTop]; simp only [allocState]
        rw [Array.getElem?_push]; simp [Nat.ne_of_lt (lt_of_getElem? hv'), hv']
  · intro r hr hrk
    rw [has_kill i l r hi] at hr
    by_cases he : l = r
    · simp [he] at hr
    · simp only [he, ↓reduceIte] at hr
      obtain ⟨b, v, hb, hv, hra⟩ := hinv.refs r hr hrk
      have hpush : ∀ b' : Addr, b' < s.heap.size →
          (withTop (allocState s .moved) { f with cells := f.cells.set! l (some s.heap.size) }).heap[b']?
            = s.heap[b']? := by
        intro b' hb'
        rw [heap_withTop]; simp only [allocState]
        rw [Array.getElem?_push]; simp [Nat.ne_of_lt hb']
      refine ⟨b, v, by rw [cells_set _ _ _ _ hl]; simp [he, hb],
        by rw [hpush b (addr_lt hinv hb)]; exact hv, refAt_frame hra (.of_eq (tail_withTop' _ _)) ?_ ?_ ?_ ?_ ?_⟩
      · intro x hx
        have hxl : l ≠ x := fun e => not_target hfree hr (e ▸ hx)
        show (f.cells.set! l (some s.heap.size))[x]? = f.cells[x]?
        rw [cells_set _ _ _ _ hl]; simp [hxl]
      · intro x b' hxb
        change (f.cells.set! l (some s.heap.size))[x]? = some (some b') at hxb
        rw [cells_set _ _ _ _ hl] at hxb
        by_cases hxl : l = x
        · simp only [hxl, ↓reduceIte, Option.some.injEq] at hxb
          exact Or.inr (Nat.le_of_eq hxb)
        · simp only [hxl, ↓reduceIte] at hxb; exact Or.inl hxb
      · intro b' _ hb' _ _
        exact keeps_of_eq (hpush b' hb')
      · intro x _ a' _ hxa _
        exact keeps_of_eq (hpush a' (addr_lt hinv hxa))
      · intro _ b' hl hbs
        exact bufKeep_of_heap hinv.own (hl.isCell hinv.top) hbs hpush
  · rw [heap_withTop, kept_withTop]; simp only [allocState, Array.size_push]
    have := hinv.ksz; omega
  · intro l' hl' hv0
    rw [has_kill i l l' hi] at hl'
    by_cases he : l = l'
    · simp [he] at hl'
    · simp only [he, ↓reduceIte] at hl'
      obtain ⟨a', b', ha', hv'⟩ := hinv.vecs l' hl' hv0
      refine ⟨a', b', ?_, ?_⟩
      · rw [cells_set _ _ _ _ hl]; simp [he, ha']
      · rw [heap_withTop]; simp only [allocState]
        rw [Array.getElem?_push]; simp [Nat.ne_of_lt (lt_of_getElem? hv'), hv']
  · intro r hr hv
    rw [has_kill i l r hi] at hr
    by_cases he : l = r
    · simp [he] at hr
    · simp only [he, ↓reduceIte] at hr
      obtain ⟨ar, v, har, hv', hra⟩ := hinv.vrefs r hr hv
      have hpush : ∀ b' : Addr, b' < s.heap.size →
          (withTop (allocState s .moved) { f with cells := f.cells.set! l (some s.heap.size) }).heap[b']?
            = s.heap[b']? := by
        intro b' hb'
        rw [heap_withTop]; simp only [allocState]
        rw [Array.getElem?_push]; simp [Nat.ne_of_lt hb']
      rcases hra with ⟨e, x, b, ps, hre, hxt, hxe, rfl, hxc⟩ | hbl
      rotate_left
      · refine ⟨ar, v, by rw [cells_set _ _ _ _ hl]; simp [he, har],
          by rw [hpush ar (addr_lt hinv har)]; exact hv', .inr (hbl.keepAt ?_ ?_ ?_)⟩
        · exact .of_eq (by rw [tail_withTop']; rfl)
        · intro x b hx
          change (f.cells.set! l (some s.heap.size))[x]? = _ at hx
          rw [cells_set _ _ _ _ hl] at hx
          by_cases hlx : l = x
          · simp [hlx] at hx; exact .inr (Nat.le_of_eq hx)
          · simp [hlx] at hx; exact .inl hx
        · intro b u _ hbv _; exact hpush b (lt_of_getElem? hbv)
      have hxl : l ≠ x := fun e' => not_target hfree hr (e' ▸ hxt)
      refine ⟨ar, .ref ⟨b, ps⟩, by rw [cells_set _ _ _ _ hl]; simp [he, har],
        by rw [hpush ar (addr_lt hinv har)]; exact hv', .inl ⟨e, x, b, ps, hre, hxt, hxe, rfl, ?_⟩⟩
      have hcx : (f.cells.set! l (some s.heap.size))[x]? = f.cells[x]? := by
        rw [cells_set _ _ _ _ hl]; simp [hxl]
      dsimp only
      rw [hcx]
      rcases hxc with hc | ⟨hc, hb⟩
      · exact .inl hc
      · refine .inr ⟨hc, fun hxi => ?_⟩
        rw [has_kill i l x hi] at hxi
        simp only [hxl, ↓reduceIte] at hxi
        exact (hb hxi).of_eq (hpush b (hb hxi).lt)
  · intro l' kO hl' ho
    rw [has_kill i l l' hi] at hl'
    by_cases he : l = l'
    · simp [he] at hl'
    · simp only [he, ↓reduceIte] at hl'
      obtain ⟨a', v', ha', hv', hvk, hlv⟩ := hinv.owns l' kO hl' ho
      refine ⟨a', v', ?_, ?_, hvk, linLive_of_eq (by lins_eq) hlv⟩
      · rw [cells_set _ _ _ _ hl]; simp [he, ha']
      · rw [heap_withTop]; simp only [allocState]
        rw [Array.getElem?_push]; simp [Nat.ne_of_lt (lt_of_getElem? hv'), hv']
  · intro l' hl' ho
    rw [has_kill i l l' hi] at hl'
    by_cases he : l = l'
    · simp [he] at hl'
    · simp only [he, ↓reduceIte] at hl'
      obtain ⟨a', v', ha', hv', hvk, hko⟩ := hinv.fns l' hl' ho
      have hpush : ∀ b' : Addr, b' < s.heap.size →
          (withTop (allocState s .moved) { f with cells := f.cells.set! l (some s.heap.size) }).heap[b']?
            = s.heap[b']? := by
        intro b' hb'
        rw [heap_withTop]; simp only [allocState]
        rw [Array.getElem?_push]; simp [Nat.ne_of_lt hb']
      refine ⟨a', v', ?_, ?_, hvk, hko.mono (fun _ x b hex hc _ hx hxb => ?_) fun _ _ a0 hC => ?_⟩
      · rw [cells_set _ _ _ _ hl]; simp [he, ha']
      · rw [heap_withTop]; simp only [allocState]
        rw [Array.getElem?_push]; simp [Nat.ne_of_lt (lt_of_getElem? hv'), hv']
      · have hxl : x ≠ l := capFree_ne hcf hl' ho hvk hex hc
        refine ⟨?_, ?_⟩
        · change (f.cells.set! l (some s.heap.size))[x]? = _
          rw [cells_set _ _ _ _ hl]; simp [Ne.symm hxl, hxb]
        · rw [has_kill i l x hi]; simp [Ne.symm hxl, hx]
      · refine hC.keep (fun hcf0 => ⟨keeps_of_eq (hpush a0 (lt_of_capture hinv.own hcf0)), ?_⟩)
          (fun x hxt _ => ?_) ?_ ?_ ?_
        · rw [capture_withTop']; simp only [allocState]; rw [getD_push_false]; exact hcf0
        · have hxl : l ≠ x := fun e' => not_target hfree hl' (e' ▸ hxt)
          refine ⟨by change (f.cells.set! l (some s.heap.size))[x]? = _
                     rw [cells_set _ _ _ _ hl]; simp [hxl], fun b hb hxi hold => ?_⟩
          rw [has_kill i l x hi] at hxi
          simp only [hxl, ↓reduceIte] at hxi
          obtain ⟨u, hu⟩ := hold hxi
          exact ⟨u, by rw [hpush b (addr_lt hinv hb)]; exact hu⟩
        · exact .of_eq (by rw [tail_withTop']; rfl)
        · intro x b hx
          change (f.cells.set! l (some s.heap.size))[x]? = _ at hx
          rw [cells_set _ _ _ _ hl] at hx
          by_cases hlx : l = x
          · simp [hlx] at hx; exact .inr (Nat.le_of_eq hx)
          · simp [hlx] at hx; exact .inl hx
        · intro b _ _ ⟨w, hbv⟩; exact keeps_of_eq (hpush b (lt_of_getElem? hbv))
  · refine hinv.konts.keep (fun l' hl' _ => ?_) (fun l' hl' _ => ?_) (fun l' a' _ _ ha' => ?_)
      (by simp [conts_withTop, allocState])
      (KMineUp.of_eq (by simp [conts_withTop, allocState]) (by simp [cur_withTop, allocState]))
    · rw [has_kill i l l' hi] at hl'; split at hl' <;> simp_all
    · have : l ≠ l' := fun e => by subst e; simp [has_kill i l l hi] at hl'
      show (f.cells.set! l (some s.heap.size))[l']? = _
      rw [cells_set _ _ _ _ hl]; simp [this]
    · refine keeps_of_eq ?_
      rw [heap_withTop]; simp only [allocState]
      rw [Array.getElem?_push]; simp [Nat.ne_of_lt (addr_lt hinv ha')]
  · refine hinv.scps.keep (fun l' hl' _ => ?_) (fun l' hl' _ => ?_) (fun l' a' _ _ ha' => ?_)
      (ScopesKeep.of_eq (by rw [scopes_withTop]; rfl) (by rw [cur_withTop]; rfl))
    · rw [has_kill i l l' hi] at hl'; split at hl' <;> simp_all
    · have : l ≠ l' := fun e => by subst e; simp [has_kill i l l hi] at hl'
      show (f.cells.set! l (some s.heap.size))[l']? = _
      rw [cells_set _ _ _ _ hl]; simp [this]
    · refine keeps_of_eq ?_
      rw [heap_withTop]; simp only [allocState]
      rw [Array.getElem?_push]; simp [Nat.ne_of_lt (addr_lt hinv ha')]
  · refine ⟨fun l' hl' hkl => ?_, fun l' a' t hkl ha' hb => ?_, fun l' a' v hkl ha' hb => ?_,
      fun l' a' t hkl ha' hb => ?_⟩
    · rw [has_kill i l l' hi] at hl'
      by_cases he : l = l'
      · simp [he] at hl'
      · simp only [he, ↓reduceIte] at hl'
        obtain ⟨a', t, ha', hb⟩ := hinv.tsks.1 l' hl' hkl
        refine ⟨a', t, ?_, ?_⟩
        · show (f.cells.set! l (some s.heap.size))[l']? = _
          rw [cells_set _ _ _ _ hl]; simp [he, ha']
        · rw [heap_withTop]; simp only [allocState]
          rw [Array.getElem?_push]; simp [Nat.ne_of_lt (addr_lt hinv ha'), hb]
    · change (f.cells.set! l (some s.heap.size))[l']? = some (some a') at ha'
      rw [cells_set _ _ _ _ hl] at ha'
      rw [heap_withTop] at hb; simp only [allocState] at hb
      by_cases he : l = l'
      · simp only [he, ↓reduceIte, Option.some.injEq] at ha'
        subst ha'
        simp at hb
      · simp only [he, ↓reduceIte] at ha'
        rw [Array.getElem?_push] at hb
        simp only [Nat.ne_of_lt (addr_lt hinv ha'), ↓reduceIte] at hb
        exact has_live_mono c l l' (hinv.tsks.2 l' a' t hkl ha' hb)
    · change (f.cells.set! l (some s.heap.size))[l']? = some (some a') at ha'
      rw [cells_set _ _ _ _ hl] at ha'
      rw [heap_withTop] at hb; simp only [allocState] at hb
      by_cases he : l = l'
      · simp only [he, ↓reduceIte, Option.some.injEq] at ha'
        subst ha'
        simp at hb
        subst hb
        exact .inl flat_moved
      · simp only [he, ↓reduceIte] at ha'
        rw [Array.getElem?_push] at hb
        simp only [Nat.ne_of_lt (addr_lt hinv ha'), ↓reduceIte] at hb
        exact hinv.tsks.val l' a' v hkl ha' hb
    · change (f.cells.set! l (some s.heap.size))[l']? = some (some a') at ha'
      rw [cells_set _ _ _ _ hl] at ha'
      rw [heap_withTop] at hb; simp only [allocState] at hb
      by_cases he : l = l'
      · simp only [he, ↓reduceIte, Option.some.injEq] at ha'
        subst ha'
        simp at hb
      · simp only [he, ↓reduceIte] at ha'
        rw [Array.getElem?_push] at hb
        simp only [Nat.ne_of_lt (addr_lt hinv ha'), ↓reduceIte] at hb
        exact (hinv.tsks.res l' a' t hkl ha' hb).keep (ScopesKeep.of_eq (scopes_withTop _ _) (cur_withTop _ _))
  · intro l' a' v k ha' hv hk hf
    change (f.cells.set! l (some s.heap.size))[l']? = some (some a') at ha'
    rw [cells_set _ _ _ _ hl] at ha'
    rw [heap_withTop] at hv
    simp only [allocState] at hv
    by_cases he : l = l'
    · simp only [he, ↓reduceIte, Option.some.injEq] at ha'
      subst ha'
      rw [Array.getElem?_push] at hv
      simp only [↓reduceIte, Option.some.injEq] at hv
      subst hv; exact addrFree_moved _
    · simp only [he, ↓reduceIte] at ha'
      have hlt := hN l' a' ha'
      rw [Array.getElem?_push] at hv
      simp only [Nat.ne_of_lt hlt, ↓reduceIte] at hv
      exact hinv.flatv l' a' v k ha' hv hk hf

end Weft.Safety

namespace Weft.Safety
open Weft.Sem Weft.IR

variable {O : Addr → Prop}

theorem heap_free (s : State) (a b : Addr) (ha : a < s.heap.size) :
    (freeState s a).heap[b]? = if a = b then some none else s.heap[b]? := by
  simp only [freeState, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds, ha,
    ↓reduceIte]


/-- `Live l` keeps the frame invariant: the local has a new cell with no value. -/
theorem live_inv (env : Env) (tys : Tys) (bd : Body) (s : State) (f : Frame) (c i : Cells)
    (l : LocalId) (hinv : FrameInv tys bd s f c i) (hi : l < i.size)
    (hfree : freeOf (targets tys bd) i l = true) (henv : isEnvL bd l = false)
    (hcf : capFree tys bd i l = true) (hu : upvarL bd l = false) :
    Safe (execStmt env bd (.Live l)) s fun _ s' =>
      ∃ cs, FrameInv tys bd s' { f with cells := cs } (c.run [.live l]) (i.run [.kill l]) := by
  have hl : l < f.cells.size := hinv.fsz ▸ hi
  unfold Safe
  rw [run_live env bd s f l hinv.top hl]
  exact ⟨_, live_inv_st tys bd s f c i l hinv hi hfree henv hcf (hinv.notLent hu) hu⟩
/-- The frame invariant after `Dead l`, from the state `D` where the machine dropped the
cell `a` of `l` (`dropState`), or kept it (a kept cell, M7 part 2): `D` keeps each
address that is not `a` and not a buffer of `a`. -/
theorem dead_inv_at (tys : Tys) (bd : Body) (s : State) (f : Frame) (c i : Cells)
    (l : LocalId) (hinv : FrameInv tys bd s f c i) (hc : l < c.size) (hi : l < i.size)
    (hfree : freeOfR (targets tys bd) (fun r => (vrefOf tys bd r).isSome) i l = true)
    (hcf : capFree tys bd i l = true)
    (a : Addr) (ha : f.cells[l]? = some (some a)) (D : State) (hDt : TopIs D f)
    (hDh : ∀ b, b ≠ a → b ∉ bufsAt s.heap a → D.heap[b]? = s.heap[b]?)
    (hDk : D.kept = s.kept) (hDs : D.heap.size = s.heap.size) (hDf : D.frames = s.frames)
    (hDc : D.capture = s.capture) (hDo : OwnInv (withTop D { f with cells := f.cells.set! l none }))
    (hDl : D.lins = s.lins) (hDct : D.conts = s.conts) (hDsc : ScopesKeep s D)
    (hu : upvarL bd l = false)
    (hDfh : ∀ b, ForkHeld s b → ForkHeld D b := by fork_held) (hDcur : D.cur = s.cur := by cur_eq) :
    FrameInv tys bd (withTop D { f with cells := f.cells.set! l none })
      { f with cells := f.cells.set! l none } (c.run [.kill l]) (i.run [.kill l]) := by
  have hl : l < f.cells.size := lt_of_getElem? ha
  have tp := topIs_withTop D f { f with cells := f.cells.set! l none } hDt
  -- A cell of the frame is not a buffer of the cell of `l`.
  have hnb : ∀ (x : LocalId) (b : Addr), f.cells[x]? = some (some b) → b ∉ bufsAt s.heap a :=
    fun x b hb hm => (hinv.own.out a b (isCell_top hinv.top ha) hm).1 (isCell_top hinv.top hb)
  refine ⟨tp, hinv.noEnv.cells rfl rfl (fun l' a' ha' _ => by
      change (f.cells.set! l none)[l']? = some (some a') at ha'
      rw [cells_set _ _ _ _ hl] at ha'
      by_cases he : l = l'
      · simp [he] at ha'
      · simp only [he, ↓reduceIte] at ha'; exact .inl ha')
    (fun l' a' ha' _ => by
      change (f.cells.set! l none)[l']? = some (some a') at ha'
      rw [cells_set _ _ _ _ hl] at ha'
      by_cases he : l = l'
      · simp [he] at ha'
      · simp only [he, ↓reduceIte] at ha'; exact ha') (fun _ h => h), ?_, ?_, ?_, ?_, ?_, ?_,
    by simp [size_run, hinv.fsz], by simp [size_run, hinv.csz], hDo, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    lent_mono hinv.lent (TailSub.of_eq (by rw [tail_withTop', hDf])) rfl (fun j hj => by
        have hne : l ≠ j := fun e => hinv.notLent hu (e ▸ hj)
        simp only [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds, hne, ↓reduceIte]), ?_,
    itrs_frame hinv (.of_eq (by rw [tail_withTop', hDf])) (fun r hr hv => by
      have hkp : ∀ (x : LocalId) (b : Addr), l ≠ x → f.cells[x]? = some (some b) →
          Keeps s (withTop D { f with cells := f.cells.set! l none }) b := fun x b hx hb =>
        keeps_of_eq (by
          rw [heap_withTop, hDh _ (fun e => hx (hinv.distinct l x a ha (e ▸ hb))) (hnb x b hb)])
      have hcs : ∀ x, l ≠ x → (f.cells.set! l none)[x]? = f.cells[x]? := fun x hx => by
        rw [cells_set _ _ _ _ hl]; simp [hx]
      rw [has_kill i l r hi] at hr
      by_cases he : l = r
      · simp [he] at hr
      · simp only [he, ↓reduceIte] at hr
        have hxl : ∀ x ∈ (targets tys bd).getD r [], l ≠ x := fun x hx e =>
          not_targetR hfree hr (by rw [vrefOf_of_itr hv]; rfl) (e ▸ hx)
        exact ⟨hr, hcs r he, fun b hb => hkp r b he hb, fun x hx =>
          ⟨hcs x (hxl x hx), fun b hb _ => hkp x b (hxl x hx) hb⟩⟩)
      (fun x b hxb => by
        change (f.cells.set! l none)[x]? = some (some b) at hxb
        rw [cells_set _ _ _ _ hl] at hxb
        by_cases hxl : l = x
        · simp [hxl] at hxb
        · simp only [hxl, ↓reduceIte] at hxb; exact .inl hxb)
      (fun b _ hb ⟨w, hw, x, hx⟩ => keeps_of_eq (by
        rw [heap_withTop]
        exact hDh _ (fun e => hb l (e ▸ ha)) fun hm => (hinv.own.out a b
          (isCell_top hinv.top ha) hm).1 (.inl ⟨w, List.mem_of_mem_tail hw, x, hx⟩))),
    srefs_frame hinv (fun r hr _ => by
        rw [has_kill i l r hi] at hr
        by_cases he : l = r
        · simp [he] at hr
        · simp only [he, ↓reduceIte] at hr
          refine ⟨hr, ?_, fun b hb => keeps_of_eq ?_⟩
          · show (f.cells.set! l none)[r]? = f.cells[r]?
            rw [cells_set _ _ _ _ hl]; simp [he]
          · rw [heap_withTop]
            exact hDh _ (fun e => he (hinv.distinct l r a ha (e ▸ hb))) (hnb r b hb))
      (fun x b hxb => by
        change (f.cells.set! l none)[x]? = some (some b) at hxb
        rw [cells_set _ _ _ _ hl] at hxb
        by_cases hxl : l = x
        · simp [hxl] at hxb
        · simp only [hxl, ↓reduceIte] at hxb; exact .inl hxb)
      (fun x hx => by
        have hca := isCell_top hinv.top ha
        have hxa : x ≠ a := fun e => by rw [e, hinv.own.capC a hca] at hx; cases hx
        have hxb : x ∉ bufsAt s.heap a := fun hm => by
          rw [hinv.own.capB a x hca hm] at hx; cases hx
        refine ⟨keeps_of_eq (by rw [heap_withTop]; exact hDh _ hxa hxb), ?_⟩
        rw [capture_withTop, hDc]; exact hx)
      (fun _ b hb hnf _ => bufKeep_drop hinv.own (isCell_top hinv.top ha) hb.isCell
        (fun e => hnf l (e ▸ ha)) fun y hy hyb => by rw [heap_withTop]; exact hDh y hy hyb)
      (fun _ b h => forkHeld_withTop.mpr (hDfh b h)),
    kmall_of hinv.kmall (by rw [conts_withTop]; exact hDct) (by rw [cur_withTop]; exact hDcur) fun l' a' k ha' hv' => by
      change (f.cells.set! l none)[l']? = some (some a') at ha'
      rw [cells_set _ _ _ _ hl] at ha'
      by_cases he : l = l'
      · simp [he] at ha'
      · simp only [he, ↓reduceIte] at ha'
        refine ⟨ha', ?_⟩
        rw [heap_withTop] at hv'
        rw [← hDh _ (fun e => he (hinv.distinct l l' a ha (e ▸ ha'))) (hnb l' a' ha')]; exact hv'⟩
  · intro l' a' ha'
    rw [cells_set _ _ _ _ hl] at ha'
    by_cases he : l = l'
    · simp [he] at ha'
    · simp only [he, ↓reduceIte] at ha'
      have hne : a ≠ a' := fun hh => he (hinv.distinct l l' a ha (hh ▸ ha'))
      obtain ⟨hk, v', hv', hf'⟩ := hinv.live l' a' ha'
      rw [heap_withTop, kept_withTop, hDk,
        hDh _ (Ne.symm hne) (hnb l' a' ha')]
      exact ⟨hk, v', hv', hf'⟩
  · intro l₁ l₂ b h₁ h₂
    rw [cells_set _ _ _ _ hl] at h₁ h₂
    by_cases e1 : l = l₁
    · simp [e1] at h₁
    · by_cases e2 : l = l₂
      · simp [e2] at h₂
      · simp only [e1, e2, ↓reduceIte] at h₁ h₂
        exact hinv.distinct l₁ l₂ b h₁ h₂
  · intro l' hl'
    rw [has_kill c l l' hc] at hl'
    rw [cells_set _ _ _ _ hl]
    by_cases he : l = l'
    · simp [he] at hl'
    · simp only [he, ↓reduceIte] at hl' ⊢
      exact hinv.cell l' hl'
  · intro l' hl' hn hvn hvr ho hf hkt hsct htkt hitr hsr
    rw [has_kill i l l' hi] at hl'
    by_cases he : l = l'
    · simp [he] at hl'
    · simp only [he, ↓reduceIte] at hl'
      obtain ⟨a', v', k', ha', hv', hk', hvk⟩ := hinv.init l' hl' hn hvn hvr ho hf hkt hsct htkt hitr hsr
      have hne : a ≠ a' := fun hh => he (hinv.distinct l l' a ha (hh ▸ ha'))
      refine ⟨a', v', k', ?_, ?_, hk', hvk⟩
      · rw [cells_set _ _ _ _ hl]; simp [he, ha']
      · rw [heap_withTop, hDh _ (Ne.symm hne) (hnb l' a' ha')]; exact hv'
  · intro r hr hrk
    rw [has_kill i l r hi] at hr
    by_cases he : l = r
    · simp [he] at hr
    · simp only [he, ↓reduceIte] at hr
      obtain ⟨b, v, hb, hv, hra⟩ := hinv.refs r hr hrk
      have hfr : ∀ b' : Addr, b' ≠ a → b' ∉ bufsAt s.heap a →
          (withTop D { f with cells := f.cells.set! l none }).heap[b']? =
            s.heap[b']? := by
        intro b' hb' hbb
        rw [heap_withTop, hDh _ hb' hbb]
      have hba : b ≠ a := fun hh => he (hinv.distinct l r a ha (hh ▸ hb))
      refine ⟨b, v, by rw [cells_set _ _ _ _ hl]; simp [he, hb], by rw [hfr b hba (hnb r b hb)]; exact hv,
        refAt_frame hra (.of_eq (by rw [tail_withTop', hDf])) ?_ ?_ ?_ ?_ ?_
          (fun _ b h => forkHeld_withTop.mpr (hDfh b h))⟩
      · intro x hx
        have hxl : l ≠ x := fun e => not_targetR hfree hr (vref_false_of_ref hrk) (e ▸ hx)
        show (f.cells.set! l none)[x]? = f.cells[x]?
        rw [cells_set _ _ _ _ hl]; simp [hxl]
      · intro x b' hxb
        change (f.cells.set! l none)[x]? = some (some b') at hxb
        rw [cells_set _ _ _ _ hl] at hxb
        by_cases hxl : l = x
        · simp [hxl] at hxb
        · simp only [hxl, ↓reduceIte] at hxb; exact Or.inl hxb
      · intro b' _ _ hb' ⟨w, hw, x, hx⟩
        refine keeps_of_eq (hfr b' (fun e => hb' l (e ▸ ha)) fun hm => ?_)
        exact (hinv.own.out a b' (isCell_top hinv.top ha) hm).1
          (.inl ⟨w, List.mem_of_mem_tail hw, x, hx⟩)
      · intro x hx a' _ hxa _
        have hxl : l ≠ x := fun e => not_targetR hfree hr (vref_false_of_ref hrk) (e ▸ hx)
        exact keeps_of_eq (hfr a' (fun e => hxl (hinv.distinct l x a ha (e ▸ hxa))) (hnb x a' hxa))
      · intro _ b' hl _
        exact bufKeep_drop hinv.own (isCell_top hinv.top ha) (hl.isCell hinv.top)
          (Ne.symm (hl.ne ha (fun x y h1 h2 => hinv.distinct x l y h1 h2) fun hh _ =>
            not_targetR hfree hr (vref_false_of_ref hrk) hh)) hfr
  · rw [heap_withTop, kept_withTop, hDk, hDs]; exact hinv.ksz
  · intro l' hl' hv0
    rw [has_kill i l l' hi] at hl'
    by_cases he : l = l'
    · simp [he] at hl'
    · simp only [he, ↓reduceIte] at hl'
      obtain ⟨a', b', ha', hv'⟩ := hinv.vecs l' hl' hv0
      have hne : a ≠ a' := fun hh => he (hinv.distinct l l' a ha (hh ▸ ha'))
      refine ⟨a', b', ?_, ?_⟩
      · rw [cells_set _ _ _ _ hl]; simp [he, ha']
      · rw [heap_withTop, hDh _ (Ne.symm hne) (hnb l' a' ha')]; exact hv'
  · intro r hr hv
    rw [has_kill i l r hi] at hr
    by_cases he : l = r
    · simp [he] at hr
    · simp only [he, ↓reduceIte] at hr
      obtain ⟨ar, v, har, hv', hra⟩ := hinv.vrefs r hr hv
      have hne : a ≠ ar := fun hh => he (hinv.distinct l r a ha (hh ▸ har))
      rcases hra with ⟨e, x, b, ps, hre, hxt, hxe, rfl, hxc⟩ | hbl
      rotate_left
      · refine ⟨ar, v, by rw [cells_set _ _ _ _ hl]; simp [he, har],
          by rw [heap_withTop, hDh _ (Ne.symm hne) (hnb r ar har)]; exact hv',
          .inr (hbl.keepAt ?_ ?_ ?_)⟩
        · exact .of_eq (by rw [tail_withTop', hDf])
        · intro x b hx
          change (f.cells.set! l none)[x]? = _ at hx
          rw [cells_set _ _ _ _ hl] at hx
          by_cases hlx : l = x
          · simp [hlx] at hx
          · simp [hlx] at hx; exact .inl hx
        · intro b u hnf _ ⟨w, hw, y, hy⟩
          have hcb : IsCell s b := .inl ⟨w, List.mem_of_mem_tail hw, y, hy⟩
          rw [heap_withTop]
          exact hDh b (fun hh => hnf l (hh ▸ ha))
            (fun hm => (hinv.own.out a b (isCell_top hinv.top ha) hm).1 hcb)
      refine ⟨ar, .ref ⟨b, ps⟩, by rw [cells_set _ _ _ _ hl]; simp [he, har],
        by rw [heap_withTop, hDh _ (Ne.symm hne) (hnb r ar har)]; exact hv',
        .inl ⟨e, x, b, ps, hre, hxt, hxe, rfl, ?_⟩⟩
      dsimp only
      by_cases hxl : l = x
      · subst hxl; left; rw [cells_set _ _ _ _ hl]; simp
      · have hcx : (f.cells.set! l none)[x]? = f.cells[x]? := by
          rw [cells_set _ _ _ _ hl]; simp [hxl]
        rw [hcx]
        rcases hxc with hc | ⟨hc, hb⟩
        · exact .inl hc
        · refine .inr ⟨hc, fun hxi => ?_⟩
          rw [has_kill i l x hi] at hxi
          simp only [hxl, ↓reduceIte] at hxi
          have hnx : a ≠ b := fun hh => hxl (hinv.distinct l x a ha (hh ▸ hc))
          exact (hb hxi).of_eq (by rw [heap_withTop, hDh _ (Ne.symm hnx) (hnb x b hc)])
  · intro l' kO hl' ho
    rw [has_kill i l l' hi] at hl'
    by_cases he : l = l'
    · simp [he] at hl'
    · simp only [he, ↓reduceIte] at hl'
      obtain ⟨a', v', ha', hv', hvk, hlv⟩ := hinv.owns l' kO hl' ho
      have hne : a ≠ a' := fun hh => he (hinv.distinct l l' a ha (hh ▸ ha'))
      refine ⟨a', v', ?_, ?_, hvk, linLive_of_eq (by rw [lins_withTop, hDl]) hlv⟩
      · rw [cells_set _ _ _ _ hl]; simp [he, ha']
      · rw [heap_withTop, hDh _ (Ne.symm hne) (hnb l' a' ha')]; exact hv'
  · intro l' hl' ho
    rw [has_kill i l l' hi] at hl'
    by_cases he : l = l'
    · simp [he] at hl'
    · simp only [he, ↓reduceIte] at hl'
      obtain ⟨a', v', ha', hv', hvk, hko⟩ := hinv.fns l' hl' ho
      have hne : a ≠ a' := fun hh => he (hinv.distinct l l' a ha (hh ▸ ha'))
      refine ⟨a', v', ?_, ?_, hvk, hko.mono (fun _ x b hex hc _ hx hxb => ?_) fun _ _ a0 hC => ?_⟩
      · rw [cells_set _ _ _ _ hl]; simp [he, ha']
      · rw [heap_withTop, hDh _ (Ne.symm hne) (hnb l' a' ha')]; exact hv'
      · have hxl : x ≠ l := capFree_ne hcf hl' ho hvk hex hc
        refine ⟨?_, ?_⟩
        · change (f.cells.set! l none)[x]? = _
          rw [cells_set _ _ _ _ hl]; simp [Ne.symm hxl, hxb]
        · rw [has_kill i l x hi]; simp [Ne.symm hxl, hx]
      · have hca := isCell_top hinv.top ha
        refine hC.keep (fun hcf0 => ⟨keeps_of_eq ?_, by rw [capture_withTop', hDc]; exact hcf0⟩)
          (fun x hxt _ => ?_) ?_ ?_ ?_
        · have h1 : a0 ≠ a := fun e => by rw [e, hinv.own.capC a hca] at hcf0; cases hcf0
          have h2 : a0 ∉ bufsAt s.heap a := fun hm => by
            rw [hinv.own.capB a a0 hca hm] at hcf0; cases hcf0
          rw [heap_withTop]; exact hDh a0 h1 h2
        · have hxl : l ≠ x := fun e' =>
            not_targetR hfree hl' (by simp [vrefOf_of_fn ho]) (e' ▸ hxt)
          refine ⟨by change (f.cells.set! l none)[x]? = _
                     rw [cells_set _ _ _ _ hl]; simp [hxl], fun b hb hxi hold => ?_⟩
          rw [has_kill i l x hi] at hxi
          simp only [hxl, ↓reduceIte] at hxi
          obtain ⟨u, hu⟩ := hold hxi
          have hnx : a ≠ b := fun hh => hxl (hinv.distinct l x a ha (hh ▸ hb))
          exact ⟨u, by rw [heap_withTop, hDh _ (Ne.symm hnx) (hnb x b hb)]; exact hu⟩
        · exact .of_eq (by rw [tail_withTop', hDf])
        · intro x b hx
          change (f.cells.set! l none)[x]? = _ at hx
          rw [cells_set _ _ _ _ hl] at hx
          by_cases hlx : l = x
          · simp [hlx] at hx
          · simp [hlx] at hx; exact .inl hx
        · intro b hnf ⟨w, hw, y, hy⟩ _
          have hcb : IsCell s b := .inl ⟨w, List.mem_of_mem_tail hw, y, hy⟩
          refine keeps_of_eq ?_
          rw [heap_withTop]
          exact hDh b (fun hh => hnf l (hh ▸ ha))
            (fun hm => (hinv.own.out a b (isCell_top hinv.top ha) hm).1 hcb)
  · refine hinv.konts.keep (fun l' hl' _ => ?_) (fun l' hl' _ => ?_) (fun l' a' hl' _ ha' => ?_)
      (by rw [conts_withTop, hDct]; exact Nat.le_refl _)
      (KMineUp.of_eq (by rw [conts_withTop, hDct]) (by rw [cur_withTop, hDcur]))
    · rw [has_kill i l l' hi] at hl'; split at hl' <;> simp_all
    · have : l ≠ l' := fun e => by subst e; simp [has_kill i l l hi] at hl'
      show (f.cells.set! l none)[l']? = _
      rw [cells_set _ _ _ _ hl]; simp [this]
    · have he : l ≠ l' := fun e => by subst e; simp [has_kill i l l hi] at hl'
      have hne : a ≠ a' := fun hh => he (hinv.distinct l l' a ha (hh ▸ ha'))
      exact keeps_of_eq (by rw [heap_withTop, hDh _ (Ne.symm hne) (hnb l' a' ha')])
  · refine hinv.scps.keep (fun l' hl' _ => ?_) (fun l' hl' _ => ?_) (fun l' a' hl' _ ha' => ?_)
      (hDsc.trans (ScopesKeep.of_eq (scopes_withTop _ _) (cur_withTop _ _)))
    · rw [has_kill i l l' hi] at hl'; split at hl' <;> simp_all
    · have : l ≠ l' := fun e => by subst e; simp [has_kill i l l hi] at hl'
      show (f.cells.set! l none)[l']? = _
      rw [cells_set _ _ _ _ hl]; simp [this]
    · have he : l ≠ l' := fun e => by subst e; simp [has_kill i l l hi] at hl'
      have hne : a ≠ a' := fun hh => he (hinv.distinct l l' a ha (hh ▸ ha'))
      exact keeps_of_eq (by rw [heap_withTop, hDh _ (Ne.symm hne) (hnb l' a' ha')])
  · refine ⟨fun l' hl' hkl => ?_, fun l' a' t hkl ha' hb => ?_, fun l' a' v hkl ha' hb => ?_,
      fun l' a' t hkl ha' hb => ?_⟩
    · have he : l ≠ l' := fun e => by subst e; simp [has_kill i l l hi] at hl'
      rw [has_kill i l l' hi] at hl'; simp only [he, ↓reduceIte] at hl'
      obtain ⟨a', t, ha', hb⟩ := hinv.tsks.1 l' hl' hkl
      have hne : a ≠ a' := fun hh => he (hinv.distinct l l' a ha (hh ▸ ha'))
      refine ⟨a', t, ?_, ?_⟩
      · show (f.cells.set! l none)[l']? = _
        rw [cells_set _ _ _ _ hl]; simp [he, ha']
      · rw [heap_withTop, hDh _ (Ne.symm hne) (hnb l' a' ha')]; exact hb
    · change (f.cells.set! l none)[l']? = some (some a') at ha'
      rw [cells_set _ _ _ _ hl] at ha'
      have he : l ≠ l' := fun e => by subst e; simp at ha'
      simp only [he, ↓reduceIte] at ha'
      have hne : a ≠ a' := fun hh => he (hinv.distinct l l' a ha (hh ▸ ha'))
      rw [heap_withTop, hDh _ (Ne.symm hne) (hnb l' a' ha')] at hb
      rw [has_kill c l l' hc]; simp only [he, ↓reduceIte]
      exact hinv.tsks.2 l' a' t hkl ha' hb
    · change (f.cells.set! l none)[l']? = some (some a') at ha'
      rw [cells_set _ _ _ _ hl] at ha'
      have he : l ≠ l' := fun e => by subst e; simp at ha'
      simp only [he, ↓reduceIte] at ha'
      have hne : a ≠ a' := fun hh => he (hinv.distinct l l' a ha (hh ▸ ha'))
      rw [heap_withTop, hDh _ (Ne.symm hne) (hnb l' a' ha')] at hb
      exact hinv.tsks.val l' a' v hkl ha' hb
    · change (f.cells.set! l none)[l']? = some (some a') at ha'
      rw [cells_set _ _ _ _ hl] at ha'
      have he : l ≠ l' := fun e => by subst e; simp at ha'
      simp only [he, ↓reduceIte] at ha'
      have hne : a ≠ a' := fun hh => he (hinv.distinct l l' a ha (hh ▸ ha'))
      rw [heap_withTop, hDh _ (Ne.symm hne) (hnb l' a' ha')] at hb
      exact (hinv.tsks.res l' a' t hkl ha' hb).keep
        (hDsc.trans (ScopesKeep.of_eq (scopes_withTop _ _) (cur_withTop _ _)))
  · intro l' a' v k ha' hv hk hf
    change (f.cells.set! l none)[l']? = some (some a') at ha'
    rw [cells_set _ _ _ _ hl] at ha'
    by_cases he : l = l'
    · simp [he] at ha'
    · simp only [he, ↓reduceIte] at ha'
      have hne : a ≠ a' := fun hh => he (hinv.distinct l l' a ha (hh ▸ ha'))
      rw [heap_withTop, hDh _ (Ne.symm hne) (hnb l' a' ha')] at hv
      exact hinv.flatv l' a' v k ha' hv hk hf

/-- A cell of a frame of `FrameInv` holds no task handle. -/
theorem FrameInv.notTask {tys : Tys} {bd : Body} {s : State} {f : Frame} {c i : Cells}
    (hinv : FrameInv tys bd s f c i) {l : LocalId} {a : Addr} {v : Val}
    (ha : f.cells[l]? = some (some a)) (hv : s.heap[a]? = some (some v))
    (ht : tskOf tys bd l = false) : ∀ t, v ≠ .task t := by
  obtain ⟨-, w, hw, hcv⟩ := hinv.live l a ha
  rw [hw] at hv; cases hv
  exact hcv.notTask ht

/-- The parts of the state that the scheduler reads: the tasks, the running task,
the run queues, the simulations, the timers, the scopes, the step count, the state of
the random choice and the timeouts that passed. A step of a task of stage M5 does not
change them. -/
def schedView (s : State) :=
  (s.tasks, s.cur, s.queues, s.sims, s.timers, s.scopes, s.steps, s.sched, s.expired)

/-- The step from `s` to `s'` keeps the parts of the state that the scheduler reads.
It also keeps the continuations (M9): only `perform` and `resume` change them. The next
handler id does not get smaller (M9): a new handler gets a new id. -/
def Calm (s s' : State) : Prop :=
  schedView s' = schedView s ∧ s'.flow = s.flow ∧ ContsSame s s' ∧
    s.nextId ≤ s'.nextId

theorem Calm.conts {s s' : State} (h : Calm s s') : ContsSame s s' := h.2.2.1

/-- `Calm`, but the flow can also become `preempt` (a back edge at the end of a quantum,
`goto`). -/
def CalmP (s s' : State) : Prop :=
  schedView s' = schedView s ∧ (s'.flow = s.flow ∨ s'.flow = .preempt) ∧ ContsSame s s' ∧
    s.nextId ≤ s'.nextId

theorem Calm.p {s s' : State} (h : Calm s s') : CalmP s s' := ⟨h.1, .inl h.2.1, h.2.2⟩

theorem CalmP.conts {s s' : State} (h : CalmP s s') : ContsSame s s' := h.2.2.1

theorem schedView_forkHeld {s s' : State} (h : schedView s' = schedView s) :
    ∀ b, ForkHeld s b → ForkHeld s' b := by
  intro b hb
  simp only [schedView, Prod.mk.injEq] at h
  exact hb.congr h.2.1 h.1 (.of_eq h.2.2.2.2.2.1)

theorem CalmP.forkHeld {s s' : State} (h : CalmP s s') : ∀ b, ForkHeld s b → ForkHeld s' b :=
  schedView_forkHeld h.1

theorem Calm.forkHeld {s s' : State} (h : Calm s s') : ∀ b, ForkHeld s b → ForkHeld s' b :=
  schedView_forkHeld h.1

macro_rules
  | `(tactic| fork_held) => `(tactic| first
      | (apply CalmP.forkHeld; assumption)
      | (apply Calm.forkHeld; assumption)
      | (apply schedView_forkHeld; assumption))

/-- The result of a task that an unwinding ends: a failure or a cancel, not a value. -/
def EndR (r : TaskRes) : Prop := ∀ v, r ≠ .ok v

/-- The default proof of `EndR`. -/
macro "end_r" : tactic => `(tactic| first | assumption | exact fun _ e => by cases e)

/-- A scope with no failure and no child task (M10 part 3: the first cut has no `spawn`). -/
def ScopeClean (sc : Weft.Sem.ScopeRec) : Prop := sc.failure = none ∧ sc.children = []

/-- The table of scopes after a step of a task (M10 part 3): the old scopes stay as they
are, but a step of the task `c` can mark a scope of `c` as propagated (stage X4: its owner
saw the failure), and the new scopes at the end are clean and belong to `c`. -/
def ScopesUp (c : Nat) (a b : Array Weft.Sem.ScopeRec) : Prop :=
  a.size ≤ b.size ∧ ∀ (x : Nat) (sc : Weft.Sem.ScopeRec), b[x]? = some sc →
    (∃ sc0 p, a[x]? = some sc0 ∧ sc = { sc0 with propagated := p } ∧
      (p = sc0.propagated ∨ sc0.owner = c)) ∨
    (a[x]? = none ∧ ScopeClean sc ∧ sc.owner = c)

/-- `ScopesUp` keeps each old scope with its owner and its children (stage C2). -/
theorem ScopesUp.grow {c : Nat} {s s' : State} (h : ScopesUp c s.scopes s'.scopes) :
    ScopesGrow s s' := by
  intro x sc hsc
  have hb : x < s'.scopes.size := Nat.lt_of_lt_of_le (lt_of_getElem? hsc) h.1
  rcases h.2 x _ (Array.getElem?_eq_getElem hb) with ⟨sc0, p, e0, e1, -⟩ | ⟨e0, -⟩
  · rw [hsc] at e0; cases e0
    exact ⟨_, Array.getElem?_eq_getElem hb, by rw [e1], fun y hy => by rw [e1]; exact hy⟩
  · rw [hsc] at e0; cases e0

theorem ScopesUp.refl {c : Nat} (a : Array Weft.Sem.ScopeRec) : ScopesUp c a a :=
  ⟨Nat.le_refl _, fun _ sc h => .inl ⟨sc, sc.propagated, h, rfl, .inl rfl⟩⟩

theorem ScopesUp.trans {c : Nat} {a b d : Array Weft.Sem.ScopeRec} (h1 : ScopesUp c a b)
    (h2 : ScopesUp c b d) : ScopesUp c a d := by
  refine ⟨Nat.le_trans h1.1 h2.1, fun x sc h => ?_⟩
  rcases h2.2 x sc h with ⟨sc1, p, e1, rfl, hp⟩ | ⟨e1, hc⟩
  · rcases h1.2 x sc1 e1 with ⟨sc0, q, e0, rfl, hq⟩ | ⟨e0, hc, ho⟩
    · refine .inl ⟨sc0, p, e0, rfl, ?_⟩
      rcases hp with rfl | hp
      · exact hq
      · exact .inr hp
    · exact .inr ⟨e0, hc, ho⟩
  · exact .inr ⟨Array.getElem?_eq_none (Nat.le_trans h1.1 (Array.getElem?_eq_none_iff.mp e1)), hc⟩

/-- A new clean scope of the task keeps `ScopesUp`. -/
theorem ScopesUp.push {c : Nat} (a : Array Weft.Sem.ScopeRec) (r : Weft.Sem.ScopeRec)
    (hr : ScopeClean r) (ho : r.owner = c) : ScopesUp c a (a.push r) := by
  refine ⟨by simp, fun x sc h => ?_⟩
  rw [Array.getElem?_push] at h
  split at h
  · rename_i e; cases h
    exact .inr ⟨Array.getElem?_eq_none (Nat.le_of_eq e.symm), hr, ho⟩
  · exact .inl ⟨sc, sc.propagated, h, rfl, .inl rfl⟩

/-- The mark of a scope of the task as propagated keeps `ScopesUp`. -/
theorem ScopesUp.modify {c : Nat} (a : Array Weft.Sem.ScopeRec) (sid : Nat)
    (ho : ∀ sc, a[sid]? = some sc → sc.owner = c) :
    ScopesUp c a (a.modify sid fun sc => { sc with propagated := true }) := by
  refine ⟨by simp, fun x sc' h' => ?_⟩
  rw [Array.getElem?_modify] at h'
  split at h'
  · rename_i ex; subst ex
    cases e : a[sid]? with
    | none => rw [e] at h'; cases h'
    | some sc => rw [e] at h'; cases h'; exact .inl ⟨sc, true, rfl, rfl, .inr (ho sc e)⟩
  · exact .inl ⟨sc', sc'.propagated, h', rfl, .inl rfl⟩

theorem ScopesUp.prop {c : Nat} (a : Array Weft.Sem.ScopeRec) (sid : Nat) (sc : Weft.Sem.ScopeRec)
    (h : a[sid]? = some sc) (ho : sc.owner = c) :
    ScopesUp c a (a.set! sid { sc with propagated := true }) := by
  refine ⟨by simp, fun x sc' h' => ?_⟩
  simp only [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds] at h'
  split at h'
  · rename_i e; subst e
    split at h'
    · cases h'; exact .inl ⟨sc, true, h, rfl, .inr ho⟩
    · cases h'
  · exact .inl ⟨sc', sc'.propagated, h', rfl, .inl rfl⟩

/-- An old scope is in the new table with its owner, its children, its failure and its
handlers. -/
theorem ScopesUp.get {c : Nat} {a b : Array Weft.Sem.ScopeRec} (h : ScopesUp c a b) {x : Nat}
    {sc : Weft.Sem.ScopeRec} (e : a[x]? = some sc) : ∃ p, b[x]? = some { sc with propagated := p } := by
  have hlt : x < b.size := Nat.lt_of_lt_of_le (Array.getElem?_eq_some_iff.mp e).1 h.1
  rcases h.2 x _ (Array.getElem?_eq_getElem hlt) with ⟨sc0, p, e0, e1, -⟩ | ⟨e0, -⟩
  · rw [e] at e0; cases e0
    exact ⟨p, by rw [Array.getElem?_eq_getElem hlt, e1]⟩
  · rw [e] at e0; cases e0

/-- A scope of another task stays as it is. -/
theorem ScopesUp.other {c : Nat} {a b : Array Weft.Sem.ScopeRec} (h : ScopesUp c a b) {x : Nat}
    {sc : Weft.Sem.ScopeRec} (e : a[x]? = some sc) (ho : sc.owner ≠ c) : b[x]? = some sc := by
  have hlt : x < b.size := Nat.lt_of_lt_of_le (Array.getElem?_eq_some_iff.mp e).1 h.1
  rcases h.2 x _ (Array.getElem?_eq_getElem hlt) with ⟨sc0, p, e0, e1, hp⟩ | ⟨e0, -⟩
  · rw [e] at e0; cases e0
    rw [Array.getElem?_eq_getElem hlt, e1, hp.resolve_right ho]
  · rw [e] at e0; cases e0

/-- The timers that stay after a removal of the timeouts `ids` (`removeTimeout`, U5). -/
def tmKeep (ids : List Nat) : (Nat × Nat) × Timer → Bool
  | (_, .timeout _ x) => !ids.contains x
  | _ => true

theorem tmKeep_nil : tmKeep [] = fun _ => true := by
  funext e; rcases e with ⟨k, _ | _⟩ <;> rfl

theorem filter_all_true {α : Type} (l : List α) : l.filter (fun _ => true) = l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.filter, ih]

/-- The state after a removal of the timeouts `ids`: their timers and their expired ids
(U5). -/
def tmDels (s : State) (ids xs : List Nat) : State :=
  { s with timers := s.timers.filter (tmKeep ids),
           expired := s.expired.filter fun x => !xs.contains x }

/-- The state after the timer of timeout `id` goes (`removeTimeout`, U5a). -/
def tmDel (s : State) (id : Nat) : State :=
  { s with
    timers := s.timers.filter fun (_, tm) => match tm with
      | .timeout _ x => x != id
      | _ => true
    expired := s.expired.filter (· != id) }

theorem tmDel_eq (s : State) (id : Nat) : tmDel s id = tmDels s [id] [id] := by
  unfold tmDel tmDels
  congr 1
  · congr 1; funext e; rcases e with ⟨k, _ | ⟨_, x⟩⟩
    · rfl
    · by_cases hx : x = id <;> simp [tmKeep, hx]
  · congr 1; funext x; by_cases hx : x = id <;> simp [hx]

/-- `ts` is the table of tasks of `s` after the unwinder ended some task handles (stage
X3): it sets the handle of a child task after the running task to `aborted`. -/
def HdlAb (s : State) (ts : Array Weft.Sem.Task) : Prop :=
  ∀ k : Nat, ts[k]? = s.tasks[k]? ∨
    (ChildT s k ∧ ts[k]? = (s.tasks[k]?).map fun x => { x with handle := .aborted })

theorem HdlAb.refl (s : State) : HdlAb s s.tasks := fun _ => .inl rfl

theorem HdlAb.of_eq {s : State} {ts : Array Weft.Sem.Task} (h : ts = s.tasks) : HdlAb s ts :=
  h ▸ .refl s

/-- A field that is not the handle stays. -/
theorem HdlAb.map {α : Type} {s : State} {ts : Array Weft.Sem.Task} (h : HdlAb s ts)
    (f : Weft.Sem.Task → α) (hf : ∀ x, f { x with handle := .aborted } = f x) (k : Nat) :
    (ts[k]?).map f = (s.tasks[k]?).map f := by
  rcases h k with e | ⟨-, e⟩
  · rw [e]
  · rw [e, Option.map_map]; exact congrArg (Option.map · s.tasks[k]?) (funext hf)

theorem HdlAb.size {s : State} {ts : Array Weft.Sem.Task} (h : HdlAb s ts) :
    ts.size = s.tasks.size := by
  have hk : ∀ k : Nat, ts[k]? = none ↔ s.tasks[k]? = none := fun k => by
    have := h.map (fun _ => ()) (fun _ => rfl) k
    cases h1 : ts[k]? <;> cases h2 : s.tasks[k]? <;> simp_all
  refine Nat.le_antisymm ?_ ?_
  · exact Array.getElem?_eq_none_iff.mp ((hk _).mpr (Array.getElem?_eq_none_iff.mpr (Nat.le_refl _)))
  · exact Array.getElem?_eq_none_iff.mp ((hk _).mp (Array.getElem?_eq_none_iff.mpr (Nat.le_refl _)))

/-- The record of the running task stays. -/
theorem HdlAb.cur {s : State} {ts : Array Weft.Sem.Task} (h : HdlAb s ts) :
    ts[s.cur]? = s.tasks[s.cur]? :=
  (h s.cur).elim id fun h => absurd h.1.1 (Nat.lt_irrefl _)

theorem HdlAb.keep {s : State} {ts : Array Weft.Sem.Task} (h : HdlAb s ts) :
    ∀ k : Nat, (ts[k]?).map (fun x : Weft.Sem.Task => (x.scope, x.shape)) =
      (s.tasks[k]?).map (fun x : Weft.Sem.Task => (x.scope, x.shape)) := h.map _ fun _ => rfl

theorem ChildT.of_scope {s s' : State} {t : Nat} (h : ChildT s t) (hc : s'.cur = s.cur)
    (ht : (s'.tasks[t]?).map (fun x : Weft.Sem.Task => (x.scope, x.shape)) =
      (s.tasks[t]?).map (fun x : Weft.Sem.Task => (x.scope, x.shape))) : ChildT s' t := by
  obtain ⟨hlt, x, hx, hs⟩ := h
  rw [hx] at ht
  cases e : s'.tasks[t]? with
  | none => rw [e] at ht; cases ht
  | some y =>
    rw [e] at ht
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at ht
    exact ⟨hc ▸ hlt, y, e, fun e' => hs (by rw [← ht.1, e'])⟩

theorem HdlAb.trans {s1 s2 : State} {ts : Array Weft.Sem.Task} (h1 : HdlAb s1 s2.tasks)
    (hc : s2.cur = s1.cur) (h2 : HdlAb s2 ts) : HdlAb s1 ts := fun k => by
  rcases h1 k with e1 | ⟨r1, e1⟩ <;> rcases h2 k with e2 | ⟨r2, e2⟩
  · exact .inl (e2.trans e1)
  · refine .inr ⟨r2.of_scope hc.symm (by rw [e1]), by rw [e2, e1]⟩
  · exact .inr ⟨r1, e2.trans e1⟩
  · refine .inr ⟨r1, ?_⟩
    rw [e2, e1, Option.map_map]; rfl

/-- The parts of `Calm` that the scheduler reads: a step of a task keeps the view of the
scheduler and the flow (M9: a `resume` changes the continuations, so it is not `Calm`).
The table of scopes can grow (`ScopesUp`, M10 part 3: a `Scope` terminator makes a
scope). The unwinder can end the handles of child tasks (`HdlAb`, stage X3). -/
def Steady (s s' : State) : Prop :=
  (∃ sc ids xs, schedView s' = schedView { tmDels s ids xs with scopes := sc, tasks := s'.tasks } ∧
      ScopesUp s.cur s.scopes sc ∧ HdlAb s s'.tasks) ∧
    (s'.flow = s.flow ∨ s'.flow = .preempt)

/-- The timers and the expired ids after a removal of the timeouts `ids` (U5b). -/
def TmD (s s' : State) : Prop :=
  ∃ ids xs, s'.timers = (tmDels s ids xs).timers ∧ s'.expired = (tmDels s ids xs).expired

theorem TmD.refl (s : State) : TmD s s := ⟨[], [], by simp [tmDels, tmKeep_nil, filter_all_true], by simp [tmDels, filter_all_true]⟩

theorem TmD.empty {s s' : State} (h : TmD s s') (he : s.expired = []) : s'.expired = [] := by
  obtain ⟨ids, xs, -, e⟩ := h; rw [e]; simp [tmDels, he]

theorem TmD.sub {s s' : State} (h : TmD s s') : ∀ z ∈ s'.expired, z ∈ s.expired := by
  obtain ⟨ids, xs, -, e⟩ := h; intro z hz; rw [e] at hz; exact (List.mem_filter.mp hz).1

theorem TmD.timers_nil {s s' : State} (h : TmD s s') (he : s.timers = []) : s'.timers = [] := by
  obtain ⟨ids, xs, e, -⟩ := h; rw [e]; simp [tmDels, he]

theorem tmDels_dels (s : State) (a b xa xb : List Nat) :
    (tmDels (tmDels s a xa) b xb).timers = (tmDels s (a ++ b) (xa ++ xb)).timers ∧
      (tmDels (tmDels s a xa) b xb).expired = (tmDels s (a ++ b) (xa ++ xb)).expired := by
  refine ⟨?_, ?_⟩
  · simp only [tmDels, List.filter_filter]
    congr 1; funext e; rcases e with ⟨k, _ | ⟨_, x⟩⟩ <;> simp [tmKeep, Bool.and_comm]
  · simp only [tmDels, List.filter_filter]
    congr 1; funext x; simp [Bool.and_comm]

theorem TmD.trans {s1 s2 s3 : State} (h1 : TmD s1 s2) (h2 : TmD s2 s3) : TmD s1 s3 := by
  obtain ⟨a, xa, ha1, ha2⟩ := h1
  obtain ⟨b, xb, hb1, hb2⟩ := h2
  refine ⟨a ++ b, xa ++ xb, ?_, ?_⟩
  · rw [hb1, ← (tmDels_dels s1 a b xa xb).1]; simp only [tmDels, ha1]
  · rw [hb2, ← (tmDels_dels s1 a b xa xb).2]; simp only [tmDels, ha2]

/-- The parts of the scheduler view that a `Steady` step keeps. -/
theorem Steady.view {s s' : State} (h : Steady s s') :
    HdlAb s s'.tasks ∧ s'.cur = s.cur ∧ s'.queues = s.queues ∧ s'.sims = s.sims ∧
      TmD s s' ∧ s'.steps = s.steps ∧ s'.sched = s.sched ∧
      (s.expired = [] → s'.expired = []) ∧ ScopesUp s.cur s.scopes s'.scopes := by
  obtain ⟨⟨sc, ids, xs, hv, hu, h1⟩, -⟩ := h
  simp only [schedView, Prod.mk.injEq] at hv
  obtain ⟨-, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hv
  have hd : TmD s s' := ⟨ids, xs, h5, h9⟩
  exact ⟨h1, h2, h3, h4, hd, h7, h8, hd.empty, h6 ▸ hu⟩

theorem schedView_dels_nil (s : State) : schedView (tmDels s [] []) = schedView s := by
  simp [schedView, tmDels, tmKeep_nil, filter_all_true]

/-- `Steady` from the view with the table of tasks of `s`. -/
theorem Steady.mk' {s s' : State} {sc : Array Weft.Sem.ScopeRec} {ids xs : List Nat}
    (hv : schedView s' = schedView { tmDels s ids xs with scopes := sc })
    (hu : ScopesUp s.cur s.scopes sc) (hf : s'.flow = s.flow ∨ s'.flow = .preempt) : Steady s s' := by
  have ht : s'.tasks = s.tasks := by simp only [schedView, Prod.mk.injEq] at hv; exact hv.1
  refine ⟨⟨sc, ids, xs, ?_, hu, .of_eq ht⟩, hf⟩
  rw [hv]; simp only [schedView, tmDels, ht]

theorem Calm.steady {s s' : State} (h : Calm s s') : Steady s s' :=
  .mk' (sc := s.scopes) (ids := []) (xs := []) (by rw [h.1]; simp [schedView, tmDels, tmKeep_nil, filter_all_true]) (.refl _) (.inl h.2.1)

theorem CalmP.steady {s s' : State} (h : CalmP s s') : Steady s s' :=
  .mk' (sc := s.scopes) (ids := []) (xs := []) (by rw [h.1]; simp [schedView, tmDels, tmKeep_nil, filter_all_true]) (.refl _) h.2.1

/-- A `Steady` step that removes no timeout. -/
theorem Steady.of_sc {s s' : State} (sc : Array Weft.Sem.ScopeRec)
    (hv : schedView s' = schedView { s with scopes := sc }) (hu : ScopesUp s.cur s.scopes sc)
    (hf : s'.flow = s.flow ∨ s'.flow = .preempt) : Steady s s' :=
  .mk' (sc := sc) (ids := []) (xs := []) (by rw [hv]; simp [schedView, tmDels, tmKeep_nil, filter_all_true]) hu hf

/-- `Steady` with the same flow: the step does not end the quantum (M10 part 2). -/
def Still (s s' : State) : Prop := schedView s' = schedView s ∧ s'.flow = s.flow

theorem Still.steady {s s' : State} (h : Still s s') : Steady s s' :=
  .mk' (sc := s.scopes) (ids := []) (xs := []) (by rw [h.1]; simp [schedView, tmDels, tmKeep_nil, filter_all_true]) (.refl _) (.inl h.2)

/-- `Still`, but the step can remove the timer and the expired id of timeouts (U5b: the
unwinder steps over a `with_timeout` mark), it can end the handles of child tasks
(`HdlAb`, stage X3), and it can mark a scope as propagated (stage X4). -/
def StillD (s s' : State) : Prop :=
  ∃ ids xs, Still { tmDels s ids xs with tasks := s'.tasks, scopes := s'.scopes } s' ∧
    HdlAb s s'.tasks ∧ ScopesUp s.cur s.scopes s'.scopes

theorem Still.dels {s s' : State} {ids xs : List Nat} (h : Still (tmDels s ids xs) s') :
    StillD s s' := by
  have ht : s'.tasks = s.tasks := by
    have hv := h.1; simp only [schedView, Prod.mk.injEq] at hv; exact hv.1
  have hsc : s'.scopes = s.scopes := by
    have hv := h.1; simp only [schedView, Prod.mk.injEq] at hv; exact hv.2.2.2.2.2.1
  refine ⟨ids, xs, ⟨?_, h.2⟩, .of_eq ht, by rw [hsc]; exact .refl _⟩
  rw [h.1]; simp only [schedView, tmDels, ht, hsc]

theorem Still.d {s s' : State} (h : Still s s') : StillD s s' :=
  Still.dels (ids := []) (xs := []) (by rw [Still, schedView_dels_nil]; exact h)

/-- `Still`, but the unwinder ends the handles of child tasks (stage X3). -/
theorem StillD.of_hdl {s s' : State} {ts : Array Weft.Sem.Task} (h : Still { s with tasks := ts } s')
    (ht : HdlAb s ts) : StillD s s' := by
  have e : s'.tasks = ts := by
    have hv := h.1; simp only [schedView, Prod.mk.injEq] at hv; exact hv.1
  have hsc : s'.scopes = s.scopes := by
    have hv := h.1; simp only [schedView, Prod.mk.injEq] at hv; exact hv.2.2.2.2.2.1
  refine ⟨[], [], ⟨?_, h.2⟩, e ▸ ht, by rw [hsc]; exact .refl _⟩
  rw [h.1]; simp [schedView, tmDels, tmKeep_nil, filter_all_true, e, hsc]

/-- `StillD` with the mark of a scope as propagated (stage X4). -/
theorem StillD.of_sc {s s' : State} {sc : Array Weft.Sem.ScopeRec} (h : Still { s with scopes := sc } s')
    (hu : ScopesUp s.cur s.scopes sc) : StillD s s' := by
  have hv := h.1; simp only [schedView, Prod.mk.injEq] at hv
  refine ⟨[], [], ⟨?_, h.2⟩, .of_eq hv.1, by rw [hv.2.2.2.2.2.1]; exact hu⟩
  rw [h.1]; simp [schedView, tmDels, tmKeep_nil, filter_all_true, hv.1, hv.2.2.2.2.2.1]

theorem StillD.hdl {s s' : State} (h : StillD s s') : HdlAb s s'.tasks := h.choose_spec.choose_spec.2.1

theorem ScopesUp.keep {s s' : State} (h : ScopesUp s.cur s.scopes s'.scopes) (hc : s'.cur = s.cur)
    (ht : TasksKeep s s') : ScopesKeep s s' :=
  ⟨h.1, hc, fun x sc e => by obtain ⟨p, h⟩ := h.get e; exact ⟨_, h, rfl, rfl⟩, ht.old⟩

/-- After a `StillD` step each expired id was an expired id before it. -/
theorem StillD.exp {s s' : State} (h : StillD s s') : ∀ x ∈ s'.expired, x ∈ s.expired := by
  obtain ⟨ids, xs, ⟨hv, -⟩, -⟩ := h
  intro x hx
  have e : s'.expired = (tmDels s ids xs).expired := by
    simp only [schedView, Prod.mk.injEq] at hv; exact hv.2.2.2.2.2.2.2.2
  rw [e] at hx
  exact (List.mem_filter.mp hx).1

theorem StillD.flow {s s' : State} (h : StillD s s') : s'.flow = s.flow := by
  obtain ⟨ids, xs, ⟨-, hf⟩, -⟩ := h; exact hf

theorem StillD.scopesLe {s s' : State} (h : StillD s s') : ScopesKeep s s' := by
  obtain ⟨ids, xs, ⟨hv, -⟩, ht, hu⟩ := h
  simp only [schedView, tmDels, Prod.mk.injEq] at hv
  refine ⟨hu.1, hv.2.1, fun x sc e => ?_, (TasksKeep.of_map ht.keep).old⟩
  obtain ⟨p, h⟩ := hu.get e
  exact ⟨_, h, rfl, rfl⟩

/-- The same running task and the same frames of each task give the same frames of the
other tasks. -/
theorem otherTF_of_frames {s s' : State} (hc : s'.cur = s.cur)
    (hm : ∀ k : Nat, (s'.tasks[k]?).map (fun x : Weft.Sem.Task => x.frames) =
      (s.tasks[k]?).map (fun x : Weft.Sem.Task => x.frames))
    (hh : heldFrames s' = heldFrames s := by held_eq) :
    otherTaskFrames s' = otherTaskFrames s := by
  have hsz : s'.tasks.size = s.tasks.size := by
    rcases Nat.lt_trichotomy s'.tasks.size s.tasks.size with h | h | h
    · have e := hm s'.tasks.size
      rw [Array.getElem?_eq_none (Nat.le_refl _), Array.getElem?_eq_getElem h] at e
      simp at e
    · exact h
    · have e := hm s.tasks.size
      rw [Array.getElem?_eq_none (Nat.le_refl _), Array.getElem?_eq_getElem h] at e
      simp at e
  unfold otherTaskFrames stackFrames
  rw [hsz, hc, hh]
  simp only [hm]

/-- `StillD` keeps the frames of the other tasks. -/
theorem StillD.otherTF {s s' : State} (h : StillD s s')
    (hh : heldFrames s' = heldFrames s := by held_eq) : otherTaskFrames s' = otherTaskFrames s := by
  obtain ⟨ids, xs, ⟨hv, -⟩, ht, -⟩ := h
  simp only [schedView, tmDels, Prod.mk.injEq] at hv
  refine otherTF_of_frames hv.2.1 (fun k => ?_) hh
  rcases ht k with e | ⟨-, e⟩
  · rw [e]
  · rw [e]; cases s.tasks[k]? <;> rfl

/-- `StillD` keeps `ForkHeld` (stage C2): the frames of the tasks stay, and the scopes
grow. -/
theorem StillD.forkHeld {s s' : State} (h : StillD s s') : ∀ b, ForkHeld s b → ForkHeld s' b := by
  intro b hb
  obtain ⟨ids, xs, ⟨hv, -⟩, ht, hu⟩ := h
  simp only [schedView, tmDels, Prod.mk.injEq] at hv
  refine hb.of_tasks hv.2.1 (fun j x _ hx => ?_) hu.grow
  rcases ht j with e | ⟨-, e⟩
  · exact ⟨x, by rw [e, hx], rfl⟩
  · rw [hx] at e
    exact ⟨_, e, rfl⟩

theorem StillD.trans {s1 s2 s3 : State} (h1 : StillD s1 s2) (h2 : Still s2 s3) : StillD s1 s3 := by
  obtain ⟨ids, xs, ⟨hv, hf⟩, ht, hu⟩ := h1
  have e : s3.tasks = s2.tasks := by
    have hv := h2.1; simp only [schedView, Prod.mk.injEq] at hv; exact hv.1
  have e' : s3.scopes = s2.scopes := by
    have hv := h2.1; simp only [schedView, Prod.mk.injEq] at hv; exact hv.2.2.2.2.2.1
  exact ⟨ids, xs, ⟨by rw [e, e']; exact h2.1.trans hv, h2.2.trans hf⟩, e ▸ ht, e' ▸ hu⟩

theorem StillD.steady {s s' : State} (h : StillD s s') : Steady s s' := by
  obtain ⟨ids, xs, ⟨hv, hf⟩, ht, hu⟩ := h
  exact ⟨⟨s'.scopes, ids, xs, hv, hu, ht⟩, .inl hf⟩

/-- `CalmP` after the removal of the timer of a timeout (a `Return` through the mark,
U5d) is `Steady`. -/
theorem CalmP.del_steady {s s' : State} {id : Nat} (h : CalmP (tmDel s id) s') : Steady s s' :=
  .mk' (sc := s.scopes) (ids := [id]) (xs := [id]) (by rw [h.1, tmDel_eq]; rfl) (.refl _) h.2.1

theorem Calm.still {s s' : State} (h : Calm s s') : Still s s' := ⟨h.1, h.2.1⟩

theorem Still.trans {s1 s2 s3 : State} (h1 : Still s1 s2) (h2 : Still s2 s3) : Still s1 s3 :=
  ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

/-- `StillD` through a state with the same view. -/
theorem StillD.of_still {s W S' : State} (h1 : Still s W) (h2 : StillD W S') : StillD s S' := by
  obtain ⟨ids, xs, ⟨hv, hf⟩, ht⟩ := h2
  have e := h1.1
  have et : W.tasks = s.tasks := by simp only [schedView, Prod.mk.injEq] at e; exact e.1
  have ec : W.cur = s.cur := by simp only [schedView, Prod.mk.injEq] at e; exact e.2.1
  have e6' : W.scopes = s.scopes := by simp only [schedView, Prod.mk.injEq] at e; exact e.2.2.2.2.2.1
  refine ⟨ids, xs, ⟨hv.trans ?_, hf.trans h1.2⟩, (HdlAb.of_eq et).trans ec ht.1, ec ▸ e6' ▸ ht.2⟩
  simp only [schedView, tmDels, Prod.mk.injEq] at e ⊢
  obtain ⟨-, e2, e3, e4, e5, -, e7, e8, e9⟩ := e
  rw [e2, e3, e4, e5, e7, e8, e9]
  exact ⟨trivial, rfl, rfl, rfl, rfl, trivial, rfl, rfl, rfl⟩

theorem Steady.trans {s1 s2 s3 : State} (h1 : Steady s1 s2) (h2 : Steady s2 s3) : Steady s1 s3 := by
  refine ⟨?_, ?_⟩
  · obtain ⟨a1, a2, a3, a4, a5, a6, a7, -, a9⟩ := h1.view
    obtain ⟨b1, b2, b3, b4, b5, b6, b7, -, b9⟩ := h2.view
    obtain ⟨ids, xs, e1, e2⟩ := a5.trans b5
    refine ⟨s3.scopes, ids, xs, ?_, a9.trans (a2 ▸ b9), a1.trans a2 b1⟩
    simp only [schedView, Prod.mk.injEq]
    exact ⟨trivial, b2.trans a2, b3.trans a3, b4.trans a4, e1, trivial, b6.trans a6,
      b7.trans a7, e2⟩
  rcases h2.2 with e2 | e2
  · rcases h1.2 with e1 | e1
    · exact .inl (e2.trans e1)
    · exact .inr (e2.trans e1)
  · exact .inr e2

theorem Calm.nextId {s s' : State} (h : Calm s s') : s.nextId ≤ s'.nextId := h.2.2.2

theorem CalmP.nextId {s s' : State} (h : CalmP s s') : s.nextId ≤ s'.nextId := h.2.2.2

/-- A `Calm` change after a `CalmP` change. -/
theorem Calm.transP {s1 s2 s3 : State} (h2 : Calm s2 s3) (h1 : CalmP s1 s2) : CalmP s1 s3 := by
  refine ⟨h2.1.trans h1.1, ?_, h1.2.2.1.trans h2.2.2.1, Nat.le_trans h1.2.2.2 h2.2.2.2⟩
  rw [h2.2.1]; exact h1.2.1

/-- A `CalmP` change after a `Calm` change. -/
theorem CalmP.trans {s1 s2 s3 : State} (h2 : CalmP s2 s3) (h1 : Calm s1 s2) : CalmP s1 s3 := by
  refine ⟨h2.1.trans h1.1, ?_, h1.2.2.1.trans h2.2.2.1, Nat.le_trans h1.2.2.2 h2.2.2.2⟩
  rcases h2.2.1 with e | e
  · rw [e]; exact .inl h1.2.1
  · exact .inr e

theorem nextId_withTop (s : State) (f : Frame) : (withTop s f).nextId = s.nextId := by
  unfold withTop; split <;> rfl

theorem nextId_dropBufs (h : Array (Option Val)) (t : State) (a : Addr) :
    (dropBufs h t a).nextId = t.nextId := by
  rw [(freed_dropBufs h t a).1]

/-- The next handler id does not get smaller: the default proof of `calm_same`. -/
syntax "nid_le" : tactic
macro_rules
  | `(tactic| nid_le) => `(tactic| first
    | exact Nat.le_refl _
    | assumption
    | (apply Nat.le_of_eq; simp (config := { zetaDelta := true }) [nextId_withTop,
        nextId_dropBufs, allocState, freeState, storeCell]; done)
    | (apply Nat.le_of_eq; simp_all [nextId_withTop, nextId_dropBufs]; done))
macro_rules
  | `(tactic| nid_le) => `(tactic| exact Calm.nextId ‹_›)

macro_rules
  | `(tactic| conts_same) => `(tactic| exact Calm.conts ‹_›)
macro_rules
  | `(tactic| conts_same) => `(tactic| exact CalmP.conts ‹_›)
macro_rules
  | `(tactic| own_cz) => `(tactic| exact ContsSame.le (Calm.conts ‹_›))
macro_rules
  | `(tactic| own_cz) => `(tactic| exact ContsSame.le (CalmP.conts ‹_›))
macro_rules
  | `(tactic| nid_le) => `(tactic| exact CalmP.nextId ‹_›)

theorem Calm.scopesLe {s s' : State} (h : Calm s s') : ScopesKeep s s' := by
  have hv := h.1; simp only [schedView, Prod.mk.injEq] at hv
  exact ScopesKeep.of_eq hv.2.2.2.2.2.1 hv.2.1 (.of_eq hv.1)

theorem CalmP.scopesLe {s s' : State} (h : CalmP s s') : ScopesKeep s s' := by
  have hv := h.1; simp only [schedView, Prod.mk.injEq] at hv
  exact ScopesKeep.of_eq hv.2.2.2.2.2.1 hv.2.1 (.of_eq hv.1)

theorem scopes_of_view {s s' : State} (h : schedView s' = schedView s) :
    s'.scopes = s.scopes := by
  simp only [schedView, Prod.mk.injEq] at h; exact h.2.2.2.2.2.1

theorem cur_of_view {s s' : State} (h : schedView s' = schedView s) : s'.cur = s.cur := by
  simp only [schedView, Prod.mk.injEq] at h; exact h.2.1

macro_rules
  | `(tactic| cur_eq) => `(tactic| exact cur_of_view (by assumption))

macro_rules
  | `(tactic| held_eq) => `(tactic| first
    | exact ContsSame.held (by assumption)
    | exact ContsSame.held (Calm.conts (by assumption))
    | exact ContsSame.held (CalmP.conts (by assumption)))

theorem ScopesKeep.of_view {s s' : State} (h : schedView s' = schedView s) : ScopesKeep s s' := by
  have hv := h; simp only [schedView, Prod.mk.injEq] at hv
  exact ScopesKeep.of_eq (scopes_of_view h) (cur_of_view h) (.of_eq hv.1)

theorem Still.scopesLe {s s' : State} (h : Still s s') : ScopesKeep s s' := by
  have hv := h.1; simp only [schedView, Prod.mk.injEq] at hv
  exact ScopesKeep.of_eq hv.2.2.2.2.2.1 hv.2.1 (.of_eq hv.1)

-- The scopes do not get fewer (M10 part 3): the default proof for `ScpsAt`.
macro_rules
  | `(tactic| scopes_le) => `(tactic| first
    | exact ScopesKeep.refl _
    | (refine ScopesKeep.of_eqT ?_ ?_ (.of_eq ?_) <;> (simp (config := { zetaDelta := true }) [scopes_withTop, scopes_dropBufs, cur_withTop, cur_dropBufs, tasks_withTop, tasks_dropBufs, allocState, freeState, storeCell]; done))
    | (refine ScopesKeep.of_eqT ?_ ?_ (.of_eq ?_) <;> (simp_all [scopes_withTop, scopes_dropBufs, cur_withTop, cur_dropBufs, tasks_withTop, tasks_dropBufs]; done)))
macro_rules
  | `(tactic| scopes_le) => `(tactic| exact Calm.scopesLe ‹_›)
macro_rules
  | `(tactic| scopes_le) => `(tactic| exact CalmP.scopesLe ‹_›)
macro_rules
  | `(tactic| scopes_le) => `(tactic| first
    | (refine ScopesKeep.trans (ScopesKeep.of_eqT ?_ ?_ (.of_eq ?_)) (Calm.scopesLe ‹_›) <;> (simp [storeCell, scopes_dropBufs, scopes_withTop, cur_dropBufs, cur_withTop, tasks_dropBufs, tasks_withTop, allocState, freeState]; done)))

/-- The frames of the other tasks are read from the scheduler state (M10). -/
theorem taskFrames_of_view {s s' : State} (h : schedView s' = schedView s)
    (ht : templFrames s' = templFrames s) (hh : heldFrames s' = heldFrames s := by held_eq) :
    taskFrames s' = taskFrames s := by
  simp only [schedView, Prod.mk.injEq] at h
  unfold taskFrames otherTaskFrames stackFrames; rw [h.1, h.2.1, ht, hh]

/-- A push of a continuation record keeps the frames of the other tasks in the list. -/
theorem taskFrames_sub_push {s s' : State} {rec : ContRec} (h : schedView s' = schedView s)
    (hc : s'.conts = s.conts.push rec) : ∀ w ∈ taskFrames s, w ∈ taskFrames s' := by
  simp only [schedView, Prod.mk.injEq] at h
  intro w hw
  unfold taskFrames otherTaskFrames stackFrames heldFrames templFrames at hw ⊢
  rw [h.1, h.2.1, hc, Array.toList_push, List.flatMap_append, List.flatMap_append]
  simp only [List.mem_append] at hw ⊢
  grind

/-- The end of task handles keeps the frames of the tasks that do not run. -/
theorem HdlAb.otherTaskFrames {s s' : State} (h : HdlAb s s'.tasks) (hc : s'.cur = s.cur)
    (hh : heldFrames s' = heldFrames s := by held_eq) :
    otherTaskFrames s' = otherTaskFrames s := by
  unfold Weft.Safety.otherTaskFrames stackFrames
  rw [h.size, hc, hh]
  congr 2
  funext i
  rw [h.map (fun x => x.frames) fun _ => rfl]

/-- The end of task handles keeps the frames of the other tasks. -/
theorem HdlAb.taskFrames {s s' : State} (h : HdlAb s s'.tasks) (hc : s'.cur = s.cur)
    (ht : templFrames s' = templFrames s := by first | rfl | exact templFrames_of_conts rfl)
    (hh : heldFrames s' = heldFrames s := by held_eq) :
    taskFrames s' = taskFrames s := by
  unfold Weft.Safety.taskFrames
  rw [h.otherTaskFrames hc hh, ht]

/-- A `Steady` step that keeps the templates keeps the frames of the other tasks. -/
theorem Steady.taskFrames {s s' : State} (h : Steady s s') (ht : templFrames s' = templFrames s)
    (hh : heldFrames s' = heldFrames s := by held_eq) : taskFrames s' = taskFrames s := by
  obtain ⟨h1, h2, -⟩ := h.view
  rw [h1.taskFrames h2 ht hh]

/-- A state change that keeps the scheduler state and the flow. -/
theorem calm_same {s s' : State} (h : schedView s' = schedView s) (hf : s'.flow = s.flow)
    (hc : s'.conts = s.conts := by first | rfl | simp_all [conts_withTop])
    (hn : s.nextId ≤ s'.nextId := by nid_le) :
    Calm s s' := ⟨h, hf, contsSame_of_eq hc (taskFrames_of_view h (templFrames_of_conts hc)), hn⟩

theorem Calm.trans {s1 s2 s3 : State} (h2 : Calm s2 s3) (h1 : Calm s1 s2) : Calm s1 s3 :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h1.2.2.1.trans h2.2.2.1, Nat.le_trans h1.2.2.2 h2.2.2.2⟩

/-- The linear part of the footprint of frame `f` (M8): each linear record stays, or no
cell of a frame below `f` holds its id (a cell that is not a cell of `f` and not in `O`).
A `Consume` in `f` ends the record of an id that only a cell of `f` holds. -/
def LinFoot (f : Frame) (O : Addr → Prop) (s s' : State) : Prop :=
  ∀ (n : Nat) (e : LinSt × Bool), s.lins[n]? = some e →
    s'.lins[n]? = some e ∨
    ∀ w ∈ s.frames.tail ++ parkFrames s, ∀ (l : LocalId) (b : Addr), w.cellOf l = some b →
      b < s.heap.size → (∀ l' : LocalId, l' ∉ f.lent → f.cells[l']? ≠ some (some b)) → ¬ O b →
      cellId s.heap b ≠ some n

theorem linFoot_of_eq {f : Frame} {s s' : State} (e : s'.lins = s.lins) : LinFoot f O s s' :=
  fun _ _ h => .inl (by rw [e]; exact h)

/-- The footprint of frame `f` from `s` to `s'`: the heap only grows, and each
address below the old size that is not a cell of `f` and not in `O` keeps its value
(`Keeps`) and its `kept` flag. `O` holds the buffers that the step may change (the
buffers of the cells of `f`, M6 part 4); a step that changes no buffer has the
footprint for each `O`. The live linear records of the frames below stay live
(`LinFoot`, M8). -/
def Foot (f : Frame) (O : Addr → Prop) (s s' : State) : Prop :=
  s.heap.size ≤ s'.heap.size ∧
  (∀ b : Addr, b < s.heap.size → (∀ l : LocalId, l ∉ f.lent → f.cells[l]? ≠ some (some b)) → ¬ O b →
    Keeps s s' b ∧ s'.kept.getD b false = s.kept.getD b false ∧
      s'.capture.getD b false = s.capture.getD b false) ∧
  s'.frames.tail = s.frames.tail ∧ Calm s s' ∧ LinFoot f O s s'

/-- `Foot` with `CalmP`: the step may end the quantum at a back edge (`goto`). -/
def FootP (f : Frame) (O : Addr → Prop) (s s' : State) : Prop :=
  s.heap.size ≤ s'.heap.size ∧
  (∀ b : Addr, b < s.heap.size → (∀ l : LocalId, l ∉ f.lent → f.cells[l]? ≠ some (some b)) → ¬ O b →
    Keeps s s' b ∧ s'.kept.getD b false = s.kept.getD b false ∧
      s'.capture.getD b false = s.capture.getD b false) ∧
  s'.frames.tail = s.frames.tail ∧ CalmP s s' ∧ LinFoot f O s s'

/-- The list of dropped task handles is not read by `Foot` (M10 part 3). -/
theorem Foot.dropped {f : Frame} {s s' : State} (h : Foot f O s s') (x : List Nat) :
    Foot f O s { s' with droppedTasks := x } := h

theorem Foot.p {f : Frame} {s s' : State} (h : Foot f O s s') : FootP f O s s' :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1.p, h.2.2.2.2⟩

theorem foot_refl (f : Frame) (s : State) : Foot f O s s :=
  ⟨Nat.le_refl _, fun _ _ _ _ => ⟨keeps_refl _ _, rfl, rfl⟩, rfl, calm_same rfl rfl,
    linFoot_of_eq rfl⟩

theorem foot_storeCell (f : Frame) (s : State) (l : LocalId) (a : Addr) (x : Val)
    (ha : f.cells[l]? = some (some a)) (hl : l ∉ f.lent := by lent_ok) :
    Foot f O s (storeCell s a x) := by
  refine ⟨by simp [storeCell], fun b _ hb _ => ⟨keeps_of_eq ?_, rfl, rfl⟩, rfl, calm_same rfl rfl,
    linFoot_of_eq rfl⟩
  have hne : a ≠ b := fun h => hb l hl (h ▸ ha)
  simp only [storeCell, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
  simp [hne]

/-- A cell that keeps its value or its shape keeps its linear id. -/
theorem keeps_cellId {s s' : State} {b : Addr} {n : Nat} (h : Keeps s s' b)
    (hn : cellId s.heap b = some n) : cellId s'.heap b = some n := by
  rcases h with h | ⟨k, w, w', hs, h0, -, hk, -⟩
  · rw [cellId_congr h]; exact hn
  · rw [cellId_some h0, linIdOf_flat hs.2 hk] at hn; cases hn

theorem foot_trans {f : Frame} {s1 s2 s3 : State} (h1 : Foot f O s1 s2) (h2 : Foot f O s2 s3) :
    Foot f O s1 s3 := by
  refine ⟨Nat.le_trans h1.1 h2.1, fun b hb hn ho => ?_, by rw [h2.2.2.1, h1.2.2.1],
    h2.2.2.2.1.trans h1.2.2.2.1, fun n oa h => ?_⟩
  · obtain ⟨e1, k1, c1⟩ := h1.2.1 b hb hn ho
    obtain ⟨e2, k2, c2⟩ := h2.2.1 b (Nat.lt_of_lt_of_le hb h1.1) hn ho
    exact ⟨keeps_trans e1 e2, by rw [k2, k1], by rw [c2, c1]⟩
  · rcases h1.2.2.2.2 n oa h with h' | hno
    · rcases h2.2.2.2.2 n oa h' with h'' | hno2
      · exact .inl h''
      · refine .inr fun w hw l b hb hbs hnf hO hid => ?_
        exact hno2 w (by rw [h1.2.2.1, h1.2.2.2.1.conts.park]; exact hw) l b hb (Nat.lt_of_lt_of_le hbs h1.1) hnf hO
          (keeps_cellId (h1.2.1 b hbs hnf hO).1 hid)
    · exact .inr hno

theorem footP_trans {f : Frame} {s1 s2 s3 : State} (h1 : Foot f O s1 s2) (h2 : FootP f O s2 s3) :
    FootP f O s1 s3 := by
  refine ⟨Nat.le_trans h1.1 h2.1, fun b hb hn ho => ?_, by rw [h2.2.2.1, h1.2.2.1],
    h2.2.2.2.1.trans h1.2.2.2.1, fun n oa h => ?_⟩
  · obtain ⟨e1, k1, c1⟩ := h1.2.1 b hb hn ho
    obtain ⟨e2, k2, c2⟩ := h2.2.1 b (Nat.lt_of_lt_of_le hb h1.1) hn ho
    exact ⟨keeps_trans e1 e2, by rw [k2, k1], by rw [c2, c1]⟩
  · rcases h1.2.2.2.2 n oa h with h' | hno
    · rcases h2.2.2.2.2 n oa h' with h'' | hno2
      · exact .inl h''
      · refine .inr fun w hw l b hb hbs hnf hO hid => ?_
        exact hno2 w (by rw [h1.2.2.1, h1.2.2.2.1.conts.park]; exact hw) l b hb (Nat.lt_of_lt_of_le hbs h1.1) hnf hO
          (keeps_cellId (h1.2.1 b hbs hnf hO).1 hid)
    · exact .inr hno

/-- The run of a move of a whole plain local: the value, and the cell holds no value
after it. -/
theorem run_readOperand_move (s : State) (f : Frame) (l : LocalId) (a : Addr) (v : Val)
    (ht : TopIs s f) (hl : PlainLocal f l a) (hv : s.heap[a]? = some (some v)) :
    StateT.run (ExceptT.run (readOperand (.Move ⟨l, #[]⟩))) s = (.ok v, storeCell s a .moved) := by
  simp only [readOperand, evalPlace, deepFuel_succ, run_bind,
    run_evalPlace_local s f l a 99999 ht hl, run_load s a v hv, run_store_cell s a v .moved hv,
    run_pure]

theorem kindOf_of_vec {tys : Tys} {bd : Body} {l : LocalId} {e : VTy}
    (h : vecOf tys bd l = some e) : kindOf tys bd l = none := by
  cases hk : kindOf tys bd l with
  | none => rfl
  | some k => rw [vecOf_of_kind hk] at h; cases h

/-- A function local has no field shape. -/
theorem notFits_of_fn {tys : Tys} {bd : Body} {l : LocalId} (h : fnOf tys bd l = true) :
    ∀ e, ¬ LocalFits tys bd l e := fun e he => by rw [fnOf_of_fits he] at h; cases h

/-- A `Vec` local has no field shape. -/
theorem notFits_of_vec {tys : Tys} {bd : Body} {l : LocalId} {k : VTy}
    (h : vecOf tys bd l = some k) : ∀ e, ¬ LocalFits tys bd l e := fun e he => by
  rw [vecOf_of_fits he] at h; cases h

/-- The iterators over elements after a store to the cell of a local `l` that leaves the init
state, when `l` is no target with a `Vec` part of an iterator with a value. -/
theorem itrs_kill {tys : Tys} {bd : Body} {s : State} {f : Frame} {c i : Cells} {l : LocalId}
    {a : Addr} {v : Val} (hinv : FrameInv tys bd s f c i) (ha : f.cells[l]? = some (some a))
    (hasz : a < s.heap.size) (hsz : l < i.size)
    (hx : ∀ r : LocalId, i.has r = true → (itrOf tys bd r).isSome = true →
      l ∈ (targets tys bd).getD r [] → ¬ HeavyL tys bd l) :
    ItrsAt tys bd (storeCell s a v) f (i.run [.kill l]) := by
  have h : ∀ l' : LocalId, (i.run [.kill l]).has l' = true → l' ≠ l ∧ i.has l' = true :=
    fun l' hl' => by
      rw [has_kill i l l' hsz] at hl'
      by_cases e : l = l'
      · simp [e] at hl'
      · exact ⟨Ne.symm e, by simpa [e] using hl'⟩
  exact itrs_storeCell hinv ha hasz (.inr (by rw [has_kill i l l hsz]; simp))
    (fun l' hl' _ => (h l' hl').2) fun r hr hv => hx r (h r hr).2 hv

/-- The slice reference locals after a store to the cell of a local `l` that leaves the
init state (stage C2). -/
theorem srefs_kill {tys : Tys} {bd : Body} {s : State} {f : Frame} {c i : Cells} {l : LocalId}
    {a : Addr} {v : Val} (hinv : FrameInv tys bd s f c i) (ha : f.cells[l]? = some (some a))
    (hasz : a < s.heap.size) (hsz : l < i.size) :
    SRefsAt tys bd (storeCell s a v) f (i.run [.kill l]) :=
  srefs_storeCell hinv ha hasz (.inr (by rw [has_kill i l l hsz]; simp)) fun l' hl' _ => by
    rw [has_kill i l l' hsz] at hl'
    by_cases e : l = l'
    · simp [e] at hl'
    · simpa [e] using hl'

/-- A move out of a whole local with a value: the value is of the kind of the local,
the cell holds no value, the local leaves the init state, and the invariant holds. -/
theorem kill_inv {tys : Tys} {bd : Body} {s : State} {f : Frame} {c i : Cells}
    (hinv : FrameInv tys bd s f c i) (l : LocalId) (hi : i.has l = true) (a : Addr)
    (ha : f.cells[l]? = some (some a)) (hfree : freeOf (targets tys bd) i l = true)
    (hkk : (∀ e, ¬ LocalFits tys bd l e) ∨ keptL bd l = false) (hu : upvarL bd l = false) :
    FrameInv tys bd (storeCell s a .moved) f c (i.run [.kill l]) ∧
      Foot f O s (storeCell s a .moved) := by
  have hasz : a < s.heap.size := addr_lt hinv ha
  have hisz : l < i.size := by
    rcases Nat.lt_or_ge l i.size with h | h
    · exact h
    · rw [Cells.has] at hi; simp [Array.getD, Nat.not_lt.mpr h] at hi
  have hkl : (i.run [.kill l]).has l = false := by
    rw [has_kill i l l hisz]; simp
  refine ⟨?_, foot_storeCell f s l a .moved ha (hinv.notLent hu)⟩
  refine ⟨topIs_storeCell s f a .moved hinv.top, hinv.noEnv, ?_, hinv.distinct, hinv.cell, ?_,
    ?_, by simpa [storeCell] using hinv.ksz, by rw [size_run]; exact hinv.fsz,
    by rw [size_run]; exact hinv.csz, own_store_flat hinv.own (isCell_top hinv.top ha) hasz flat_moved,
    vecs_storeCell hinv ha hasz (.inr hkl) (fun l' hl' hne => by
      rw [has_kill i l l' hisz] at hl'; simpa [Ne.symm hne] using hl'),
    vrefs_storeCell hinv ha hasz (.inr hkl) (fun l' hl' hne => by
      rw [has_kill i l l' hisz] at hl'; simpa [Ne.symm hne] using hl') fun r hr _ hm _ => by
      have hrl : r ≠ l := fun e => by subst e; rw [hkl] at hr; cases hr
      rw [has_kill i l r hisz] at hr
      simp only [Ne.symm hrl, ↓reduceIte] at hr
      exact (not_target hfree hr hm).elim, ?_, ?_,
    kontsAt_storeCell hinv ha hasz (.inr (by rw [has_kill i l l hisz]; simp)) (fun l' hl' hne => by
      rw [has_kill i l l' hisz] at hl'; simpa [Ne.symm hne] using hl'),
    scpsAt_storeCell hinv ha hasz (.inr (by rw [has_kill i l l hisz]; simp)) (fun l' hl' hne => by
      rw [has_kill i l l' hisz] at hl'; simpa [Ne.symm hne] using hl'),
    tsksAt_storeCell hinv ha hasz (.inr (by rw [has_kill i l l hisz]; simp)) (fun l' hl' hne => by
      rw [has_kill i l l' hisz] at hl'; simpa [Ne.symm hne] using hl') flat_moved.notTask
      (.inr flat_moved), hinv.lent,
      flatv_storeCell hinv ha hasz fun _ _ _ => addrFree_moved _,
      itrs_kill hinv ha hasz hisz fun _ hr _ hm => (not_target hfree hr hm).elim,
      srefs_kill hinv ha hasz hisz,
    kmall_storeCell hinv.kmall hasz ha hinv.distinct fun n e => by cases e⟩
  · intro l' a' ha'
    obtain ⟨hk', v', hv', hf'⟩ := hinv.live l' a' ha'
    refine ⟨hk', ?_⟩
    rw [heap_storeCell s a a' .moved hasz]
    by_cases he : a = a'
    · subst he; exact ⟨.moved, by simp, cellVal_moved⟩
    · simp only [he, ↓reduceIte]; exact ⟨v', hv', hf'⟩
  · intro l' hl' hn' hvn hvr ho hf hkt hsct htkt hitr hsr
    rw [has_kill i l l' hisz] at hl'
    by_cases he : l = l'
    · simp [he] at hl'
    · simp only [he, ↓reduceIte] at hl'
      obtain ⟨a', v', k', ha', hv', hk', hvk'⟩ := hinv.init l' hl' hn' hvn hvr ho hf hkt hsct htkt hitr hsr
      refine ⟨a', v', k', ha', ?_, hk', hvk'⟩
      rw [heap_storeCell s a a' .moved hasz]
      have : a ≠ a' := fun hh => he (hinv.distinct l l' a ha (hh ▸ ha'))
      simp only [this, ↓reduceIte]; exact hv'
  · intro r hr hrk
    rw [has_kill i l r hisz] at hr
    by_cases he : l = r
    · simp [he] at hr
    · simp only [he, ↓reduceIte] at hr
      obtain ⟨b, w, hb, hw, hra⟩ := hinv.refs r hr hrk
      have hab : a ≠ b := fun hh => he (hinv.distinct l r a ha (hh ▸ hb))
      refine ⟨b, w, hb, by rw [heap_storeCell s a b .moved hasz]; simp [hab, hw],
        refAt_heap hra (.of_eq rfl) ?_ ?_ ?_⟩
      · intro b' _ _ hb' _
        have : a ≠ b' := fun hh => hb' l (hh ▸ ha)
        refine keeps_of_eq ?_; rw [heap_storeCell s a b' .moved hasz]; simp [this]
      · intro x hx a' k' w' hxa _ hw' hwk
        have hxl : l ≠ x := fun e => not_target hfree hr (e ▸ hx)
        have : a ≠ a' := fun hh => hxl (hinv.distinct l x a ha (hh ▸ hxa))
        rw [heap_storeCell s a a' .moved hasz]; simp only [this, ↓reduceIte]; exact ⟨w', hw', hwk⟩
      · intro _ b' hl _
        exact bufKeep_storeCell hinv.own (isCell_top hinv.top ha) (hl.isCell hinv.top)
          (hl.ne ha (fun x y h1 h2 => hinv.distinct x l y h1 h2) fun hh _ =>
            not_target hfree hr hh)
  · intro l' kO hl' ho
    rw [has_kill i l l' hisz] at hl'
    by_cases he : l = l'
    · simp [he] at hl'
    · simp only [he, ↓reduceIte] at hl'
      obtain ⟨a', v', ha', hv', hvk'⟩ := hinv.owns l' kO hl' ho
      refine ⟨a', v', ha', ?_, hvk'⟩
      rw [heap_storeCell s a a' .moved hasz]
      have : a ≠ a' := fun hh => he (hinv.distinct l l' a ha (hh ▸ ha'))
      simp only [this, ↓reduceIte]; exact hv'
  · intro l' hl' ho
    rw [has_kill i l l' hisz] at hl'
    by_cases he : l = l'
    · simp [he] at hl'
    · simp only [he, ↓reduceIte] at hl'
      obtain ⟨a', v', ha', hv', hvk', hko⟩ := hinv.fns l' hl' ho
      refine ⟨a', v', ha', ?_, hvk', hko.mono (fun _ x _ _ hc hkx hx hxb => ⟨hxb, ?_⟩)
        fun _ _ _ hC => hC.storeCell hinv ha hasz
          (fun x hx hne => by rw [has_kill i l x hisz] at hx; simpa [Ne.symm hne] using hx)
          (fun _ hx => by rw [has_kill i l l hisz] at hx; simp at hx)⟩
      · rw [heap_storeCell s a a' .moved hasz]
        have : a ≠ a' := fun hh => he (hinv.distinct l l' a ha (hh ▸ ha'))
        simp only [this, ↓reduceIte]; exact hv'
      · have hxl : x ≠ l := by
          intro e; subst e
          rcases hkk with h | h
          · obtain ⟨e, he⟩ := hkx; exact h e he
          · simp [keptL_of_capL hc] at h
        rw [has_kill i l x hisz]; simp [Ne.symm hxl, hx]

/-- A move out of a whole local with a value: the value is of the kind of the local,
the cell holds no value, the local leaves the init state, and the invariant holds. -/
theorem move_inv {tys : Tys} {bd : Body} {s : State} {f : Frame} {c i : Cells}
    (hinv : FrameInv tys bd s f c i) (l : LocalId) (hi : i.has l = true)
    (hn : refKindOf tys bd l = none) (hvn : vecOf tys bd l = none)
    (hvr : vrefOf tys bd l = none) (ho : ownOf tys bd l = none) (hf : fnOf tys bd l = false)
    (hkt : kontOf tys bd l = false) (hsct : scpOf tys bd l = false) (htkt : tskOf tys bd l = false)
    (hitr : itrOf tys bd l = none) (hsr : srefOf tys bd l = none)
    (hfree : freeOf (targets tys bd) i l = true) (hkl : keptL bd l = false)
    (hu : upvarL bd l = false) :
    ∃ (a : Addr) (v : Val) (k : VTy), f.cells[l]? = some (some a) ∧
      s.heap[a]? = some (some v) ∧ kindOf tys bd l = some k ∧ ValOk k v ∧
      FrameInv tys bd (storeCell s a .moved) f c (i.run [.kill l]) ∧
      Foot f O s (storeCell s a .moved) := by
  obtain ⟨a, v, k, ha, hv, hk, hvk⟩ := hinv.init l hi hn hvn hvr ho hf hkt hsct htkt hitr hsr
  exact ⟨a, v, k, ha, hv, hk, hvk, kill_inv hinv l hi a ha hfree (.inr hkl) hu⟩

/-- A move out of a whole `Vec` local with a value: the value is `.vec b`, the cell
holds no value, the local leaves the init state, and the invariant holds. -/
theorem move_vec_inv {tys : Tys} {bd : Body} {s : State} {f : Frame} {c i : Cells}
    (hinv : FrameInv tys bd s f c i) (l : LocalId) (hi : i.has l = true)
    (hv : (vecOf tys bd l).isSome = true) (hfree : freeOf (targets tys bd) i l = true)
    (hu : upvarL bd l = false) :
    ∃ (a b : Addr), f.cells[l]? = some (some a) ∧
      s.heap[a]? = some (some (.vec b (vecOf tys bd l))) ∧
      FrameInv tys bd (storeCell s a .moved) f c (i.run [.kill l]) ∧
      Foot f O s (storeCell s a .moved) := by
  obtain ⟨a, b, ha, hb⟩ := hinv.vecs l hi hv
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp hv
  exact ⟨a, b, ha, hb, kill_inv hinv l hi a ha hfree (.inl (notFits_of_vec he)) hu⟩

/-- An owning local has no field shape (M8). -/
theorem notFits_of_own {tys : Tys} {bd : Body} {l : LocalId} {k : VTy}
    (h : ownOf tys bd l = some k) : ∀ e, ¬ LocalFits tys bd l e := by
  intro e he
  cases e with
  | val k' => simp only [LocalFits] at he; rw [kindOf_of_own h] at he; cases he
  | ref k' => simp only [LocalFits] at he; rw [refKindOf_of_own h] at he; cases he
  | vref k' => simp only [LocalFits] at he; rw [vrefOf_of_own h] at he; cases he
  | vec _ => exact he
  | sref _ => exact he

/-- A move out of a whole linear local with a value (M8): the value has the shape of
the local, the cell holds no value, the local leaves the init state, and the invariant
holds. -/
theorem move_lin_inv {tys : Tys} {bd : Body} {s : State} {f : Frame} {c i : Cells}
    (hinv : FrameInv tys bd s f c i) (l : LocalId) (hi : i.has l = true) {k : VTy}
    (hk : linOf tys bd l = some k) (hfree : freeOf (targets tys bd) i l = true)
    (hu : upvarL bd l = false) :
    ∃ (a : Addr) (v : Val), f.cells[l]? = some (some a) ∧ s.heap[a]? = some (some v) ∧
      ValOk k v ∧ LinLive s v ∧ FrameInv tys bd (storeCell s a .moved) f c (i.run [.kill l]) ∧
      Foot f O s (storeCell s a .moved) := by
  obtain ⟨a, v, ha, hv, hvk, hlv⟩ := hinv.owns l k hi (linOf_own hk).1
  exact ⟨a, v, ha, hv, hvk, hlv,
    kill_inv hinv l hi a ha hfree (.inl (notFits_of_own (linOf_own hk).1)) hu⟩

/-- A move out of a whole reference local with a value: the value is a good
reference, the cell holds no value, the local leaves the init state, and the
invariant holds. -/
theorem move_ref_inv {tys : Tys} {bd : Body} {s : State} {f : Frame} {c i : Cells}
    (hinv : FrameInv tys bd s f c i) (r : LocalId) (hi : i.has r = true)
    (hr : (refKindOf tys bd r).isSome = true) (hkl : keptL bd r = false)
    (hu : upvarL bd r = false) :
    ∃ (a : Addr) (v : Val), f.cells[r]? = some (some a) ∧ s.heap[a]? = some (some v) ∧
      RefAt tys bd s f r v ∧
      FrameInv tys bd (storeCell s a .moved) f c (i.run [.kill r]) ∧
      Foot f O s (storeCell s a .moved) := by
  obtain ⟨a, v, ha, hv, hra⟩ := hinv.refs r hi hr
  have hasz : a < s.heap.size := lt_of_getElem? hv
  have hisz : r < i.size := by
    rcases Nat.lt_or_ge r i.size with h | h
    · exact h
    · rw [Cells.has] at hi; simp [Array.getD, Nat.not_lt.mpr h] at hi
  have hkr : kindOf tys bd r = none := by
    obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hr
    exact kindOf_of_ref hk
  have hrk : vecOf tys bd r = none := by
    obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hr
    exact vecOf_of_ref hk
  refine ⟨a, v, ha, hv, hra, ?_, foot_storeCell f s r a .moved ha⟩
  refine ⟨topIs_storeCell s f a .moved hinv.top, hinv.noEnv, ?_, hinv.distinct, hinv.cell, ?_,
    ?_, by simpa [storeCell] using hinv.ksz, by rw [size_run]; exact hinv.fsz,
    by rw [size_run]; exact hinv.csz, own_store_flat hinv.own (isCell_top hinv.top ha) hasz flat_moved,
    vecs_storeCell hinv ha hasz (.inl hrk) (fun l' hl' hne => by
      rw [has_kill i r l' hisz] at hl'; simpa [Ne.symm hne] using hl'),
    vrefs_storeCell hinv ha hasz (.inr (by rw [has_kill i r r hisz]; simp)) (fun l' hl' hne => by
      rw [has_kill i r l' hisz] at hl'; simpa [Ne.symm hne] using hl')
      (fun _ _ _ _ _ _ _ _ hx => by rw [has_kill i r r hisz] at hx; simp at hx), ?_, ?_,
    kontsAt_storeCell hinv ha hasz (.inr (by rw [has_kill i r r hisz]; simp)) (fun l' hl' hne => by
      rw [has_kill i r l' hisz] at hl'; simpa [Ne.symm hne] using hl'),
    scpsAt_storeCell hinv ha hasz (.inr (by rw [has_kill i r r hisz]; simp)) (fun l' hl' hne => by
      rw [has_kill i r l' hisz] at hl'; simpa [Ne.symm hne] using hl'),
    tsksAt_storeCell hinv ha hasz (.inr (by rw [has_kill i r r hisz]; simp)) (fun l' hl' hne => by
      rw [has_kill i r l' hisz] at hl'; simpa [Ne.symm hne] using hl') flat_moved.notTask
      (.inr flat_moved), hinv.lent,
      flatv_storeCell hinv ha hasz fun _ _ _ => addrFree_moved _,
      itrs_kill hinv ha hasz hisz fun _ _ _ _ => not_heavyL hrk (by
        obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hr; exact ownOf_of_ref hk),
      srefs_kill hinv ha hasz hisz,
    kmall_storeCell hinv.kmall hasz ha hinv.distinct fun n e => by cases e⟩
  · intro l' a' ha'
    obtain ⟨hk', v', hv', hf'⟩ := hinv.live l' a' ha'
    refine ⟨hk', ?_⟩
    rw [heap_storeCell s a a' .moved hasz]
    by_cases he : a = a'
    · subst he; exact ⟨.moved, by simp, cellVal_moved⟩
    · simp only [he, ↓reduceIte]; exact ⟨v', hv', hf'⟩
  · intro l' hl' hn' hvn hvr ho hf hkt hsct htkt hitr hsr
    rw [has_kill i r l' hisz] at hl'
    by_cases he : r = l'
    · simp [he] at hl'
    · simp only [he, ↓reduceIte] at hl'
      obtain ⟨a', v', k', ha', hv', hk', hvk'⟩ := hinv.init l' hl' hn' hvn hvr ho hf hkt hsct htkt hitr hsr
      refine ⟨a', v', k', ha', ?_, hk', hvk'⟩
      rw [heap_storeCell s a a' .moved hasz]
      have : a ≠ a' := fun hh => he (hinv.distinct r l' a ha (hh ▸ ha'))
      simp only [this, ↓reduceIte]; exact hv'
  · intro r' hr' hrk
    rw [has_kill i r r' hisz] at hr'
    by_cases he : r = r'
    · simp [he] at hr'
    · simp only [he, ↓reduceIte] at hr'
      obtain ⟨b, w, hb, hw, hra'⟩ := hinv.refs r' hr' hrk
      have hab : a ≠ b := fun hh => he (hinv.distinct r r' a ha (hh ▸ hb))
      refine ⟨b, w, hb, by rw [heap_storeCell s a b .moved hasz]; simp [hab, hw],
        refAt_heap hra' (.of_eq rfl) ?_ ?_ ?_⟩
      · intro b' _ _ hb' _
        have : a ≠ b' := fun hh => hb' r (hh ▸ ha)
        refine keeps_of_eq ?_; rw [heap_storeCell s a b' .moved hasz]; simp [this]
      · intro x _ a' k' w' hxa hxk hw' hwk
        have hxr : r ≠ x := fun e => by rw [e] at hkr; rw [hkr] at hxk; cases hxk
        have : a ≠ a' := fun hh => hxr (hinv.distinct r x a ha (hh ▸ hxa))
        rw [heap_storeCell s a a' .moved hasz]; simp only [this, ↓reduceIte]; exact ⟨w', hw', hwk⟩
      · intro _ b' hl _
        obtain ⟨k0, hk0⟩ := Option.isSome_iff_exists.mp hr
        exact bufKeep_storeCell hinv.own (isCell_top hinv.top ha) (hl.isCell hinv.top)
          (hl.ne ha (fun x y h1 h2 => hinv.distinct x r y h1 h2) fun _ hh => by
            rw [vecOf_of_ref hk0, ownOf_of_ref hk0] at hh; simp at hh)
  · intro l' kO hl' ho
    rw [has_kill i r l' hisz] at hl'
    by_cases he : r = l'
    · simp [he] at hl'
    · simp only [he, ↓reduceIte] at hl'
      obtain ⟨a', v', ha', hv', hvk'⟩ := hinv.owns l' kO hl' ho
      refine ⟨a', v', ha', ?_, hvk'⟩
      rw [heap_storeCell s a a' .moved hasz]
      have : a ≠ a' := fun hh => he (hinv.distinct r l' a ha (hh ▸ ha'))
      simp only [this, ↓reduceIte]; exact hv'
  · intro l' hl' ho
    rw [has_kill i r l' hisz] at hl'
    by_cases he : r = l'
    · simp [he] at hl'
    · simp only [he, ↓reduceIte] at hl'
      obtain ⟨a', v', ha', hv', hvk', hko⟩ := hinv.fns l' hl' ho
      refine ⟨a', v', ha', ?_, hvk', hko.mono (fun _ x _ _ hc hkx hx hxb => ⟨hxb, ?_⟩)
        fun _ _ _ hC => hC.storeCell hinv ha hasz
          (fun x hx hne => by rw [has_kill i r x hisz] at hx; simpa [Ne.symm hne] using hx)
          (fun _ hx => by rw [has_kill i r r hisz] at hx; simp at hx)⟩
      · rw [heap_storeCell s a a' .moved hasz]
        have : a ≠ a' := fun hh => he (hinv.distinct r l' a ha (hh ▸ ha'))
        simp only [this, ↓reduceIte]; exact hv'
      · have hxr : x ≠ r := by
          rintro rfl
          rw [keptL_of_capL hc] at hkl; cases hkl
        rw [has_kill i r x hisz]; simp [Ne.symm hxr, hx]

/-- A store of a value of the kind of local `l` to its cell keeps the frame
invariant, and `l` has a value after it. -/
theorem store_inv {tys : Tys} {bd : Body} {s : State} {f : Frame} {c i : Cells}
    (h : FrameInv tys bd s f c i) (l : LocalId) (a : Addr) (ha : f.cells[l]? = some (some a))
    (k : VTy) (hk : kindOf tys bd l = some k) (r : Val) (hr : ValOk k r) (hsz : l < i.size) :
    FrameInv tys bd (storeCell s a r) f c (i.run (setOps l)) := by
  have hasz : a < s.heap.size := addr_lt h ha
  refine ⟨topIs_storeCell s f a r h.top, h.noEnv, ?_, h.distinct, h.cell, ?_,
    refs_store h ha hk hr hasz hsz, by simpa [storeCell] using h.ksz,
    by rw [size_run]; exact h.fsz, by rw [size_run]; exact h.csz,
    own_store_flat h.own (isCell_top h.top ha) hasz (flat_of_valOk hr (kindOf_depth hk))
      (linOk_none (linIdOf_flat (kindOf_depth hk) hr)),
    vecs_storeCell h ha hasz (.inl (vecOf_of_kind hk)) (fun l' hl' hne => by
      rw [has_setOps i l l' hsz] at hl'; simpa [Ne.symm hne] using hl'),
    vrefs_storeCell h ha hasz (.inl (vrefOf_of_kind hk)) (fun l' hl' hne => by
      rw [has_setOps i l l' hsz] at hl'; simpa [Ne.symm hne] using hl')
      (fun _ _ _ _ _ _ hp => absurd hp (vecPath_none (vecOf_of_kind hk) (ownOf_of_kind hk))), ?_, ?_,
    kontsAt_storeCell h ha hasz (.inl (kontOf_of_kind hk)) (fun l' hl' hne => by
      rw [has_setOps i l l' hsz] at hl'; simpa [Ne.symm hne] using hl'),
    scpsAt_storeCell h ha hasz (.inl (scpOf_of_kind hk)) (fun l' hl' hne => by
      rw [has_setOps i l l' hsz] at hl'; simpa [Ne.symm hne] using hl'),
    tsksAt_storeCell h ha hasz (.inl (tskOf_of_kind hk)) (fun l' hl' hne => by
      rw [has_setOps i l l' hsz] at hl'; simpa [Ne.symm hne] using hl')
      (flat_of_valOk hr (kindOf_depth hk)).notTask (.inl (tskOf_of_kind hk)), h.lent,
    flatv_storeCell h ha hasz fun k' hk' hf' => by
      rw [hk] at hk'; cases hk'; exact addrFree_of_flat hf' hr,
    itrs_set h ha hasz hsz (itrOf_of_kind hk)
      fun _ _ _ _ => not_heavyL (vecOf_of_kind hk) (ownOf_of_kind hk),
    srefs_set h ha hasz hsz (srefOf_of_kind hk),
    kmall_storeCell h.kmall hasz ha h.distinct fun n e => absurd e (noKont_of_valOk hr (kindOf_depth hk) n)⟩
  · intro l' a' ha'
    obtain ⟨hk', v', hv', hf'⟩ := h.live l' a' ha'
    refine ⟨hk', ?_⟩
    rw [heap_storeCell s a a' r hasz]
    by_cases he : a = a'
    · subst he; obtain rfl := h.distinct l l' a ha ha'; exact ⟨r, by simp, cellVal_valOk hk hr⟩
    · simp only [he, ↓reduceIte]; exact ⟨v', hv', hf'⟩
  · intro l' hl' hn hvn hvr ho hf hkt hsct htkt hitr hsr
    rw [has_setOps i l l' hsz] at hl'
    by_cases he : l = l'
    · subst he
      refine ⟨a, r, k, ha, ?_, hk, hr⟩
      simp [heap_storeCell s a a r hasz]
    · simp only [he, ↓reduceIte] at hl'
      obtain ⟨a', v', k', ha', hv', hk', hvk⟩ := h.init l' hl' hn hvn hvr ho hf hkt hsct htkt hitr hsr
      refine ⟨a', v', k', ha', ?_, hk', hvk⟩
      rw [heap_storeCell s a a' r hasz]
      have : a ≠ a' := fun hh => he (h.distinct l l' a ha (hh ▸ ha'))
      simp only [this, ↓reduceIte]; exact hv'
  · intro l' kO hl' ho
    rw [has_setOps i l l' hsz] at hl'
    by_cases he : l = l'
    · subst he; rw [ownOf_of_kind hk] at ho; cases ho
    · simp only [he, ↓reduceIte] at hl'
      obtain ⟨a', v', ha', hv', hvk⟩ := h.owns l' kO hl' ho
      refine ⟨a', v', ha', ?_, hvk⟩
      rw [heap_storeCell s a a' r hasz]
      have : a ≠ a' := fun hh => he (h.distinct l l' a ha (hh ▸ ha'))
      simp only [this, ↓reduceIte]; exact hv'
  · intro l' hl' ho
    rw [has_setOps i l l' hsz] at hl'
    by_cases he : l = l'
    · subst he; rw [fnOf_of_kind hk] at ho; cases ho
    · simp only [he, ↓reduceIte] at hl'
      obtain ⟨a', v', ha', hv', hvk, hko⟩ := h.fns l' hl' ho
      refine ⟨a', v', ha', ?_, hvk, hko.mono (fun _ x _ _ _ _ hx hxb =>
        ⟨hxb, has_setOps_mono hsz hx⟩) fun _ _ _ hC => hC.storeCell h ha hasz
          (fun x hx hne => by rw [has_setOps i l x hsz] at hx; simpa [Ne.symm hne] using hx)
          (fun hv => by rw [vecOf_of_kind hk] at hv; cases hv)⟩
      rw [heap_storeCell s a a' r hasz]
      have : a ≠ a' := fun hh => he (h.distinct l l' a ha (hh ▸ ha'))
      simp only [this, ↓reduceIte]; exact hv'

/-- An assignment to a whole local: the rvalue gives a value of the kind of the local
and a state with the invariant (its moves leave the init state `i1`); the store keeps
the invariant, and the footprint is the frame. -/
theorem assign_gen (env : Env) (tys : Tys) (bd : Body) (s : State) (f : Frame) (c i1 : Cells)
    (l : LocalId) (rv : Rvalue) (k : VTy) (hcl : c.has l = true)
    (hk : kindOf tys bd l = some k) (hsz : l < i1.size) (hu : upvarL bd l = false)
    (hrv : Safe (evalRvalue env rv) s fun v s' =>
      ValOk k v ∧ FrameInv tys bd s' f c i1 ∧ Foot f O s s') :
    Safe (execStmt env bd (.Assign ⟨l, #[]⟩ rv)) s fun _ s'' =>
      FrameInv tys bd s'' f c (i1.run (setOps l)) ∧ Foot f O s s'' := by
  have e : StateT.run (ExceptT.run (execStmt env bd (.Assign ⟨l, #[]⟩ rv))) s =
      StateT.run (ExceptT.run (evalRvalue env rv >>= fun v =>
        evalPlace ⟨l, #[]⟩ >>= fun p => load p >>= fun old => dropVal old >>= fun _ =>
          store p v)) s := rfl
  refine (safe_congr _ _ s _ e).mpr ?_
  refine safe_bind _ _ s _ _ hrv ?_
  rintro v s' ⟨hv, hinv, hfoot⟩
  obtain ⟨a, ha⟩ := hinv.cell l hcl
  obtain ⟨-, old, ho, hflat⟩ := hinv.live l a ha
  unfold Safe
  simp only [run_bind, evalPlace, deepFuel_succ,
    run_evalPlace_local s' f l a 99999 hinv.top (plain_of_inv hinv ha),
    run_load s' a old ho, run_dropVal_flat old s' (hflat.flat (vecOf_of_kind hk) (ownOf_of_kind hk) (fnOf_of_kind hk) (tskOf_of_kind hk)), run_store_cell s' a old v ho]
  exact ⟨store_inv hinv l a ha k hk v hv hsz, foot_trans hfoot (foot_storeCell f s' l a v ha)⟩

/-- The buffers of the cells keep their values: the default proof. -/
syntax "bufs_same" : tactic
macro_rules
  | `(tactic| bufs_same) => `(tactic| exact fun _ _ _ _ _ => rfl)

/-- The continuations do not get fewer (M9): the default proof for `KontsAt`. -/
syntax "conts_le" : tactic
macro_rules
  | `(tactic| conts_le) => `(tactic| exact Nat.le_refl _)
macro_rules
  | `(tactic| conts_le) =>
    `(tactic| exact Nat.le_of_eq (ContsSame.size (by conts_same)).symm)

/-- `inv_keepT` with the weak buffer facts (stage C2): the buffers of the cells of the
stack, and `OthersHoldB` for the cells of `ForkHeld`. -/
theorem inv_keepTG {tys : Tys} {bd : Body} {s s' : State} {f : Frame} {c i : Cells}
    (h : FrameInv tys bd s f c i) (ht : TopIs s' f)
    (hh : ∀ (l : LocalId) (a : Addr), f.cells[l]? = some (some a) →
      Keeps s s' a ∧ s'.kept.getD a false = s.kept.getD a false)
    (hks : s'.kept.size ≤ s'.heap.size) (htl : TailSub s s')
    (hout : ∀ w ∈ s.frames.tail, ∀ (l : LocalId) (b : Addr), w.cellOf l = some b →
      Keeps s s' b) (hown : OwnInv s')
    (hkc : ∀ a : Addr, s.capture.getD a false = true →
      Keeps s s' a ∧ s'.capture.getD a false = true)
    (hlk : ∀ (l : LocalId) (a : Addr), f.cells[l]? = some (some a) → LinKeepAt s s' a := by
      lin_keep)
    (hct : s.conts.size ≤ s'.conts.size := by conts_le)
    (hsc : ScopesKeep s s' := by scopes_le)
    (hbs : ERefInL tys bd i →
      ∀ (a y : Addr), ((∃ x : LocalId, f.cells[x]? = some (some a)) ∨
        ∃ w ∈ s.frames.tail, ∃ l : LocalId, w.cellOf l = some a) →
        y ∈ bufsAt s.heap a → s'.heap[y]? = s.heap[y]?)
    (hot : ERefIn tys bd i →
      OthersHoldB s s') (hkm : KMineUp s s' := by kmine) :
    FrameInv tys bd s' f c i := by
  refine ⟨ht, h.noEnv, ?_, h.distinct, h.cell, ?_, ?_, hks, h.fsz, h.csz, hown, fun l hl hv0 => ?_,
    vrefs_keep h rfl (fun _ hr => hr) (fun l a ha => (hh l a ha).1) htl hout, ?_, ?_,
    h.konts.keep (fun _ hl _ => hl) (fun _ _ _ => rfl) (fun l a _ _ ha => (hh l a ha).1) hct,
    h.scps.keep (fun _ hl _ => hl) (fun _ _ _ => rfl) (fun l a _ _ ha => (hh l a ha).1) hsc,
    h.tsks.keep (fun _ hl _ => hl) (fun _ _ => rfl) (fun l a _ ha => (hh l a ha).1)
      (fun _ _ hc => hc) hsc, lent_mono h.lent htl rfl (fun _ _ => rfl),
    flatv_keep h fun l a ha => (hh l a ha).1,
    itrs_keep h rfl (fun _ hr => hr) (fun l a ha => (hh l a ha).1) htl hout,
    srefs_keep h rfl (fun _ hr => hr) (fun l a ha => (hh l a ha).1) hkc
      (fun he b hb _ hlt => ((hot he b hb).2 hlt).2) fun he b hb => (hot he b hb).1,
    kmall_keep h.kmall h.kmall_lt (fun l a ha => ha) (fun l a ha => (hh l a ha).1) hkm⟩
  · intro l a ha
    obtain ⟨hk, v, hv, hf⟩ := h.live l a ha
    exact ⟨by rw [(hh l a ha).2]; exact hk, keeps_cellVal (hh l a ha).1 hv hf⟩
  · intro l hl hn hvn hvr ho hf hkt hsct htkt hitr hsr
    obtain ⟨a, v, k, ha, hv, hk, hvk⟩ := h.init l hl hn hvn hvr ho hf hkt hsct htkt hitr hsr
    obtain ⟨v', hv', hvk'⟩ := keeps_valOk (hh l a ha).1 hv hvk
    exact ⟨a, v', k, ha, hv', hk, hvk'⟩
  · intro l hl hr
    obtain ⟨a, v, ha, hv, hra⟩ := h.refs l hl hr
    have hvr : ∃ b ps, v = .ref ⟨b, ps⟩ := by
      rcases hra with ⟨_, b, ps, _, _, _, hvb, _⟩ | ⟨_, _, buf, j, _, _, _, _, hvb, _⟩
      · exact ⟨b, ps, hvb⟩
      · exact ⟨buf, [j], hvb⟩
    obtain ⟨b0, ps0, hb0⟩ := hvr
    refine ⟨a, v, ha, by rw [keeps_ref (hh l a ha).1 (hb0 ▸ hv)]; exact hv,
      refAt_frame hra htl (fun _ _ => rfl) (fun x b hb => Or.inl hb) ?_ ?_ ?_
        (fun hre b hb => ((hot ⟨l, hl, .inl ⟨hr, hre⟩⟩) b hb).1)⟩
    · intro b _ _ _ ⟨w, hw, l', hl'⟩
      exact hout w hw l' b hl'
    · intro x _ b _ hxb _
      exact (hh x b hxb).1
    · intro hre b ⟨hel, hli⟩ hblt
      cases hi : irefL tys bd l
      rotate_left
      · exact (((hot ⟨l, hl, .inl ⟨hr, hre⟩⟩) b (hli hi).2).2 hblt).2
      have hre' := hre
      have hbc := hel.isCell h.top
      rcases hel with ⟨x, -, hxb, -⟩ | ⟨-, ⟨w, hw, l', hl'⟩ | hfb⟩
      · exact keeps_bufKeep h.own hbc (hh x b hxb).1
          (fun y hy => hbs ⟨l, hl, hr, hre'.resolve_right (by rw [hi]; simp), hi⟩ b y
            (.inl ⟨x, hxb⟩) hy)
      · exact keeps_bufKeep h.own hbc (hout w hw l' b hl')
          (fun y hy => hbs ⟨l, hl, hr, hre'.resolve_right (by rw [hi]; simp), hi⟩ b y
            (.inr ⟨w, hw, l', hl'⟩) hy)
      · exact (((hot ⟨l, hl, .inl ⟨hr, hre⟩⟩) b hfb).2 hblt).2
  · obtain ⟨a, b, ha, hv⟩ := h.vecs l hl hv0
    exact ⟨a, b, ha, keeps_vec (hh l a ha).1 hv⟩
  · intro l k hl ho
    obtain ⟨a, v, ha, hv, hvk, hlv⟩ := h.owns l k hl ho
    obtain ⟨v', hv', hvk', hlv'⟩ := keeps_valLive (hh l a ha).1 (hlk l a ha) hv hvk hlv
    exact ⟨a, v', ha, hv', hvk', hlv'⟩
  · intro l hl ho
    obtain ⟨a, v, ha, hv, hvk, hko⟩ := h.fns l hl ho
    refine ⟨a, v, ha, keeps_fnVal (hh l a ha).1 hv hvk, hvk,
      hko.mono (fun _ _ _ _ _ _ hx hxa => ⟨hxa, hx⟩) fun _ _ a0 hC => hC.keep (hkc a0)
        (fun x _ _ => ⟨rfl, fun b hb hxi hold => ?_⟩) htl
          (fun _ _ hb => .inl hb) (fun b _ ⟨w, hw, y, hy⟩ _ => hout w hw y b hy)⟩
    · obtain ⟨u, hu⟩ := hold hxi
      exact ⟨u, keeps_vec (hh x b hb).1 hu⟩

/-- The frame invariant holds in a new state where each cell of the frame and of the
frames below keeps its value or its shape (`Keeps`). -/
theorem inv_keepT {tys : Tys} {bd : Body} {s s' : State} {f : Frame} {c i : Cells}
    (h : FrameInv tys bd s f c i) (ht : TopIs s' f)
    (hh : ∀ (l : LocalId) (a : Addr), f.cells[l]? = some (some a) →
      Keeps s s' a ∧ s'.kept.getD a false = s.kept.getD a false)
    (hks : s'.kept.size ≤ s'.heap.size) (htl : TailSub s s')
    (hout : ∀ w ∈ s.frames.tail, ∀ (l : LocalId) (b : Addr), w.cellOf l = some b →
      Keeps s s' b) (hown : OwnInv s')
    (hkc : ∀ a : Addr, s.capture.getD a false = true →
      Keeps s s' a ∧ s'.capture.getD a false = true)
    (hlk : ∀ (l : LocalId) (a : Addr), f.cells[l]? = some (some a) → LinKeepAt s s' a := by
      lin_keep)
    (hct : s.conts.size ≤ s'.conts.size := by conts_le)
    (hsc : ScopesKeep s s' := by scopes_le)
    (hbs : ERefIn tys bd i →
      ∀ (a y : Addr), IsCell s a → y ∈ bufsAt s.heap a → s'.heap[y]? = s.heap[y]? := by
      bufs_same)
    (hot : ERefIn tys bd i →
      OthersHold s s' := by others_same) (hkm : KMineUp s s' := by kmine) :
    FrameInv tys bd s' f c i :=
  inv_keepTG h ht hh hks htl hout hown hkc hlk hct hsc
    (fun he a y hc hy => hbs he.toIn a y (by
      rcases hc with ⟨x, hx⟩ | ⟨w, hw, l, hl⟩
      · exact isCell_top h.top hx
      · exact .inl ⟨w, List.mem_of_mem_tail hw, l, hl⟩) hy)
    (fun he => (hot he).withBufs h.own (hbs he))

/-- The frame invariant holds in a new state where each cell of the frame and of the
frames below keeps its value or its shape (`Keeps`). -/
theorem inv_keep {tys : Tys} {bd : Body} {s s' : State} {f : Frame} {c i : Cells}
    (h : FrameInv tys bd s f c i) (ht : TopIs s' f)
    (hh : ∀ (l : LocalId) (a : Addr), f.cells[l]? = some (some a) →
      Keeps s s' a ∧ s'.kept.getD a false = s.kept.getD a false)
    (hks : s'.kept.size ≤ s'.heap.size) (htl : s'.frames.tail = s.frames.tail)
    (hout : ∀ w ∈ s.frames.tail, ∀ (l : LocalId) (b : Addr), w.cellOf l = some b →
      Keeps s s' b) (hown : OwnInv s')
    (hkc : ∀ a : Addr, s.capture.getD a false = true →
      Keeps s s' a ∧ s'.capture.getD a false = true)
    (hlk : ∀ (l : LocalId) (a : Addr), f.cells[l]? = some (some a) → LinKeepAt s s' a := by
      lin_keep)
    (hct : s.conts.size ≤ s'.conts.size := by conts_le)
    (hsc : ScopesKeep s s' := by scopes_le)
    (hbs : ERefIn tys bd i →
      ∀ (a y : Addr), IsCell s a → y ∈ bufsAt s.heap a → s'.heap[y]? = s.heap[y]? := by
      bufs_same)
    (hot : ERefIn tys bd i →
      OthersHold s s' := by others_same) (hkm : KMineUp s s' := by kmine) :
    FrameInv tys bd s' f c i :=
  inv_keepT h ht hh hks (.of_eq htl) hout hown hkc hlk hct hsc hbs hot


/-- `inv_keep` where only an element reference that is no item reference asks for the
buffers of the cells (stage C2): an item reference or a slice reference asks for
`OthersHoldB`. -/
theorem inv_keepB {tys : Tys} {bd : Body} {s s' : State} {f : Frame} {c i : Cells}
    (h : FrameInv tys bd s f c i) (ht : TopIs s' f)
    (hh : ∀ (l : LocalId) (a : Addr), f.cells[l]? = some (some a) →
      Keeps s s' a ∧ s'.kept.getD a false = s.kept.getD a false)
    (hks : s'.kept.size ≤ s'.heap.size) (htl : s'.frames.tail = s.frames.tail)
    (hout : ∀ w ∈ s.frames.tail, ∀ (l : LocalId) (b : Addr), w.cellOf l = some b →
      Keeps s s' b) (hown : OwnInv s')
    (hkc : ∀ a : Addr, s.capture.getD a false = true →
      Keeps s s' a ∧ s'.capture.getD a false = true)
    (hlk : ∀ (l : LocalId) (a : Addr), f.cells[l]? = some (some a) → LinKeepAt s s' a := by
      lin_keep)
    (hct : s.conts.size ≤ s'.conts.size := by conts_le)
    (hsc : ScopesKeep s s' := by scopes_le)
    (hbs : ERefInL tys bd i →
      ∀ (a y : Addr), IsCell s a → y ∈ bufsAt s.heap a → s'.heap[y]? = s.heap[y]?)
    (hot : ERefIn tys bd i → OthersHoldB s s') (hkm : KMineUp s s' := by kmine) :
    FrameInv tys bd s' f c i :=
  inv_keepTG h ht hh hks (.of_eq htl) hout hown hkc hlk hct hsc
    (fun he a y hc hy => hbs he a y (by
      rcases hc with ⟨x, hx⟩ | ⟨w, hw, l, hl⟩
      · exact isCell_top h.top hx
      · exact .inl ⟨w, List.mem_of_mem_tail hw, l, hl⟩) hy) hot
/-- The list of dropped task handles is not read by the frame invariant (M10 part 3). -/
theorem withTop_dropped (s : State) (g : Frame) (x : List Nat) :
    withTop { s with droppedTasks := x } g = { withTop s g with droppedTasks := x } := by
  unfold withTop
  cases h : s.frames with
  | nil => simp [h]
  | cons w ws => cases w <;> simp [h]

theorem own_dropped {s : State} (h : OwnInv s) (x : List Nat) :
    OwnInv { s with droppedTasks := x } :=
  own_eq h rfl rfl rfl rfl (linsUp_of_eq rfl) (contsSame_of_eq rfl rfl)

theorem FrameInv.dropped {tys : Tys} {bd : Body} {s : State} {f : Frame} {c i : Cells}
    (h : FrameInv tys bd s f c i) (x : List Nat) :
    FrameInv tys bd { s with droppedTasks := x } f c i :=
  inv_keep h h.top (fun _ _ _ => ⟨keeps_of_eq rfl, rfl⟩) h.ksz rfl (fun _ _ _ _ _ => keeps_of_eq rfl)
    (own_dropped h.own x) (fun _ hc => ⟨keeps_of_eq rfl, hc⟩) (fun _ _ _ => linKeepAt_of_eq rfl)
    (Nat.le_refl _) (ScopesKeep.refl _)

/-- `Dead l` of a local with a cell keeps the frame invariant: the cell is freed (or
kept, for a kept capture) and the local has no cell and no value after it. -/
theorem dead_inv (env : Env) (tys : Tys) (bd : Body) (s : State) (f : Frame) (c i : Cells)
    (l : LocalId) (hinv : FrameInv tys bd s f c i) (hcl : c.has l = true)
    (hfor : bd.foreign l = false) (hc : l < c.size) (hi : l < i.size)
    (hfree : freeOfR (targets tys bd) (fun r => (vrefOf tys bd r).isSome) i l = true)
    (hcf : capFree tys bd i l = true) :
    Safe (execStmt env bd (.Dead l)) s fun _ s' =>
      ∃ cs, FrameInv tys bd s' { f with cells := cs } (c.run [.kill l]) (i.run [.kill l]) := by
  obtain ⟨a, ha⟩ := hinv.cell l hcl
  obtain ⟨-, v, hv, hf⟩ := hinv.live l a ha
  unfold Safe
  cases hk : s.kept.getD a false with
  | false =>
    by_cases htv : ∃ t, v = .task t
    · obtain ⟨t, rfl⟩ := htv
      rw [run_dead_task env bd s f l a t hinv.top (plain_of_inv hinv ha) hfor hk hv,
        taskDropState, withTop_dropped]
      refine ⟨f.cells.set! l none, ?_⟩
      have h0 := dead_inv_at tys bd s f c i l hinv hc hi hfree hcf a ha _
        (topIs_dropState s.heap s f a hinv.top) (fun b hb hbb => heap_dropState _ _ _ _ hb hbb)
        (kept_dropState _ _ _) (size_dropState _ _ _) (by rw [dropState_eq]) (capture_dropState _ _ _)
        (own_deadDrop hinv.own hinv.top ha) (lins_dropState _ _ _) (by rw [dropState_eq])
        (ScopesKeep.of_eq (by rw [dropState_eq]) (by rw [dropState_eq]) (.of_eq (by rw [dropState_eq])))
        (upvarL_of_foreign hfor) (hDcur := by rw [dropState_eq])
      exact h0.dropped _
    rw [run_dead_drop env bd s f l a v hinv.top (plain_of_inv hinv ha) hfor hk hv hinv.own
      (fun t e => htv ⟨t, e⟩)]
    exact ⟨_, dead_inv_at tys bd s f c i l hinv hc hi hfree hcf a ha _
      (topIs_dropState s.heap s f a hinv.top) (fun b hb hbb => heap_dropState _ _ _ _ hb hbb)
      (kept_dropState _ _ _) (size_dropState _ _ _) (by rw [dropState_eq]) (capture_dropState _ _ _)
      (own_deadDrop hinv.own hinv.top ha) (lins_dropState _ _ _) (by rw [dropState_eq])
      (ScopesKeep.of_eq (by rw [dropState_eq]) (by rw [dropState_eq]) (.of_eq (by rw [dropState_eq])))
      (upvarL_of_foreign hfor) (hDcur := by rw [dropState_eq])⟩
  | true =>
    rw [run_dead_kept env bd s f l a hinv.top (plain_of_inv hinv ha) hfor hk]
    exact ⟨_, dead_inv_at tys bd s f c i l hinv hc hi hfree hcf a ha s hinv.top (fun _ _ _ => rfl)
      rfl rfl rfl rfl (own_deadKept hinv.own hinv.top) rfl rfl (ScopesKeep.refl _) (upvarL_of_foreign hfor)⟩

end Weft.Safety
