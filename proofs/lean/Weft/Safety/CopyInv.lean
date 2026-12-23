import Weft.Safety.Copy

/-!
# The invariant of a copied frame (stage MM, MM-e3)

A `resume` of a `multi` continuation copies the frames of its template
(`copyFrames`). Each cell of a copied code frame is the copy of a cell of the template
frame, or the same cell. This file shows that the frame invariant of a frame of a flat
body (`FlatBody`) goes to its copy.
-/

namespace Weft.Safety
open Weft.Sem Weft.IR

/-- Each local of body `bd` has a flat shape that a copy keeps: it is not a reference, a
`Vec`, a receiver, an owning local, a function, a continuation, a scope or a task
(stage MM). -/
def FlatBody (tys : Tys) (bd : Body) : Prop :=
  ∀ l : LocalId, refKindOf tys bd l = none ∧ vecOf tys bd l = none ∧ vrefOf tys bd l = none ∧
    ownOf tys bd l = none ∧ fnOf tys bd l = false ∧ kontOf tys bd l = false ∧
    scpOf tys bd l = false ∧ tskOf tys bd l = false

/-- The parts of the frame invariant that a frame of a template keeps (stage MM,
MM-e4b): the facts of its own cells. The other parts read the stack or the global
facts of the state, and a copy of the template gets them again. -/
structure FrameF (tys : Tys) (bd : Body) (s : State) (f : Frame) (c i : Cells) : Prop where
  noEnv : EnvOk bd f
  live : ∀ (l : LocalId) (a : Addr), f.cells[l]? = some (some a) →
    (s.kept.getD a false = false ∨ keptL bd l = true ∨ plainL tys bd l = true) ∧
      ∃ v, s.heap[a]? = some (some v) ∧ CellVal tys bd l v
  distinct : ∀ (l₁ l₂ : LocalId) (a : Addr), f.cells[l₁]? = some (some a) →
    f.cells[l₂]? = some (some a) → l₁ = l₂
  cell : ∀ l : LocalId, c.has l = true → ∃ a : Addr, f.cells[l]? = some (some a)
  init : ∀ l : LocalId, i.has l = true → refKindOf tys bd l = none → vecOf tys bd l = none →
    vrefOf tys bd l = none → ownOf tys bd l = none → fnOf tys bd l = false →
    kontOf tys bd l = false → scpOf tys bd l = false → tskOf tys bd l = false →
    ∃ (a : Addr) (v : Val) (k : VTy), f.cells[l]? = some (some a) ∧
    s.heap[a]? = some (some v) ∧ kindOf tys bd l = some k ∧ ValOk k v
  fsz : f.cells.size = i.size
  csz : c.size = i.size
  flatv : ∀ (l : LocalId) (a : Addr) (v : Val) (k : VTy), f.cells[l]? = some (some a) →
    s.heap[a]? = some (some v) → kindOf tys bd l = some k → k.flat → AddrFree flatDepth v

theorem FrameInv.toF {tys : Tys} {bd : Body} {s : State} {f : Frame} {c i : Cells}
    (h : FrameInv tys bd s f c i) : FrameF tys bd s f c i :=
  ⟨h.noEnv, h.live, h.distinct, h.cell, h.init, h.fsz, h.csz, h.flatv⟩

/-- `FrameF` holds in a new state where the cells of the frame keep their values or their
shapes, and their `kept` marks. -/
theorem FrameF.keep {tys : Tys} {bd : Body} {s s' : State} {f : Frame} {c i : Cells}
    (h : FrameF tys bd s f c i)
    (hh : ∀ (l : LocalId) (a : Addr), f.cells[l]? = some (some a) →
      Keeps s s' a ∧ s'.kept.getD a false = s.kept.getD a false) :
    FrameF tys bd s' f c i := by
  refine ⟨h.noEnv, fun l a ha => ?_, h.distinct, h.cell, fun l hl hn hvn hvr ho hf hkt hsct htkt => ?_,
    h.fsz, h.csz, fun l a v k ha hv hk hf => ?_⟩
  · obtain ⟨hk, v, hv, hf⟩ := h.live l a ha
    exact ⟨by rw [(hh l a ha).2]; exact hk, keeps_cellVal (hh l a ha).1 hv hf⟩
  · obtain ⟨a, v, k, ha, hv, hk, hvk⟩ := h.init l hl hn hvn hvr ho hf hkt hsct htkt
    obtain ⟨v', hv', hvk'⟩ := keeps_valOk (hh l a ha).1 hv hvk
    exact ⟨a, v', k, ha, hv', hk, hvk'⟩
  · rcases (hh l a ha).1 with e | ⟨k', w, w', ⟨-, hf'⟩, -, h2, -, hv'⟩
    · exact h.flatv l a v k ha (e ▸ hv) hk hf
    · rw [h2] at hv; cases hv; exact addrFree_of_flat hf' hv'

/-- The frame invariant of a frame of a flat body goes to a copy of the frame: each cell
of the copy holds the value of the cell that it copies, has a `kept` mark only if that
cell has one, and two cells of the copy are different if the cells that they copy are
different. The old frame needs only the facts of its own cells (`FrameF`). -/
theorem FrameF.copy {tys : Tys} {bd : Body} {s s2 : State} {g g' : Frame} {c i : Cells}
    (h : FrameF tys bd s g c i) (hfl : FlatBody tys bd) (m : List (Addr × Addr))
    (hcl : g'.cells = g.cells.map (·.map (cpA m))) (hvw : g'.views = g.views)
    (hce : g'.copyEnvs = g.copyEnvs) (hln : g'.lent = []) (hv0 : g.views = [])
    (hcp : ∀ (l : LocalId) (x : Addr), g.cells[l]? = some (some x) →
      s2.heap[cpA m x]? = s.heap[x]? ∧
        (s2.kept.getD (cpA m x) false = true → s.kept.getD x false = true))
    (hinj : ∀ (l₁ l₂ : LocalId) (x y : Addr), g.cells[l₁]? = some (some x) →
      g.cells[l₂]? = some (some y) → cpA m x = cpA m y → x = y)
    (htop : TopIs s2 g') (hown : OwnInv s2) (hks : s2.kept.size ≤ s2.heap.size) :
    FrameInv tys bd s2 g' c i := by
  have hc' : ∀ (l : LocalId) (a : Addr), g'.cells[l]? = some (some a) →
      ∃ x, g.cells[l]? = some (some x) ∧ a = cpA m x := by
    intro l a ha
    rw [hcl, Array.getElem?_map] at ha
    cases e : g.cells[l]? with
    | none => rw [e] at ha; cases ha
    | some o =>
      rw [e] at ha
      cases o with
      | none => cases ha
      | some x => simp only [Option.map_some, Option.some.injEq] at ha; exact ⟨x, rfl, ha.symm⟩
  have hc'' : ∀ (l : LocalId) (x : Addr), g.cells[l]? = some (some x) →
      g'.cells[l]? = some (some (cpA m x)) := by
    intro l x hx
    rw [hcl, Array.getElem?_map, hx]; rfl
  have hvi : ∀ l, i.has l = true → (refKindOf tys bd l).isSome = true → False := fun l _ h => by
    rw [(hfl l).1] at h; cases h
  refine ⟨htop, ⟨by rw [hce]; exact h.noEnv.1, (fun l hl => by rw [hvw, hv0] at hl; simp at hl)⟩,
    fun l a ha => ?_, fun l₁ l₂ a h1 h2 => ?_, fun l hl => ?_, fun l hl hr hvn hvr ho hf hk hs ht => ?_,
    (fun l hl hr => (hvi l hl hr).elim), hks, by rw [hcl, Array.size_map]; exact h.fsz, h.csz,
    hown, (fun l _ hv => by rw [(hfl l).2.1] at hv; cases hv),
    (fun l _ hv => by rw [(hfl l).2.2.1] at hv; cases hv),
    (fun l k _ ho => by rw [(hfl l).2.2.2.1] at ho; cases ho),
    (fun l _ hf => by rw [(hfl l).2.2.2.2.1] at hf; cases hf),
    (fun l _ hk => by rw [(hfl l).2.2.2.2.2.1] at hk; cases hk),
    (fun l _ hs => by rw [(hfl l).2.2.2.2.2.2.1] at hs; cases hs),
    ⟨(fun l _ ht => by rw [(hfl l).2.2.2.2.2.2.2] at ht; cases ht),
      (fun l _ _ ht => by rw [(hfl l).2.2.2.2.2.2.2] at ht; cases ht),
      (fun l _ _ ht => by rw [(hfl l).2.2.2.2.2.2.2] at ht; cases ht),
      (fun l _ _ ht => by rw [(hfl l).2.2.2.2.2.2.2] at ht; cases ht)⟩,
    (fun l hl => by rw [hln] at hl; cases hl), (fun l a v k ha hv hk hf => by
      obtain ⟨x, hx, rfl⟩ := hc' l a ha
      rw [(hcp l x hx).1] at hv
      exact h.flatv l x v k hx hv hk hf)⟩
  · obtain ⟨x, hx, rfl⟩ := hc' l a ha
    obtain ⟨hk0, v, hv, hcv⟩ := h.live l x hx
    obtain ⟨e1, e2⟩ := hcp l x hx
    refine ⟨?_, v, by rw [e1]; exact hv, hcv⟩
    cases hk2 : s2.kept.getD (cpA m x) false with
    | false => exact .inl rfl
    | true =>
      rcases hk0 with hk0 | hk0
      · rw [e2 hk2] at hk0; cases hk0
      · exact .inr hk0
  · obtain ⟨x, hx, rfl⟩ := hc' l₁ a h1
    obtain ⟨y, hy, e⟩ := hc' l₂ _ h2
    exact h.distinct l₁ l₂ x hx (by rw [hinj l₁ l₂ x y hx hy e]; exact hy)
  · obtain ⟨x, hx⟩ := h.cell l hl
    exact ⟨_, hc'' l x hx⟩
  · obtain ⟨x, v, k, hx, hv, hkd, hvk⟩ := h.init l hl hr hvn hvr ho hf hk hs ht
    exact ⟨_, v, k, hc'' l x hx, by rw [(hcp l x hx).1]; exact hv, hkd, hvk⟩

/-- `FrameF.copy` from the whole frame invariant. -/
theorem FrameInv.copy {tys : Tys} {bd : Body} {s s2 : State} {g g' : Frame} {c i : Cells}
    (h : FrameInv tys bd s g c i) (hfl : FlatBody tys bd) (m : List (Addr × Addr))
    (hcl : g'.cells = g.cells.map (·.map (cpA m))) (hvw : g'.views = g.views)
    (hce : g'.copyEnvs = g.copyEnvs) (hln : g'.lent = []) (hv0 : g.views = [])
    (hcp : ∀ (l : LocalId) (x : Addr), g.cells[l]? = some (some x) →
      s2.heap[cpA m x]? = s.heap[x]? ∧
        (s2.kept.getD (cpA m x) false = true → s.kept.getD x false = true))
    (hinj : ∀ (l₁ l₂ : LocalId) (x y : Addr), g.cells[l₁]? = some (some x) →
      g.cells[l₂]? = some (some y) → cpA m x = cpA m y → x = y)
    (htop : TopIs s2 g') (hown : OwnInv s2) (hks : s2.kept.size ≤ s2.heap.size) :
    FrameInv tys bd s2 g' c i :=
  h.toF.copy hfl m hcl hvw hce hln hv0 hcp hinj htop hown hks

/-- The pair of an element of a list with no duplicate gives its new address. -/
theorem lookup_pairsFrom : ∀ {H : Nat} {xs : List Addr}, xs.Nodup → ∀ (j : Nat) (hj : j < xs.length),
    (pairsFrom H xs).lookup xs[j] = some (H + j)
  | _, [], _, _, hj => by cases hj
  | H, x :: xs, hnd, j, hj => by
    have hx := (List.nodup_cons.mp hnd).1
    cases j with
    | zero => simp [pairsFrom]
    | succ j =>
      have hj' : j < xs.length := by simp at hj; omega
      have hne : xs[j] ≠ x := fun e => hx (e ▸ List.getElem_mem hj')
      simp only [pairsFrom, List.lookup, List.getElem_cons_succ]
      have : (xs[j] == x) = false := by simp [hne]
      rw [this]
      rw [lookup_pairsFrom (H := H + 1) (List.nodup_cons.mp hnd).2 j hj',
        show H + 1 + j = H + (j + 1) from by rw [Nat.add_assoc, Nat.add_comm 1 j]]

/-- An address out of the list has no pair. -/
theorem lookup_pairsFrom_none : ∀ {H : Nat} {xs : List Addr} {x : Addr}, x ∉ xs →
    (pairsFrom H xs).lookup x = none
  | _, [], _, _ => rfl
  | H, y :: xs, x, h => by
    have hne : x ≠ y := fun e => h (e ▸ List.mem_cons_self ..)
    simp only [pairsFrom, List.lookup]
    have : (x == y) = false := by simp [hne]
    rw [this]
    exact lookup_pairsFrom_none fun hm => h (List.mem_cons_of_mem _ hm)

/-- After a copy, the copy of an old cell holds its value, and has a `kept` or a
`capture` mark only if the old cell has it. -/
theorem cp_cell {s s' : State} {xs : List Addr} (hco : CopyOut s s' xs) (hnd : xs.Nodup)
    {x : Addr} (hx : x < s.heap.size)
    (hfix : ∀ v, s.heap[x]? = some (some v) → cpV (pairsFrom s.heap.size xs) v = v) :
    s'.heap[cpA (pairsFrom s.heap.size xs) x]? = s.heap[x]? ∧
      (s'.kept.getD (cpA (pairsFrom s.heap.size xs) x) false = true →
        s.kept.getD x false = true) ∧
      (s'.capture.getD (cpA (pairsFrom s.heap.size xs) x) false = true →
        s.capture.getD x false = true) := by
  by_cases hm : x ∈ xs
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm
    unfold cpA; rw [lookup_pairsFrom hnd j hj]
    refine ⟨?_, hco.keptNew j hj, hco.capNew j hj⟩
    rw [Option.getD_some, hco.new j hj]
    cases e : s.heap[xs[j]]? with
    | none => rfl
    | some o =>
      cases o with
      | none => rfl
      | some v => simp only [Option.map_some, hfix v e]
  · unfold cpA; rw [lookup_pairsFrom_none hm]
    simp only [Option.getD_none]
    exact ⟨hco.old x hx, fun h => by rw [← hco.keptOld x hx]; exact h,
      fun h => by rw [← hco.capOld x hx]; exact h⟩

/-- The copy map is one to one on the old cells. -/
theorem cp_inj {H : Nat} {xs : List Addr} (hnd : xs.Nodup) {x y : Addr} (hx : x < H) (hy : y < H)
    (e : cpA (pairsFrom H xs) x = cpA (pairsFrom H xs) y) : x = y := by
  have key : ∀ z, z < H → (∃ (j : Nat) (hj : j < xs.length), z = xs[j] ∧
      cpA (pairsFrom H xs) z = H + j) ∨ cpA (pairsFrom H xs) z = z := by
    intro z _
    by_cases hm : z ∈ xs
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm
      exact .inl ⟨j, hj, rfl, by unfold cpA; rw [lookup_pairsFrom hnd j hj]; rfl⟩
    · exact .inr (by unfold cpA; rw [lookup_pairsFrom_none hm]; rfl)
  rcases key x hx with ⟨j, hj, rfl, ex⟩ | ex <;> rcases key y hy with ⟨j', hj', rfl, ey⟩ | ey
  · rw [ex, ey] at e
    have e' : (H + j : Nat) = H + j' := e
    have : j = j' := Nat.add_left_cancel e'
    subst this; rfl
  · rw [ex, ey] at e
    have e' : (H + j : Nat) = y := e
    exact absurd hy (Nat.not_lt.mpr (e' ▸ Nat.le_add_right H j))
  · rw [ex, ey] at e
    have e' : (x : Nat) = H + j' := e
    exact absurd hx (Nat.not_lt.mpr (e' ▸ Nat.le_add_right H j'))
  · rw [ex, ey] at e; exact e

/-- Body `bb` is not the handled body or a clause body of a handler (stage MM). -/
def NotHB (env : Env) (bb : BodyId) : Prop :=
  ∀ (hid : HandlerId) (hd : HandlerDecl), env.prog.handlers[hid]? = some hd →
    hd.handled ≠ bb ∧ ∀ op, (op, bb) ∉ hd.clauses.toList

/-- A terminator of a body of the flat set `S` (stage MM): no `handle`, `scope` or
`resume`, and a call is a direct call of a function with a body in `S`. That body is
not the body of a handler. -/
def FlatTerm (env : Env) (S : List BodyId) : TermKind → Prop
  | .Handle .. => False
  | .Scope .. => False
  | .Resume .. => False
  | .Call (.Fn fn _) .. =>
    ∃ d bb, env.prog.fns[fn]? = some d ∧ d.body = some bb ∧ bb ∈ S ∧ NotHB env bb
  | .Call (.Value _) .. => False
  | _ => True

/-- Body `b` is in the flat set `S` (stage MM): its locals are flat, each local has a
kind, the kind is flat (so the value has no linear id), the local is not an environment
or upvar local (so a copy copies its cell), and its terminators are flat. -/
def FlatOk (env : Env) (tys : Tys) (S : List BodyId) (b : BodyId) : Prop :=
  ∃ bd, env.prog.bodies[b]? = some bd ∧ FlatBody tys bd ∧
    (∀ l, l < bd.locals.size → (kindOf tys bd l).isSome) ∧
    (∀ l, isEnvL bd l = false ∧ bd.foreign l = false ∧
      ∀ k, kindOf tys bd l = some k → k.flat) ∧
    (∀ blk ∈ bd.blocks.toList, FlatTerm env S blk.term.kind) ∧ bd.kont = none

/-- Each body of `S` is flat in `S` (stage MM). -/
def FlatClosed (env : Env) (tys : Tys) (S : List BodyId) : Prop := ∀ b ∈ S, FlatOk env tys S b

end Weft.Safety
