/-
Stage VL: a `Vec` literal of scalar elements.

`l = [o1, ..., on]` with `n ≥ 1`, where `l` is a whole `Vec` local with elements of a
scalar shape `e` and each operand has shape `e`. The machine reads the operands, puts them
in a new buffer, and gives the `Vec` the ghost tag of its first element (`litTag`). The
tag is `some e`, so the new value is a `Vec` of shape `e` with a loose buffer, and the
store to the cell of `l` keeps the frame invariant (`store_vec_inv`).
-/
import Weft.Safety.OwnAgg

namespace Weft.Safety

open Weft.Sem Weft.IR

variable {O : Addr → Prop}

/-- The frame invariant holds after an allocation, when each cell is below the heap
size. -/
theorem inv_alloc {tys : Tys} {bd : Body} {s : State} {f : Frame} {c i : Cells} (v : Val)
    (h : FrameInv tys bd s f c i) (hlt0 : ∀ a, IsCell s a → a < s.heap.size) :
    FrameInv tys bd (allocState s v) f c i := by
  have hget : ∀ b, b < s.heap.size → (allocState s v).heap[b]? = s.heap[b]? := by
    intro b hb; simp [allocState, Array.getElem?_push, Nat.ne_of_lt hb]
  have hkept : ∀ b, (allocState s v).kept.getD b false = s.kept.getD b false := by
    intro b; exact getD_push_false s.kept b
  refine inv_keep h (topIs_alloc s f v h.top) (fun l a ha => ⟨keeps_of_eq (hget a (addr_lt h ha)),
    hkept a⟩) ?_ rfl (fun w hw l b hb => keeps_of_eq (hget b (hlt0 b (.inl ⟨w,
      List.mem_of_mem_tail hw, l, hb⟩)))) (own_alloc_lt h.own hlt0)
    (fun a hc => ⟨keeps_of_eq (hget a (lt_of_capture h.own hc)), by
      show (s.capture.push false).getD a false = true; rw [getD_push_false]; exact hc⟩)
    (hbs := fun _ a y ha hy => hget y (h.own.out a y ha hy).2.1)
  show (s.kept.push false).size ≤ (s.heap.push (some v)).size
  simp only [Array.size_push]; exact Nat.succ_le_succ h.ksz

theorem foot_alloc (f : Frame) (s : State) (v : Val) : Foot f O s (allocState s v) := by
  refine ⟨by simp [allocState], fun b hb _ _ => ⟨keeps_of_eq ?_, ?_, ?_⟩, rfl, calm_same rfl rfl, linFoot_of_eq (by lins_eq)⟩
  · simp only [allocState]
    rw [Array.getElem?_push]; simp [Nat.ne_of_lt hb]
  · simp only [allocState]; exact getD_push_false _ _
  · simp only [allocState]; exact getD_push_false _ _

/-- A scalar shape: the shapes that the tag of a `Vec` literal can have (stage VL). -/
def VTy.scalar : VTy → Bool
  | .int | .bool | .unit | .str | .dur => true
  | _ => false

theorem VTy.scalar_flat {e : VTy} (h : e.scalar = true) : e.flat := by
  cases e <;> simp [VTy.scalar] at h <;> decide

/-- The tag of a literal whose first element has a scalar shape `e` is `some e`. -/
theorem litTag_of {e : VTy} (he : e.scalar = true) {v : Val} (vs : List Val) (h : ValOk e v) :
    litTag (v :: vs) = some e := by
  cases e <;> simp [VTy.scalar] at he <;> cases v <;> simp [ValOk] at h <;> rfl

/-- The operands of a literal with one shape `e` for each element. -/
theorem ownOps_of_opsKindM {tys : Tys} {bd : Body} {e : VTy} (he : e.flat) :
    ∀ (os : List Operand) (i : Cells), opsKindM tys bd i os = some (os.map fun _ => e) →
      OwnOps tys bd i os (os.map fun _ => e)
  | [], _, _ => trivial
  | o :: os, i, h => by
    simp only [opsKindM, List.map_cons] at h
    split at h
    · rename_i k ks hk hks
      simp only [Option.some.injEq, List.cons.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨.inl ⟨he, hk⟩, ownOps_of_opsKindM he os _ hks⟩
    · cases h

/-- Values of the shapes `os.map (fun _ => e)` have the shape `e`. -/
theorem valOk_of_valOks_map {e : VTy} :
    ∀ (os : List Operand) (vs : List Val), ValOks (os.map fun _ => e) vs → ∀ z ∈ vs, ValOk e z
  | [], [], _, _, hz => by cases hz
  | _ :: os, v :: vs, h, z, hz => by
    simp only [List.map_cons, ValOks] at h
    rcases List.mem_cons.mp hz with rfl | hz
    · exact h.1
    · exact valOk_of_valOks_map os vs h.2 z hz
  | [], _ :: _, h, _, _ => by simp [ValOks] at h
  | _ :: _, [], h, _, _ => by simp [ValOks] at h

/-- `l = [o1, ..., on]`: a literal with at least one element, for a whole `Vec` local `l`
with elements of a scalar shape `e`, where each operand has the shape `e`. No iterator over
`l` has a value after the reads of the operands. -/
def vecLitOk (tys : Tys) (bd : Body) (i : Cells) (l : LocalId) : Rvalue → Bool
  | .Aggregate .Vec ops =>
    match vecOf tys bd l with
    | some e => !ops.isEmpty && e.scalar &&
        opsKindM tys bd i ops.toList == some (ops.toList.map fun _ => e) &&
        itrFree tys bd (i.run (operandsInit ops)) l
    | none => false
  | _ => false

/-- An assignment of a literal of `vecLitOk` to a whole `Vec` local with a cell: no UB, the
frame invariant with the init ops of the statement, and a footprint in the frame and the
buffers of its cells (stage VL). -/
theorem vec_lit_step (env : Env) {tys : Tys} {bd : Body} {s : State} {f : Frame}
    {c i : Cells} (hinv : FrameInv tys bd s f c i) (l : LocalId) (rv : Rvalue)
    (hcl : c.has l = true) (hsz : l < i.size) (hu : upvarL bd l = false)
    (h : vecLitOk tys bd i l rv = true)
    (hO : ∀ (l : LocalId) (a : Addr), f.cells[l]? = some (some a) → ∀ x ∈ bufsAt s.heap a, O x)
    (hlt : ∀ a, IsCell s a → a < s.heap.size) :
    Safe (execStmt env bd (.Assign ⟨l, #[]⟩ rv)) s fun _ s' =>
      FrameInv tys bd s' f c (i.run (StmtKind.initOps (.Assign ⟨l, #[]⟩ rv))) ∧
        Foot f O s s' := by
  match rv, h with
  | .Aggregate .Vec ops, h =>
    simp only [vecLitOk] at h
    split at h
    rotate_left
    · cases h
    rename_i e he
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h
    obtain ⟨⟨⟨hne, hsc⟩, hks⟩, hit⟩ := h
    have hfl : e.flat := VTy.scalar_flat hsc
    have hown : OwnOps tys bd i ops.toList (ops.toList.map fun _ => e) :=
      ownOps_of_opsKindM hfl _ i hks
    have e1 : StateT.run (ExceptT.run (execStmt env bd (.Assign ⟨l, #[]⟩ (.Aggregate .Vec ops)))) s =
        StateT.run (ExceptT.run (evalRvalue env (.Aggregate .Vec ops) >>= fun v =>
          evalPlace ⟨l, #[]⟩ >>= fun p => load p >>= fun old => dropVal old >>= fun _ =>
            store p v)) s := rfl
    have hops : StmtKind.initOps (.Assign ⟨l, #[]⟩ (.Aggregate .Vec ops)) =
        operandsInit ops ++ setOps l := by
      simp [StmtKind.initOps, Place.writeOps, Rvalue.initOps]
    rw [hops, show i.run (operandsInit ops ++ setOps l) = (i.run (operandsInit ops)).run (setOps l) by
      simp only [Cells.run, List.foldl_append]]
    refine (safe_congr _ _ s _ e1).mpr ?_
    -- The literal: the reads of the operands, then a new buffer.
    refine safe_bind _ _ s _ (fun v s2 => ∃ s1 vs, FrameInv tys bd s1 f c (i.run (operandsInit ops)) ∧
        Foot f O s s1 ∧ ValOks (ops.toList.map fun _ => e) vs ∧ BufsSub s s1 ∧
        s2 = allocState s1 (.list (some e) vs) ∧ v = .vec s1.heap.size (some e)) ?_ ?_
    · simp only [evalRvalue]
      refine safe_bind _ _ s _ _ (mapM_own (O := O) ops.toList _ i s [] hinv hown (loose_nil s)) ?_
      rintro vs s1 ⟨hinv1, hf1, hvs, -, -, hb1⟩
      have ht : litTag vs = some e := by
        cases ops with
        | mk xs =>
          cases xs with
          | nil => simp at hne
          | cons o os =>
            cases vs with
            | nil => simp [ValOks] at hvs
            | cons v vs' =>
              simp only [List.map_cons, ValOks] at hvs
              exact litTag_of hsc vs' hvs.1
      unfold Safe
      simp only [ht, run_bind, run_alloc, run_pure]
      exact ⟨s1, vs, hinv1, hf1, hvs, hb1, rfl, rfl⟩
    rintro v s2 ⟨s1, vs, hinv1, hf1, hvs, hb1, rfl, rfl⟩
    have hlt1 : ∀ a, IsCell s1 a → a < s1.heap.size := fun a ha =>
      Nat.lt_of_lt_of_le (hlt a ((hb1.1 a).mp ha)) hf1.1
    have hinv2 : FrameInv tys bd (allocState s1 (.list (some e) vs)) f c (i.run (operandsInit ops)) :=
      inv_alloc _ hinv1 hlt1
    have ha0 : (allocState s1 (.list (some e) vs)).heap[s1.heap.size]? =
        some (some (.list (some e) vs)) := by
      simp [allocState]
    have hk0 : (allocState s1 (.list (some e) vs)).kept.getD s1.heap.size false = false := by
      show (s1.kept.push false).getD _ false = false
      rw [getD_push_false]
      have hn : ¬ s1.heap.size < s1.kept.size := Nat.not_lt.mpr hinv1.ksz
      simp [Array.getD, hn]
    have hcz : (allocState s1 (.list (some e) vs)).capture.getD s1.heap.size false = false :=
      capture_alloc_new hinv1.own
    have hbuf2 : ∀ x, IsCell s1 x → bufsAt (allocState s1 (.list (some e) vs)).heap x = bufsAt s1.heap x :=
      fun x hx => bufsAt_alloc_lt hinv1.own (hlt1 x hx) hx
    have hfa : Foot f O s1 (allocState s1 (.list (some e) vs)) := foot_alloc f s1 _
    generalize hA : s1.heap.size = a0 at *
    generalize hS2 : allocState s1 (.list (some e) vs) = s2 at *
    have hc2 : ∀ a, IsCell s2 a ↔ IsCell s1 a := fun _ => by rw [← hS2]; exact Iff.rfl
    have hna : ¬ IsCell s2 a0 := fun hc => Nat.lt_irrefl _ (hA ▸ hlt1 _ ((hc2 _).mp hc))
    have hnb : ∀ x, IsCell s2 x → a0 ∉ bufsAt s2.heap x := by
      intro x hx hm
      rw [hbuf2 x ((hc2 x).mp hx)] at hm
      exact Nat.lt_irrefl _ (hA ▸ (hinv1.own.out x _ ((hc2 x).mp hx) hm).2.1)
    have hflat : ∀ z ∈ vs, ElemF (some e) z := fun z hz => by
      have hz' := valOk_of_valOks_map ops.toList vs hvs z hz
      exact ⟨noLin_of_valOk' hz' hfl, fun k hk => by cases hk; exact hz'⟩
    -- The store to the cell of `l`.
    obtain ⟨al, hal⟩ := hinv2.cell l hcl
    obtain ⟨-, old, hold, hco⟩ := hinv2.live l al hal
    have hcl2 : IsCell s2 al := isCell_top hinv2.top hal
    have hfr := freed_dropBufs s2.heap s2 al
    have ho2 : (dropBufs s2.heap s2 al).heap[al]? = some (some old) := by
      rw [hfr.2.2 al]
      have : al ∉ bufsAt s2.heap al := fun hm => (hinv2.own.out al al hcl2 hm).1 hcl2
      simp [not_mem_dropAt this]
      exact hold
    unfold Safe
    simp only [run_bind, evalPlace, deepFuel_succ,
      run_evalPlace_local s2 f l al 99999 hinv2.top (plain_of_inv hinv2 hal),
      run_load s2 al old hold, run_dropVal_cell s2 al old hinv2.own hcl2 hold
        (hco.notTask (tskOf_of_vec he)),
      run_store_cell _ al old (.vec a0 (some e)) ho2]
    have hO2 : ∀ y ∈ bufsAt s2.heap al, O y := by
      intro y hy
      rw [hbuf2 al ((hc2 al).mp hcl2)] at hy
      have hcs : IsCell s al := (hb1.1 al).mp ((hc2 al).mp hcl2)
      exact hO l al hal y (hb1.2 al hcs y hy)
    have hx : treeBufs s2.heap treeDepth (.vec a0 (some e)) = some [a0] :=
      tree_vec_flat s2.heap ha0 (fun z hz => noLinD_data _ _ (hflat z hz).1) (by simp [flatDepth])
    refine ⟨store_vec_inv hinv2 l al hal e he (by rw [size_run]; exact hsz) hit a0 [a0] hx
        (by simp) (fun x hxc y hy => by simp at hy; subst hy; exact hnb x hxc)
        (fun y hy => by simp at hy; subst hy; exact ⟨hna, lt_of_getElem? ha0, hk0⟩)
        (fun y hy => by simp at hy; subst hy; exact hcz)
        (fun y hy _ xs hxs z hz => by
          simp at hy; subst hy; simp [ha0] at hxs; obtain ⟨rfl, rfl⟩ := hxs; exact (hflat z hz).ok),
      foot_trans hf1 (foot_trans hfa
        (foot_trans (foot_dropBufs f s2 al hO2) (foot_storeCell f _ l al _ hal)))⟩
  | .Use _, h | .Ref _, h | .Binary .., h | .Unary .., h | .Len _, h
  | .Discriminant _, h | .ClosureIs .., h | .Concat _, h | .Iter _, h => simp [vecLitOk] at h
  | .Aggregate .Tuple _, h | .Aggregate .Array _, h | .Aggregate (.Struct _) _, h
  | .Aggregate (.Variant ..) _, h | .Aggregate (.Closure _) _, h => simp [vecLitOk] at h

end Weft.Safety
