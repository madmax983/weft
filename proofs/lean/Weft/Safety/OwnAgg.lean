/-
Owning values with `Vec` parts (Track M, stage O2, `docs/plan/lean-soundness.md` 4.4q).

An owning local can hold a value of its shape with `Vec` parts. A struct or tuple
literal moves whole `Vec` locals and whole owning locals into its parts. The value of
a part has its buffers at a lower depth than the value in a cell: `ownD_tree` shows
that the buffers do not change with the depth, because the elements of a `Vec` are flat
(`OwnInv.flat`, stage O1).
-/
import Weft.Safety.Loose

namespace Weft.Safety

open Weft.Sem Weft.IR

/-- Value `v` has its parts to depth `n`: a tuple, struct or enum has parts of depth
below `n`, a `Vec` is a part of depth 1, a closure owns no cell. Other values have no
parts. -/
def OwnD : Nat → Val → Prop
  | n + 1, .tuple vs | n + 1, .strct _ vs _ | n + 1, .enm _ _ vs => ∀ x ∈ vs, OwnD n x
  | _ + 1, .vec _ _ => True
  | _, .closure _ _ os _ => os = []
  | 0, .tuple _ | 0, .strct _ _ _ | 0, .enm _ _ _ | 0, .vec _ _ => False
  | _, _ => True

/-- The buffers `bs` hold flat elements. -/
def FlatH (h : Array (Option Val)) (bs : List Addr) : Prop :=
  ∀ y ∈ bs, ∀ {t : Option VTy} xs, h[y]? = some (some (.list t xs)) → ∀ x ∈ xs, Flat x

theorem flatH_append {h : Array (Option Val)} {a b : List Addr} (hf : FlatH h (a ++ b)) :
    FlatH h a ∧ FlatH h b :=
  ⟨fun y hy => hf y (List.mem_append_left _ hy), fun y hy => hf y (List.mem_append_right _ hy)⟩

mutual
/-- Data owns no buffer, at each depth. -/
theorem data_tree_nil (h : Array (Option Val)) : ∀ (n d : Nat) (v : Val) (bs : List Addr),
    Data d v → treeBufs h n v = some bs → bs = []
  | 0, _, _, _, _, hb => by simp [treeBufs] at hb
  | n + 1, d, v, bs, hv, hb => by
    cases v with
    | tuple vs =>
      cases d with
      | zero => simp [Data] at hv
      | succ d => simp only [treeBufs] at hb; exact data_treeL_nil h n d vs bs hv hb
    | strct a vs l =>
      cases d with
      | zero => simp [Data] at hv
      | succ d => simp only [treeBufs] at hb; exact data_treeL_nil h n d vs bs hv hb
    | enm a j vs =>
      cases d with
      | zero => simp [Data] at hv
      | succ d => simp only [treeBufs] at hb; exact data_treeL_nil h n d vs bs hv hb
    | closure c cs os e =>
      rw [data_closure] at hv; subst hv
      simp [treeBufs, treeBufsO] at hb; exact hb
    | vec b t => cases d <;> simp [Data] at hv
    | list t xs => cases d <;> simp [Data] at hv
    | task t => cases d <;> simp [Data] at hv
    | iter x =>
      simp only [treeBufs, Option.some.injEq] at hb; exact hb.symm
    | _ => simp [treeBufs] at hb <;> (first | exact hb | exact hb.symm)
  termination_by n => (n, 0, 0)
theorem data_treeL_nil (h : Array (Option Val)) : ∀ (n d : Nat) (vs : List Val) (bs : List Addr),
    (∀ x ∈ vs, Data d x) → treeBufsL h n vs = some bs → bs = []
  | _, _, [], bs, _, hb => by simp [treeBufsL] at hb; first | exact hb | exact hb.symm
  | n, d, x :: xs, bs, hv, hb => by
    obtain ⟨a, b, ha, hb', rfl⟩ := treeBufsL_cons h n x xs bs hb
    rw [data_tree_nil h n d x a (hv x List.mem_cons_self) ha,
      data_treeL_nil h n d xs b (fun y hy => hv y (List.mem_cons_of_mem _ hy)) hb']
    rfl
  termination_by n _ vs => (n, 0, vs.length + 1)
end

mutual
/-- The buffers of a value with parts to depth `d` whose buffers hold flat elements are
the same at each depth from `d + flatDepth + 1` (stage O2). -/
theorem ownD_tree (h : Array (Option Val)) : ∀ (n d m : Nat) (v : Val) (bs : List Addr),
    OwnD d v → treeBufs h n v = some bs → FlatH h bs → d + flatDepth + 1 ≤ m →
    treeBufs h m v = some bs
  | 0, _, _, _, _, _, hb, _, _ => by simp [treeBufs] at hb
  | n + 1, d, m, v, bs, hv, hb, hf, hm => by
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    cases v with
    | tuple vs =>
      cases d with
      | zero => simp [OwnD] at hv
      | succ d =>
        simp only [treeBufs] at hb ⊢
        exact ownD_treeL h n d m vs bs hv hb hf (by omega)
    | strct a vs l =>
      cases d with
      | zero => simp [OwnD] at hv
      | succ d =>
        simp only [treeBufs] at hb ⊢
        exact ownD_treeL h n d m vs bs hv hb hf (by omega)
    | enm a j vs =>
      cases d with
      | zero => simp [OwnD] at hv
      | succ d =>
        simp only [treeBufs] at hb ⊢
        exact ownD_treeL h n d m vs bs hv hb hf (by omega)
    | vec b t =>
      simp only [treeBufs] at hb
      split at hb
      · rename_i xs hx
        obtain ⟨L, hL, rfl⟩ := Option.map_eq_some_iff.mp hb
        have hfx := hf b List.mem_cons_self xs (bufOf_eq.mp hx)
        have e := data_treeL_nil h n flatDepth xs L hfx hL
        subst e
        cases d with
        | zero => simp [OwnD] at hv
        | succ d => exact tree_vec_flat h (bufOf_eq.mp hx) hfx (by omega)
      · cases hb
    | closure c cs os e =>
      simp only [OwnD] at hv; subst hv
      simp only [treeBufs, treeBufsO] at hb ⊢; exact hb
    | iter x => simp only [treeBufs] at hb ⊢; exact hb
    | _ => simp only [treeBufs] at hb ⊢; exact hb
  termination_by n => (n, 0, 0)
theorem ownD_treeL (h : Array (Option Val)) : ∀ (n d m : Nat) (vs : List Val) (bs : List Addr),
    (∀ x ∈ vs, OwnD d x) → treeBufsL h n vs = some bs → FlatH h bs → d + flatDepth + 1 ≤ m →
    treeBufsL h m vs = some bs
  | _, _, _, [], bs, _, hb, _, _ => by simp [treeBufsL] at hb ⊢; exact hb
  | n, d, m, x :: xs, bs, hv, hb, hf, hm => by
    obtain ⟨a, b, ha, hb', rfl⟩ := treeBufsL_cons h n x xs bs hb
    obtain ⟨hfa, hfb⟩ := flatH_append hf
    simp only [treeBufsL, ownD_tree h n d m x a (hv x List.mem_cons_self) ha hfa hm,
      ownD_treeL h n d m xs b (fun y hy => hv y (List.mem_cons_of_mem _ hy)) hb' hfb hm]
  termination_by n _ _ vs => (n, 0, vs.length + 1)
end

/-- Heap `h'` keeps the buffers `bs` of heap `h`, or puts a list of flat elements in
place of a list with the same tag (stage O5: a `push` to a `Vec` part of a cell). -/
def SameOrFlat (h h' : Array (Option Val)) (bs : List Addr) : Prop :=
  ∀ y ∈ bs, h'[y]? = h[y]? ∨ ∃ (t : Option VTy) (xs ys : List Val),
    h[y]? = some (some (.list t xs)) ∧ h'[y]? = some (some (.list t ys)) ∧ ∀ x ∈ ys, Flat x

theorem sameOrFlat_append {h h' : Array (Option Val)} {a b : List Addr}
    (hs : SameOrFlat h h' (a ++ b)) : SameOrFlat h h' a ∧ SameOrFlat h h' b :=
  ⟨fun y hy => hs y (List.mem_append_left _ hy), fun y hy => hs y (List.mem_append_right _ hy)⟩

mutual
/-- `ownD_tree` in a heap that keeps the buffers of the value, or puts lists of flat
elements in their place: the value has the same buffers (stage O5). -/
theorem ownD_tree_swap (h h' : Array (Option Val)) : ∀ (n d m : Nat) (v : Val) (bs : List Addr),
    OwnD d v → treeBufs h n v = some bs → FlatH h bs → d + flatDepth + 1 ≤ m →
    SameOrFlat h h' bs → treeBufs h' m v = some bs
  | 0, _, _, _, _, _, hb, _, _, _ => by simp [treeBufs] at hb
  | n + 1, d, m, v, bs, hv, hb, hf, hm, hs => by
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    cases v with
    | tuple vs =>
      cases d with
      | zero => simp [OwnD] at hv
      | succ d =>
        simp only [treeBufs] at hb ⊢
        exact ownD_treeL_swap h h' n d m vs bs hv hb hf (by omega) hs
    | strct a vs l =>
      cases d with
      | zero => simp [OwnD] at hv
      | succ d =>
        simp only [treeBufs] at hb ⊢
        exact ownD_treeL_swap h h' n d m vs bs hv hb hf (by omega) hs
    | enm a j vs =>
      cases d with
      | zero => simp [OwnD] at hv
      | succ d =>
        simp only [treeBufs] at hb ⊢
        exact ownD_treeL_swap h h' n d m vs bs hv hb hf (by omega) hs
    | vec b t =>
      simp only [treeBufs] at hb
      split at hb
      · rename_i xs hx
        obtain ⟨L, hL, rfl⟩ := Option.map_eq_some_iff.mp hb
        have hfx := hf b List.mem_cons_self xs (bufOf_eq.mp hx)
        have e := data_treeL_nil h n flatDepth xs L hfx hL
        subst e
        cases d with
        | zero => simp [OwnD] at hv
        | succ d =>
          rcases hs b List.mem_cons_self with he | ⟨t', xs', ys, hx', hy, hfy⟩
          · exact tree_vec_flat h' (by rw [he]; exact bufOf_eq.mp hx) hfx (by omega)
          · rw [bufOf_eq.mp hx] at hx'; cases hx'
            exact tree_vec_flat h' hy hfy (by omega)
      · cases hb
    | closure c cs os e =>
      simp only [OwnD] at hv; subst hv
      simp only [treeBufs, treeBufsO] at hb ⊢; exact hb
    | iter x => simp only [treeBufs] at hb ⊢; exact hb
    | _ => simp only [treeBufs] at hb ⊢; exact hb
  termination_by n => (n, 0, 0)
theorem ownD_treeL_swap (h h' : Array (Option Val)) : ∀ (n d m : Nat) (vs : List Val)
    (bs : List Addr), (∀ x ∈ vs, OwnD d x) → treeBufsL h n vs = some bs → FlatH h bs →
    d + flatDepth + 1 ≤ m → SameOrFlat h h' bs → treeBufsL h' m vs = some bs
  | _, _, _, [], bs, _, hb, _, _, _ => by simp [treeBufsL] at hb ⊢; exact hb
  | n, d, m, x :: xs, bs, hv, hb, hf, hm, hs => by
    obtain ⟨a, b, ha, hb', rfl⟩ := treeBufsL_cons h n x xs bs hb
    obtain ⟨hfa, hfb⟩ := flatH_append hf
    obtain ⟨hsa, hsb⟩ := sameOrFlat_append hs
    simp only [treeBufsL, ownD_tree_swap h h' n d m x a (hv x List.mem_cons_self) ha hfa hm hsa,
      ownD_treeL_swap h h' n d m xs b (fun y hy => hv y (List.mem_cons_of_mem _ hy)) hb' hfb hm hsb]
  termination_by n _ _ vs => (n, 0, vs.length + 1)
end

theorem ownD_mono : ∀ (n m : Nat) (v : Val), OwnD n v → n ≤ m → OwnD m v := by
  intro n
  induction n with
  | zero =>
    intro m v h _
    cases v <;> simp_all [OwnD]
  | succ n ih =>
    intro m v h hm
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    cases v with
    | tuple vs => exact fun x hx => ih m x (h x hx) (by omega)
    | strct a vs l => exact fun x hx => ih m x (h x hx) (by omega)
    | enm a k vs => exact fun x hx => ih m x (h x hx) (by omega)
    | _ => simp_all [OwnD]

theorem ownD_of_data : ∀ (n : Nat) (v : Val), Data n v → OwnD n v := by
  intro n
  induction n with
  | zero => intro v h; cases v <;> simp_all [Data, OwnD]
  | succ n ih =>
    intro v h
    cases v with
    | tuple vs => exact fun x hx => ih x (h x hx)
    | strct a vs l => exact fun x hx => ih x (h x hx)
    | enm a k vs => exact fun x hx => ih x (h x hx)
    | _ => simp_all [Data, OwnD]

mutual
/-- A value of an owning shape has its parts to the depth of the shape. -/
theorem ownD_of_valOk : ∀ (k : VTy) (v : Val), k.ownOk = true → ValOk k v → OwnD k.depth v
  | .int, v, _, h | .bool, v, _, h | .unit, v, _, h | .str, v, _, h | .dur, v, _, h
  | .cap _, v, _, h | .kont, v, _, h | .tsk _, v, _, h | .scp, v, _, h
  | .rng, v, _, h => by
    cases v <;> first | exact h.elim | simp [OwnD]
  | .tuple ks, v, hn, h => by
    cases v <;> try exact h.elim
    rename_i vs
    exact fun x hx => ownD_of_valOks ks vs hn h x hx
  | .strct a ks, v, hn, h => by
    cases v <;> try exact h.elim
    rename_i a' vs l
    obtain ⟨rfl, -, h⟩ := h
    exact fun x hx => ownD_of_valOks ks vs hn h x hx
  | .lin a ks, v, hn, h => by
    cases v <;> try exact h.elim
    rename_i a' vs l
    obtain ⟨-, h⟩ := h
    exact fun x hx => ownD_of_valOks ks vs hn h x hx
  | .enm a kss, v, hn, h => ownD_of_data _ _ (data_of_valOk (.enm a kss) v hn h)
  | .vec _, v, _, h => by
    cases v <;> first | exact h.elim | simp [OwnD, VTy.depth]
theorem ownD_of_valOks : ∀ (ks : List VTy) (vs : List Val), ownOks ks = true → ValOks ks vs →
    ∀ x ∈ vs, OwnD (depths ks) x
  | [], [], _, _, x, hx => by cases hx
  | k :: ks, v :: vs, hn, h, x, hx => by
    simp only [ownOks, Bool.and_eq_true] at hn
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ownD_mono _ _ _ (ownD_of_valOk k x hn.1 h.1)
        (by simp only [depths]; exact Nat.le_max_left _ _)
    · exact ownD_mono _ _ _ (ownD_of_valOks ks vs hn.2 h.2 x hx)
        (by simp only [depths]; exact Nat.le_max_right _ _)
  | [], _ :: _, _, h, _, _ | _ :: _, [], _, h, _, _ => h.elim
end

variable {O : Addr → Prop}

/-- A move out of a whole owning local with a value (stage O2): the value has the shape
of the local, the cell holds no value, the local leaves the init state, and the
invariant holds. -/
theorem move_own_inv {tys : Tys} {bd : Body} {s : State} {f : Frame} {c i : Cells}
    (hinv : FrameInv tys bd s f c i) (l : LocalId) (hi : i.has l = true) {k : VTy}
    (hk : ownOf tys bd l = some k) (hfree : freeOf (targets tys bd) i l = true)
    (hu : upvarL bd l = false) :
    ∃ (a : Addr) (v : Val), f.cells[l]? = some (some a) ∧ s.heap[a]? = some (some v) ∧
      ValOk k v ∧ LinLive s v ∧ FrameInv tys bd (storeCell s a .moved) f c (i.run [.kill l]) ∧
      Foot f O s (storeCell s a .moved) := by
  obtain ⟨a, v, ha, hv, hvk, hlv⟩ := hinv.owns l k hi hk
  exact ⟨a, v, ha, hv, hvk, hlv, kill_inv hinv l hi a ha hfree (.inl (notFits_of_own hk)) hu⟩

/-- An operand for a part of shape `k` of an owning literal (stage O2): a flat value of
the shape, or a move of a whole `Vec` local or a whole owning local of the shape. -/
def OwnOp (tys : Tys) (bd : Body) (i : Cells) (o : Operand) (k : VTy) : Prop :=
  (k.flat ∧ opKindM tys bd i o = some k) ∨
  ∃ x, o = .Move ⟨x, #[]⟩ ∧ i.has x = true ∧ freeOf (targets tys bd) i x = true ∧
    upvarL bd x = false ∧ ((∃ e, vecOf tys bd x = some e ∧ k = .vec e) ∨ ownOf tys bd x = some k)

/-- The operands of the parts of shapes `ks`, read from left to right. -/
def OwnOps (tys : Tys) (bd : Body) : Cells → List Operand → List VTy → Prop
  | _, [], [] => True
  | i, o :: os, k :: ks => OwnOp tys bd i o k ∧ OwnOps tys bd (i.run o.initOps) os ks
  | _, _, _ => False

theorem run_init_move (i : Cells) (x : LocalId) :
    i.run (Operand.initOps (.Move ⟨x, #[]⟩)) = i.run [.kill x] := by
  simp only [Operand.initOps, Cells.run, List.foldl_append]
  exact congrArg (fun u => Cells.run u [.kill x]) (run_usesOnly i _ (usesOnly_readOps _))

/-- A value of an owning shape is not a task handle. -/
theorem valOk_own_notTask {tys : Tys} {bd : Body} {l : LocalId} {k : VTy} {v : Val}
    (hk : ownOf tys bd l = some k) (hv : ValOk k v) : ∀ t, v ≠ .task t := by
  intro t e; subst e
  have := (ownOf_spec hk).1
  cases k <;> simp [ValOk, VTy.isAgg] at hv this

/-- The cells of `s'` are those of `s`, and the buffers of each cell in `s'` are
buffers of the cell in `s`. -/
def BufsSub (s s' : State) : Prop :=
  (∀ a, IsCell s' a ↔ IsCell s a) ∧ ∀ a, IsCell s a → ∀ y ∈ bufsAt s'.heap a, y ∈ bufsAt s.heap a

theorem bufsSub_refl (s : State) : BufsSub s s := ⟨fun _ => Iff.rfl, fun _ _ _ hy => hy⟩

theorem bufsSub_trans {s1 s2 s3 : State} (h1 : BufsSub s1 s2) (h2 : BufsSub s2 s3) :
    BufsSub s1 s3 :=
  ⟨fun a => (h2.1 a).trans (h1.1 a),
    fun a ha y hy => h1.2 a ha y (h2.2 a ((h1.1 a).mpr ha) y hy)⟩

theorem bufsSub_moveOut {s s' : State} {v : Val} (h : OwnInv s) (hm : MoveOut s v s') :
    BufsSub s s' := by
  rcases hm with ⟨rfl, -⟩ | ⟨c, hc, hcz, -, -, rfl⟩
  · exact bufsSub_refl _
  · refine ⟨fun _ => Iff.rfl, fun a ha y hy => ?_⟩
    by_cases e : a = c
    · subst e
      rw [bufsAt_store_self hc hcz (flat_tree _ flat_moved) (by simp)] at hy; cases hy
    · rwa [bufsAt_store_other h ha hc e] at hy

/-- The read of an operand of a part of an owning literal: no UB, a value of the shape,
the invariant, and the value moves out of the state (`MoveOut`). -/
theorem ownOp_safe {tys : Tys} {bd : Body} {s : State} {f : Frame} {c i : Cells}
    (hinv : FrameInv tys bd s f c i) (o : Operand) (k : VTy) (h : OwnOp tys bd i o k) :
    Safe (readOperand o) s fun v s' =>
      ValOk k v ∧ FrameInv tys bd s' f c (i.run o.initOps) ∧ Foot f O s s' ∧ MoveOut s v s' := by
  rcases h with ⟨hkf, hk⟩ | ⟨x, rfl, hx, hfree, hu, ⟨e, he, rfl⟩ | hk⟩
  · refine safe_mono _ s _ _ (safe_and _ s _ _ (opKindM_step (O := O) hinv o k hk) ?_)
      fun _ _ ⟨⟨h1, h2, h3⟩, h4⟩ => ⟨h1, h2, h3, h4⟩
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
        obtain ⟨a, v, k', ha, hv, -, -⟩ := hinv.init y hi hn (vecOf_of_kind hk) (vrefOf_of_kind hk)
          (ownOf_of_kind hk) (fnOf_of_kind hk) (kontOf_of_kind hk) (scpOf_of_kind hk) (tskOf_of_kind hk) (itrOf_of_kind hk) (srefOf_of_kind hk)
        unfold Safe
        rw [run_readOperand_move s f y a v hinv.top (plain_of_inv hinv ha) hv]
        exact Or.inr ⟨a, isCell_top hinv.top ha, lt_of_getElem? hv, hv,
          hinv.notTask ha hv (tskOf_of_kind hk), rfl⟩
      · cases hk
    | Copy p =>
      exact safe_mono _ s _ _ (opKind_safe hinv (.Copy p) k hk) (fun _ _ h =>
        Or.inl ⟨h.1, flat_tree _ (flat_of_valOk h.2 hkf), linIdOf_flat hkf h.2⟩)
    | Const x =>
      exact safe_mono _ s _ _ (opKind_safe hinv (.Const x) k hk) (fun _ _ h =>
        Or.inl ⟨h.1, flat_tree _ (flat_of_valOk h.2 hkf), linIdOf_flat hkf h.2⟩)
  · obtain ⟨a, b, ha, hb, hinv', hft⟩ := move_vec_inv (O := O) hinv x hx (by rw [he]; rfl) hfree hu
    unfold Safe
    rw [run_readOperand_move s f x a _ hinv.top (plain_of_inv hinv ha) hb, run_init_move]
    exact ⟨by rw [he]; exact rfl, hinv', hft, Or.inr ⟨a, isCell_top hinv.top ha, lt_of_getElem? hb, hb,
      hinv.notTask ha hb (tskOf_of_vec he), rfl⟩⟩
  · obtain ⟨a, v, ha, hv, hvk, -, hinv', hft⟩ := move_own_inv (O := O) hinv x hx hk hfree hu
    unfold Safe
    rw [run_readOperand_move s f x a _ hinv.top (plain_of_inv hinv ha) hv, run_init_move]
    exact ⟨hvk, hinv', hft, Or.inr ⟨a, isCell_top hinv.top ha, lt_of_getElem? hv, hv,
      hinv.notTask ha hv (tskOf_of_own hk), rfl⟩⟩

/-- The reads of the operands of an owning literal: values of the shapes, the invariant,
and the values are loose after the values so far. -/
theorem mapM_own {tys : Tys} {bd : Body} {f : Frame} {c : Cells} :
    ∀ (os : List Operand) (ks : List VTy) (i : Cells) (s : State) (pre : List Val),
    FrameInv tys bd s f c i → OwnOps tys bd i os ks → Loose s pre →
    Safe (os.mapM readOperand) s fun vs s' =>
      FrameInv tys bd s' f c (i.run (os.flatMap Operand.initOps)) ∧ Foot f O s s' ∧
      ValOks ks vs ∧ Loose s' (pre ++ vs) ∧ s'.lins = s.lins ∧ BufsSub s s'
  | [], [], i, s, pre, hinv, _, hL => by
    exact safe_pure _ _ _ ⟨by rw [List.flatMap_nil]; exact hinv, foot_refl f s, trivial,
      by simpa using hL, rfl, bufsSub_refl s⟩
  | [], _ :: _, _, _, _, _, h, _ => h.elim
  | _ :: _, [], _, _, _, _, h, _ => h.elim
  | o :: os, k :: ks, i, s, pre, hinv, ⟨ho, hos⟩, hL => by
    rw [List.mapM_cons]
    refine safe_bind _ _ s _ _ (ownOp_safe (O := O) hinv o k ho) ?_
    rintro v s1 ⟨hv, hinv1, hft1, hmo⟩
    refine safe_bind _ _ s1 _ _ (mapM_own os ks _ s1 (pre ++ [v]) hinv1 hos
      (loose_moveOut hinv.own hL hmo)) ?_
    rintro vs s2 ⟨hinv2, hft2, hvs, hL2, hl2, hb2⟩
    exact safe_pure _ _ _ ⟨by simpa [Cells.run, List.foldl_append] using hinv2,
      foot_trans hft1 hft2, ⟨hv, hvs⟩, by simpa using hL2, hl2.trans (lins_moveOut hmo),
      bufsSub_trans (bufsSub_moveOut hinv.own hmo) hb2⟩

/-- A tuple or struct value of loose parts with parts to a depth of at most
`flatDepth - 1`... is loose: its buffers are those of the parts (stage O2). -/
theorem loose_agg {s : State} {vs : List Val} {W : Val} {d : Nat} (hL : Loose s vs)
    (hd : ∀ x ∈ vs, OwnD d x) (hdf : d ≤ flatDepth)
    (hW : ∀ n, treeBufs s.heap (n + 1) W = treeBufsL s.heap n vs) (hid : linIdOf W = none) :
    Loose s [W] := by
  obtain ⟨bx, hbx, hn, hd', ho, hcp, -, hfl⟩ := hL
  have h1 : treeBufsL s.heap (2 * flatDepth + 1) vs = some bx :=
    ownD_treeL s.heap treeDepth d _ vs bx hd hbx hfl.flat (by omega)
  have h2 : treeBufs s.heap treeDepth W = some bx := by
    rw [show treeDepth = 2 * flatDepth + 1 + 1 by simp [treeDepth], hW]; exact h1
  have h3 : treeBufsL s.heap treeDepth [W] = some bx := by
    simpa using treeBufsL_snoc' s.heap treeDepth [] W [] bx (by simp [treeBufsL]) h2
  exact ⟨bx, h3, hn, hd', ho, hcp, looseIds_nil_ids (by simp [linIds, hid]), hfl⟩

/-- Not a linear struct shape. -/
def VTy.notLin : VTy → Bool
  | .lin _ _ => false
  | _ => true

/-- An rvalue for an owning local of shape `k` (stage O2): a tuple or struct literal
whose parts are flat values or moves of whole `Vec` and owning locals, or a move of a
whole owning local of the shape that is not linear. -/
def OwnRv (tys : Tys) (bd : Body) (i : Cells) : Rvalue → VTy → Prop
  | .Aggregate .Tuple ops, .tuple ks => OwnOps tys bd i ops.toList ks
  | .Aggregate (.Struct t) ops, .strct a ks =>
    vtyOf tys 16 (.mk t []) = some (.strct a ks) ∧ OwnOps tys bd i ops.toList ks
  | .Use (.Move ⟨x, px⟩), k =>
    px = #[] ∧ i.has x = true ∧ freeOf (targets tys bd) i x = true ∧ upvarL bd x = false ∧
      ownOf tys bd x = some k ∧ k.notLin = true
  | _, _ => False

theorem linIdOf_valOk_notLin {k : VTy} {v : Val} (hk : k.isAgg = true) (hl : k.notLin = true)
    (hv : ValOk k v) : linIdOf v = none := by
  cases k <;> simp [VTy.isAgg, VTy.notLin] at hk hl <;> cases v <;> simp_all [ValOk, linIdOf]

/-- An rvalue of `OwnRv`: no UB, a value of the shape with no linear id, loose, the
invariant with the init ops of the rvalue, and a footprint in the frame. -/
theorem ownRv_step (env : Env) {tys : Tys} {bd : Body} {s : State} {f : Frame} {c i : Cells}
    (htys : env.tys = tys) (hinv : FrameInv tys bd s f c i) (rv : Rvalue) (k : VTy)
    (hk : k.isAgg = true ∧ k.depth ≤ flatDepth ∧ k.ownOk = true) (h : OwnRv tys bd i rv k) :
    Safe (evalRvalue env rv) s fun v s' =>
      ValOk k v ∧ linIdOf v = none ∧ Loose s' [v] ∧
        FrameInv tys bd s' f c (i.run rv.initOps) ∧ Foot f O s s' ∧ s'.lins = s.lins ∧
        BufsSub s s' := by
  obtain ⟨hka, hkd, hko⟩ := hk
  cases rv with
  | Aggregate ak ops =>
    cases ak with
    | Tuple =>
      cases k <;> try (simp [OwnRv] at h; done)
      rename_i ks
      simp only [OwnRv] at h
      simp only [evalRvalue]
      refine safe_bind _ _ s _ _ (mapM_own (O := O) ops.toList ks i s [] hinv h (loose_nil s)) ?_
      rintro vs s1 ⟨hinv1, hf1, hvs, hL1, hl1, hb1⟩
      refine safe_pure _ _ _ ⟨hvs, rfl, loose_agg (d := depths ks) (by simpa using hL1)
        (ownD_of_valOks ks vs hko hvs) (by simp [VTy.depth] at hkd; omega)
        (fun n => by simp [treeBufs]) rfl, hinv1, hf1, hl1, hb1⟩
    | Struct t =>
      cases k <;> try (simp [OwnRv] at h; done)
      rename_i a ks
      simp only [OwnRv] at h
      obtain ⟨heq, h⟩ := h
      obtain ⟨args, d, ht, hd, hl⟩ := vtyOf_strct heq
      subst htys
      simp only [evalRvalue]
      refine safe_bind _ _ s _ _ (mapM_own (O := O) ops.toList ks i s [] hinv h (loose_nil s)) ?_
      rintro vs s1 ⟨hinv1, hf1, hvs, hL1, hl1, hb1⟩
      unfold Safe
      simp only [run_bind, adtOf, ht, hd, hl, Bool.false_eq_true, ↓reduceIte, run_pure]
      exact ⟨⟨rfl, rfl, hvs⟩, rfl, loose_agg (d := depths ks) (by simpa using hL1)
        (ownD_of_valOks ks vs hko hvs) (by simp [VTy.depth] at hkd; omega)
        (fun n => by simp [treeBufs]) rfl, hinv1, hf1, hl1, hb1⟩
    | _ => cases k <;> simp [OwnRv] at h
  | Use o =>
    cases o with
    | Move p =>
      obtain ⟨x, px⟩ := p
      simp only [OwnRv] at h
      obtain ⟨hp, hx, hfree, hu, hok, hnl⟩ := h
      subst hp
      obtain ⟨a, v, ha, hv, hvk, -, hinv', hft⟩ := move_own_inv (O := O) hinv x hx hok hfree hu
      simp only [evalRvalue]
      unfold Safe
      rw [run_readOperand_move s f x a _ hinv.top (plain_of_inv hinv ha) hv]
      have hmo : MoveOut s v (storeCell s a .moved) := Or.inr ⟨a, isCell_top hinv.top ha,
        lt_of_getElem? hv, hv, hinv.notTask ha hv (tskOf_of_own hok), rfl⟩
      have hL := loose_moveOut hinv.own (loose_nil s) hmo
      refine ⟨hvk, linIdOf_valOk_notLin hka hnl hvk, by simpa using hL, ?_, hft, rfl,
        bufsSub_moveOut hinv.own hmo⟩
      show FrameInv tys bd _ f c (i.run (Operand.initOps (.Move ⟨x, #[]⟩)))
      rw [run_init_move]; exact hinv'
    | _ => cases k <;> simp [OwnRv] at h
  | _ => cases k <;> simp [OwnRv] at h

/-- The store of a value `w` of the owning shape `k` with the buffers `bx` to the cell of
an owning local `l`, after the drop of its old value, keeps the frame invariant, and `l`
has a value after it. No cell owns a buffer of `bx` (stage O2). -/
theorem store_own_inv {tys : Tys} {bd : Body} {s : State} {f : Frame} {c i : Cells}
    (h : FrameInv tys bd s f c i) (l : LocalId) (b : Addr) (hb : f.cells[l]? = some (some b))
    (k : VTy) (hk : ownOf tys bd l = some k) (hsz : l < i.size)
    (hit : itrFree tys bd i l = true) (w : Val) (hw : ValOk k w)
    (hwl : linIdOf w = none) (bx : List Addr)
    (hx : treeBufs s.heap treeDepth w = some bx) (hn : bx.Nodup)
    (hd : ∀ a', IsCell s a' → ∀ y ∈ bx, y ∉ bufsAt s.heap a')
    (ho : ∀ y ∈ bx, ¬ IsCell s y ∧ y < s.heap.size ∧ s.kept.getD y false = false)
    (hcp : ∀ y ∈ bx, s.capture.getD y false = false)
    (hfx : BufsFlat s bx) :
    FrameInv tys bd (storeCell (dropBufs s.heap s b) b w) f c (i.run (setOps l)) := by
  have hfr := freed_dropBufs s.heap s b
  have hbsz : b < s.heap.size := addr_lt h hb
  have hcb : IsCell s b := isCell_top h.top hb
  -- A cell of a frame is not a buffer of `b`.
  have hnB : ∀ x, IsCell s x → x ∉ bufsAt s.heap b := fun x hx hm => (h.own.out b x hcb hm).1 hx
  have hSo : ∀ y, y ≠ b → y ∉ bufsAt s.heap b →
      (storeCell (dropBufs s.heap s b) b w).heap[y]? = s.heap[y]? := by
    intro y hy hyB
    rw [storeCell_heap, hfr.2.2 y]
    simp [Ne.symm hy, not_mem_dropAt hyB]
  have hSb : (storeCell (dropBufs s.heap s b) b w).heap[b]? = some (some w) := by
    rw [storeCell_heap, hfr.2.1]; simp [hbsz]
  have hSk : (storeCell (dropBufs s.heap s b) b w).kept = s.kept := by
    show (dropBufs s.heap s b).kept = s.kept
    rw [hfr.1]
  have hSf : (storeCell (dropBufs s.heap s b) b w).frames = s.frames := by
    show (dropBufs s.heap s b).frames = s.frames
    rw [hfr.1]
  have hSz : (storeCell (dropBufs s.heap s b) b w).heap.size = s.heap.size := by
    simp [storeCell, hfr.2.1]
  -- The other cells of the frame keep their values.
  have hcell : ∀ (x : LocalId) (a : Addr), f.cells[x]? = some (some a) → x ≠ l →
      (storeCell (dropBufs s.heap s b) b w).heap[a]? = s.heap[a]? := by
    intro x a hx ne
    exact hSo a (fun e' => ne (h.distinct x l a hx (e' ▸ hb))) (hnB a (isCell_top h.top hx))
  refine ⟨?_, h.noEnv, ?_, h.distinct, h.cell, ?_, ?_, ?_, by rw [size_run]; exact h.fsz,
    by rw [size_run]; exact h.csz, ?_, ?_, ?_, ?_, ?_,
    h.konts.keep (fun x hx hkx => ?_) (fun _ _ _ => rfl) (fun x a hx hkx ha => ?_)
      (by simp [storeCell, conts_dropBufs]),
    h.scps.keep (fun x hx hkx => ?_) (fun _ _ _ => rfl) (fun x a hx hkx ha => ?_)
      (ScopesKeep.of_eq (by simp [storeCell, scopes_dropBufs]) (by simp [storeCell, cur_dropBufs])),
    h.tsks.keep (fun x hx hkx => ?_) (fun _ _ => rfl) (fun x a hkx ha => ?_) (fun _ _ hc => hc)
      (ScopesKeep.of_eq (by simp [storeCell, scopes_dropBufs]) (by simp [storeCell, cur_dropBufs])),
    lent_mono h.lent (TailSub.of_eq (by rw [hSf])) rfl (fun _ _ => rfl), ?_, ?_,
    srefs_frame h (fun r hr hv => by
        have ne : r ≠ l := fun e' => by subst e'; rw [srefOf_of_own hk] at hv; cases hv
        rw [has_setOps i l r hsz] at hr
        simp only [Ne.symm ne, ↓reduceIte] at hr
        exact ⟨hr, rfl, fun a ha => keeps_of_eq (hcell r a ha ne)⟩)
      (fun _ _ hx => .inl hx)
      (fun x hx => by
        have hxb : x ≠ b := fun e' => by rw [e', h.own.capC b hcb] at hx; cases hx
        have hxB : x ∉ bufsAt s.heap b := fun hm => by rw [h.own.capB b x hcb hm] at hx; cases hx
        refine ⟨keeps_of_eq (hSo x hxb hxB), ?_⟩
        show (dropBufs s.heap s b).capture.getD x false = true
        rw [hfr.1]; exact hx)
      (fun _ b' hb' hnf _ => bufKeep_drop h.own hcb hb'.isCell (fun e' => hnf l (e' ▸ hb)) hSo)
      (fun _ b' hb' => by simpa only [forkHeld_storeCell, forkHeld_dropBufs] using hb'),
    kmall_of h.kmall (by simp [storeCell, conts_dropBufs]) (by simp [storeCell, cur_dropBufs])
      fun x a k' hx hv => by
        by_cases ne : x = l
        · subst ne; rw [hb] at hx; cases hx; rw [hSb] at hv; cases hv
          exact absurd rfl (noKont_of_own hk hw k')
        · exact ⟨hx, by rw [← hcell x a hx ne]; exact hv⟩⟩
  · obtain ⟨fs, hfs⟩ := h.top; exact ⟨fs, by rw [hSf]; exact hfs⟩
  · intro x a hx
    rw [hSk]
    obtain ⟨hk', v, hv, hcv⟩ := h.live x a hx
    by_cases ex : x = l
    · subst ex
      rw [hb] at hx; cases hx
      exact ⟨hk', w, hSb, .inr (.inr (.inl ⟨k, hk, hw⟩))⟩
    · exact ⟨hk', v, by rw [hcell x a hx ex]; exact hv, hcv⟩
  · intro x hx hn hvn hvr ho hf hkt hsct htkt hitr hsr
    have ne : x ≠ l := fun e' => by subst e'; rw [hk] at ho; cases ho
    rw [has_setOps i l x hsz] at hx
    simp only [Ne.symm ne, ↓reduceIte] at hx
    obtain ⟨a, v, k', ha, hv, hk', hvk⟩ := h.init x hx hn hvn hvr ho hf hkt hsct htkt hitr hsr
    exact ⟨a, v, k', ha, by rw [hcell x a ha ne]; exact hv, hk', hvk⟩
  · intro r hr hrk
    have ne : r ≠ l := fun e' => by
      subst e'
      obtain ⟨k', hk'⟩ := Option.isSome_iff_exists.mp hrk
      rw [ownOf_of_ref hk'] at hk; cases hk
    rw [has_setOps i l r hsz] at hr
    simp only [Ne.symm ne, ↓reduceIte] at hr
    obtain ⟨a, v, ha, hv, hra⟩ := h.refs r hr hrk
    refine ⟨a, v, ha, by rw [hcell r a ha ne]; exact hv,
      refAt_frame hra (.of_eq (by rw [hSf])) (fun _ _ => rfl) (fun x b' hb' => Or.inl hb') ?_ ?_ ?_⟩
    · intro b' _ _ hnf ⟨w, hw, x, hx⟩
      refine keeps_of_eq (hSo b' (fun e' => hnf l (e' ▸ hb)) (hnB b' ?_))
      exact .inl ⟨w, List.mem_of_mem_tail hw, x, hx⟩
    · intro x _ a k' hx hk'
      have nx : x ≠ l := fun e' => by subst e'; rw [ownOf_of_kind hk'] at hk; cases hk
      exact keeps_of_eq (hcell x a hx nx)
    · intro hre b' hl _
      exact bufKeep_drop h.own hcb (hl.isCell h.top)
        (Ne.symm (hl.ne_itr hb (fun x y h1 h2 => h.distinct x l y h1 h2) hit hr hre)) hSo
  · rw [hSk, hSz]; exact h.ksz
  · exact own_store_drop h.own hcb hbsz hx hn hd ho hcp (linOk_none hwl) hfx (kontV_of_own hk hw)
  · intro x hx hvx
    by_cases ex : x = l
    · subst ex; obtain ⟨e', he'⟩ := Option.isSome_iff_exists.mp hvx
      rw [vecOf_of_own hk] at he'; cases he'
    · rw [has_setOps i l x hsz] at hx
      simp only [Ne.symm ex, ↓reduceIte] at hx
      obtain ⟨a, b', ha, hv⟩ := h.vecs x hx hvx
      exact ⟨a, b', ha, by rw [hcell x a ha ex]; exact hv⟩
  · intro r hr hv
    have ne : r ≠ l := fun e' => by subst e'; rw [vrefOf_of_own hk] at hv; cases hv
    rw [has_setOps i l r hsz] at hr
    simp only [Ne.symm ne, ↓reduceIte] at hr
    obtain ⟨ar, v, har, hv', hra⟩ := h.vrefs r hr hv
    rcases hra with ⟨e1, x, b1, ps, hre, hxt, hxe, rfl, hxc⟩ | hbl
    rotate_left
    · refine ⟨ar, v, har, by rw [hcell r ar har ne]; exact hv',
        .inr (hbl.keepAt (.of_eq (by rw [hSf])) (fun x b' hx => .inl hx) ?_)⟩
      intro b' u hnf _ ⟨w, hw, y, hy⟩
      exact hSo b' (fun e' => hnf l (e' ▸ hb))
        (hnB b' (.inl ⟨w, List.mem_of_mem_tail hw, y, hy⟩))
    refine ⟨ar, .ref ⟨b1, ps⟩, har, by rw [hcell r ar har ne]; exact hv',
      .inl ⟨e1, x, b1, ps, hre, hxt, hxe, rfl, ?_⟩⟩
    rcases hxc with hc | ⟨hc, hb1⟩
    · exact .inl hc
    · refine .inr ⟨hc, fun hxi => ?_⟩
      by_cases ex : x = l
      · subst ex; rw [hb] at hc; cases hc
        exact ⟨w, hSb, heavyPart_own hk hw hxe (vrefOf_heavy hre).vecPart⟩
      · rw [has_setOps i l x hsz] at hxi
        simp only [Ne.symm ex, ↓reduceIte] at hxi
        exact (hb1 hxi).of_eq (hcell x b1 hc ex)
  · intro x k' hx ho
    by_cases ne : x = l
    · subst ne; rw [hk] at ho; cases ho
      exact ⟨b, w, hb, hSb, hw, linLive_none hwl⟩
    rw [has_setOps i l x hsz] at hx
    simp only [Ne.symm ne, ↓reduceIte] at hx
    obtain ⟨a, v, ha, hv, hvk, hlv⟩ := h.owns x k' hx ho
    exact ⟨a, v, ha, by rw [hcell x a ha ne]; exact hv, hvk, linLive_of_eq (by simp [lins_dropBufs, storeCell]) hlv⟩
  · intro x hx ho
    have ne : x ≠ l := fun e' => by subst e'; rw [fnOf_of_own hk] at ho; cases ho
    rw [has_setOps i l x hsz] at hx
    simp only [Ne.symm ne, ↓reduceIte] at hx
    obtain ⟨a, v, ha, hv, hvk, hko⟩ := h.fns x hx ho
    refine ⟨a, v, ha, by rw [hcell x a ha ne]; exact hv, hvk,
      hko.mono (fun _ y _ _ _ _ hy hya => ⟨hya, has_setOps_mono hsz hy⟩) fun _ _ ac hC =>
        hC.keep (fun hcf => ⟨keeps_of_eq ?_, ?_⟩) (fun y hy1 hy2 => ⟨rfl, fun b' hb' hyi hold => ?_⟩)
          (.of_eq (by rw [hSf])) (fun x b' hx => .inl hx) ?_⟩
    · refine hSo ac (fun e' => ?_) fun hm => ?_
      · rw [e', h.own.capC b hcb] at hcf; cases hcf
      · rw [h.own.capB b ac hcb hm] at hcf; cases hcf
    · show (dropBufs s.heap s b).capture.getD ac false = true
      rw [hfr.1]; exact hcf
    · by_cases ey : y = l
      · subst ey; rw [vecOf_of_own hk] at hy2; cases hy2
      · rw [has_setOps i l y hsz] at hyi
        simp only [Ne.symm ey, ↓reduceIte] at hyi
        obtain ⟨u, hu⟩ := hold hyi
        exact ⟨u, by rw [hcell y b' hb' ey]; exact hu⟩
    · intro b' hnf ⟨w, hw, y, hy⟩ _
      refine keeps_of_eq ?_
      exact hSo b' (fun e' => hnf l (e' ▸ hb))
        (hnB b' (.inl ⟨w, List.mem_of_mem_tail hw, y, hy⟩))
  · have ne : x ≠ l := fun e' => by subst e'; rw [kontOf_of_own hk] at hkx; cases hkx
    rw [has_setOps i l x hsz] at hx
    simpa [Ne.symm ne] using hx
  · have ne : x ≠ l := fun e' => by subst e'; rw [kontOf_of_own hk] at hkx; cases hkx
    exact keeps_of_eq (hcell x a ha ne)
  · have ne : x ≠ l := fun e' => by subst e'; rw [scpOf_of_own hk] at hkx; cases hkx
    rw [has_setOps i l x hsz] at hx
    simpa [Ne.symm ne] using hx
  · have ne : x ≠ l := fun e' => by subst e'; rw [scpOf_of_own hk] at hkx; cases hkx
    exact keeps_of_eq (hcell x a ha ne)
  · have ne : x ≠ l := fun e' => by subst e'; rw [tskOf_of_own hk] at hkx; cases hkx
    rw [has_setOps i l x hsz] at hx
    simpa [Ne.symm ne] using hx
  · have ne : x ≠ l := fun e' => by subst e'; rw [tskOf_of_own hk] at hkx; cases hkx
    exact keeps_of_eq (hcell x a ha ne)
  · intro x a v k' hx hv hk' hf
    by_cases ne : x = l
    · subst ne; rw [kindOf_of_own hk] at hk'; cases hk'
    · rw [hcell x a hx ne] at hv; exact h.flatv x a v k' hx hv hk' hf
  · refine itrs_frame h (.of_eq (by rw [hSf])) (fun r hr hv => ?_) (fun _ _ hx => .inl hx)
      fun b' _ hnf ⟨w, hw, x, hx⟩ => keeps_of_eq (hSo b' (fun e' => hnf l (e' ▸ hb))
        (hnB b' (.inl ⟨w, List.mem_of_mem_tail hw, x, hx⟩)))
    have ne : r ≠ l := fun e' => by subst e'; rw [itrOf_of_own hk] at hv; cases hv
    rw [has_setOps i l r hsz] at hr
    simp only [Ne.symm ne, ↓reduceIte] at hr
    exact ⟨hr, rfl, fun a ha => keeps_of_eq (hcell r a ha ne), fun x hx => ⟨rfl, fun a ha _ =>
      keeps_of_eq (hcell x a ha fun e' => itrFree_spec hit r hr hv (e' ▸ hx))⟩⟩

theorem treeBufs_of_loose1 {s : State} {v : Val} (hL : Loose s [v]) :
    ∃ bx, treeBufs s.heap treeDepth v = some bx ∧ bx.Nodup ∧
      (∀ a, IsCell s a → ∀ y ∈ bx, y ∉ bufsAt s.heap a) ∧
      (∀ y ∈ bx, ¬ IsCell s y ∧ y < s.heap.size ∧ s.kept.getD y false = false) ∧
      (∀ y ∈ bx, s.capture.getD y false = false) ∧ BufsFlat s bx := by
  obtain ⟨bx, hbx, hn, hd, ho, hcp, -, hfl⟩ := hL
  obtain ⟨a, b, ha, hb, rfl⟩ := treeBufsL_cons _ _ v [] bx hbx
  simp only [treeBufsL, Option.some.injEq] at hb
  subst hb
  simp only [List.append_nil] at *
  exact ⟨a, ha, hn, hd, ho, hcp, hfl⟩

/-- An assignment of an rvalue of `OwnRv` to a whole owning local with a cell (stage
O2): no UB, the frame invariant with the init ops of the statement, and a footprint in
the frame and the buffers of its cells. -/
theorem own_assign_step (env : Env) {tys : Tys} {bd : Body} {s : State} {f : Frame}
    {c i : Cells} (htys : env.tys = tys) (hinv : FrameInv tys bd s f c i) (l : LocalId)
    (rv : Rvalue) (hcl : c.has l = true) (hsz : l < i.size) (hu : upvarL bd l = false)
    (k : VTy) (hk : ownOf tys bd l = some k) (h : OwnRv tys bd i rv k)
    (hit : itrFree tys bd (i.run rv.initOps) l = true)
    (hO : ∀ (l : LocalId) (a : Addr), f.cells[l]? = some (some a) → ∀ x ∈ bufsAt s.heap a, O x) :
    Safe (execStmt env bd (.Assign ⟨l, #[]⟩ rv)) s fun _ s' =>
      FrameInv tys bd s' f c (i.run (StmtKind.initOps (.Assign ⟨l, #[]⟩ rv))) ∧
        Foot f O s s' := by
  have e1 : StateT.run (ExceptT.run (execStmt env bd (.Assign ⟨l, #[]⟩ rv))) s =
      StateT.run (ExceptT.run (evalRvalue env rv >>= fun v =>
        evalPlace ⟨l, #[]⟩ >>= fun p => load p >>= fun old => dropVal old >>= fun _ =>
          store p v)) s := rfl
  have hops : StmtKind.initOps (.Assign ⟨l, #[]⟩ rv) = rv.initOps ++ setOps l := by
    simp [StmtKind.initOps, Place.writeOps]
  rw [hops, show i.run (rv.initOps ++ setOps l) = (i.run rv.initOps).run (setOps l) by
    simp only [Cells.run, List.foldl_append]]
  refine (safe_congr _ _ s _ e1).mpr ?_
  have hks := ownOf_spec hk
  refine safe_bind _ _ s _ _ (ownRv_step (O := O) env htys hinv rv k
    ⟨hks.1, hks.2.2.1, hks.2.2.2⟩ h) ?_
  rintro v s1 ⟨hvk, hwl, hL1, hinv1, hf1, -, hb1⟩
  obtain ⟨bx, hx, hn, hd, ho, hcp, hfx⟩ := treeBufs_of_loose1 hL1
  obtain ⟨al, hal⟩ := hinv1.cell l hcl
  obtain ⟨-, old, hold, hco⟩ := hinv1.live l al hal
  have hcl1 : IsCell s1 al := isCell_top hinv1.top hal
  have hfr := freed_dropBufs s1.heap s1 al
  have ho2 : (dropBufs s1.heap s1 al).heap[al]? = some (some old) := by
    rw [hfr.2.2 al]
    have : al ∉ bufsAt s1.heap al := fun hm => (hinv1.own.out al al hcl1 hm).1 hcl1
    simp [not_mem_dropAt this]
    exact hold
  unfold Safe
  simp only [run_bind, evalPlace, deepFuel_succ,
    run_evalPlace_local s1 f l al 99999 hinv1.top (plain_of_inv hinv1 hal),
    run_load s1 al old hold, run_dropVal_cell s1 al old hinv1.own hcl1 hold
      (hco.notTask (tskOf_of_own hk)),
    run_store_cell _ al old v ho2]
  have hO1 : ∀ y ∈ bufsAt s1.heap al, O y := by
    intro y hy
    have hcs : IsCell s al := (hb1.1 al).mp hcl1
    have hals : f.cells[l]? = some (some al) := hal
    exact hO l al hals y (hb1.2 al hcs y hy)
  refine ⟨store_own_inv hinv1 l al hal k hk (by rw [size_run]; exact hsz) hit v hvk hwl bx hx hn hd
      ho hcp hfx,
    foot_trans hf1 (foot_trans (foot_dropBufs f s1 al hO1) (foot_storeCell f _ l al _ hal))⟩

/-! The checks of stage O2. -/

/-- The check of `OwnOp`. -/
def ownOpB (tys : Tys) (bd : Body) (i : Cells) (o : Operand) (k : VTy) : Bool :=
  (decide k.flat && opKindM tys bd i o == some k) ||
  (match o with
   | .Move ⟨x, px⟩ =>
     px.isEmpty && i.has x && freeOf (targets tys bd) i x && !upvarL bd x &&
       ((match vecOf tys bd x with
         | some e => k == .vec e
         | none => false) || ownOf tys bd x == some k)
   | _ => false)

/-- The check of `OwnOps`. -/
def ownOpsB (tys : Tys) (bd : Body) : Cells → List Operand → List VTy → Bool
  | _, [], [] => true
  | i, o :: os, k :: ks => ownOpB tys bd i o k && ownOpsB tys bd (i.run o.initOps) os ks
  | _, _, _ => false

/-- The check of `OwnRv`. -/
def ownRvB (tys : Tys) (bd : Body) (i : Cells) : Rvalue → VTy → Bool
  | .Aggregate .Tuple ops, .tuple ks => ownOpsB tys bd i ops.toList ks
  | .Aggregate (.Struct t) ops, .strct a ks =>
    vtyOf tys 16 (.mk t []) == some (.strct a ks) && ownOpsB tys bd i ops.toList ks
  | .Use (.Move ⟨x, px⟩), k =>
    px.isEmpty && i.has x && freeOf (targets tys bd) i x && !upvarL bd x &&
      ownOf tys bd x == some k && k.notLin
  | _, _ => false

/-- An assignment of the fragment to a whole owning local (stage O2). -/
def ownAssignOk (tys : Tys) (bd : Body) (i : Cells) (l : LocalId) (rv : Rvalue) : Bool :=
  match ownOf tys bd l with
  | some k => ownRvB tys bd i rv k && itrFree tys bd (i.run rv.initOps) l
  | none => false

theorem ownOpB_sound {tys : Tys} {bd : Body} {i : Cells} {o : Operand} {k : VTy}
    (h : ownOpB tys bd i o k = true) : OwnOp tys bd i o k := by
  simp only [ownOpB, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with h | h
  · exact .inl h
  · split at h
    · rename_i x px
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at h
      obtain ⟨⟨⟨⟨hp, hx⟩, hfree⟩, hu⟩, hv⟩ := h
      have hp' : px = #[] := by simpa using hp
      subst hp'
      refine .inr ⟨x, rfl, hx, hfree, hu, ?_⟩
      rcases hv with hv | hv
      · split at hv
        · rename_i e he; exact .inl ⟨e, he, by simpa using hv⟩
        · cases hv
      · exact .inr hv
    · cases h

theorem ownOpsB_sound {tys : Tys} {bd : Body} :
    ∀ (i : Cells) (os : List Operand) (ks : List VTy), ownOpsB tys bd i os ks = true →
      OwnOps tys bd i os ks
  | _, [], [], _ => trivial
  | i, o :: os, k :: ks, h => by
    simp only [ownOpsB, Bool.and_eq_true] at h
    exact ⟨ownOpB_sound h.1, ownOpsB_sound _ os ks h.2⟩
  | _, [], _ :: _, h | _, _ :: _, [], h => by simp [ownOpsB] at h

theorem ownRvB_sound {tys : Tys} {bd : Body} {i : Cells} {rv : Rvalue} {k : VTy}
    (h : ownRvB tys bd i rv k = true) : OwnRv tys bd i rv k := by
  cases rv with
  | Aggregate ak ops =>
    cases ak with
    | Tuple =>
      cases k <;> try (simp [ownRvB] at h; done)
      exact ownOpsB_sound _ _ _ h
    | Struct t =>
      cases k <;> try (simp [ownRvB] at h; done)
      simp only [ownRvB, Bool.and_eq_true, beq_iff_eq] at h
      exact ⟨h.1, ownOpsB_sound _ _ _ h.2⟩
    | _ => cases k <;> simp [ownRvB] at h
  | Use o =>
    cases o with
    | Move p =>
      obtain ⟨x, px⟩ := p
      simp only [ownRvB, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h
      obtain ⟨⟨⟨⟨⟨hp, hx⟩, hfree⟩, hu⟩, hok⟩, hnl⟩ := h
      exact ⟨by simpa using hp, hx, hfree, hu, hok, hnl⟩
    | _ => cases k <;> simp [ownRvB] at h
  | _ => cases k <;> simp [ownRvB] at h

theorem ownAssignOk_sound {tys : Tys} {bd : Body} {i : Cells} {l : LocalId} {rv : Rvalue}
    (h : ownAssignOk tys bd i l rv = true) :
    ∃ k, ownOf tys bd l = some k ∧ OwnRv tys bd i rv k ∧
      itrFree tys bd (i.run rv.initOps) l = true := by
  unfold ownAssignOk at h
  split at h
  · rename_i k hk; simp only [Bool.and_eq_true] at h; exact ⟨k, hk, ownRvB_sound h.1, h.2⟩
  · cases h
