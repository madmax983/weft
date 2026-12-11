/-
Writes through references (Track M, stage M6 part 3, `docs/plan/lean-soundness.md`
4.4c).

`(*r).ps = rv`: `r` is a whole reference local with a value, its target shape `k0`
is a unique shape (no enum), `ps` names a part of shape `kf`, and `rv` gives a value
of shape `kf`. The value of `r` is a reference to the part at path `qs` of cell `b`
(M6 part 5: `qs` is not empty for a reference to a part), so the write changes the
part at path `qs ++ ps` of `b`. Cell `b` can be a cell of a frame below. The root
shape of `b` is unique and flat (`RefAt`), so the cell keeps a value of the root
shape (`valOk_set`, `Keeps`), and the frame invariant and the footprint hold
(`deref_assign_step`).
-/
import Weft.Safety.RefStmt

namespace Weft.Safety

open Weft.Sem Weft.IR

variable {O : Addr → Prop}

/-- A store to a path of a cell whose value has the path. -/
theorem run_store_path (s : State) (b : Addr) (w w' v : Val) (p : List Nat)
    (hw : s.heap[b]? = some (some w)) (hs : w.set? p v = some w') :
    StateT.run (ExceptT.run (store ⟨b, p⟩ v)) s = (.ok (), storeCell s b w') := by
  unfold store
  simp only [run_bind, run_get, hw, hs]
  rfl

theorem refKindOf_depth {tys : Tys} {bd : Body} {r : LocalId} {k : VTy}
    (h : refKindOf tys bd r = some k) : k.flat := by
  unfold refKindOf at h
  split at h
  · split at h
    · split at h
      · split at h
        · cases h; assumption
        · cases h
      · cases h
    · cases h
  · cases h

/-- A store of a value of a unique flat shape `k` to a cell with a value of shape
`k`: each cell keeps its value or its shape. -/
theorem keeps_storeCell {s : State} {b : Addr} {k : VTy} {w v : Val}
    (hs : k.uniq = true ∧ k.flat)
    (hw : s.heap[b]? = some (some w)) (hwk : ValOk k w) (hvk : ValOk k v) (x : Addr) :
    Keeps s (storeCell s b v) x := by
  have hb : b < s.heap.size := lt_of_getElem? hw
  by_cases e : b = x
  · subst e
    exact Or.inr ⟨k, w, v, hs, hw, by rw [heap_storeCell s b b v hb]; simp, hwk, hvk⟩
  · exact Or.inl (by rw [heap_storeCell s b x v hb]; simp [e])

/-- The footprint of a shape-keeping store. -/
theorem foot_shape (f : Frame) {s : State} {b : Addr} {k : VTy} {w v : Val}
    (hs : k.uniq = true ∧ k.flat) (hw : s.heap[b]? = some (some w))
    (hwk : ValOk k w) (hvk : ValOk k v) : Foot f O s (storeCell s b v) :=
  ⟨by simp [storeCell], fun x _ _ _ => ⟨keeps_storeCell hs hw hwk hvk x, rfl⟩, rfl,
    calm_same rfl rfl⟩

/-- The check of a write through a reference: `(*r).ps = rv`, where `r` has a cell
and a value after `rv`, its target shape `k0` is a unique shape, `ps` names a part of
shape `kf`, and `rv` gives a value of shape `kf`. -/
def derefAssignOk (tys : Tys) (bd : Body) (c i : Cells) (p : Place) (rv : Rvalue) : Bool :=
  match p.proj.toList with
  | .Deref .Ref :: rest =>
    c.has p.local && (i.run rv.initOps).has p.local &&
      (match refKindOf tys bd p.local with
       | some k0 => k0.uniq &&
         (match projKind (.ty k0) rest with
          | some kf => rvKindM tys bd i rv == some kf
          | none => false)
       | none => false)
  | _ => false

theorem derefAssignOk_spec {tys : Tys} {bd : Body} {c i : Cells} {p : Place} {rv : Rvalue}
    (h : derefAssignOk tys bd c i p rv = true) :
    ∃ rest, p.proj.toList = .Deref .Ref :: rest ∧ c.has p.local = true ∧
      (i.run rv.initOps).has p.local = true ∧
      ∃ k0 kf, refKindOf tys bd p.local = some k0 ∧ k0.uniq = true ∧
        projKind (.ty k0) rest = some kf ∧ rvKindM tys bd i rv = some kf := by
  unfold derefAssignOk at h
  split at h
  · rename_i rest hp
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨hc, hi⟩, hk⟩ := h
    refine ⟨rest, hp, hc, hi, ?_⟩
    cases hr : refKindOf tys bd p.local with
    | none => rw [hr] at hk; cases hk
    | some k0 =>
      rw [hr] at hk
      simp only [Bool.and_eq_true] at hk
      obtain ⟨hu, hk⟩ := hk
      cases hf : projKind (.ty k0) rest with
      | none => rw [hf] at hk; cases hk
      | some kf =>
        rw [hf] at hk
        exact ⟨k0, kf, rfl, hu, hf, by simpa using hk⟩
  · cases h

/-- A write through a reference of `derefAssignOk` has no UB, keeps the frame
invariant, and has the footprint of the frame. -/
theorem deref_assign_step (env : Env) {tys : Tys} {bd : Body} {s : State} {f : Frame}
    {c i : Cells} (htys : env.tys = tys) (hinv : FrameInv tys bd s f c i) (p : Place)
    (rv : Rvalue) (h : derefAssignOk tys bd c i p rv = true) :
    Safe (execStmt env bd (.Assign p rv)) s fun _ s' =>
      FrameInv tys bd s' f c (i.run (StmtKind.initOps (.Assign p rv))) ∧ Foot f O s s' := by
  obtain ⟨rest, hp, hcl, hi1, k0, kf, hk, hu, hkf, hrv⟩ := derefAssignOk_spec h
  obtain ⟨r, ps⟩ := p
  simp only at hp hcl hi1 hk
  have hne : ps.isEmpty = false := by
    cases ps; simp_all
  have e : StateT.run (ExceptT.run (execStmt env bd (.Assign ⟨r, ps⟩ rv))) s =
      StateT.run (ExceptT.run (evalRvalue env rv >>= fun v =>
        evalPlace.go (99999 + 1) ⟨r, ps⟩ >>= fun q => load q >>= fun old =>
          dropVal old >>= fun _ => store q v)) s := rfl
  have hops : i.run (StmtKind.initOps (.Assign ⟨r, ps⟩ rv)) = i.run rv.initOps := by
    simp only [StmtKind.initOps, Place.writeOps, hne, Bool.false_eq_true, ↓reduceIte]
    simp only [Cells.run, List.foldl_append]
    exact run_usesOnly _ _ (usesOnly_readOps _)
  rw [hops]
  refine (safe_congr _ _ s _ e).mpr ?_
  refine safe_bind _ _ s _ _ (rvKindM_step (O := O) env htys hinv rv kf hrv) ?_
  rintro v s1 ⟨hvk, hinv1, hfoot⟩
  obtain ⟨a, u, ha, hu1, hra⟩ := hinv1.refs r hi1 (by rw [hk]; rfl)
  obtain ⟨k', b, ps0, w, kr, hk', rfl, hw, hwk, hpk, hu0, hwhere⟩ := hra
  rw [hk] at hk'; cases hk'
  have hcb : IsCell s1 b := by
    rcases hwhere with ⟨x, -, hx, -⟩ | ⟨-, w0, hw0, l0, hl0⟩
    · exact isCell_top hinv1.top hx
    · exact ⟨w0, List.mem_of_mem_tail hw0, l0, hl0⟩
  have hd : k0.flat := refKindOf_depth hk
  -- The root shape is unique and flat.
  have hr : kr.uniq = true ∧ kr.flat := by
    rcases hu0 with rfl | h
    · simp only [pathKind, Option.some.injEq] at hpk; subst hpk; exact ⟨hu, hd⟩
    · exact h
  obtain ⟨y, hy, hyk⟩ := valOk_path ps0 kr k0 w hwk hpk
  have hwf : Flat w := flat_of_valOk hwk hr.2
  refine safe_bind _ _ s1 _ _ (evalPlace_deref s1 f r a b ps0 w y 99999 hinv1.top
    (plain_of_inv hinv1 ha) hu1 hw hy ps rest hp k0 kf hyk hkf) ?_
  rintro ⟨qa, qp⟩ s2 ⟨rfl, hqa, x, hx, hxk⟩
  simp only at hqa hx
  subst hqa
  obtain ⟨w', hset, hw'k⟩ := valOk_set qp kr w x v kf hr.1 hwk hx hxk hvk
  have hxf : Flat x := data_get qp flatDepth w x hwf hx
  unfold Safe
  simp only [run_bind, run_load_path s2 qa w x qp hw hx, run_dropVal_flat x s2 hxf,
    run_store_path s2 qa w w' v qp hw hset]
  refine ⟨?_, foot_trans hfoot (foot_shape f hr hw hwk hw'k)⟩
  exact inv_keep hinv1 hinv1.top (fun _ y _ => ⟨keeps_storeCell hr hw hwk hw'k y, rfl⟩)
    (by simpa [storeCell] using hinv1.ksz) rfl
    (fun _ _ _ y _ => keeps_storeCell hr hw hwk hw'k y)
    (own_store_flat hinv1.own hcb (lt_of_getElem? hw) (flat_of_valOk hw'k hr.2))

end Weft.Safety
