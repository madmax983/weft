/-
Places with `Field` and `Variant` steps (Track M, stage M5).

A copy of `l.ps`, where `l` is a plain local with a value of shape `k0` and each
step of `ps` is a `Field` or a `Variant`, has no UB: a `Field` step goes into a part
that the shape has, and a `Variant` step on an enum of another variant is a fault.
The value is of the shape that `projKind` gives.
-/
import Weft.Safety.Inv

namespace Weft.Safety
open Weft.Sem Weft.IR

/-- The shape of a place in a path: a value, or the fields of a variant. -/
inductive PK where
  | ty (k : VTy)
  | var (ks : List VTy)

/-- The shape at the end of the projections `r` from a place of shape `pk`: only
`Field` and `Variant` steps. -/
def projKind : PK → List Proj → Option VTy
  | .ty k, [] => some k
  | .ty (.tuple ks), .Field j :: r | .ty (.strct _ ks), .Field j :: r
  | .ty (.lin _ ks), .Field j :: r | .var ks, .Field j :: r =>
    match ks[j]? with
    | some k => projKind (.ty k) r
    | none => none
  | .ty (.enm _ kss), .Variant j :: r =>
    match kss[j]? with
    | some ks => projKind (.var ks) r
    | none => none
  | _, _ => none

/-- A value of the shape of a place. -/
def PKOk : PK → Val → Prop
  | .ty k, w => ValOk k w
  | .var ks, w => ∃ a j ws, w = .enm a j ws ∧ ValOks ks ws

theorem valOks_get : ∀ {ks : List VTy} {vs : List Val} {j : Nat} {k : VTy},
    ValOks ks vs → ks[j]? = some k → ∃ x, vs[j]? = some x ∧ ValOk k x
  | [], _, _, _, _, h => by cases h
  | _ :: _, [], _, _, h, _ => h.elim
  | k' :: ks, v :: vs, 0, k, h, hk => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
    subst hk
    exact ⟨v, rfl, h.1⟩
  | k' :: ks, v :: vs, j + 1, k, h, hk => by
    simp only [List.getElem?_cons_succ] at hk ⊢
    exact valOks_get h.2 hk

theorem variantOk_get : ∀ {kss : List (List VTy)} {j : Nat} {vs : List Val} {ks : List VTy},
    VariantOk kss j vs → kss[j]? = some ks → ValOks ks vs
  | [], _, _, _, h, _ => h.elim
  | ks' :: kss, 0, vs, ks, h, hk => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
    subst hk; exact h
  | ks' :: kss, j + 1, vs, ks, h, hk => by
    simp only [List.getElem?_cons_succ] at hk
    exact variantOk_get (kss := kss) (j := j) h hk

theorem get?_append (v : Val) (p : List Nat) (i : Nat) :
    v.get? (p ++ [i]) = (v.get? p).bind fun w => w.part? i := by
  induction p generalizing v with
  | nil => simp [Val.get?]
  | cons j p ih =>
    simp only [List.cons_append, Val.get?]
    cases v.part? j with
    | none => rfl
    | some x => exact ih x

theorem run_load_path (s : State) (a : Addr) (v w : Val) (p : List Nat)
    (hv : s.heap[a]? = some (some v)) (hw : v.get? p = some w) :
    StateT.run (ExceptT.run (load ⟨a, p⟩)) s = (.ok w, s) := by
  unfold load
  simp only [run_bind, run_get, hv, hw]
  rfl

/-- The part at a path of `pathKind` of a value of shape `k0` has the shape that
`pathKind` gives (M6 part 5). -/
theorem valOk_path : ∀ (ps : List Nat) (k0 k : VTy) (w : Val), ValOk k0 w →
    pathKind k0 ps = some k → ∃ x, w.get? ps = some x ∧ ValOk k x
  | [], k0, k, w, hw, hk => by
    simp only [pathKind, Option.some.injEq] at hk
    subst hk
    exact ⟨w, rfl, hw⟩
  | j :: ps, k0, k, w, hw, hk => by
    cases k0 with
    | tuple ks =>
      cases w with
      | tuple vs =>
        simp only [pathKind] at hk
        split at hk
        · rename_i k1 hk1
          obtain ⟨y, hy, hyk⟩ := valOks_get hw hk1
          obtain ⟨x, hx, hxk⟩ := valOk_path ps k1 k y hyk hk
          exact ⟨x, by simp [Val.get?, Val.part?, hy, hx], hxk⟩
        · cases hk
      | _ => exact hw.elim
    | strct a ks =>
      cases w with
      | strct a' vs l =>
        obtain ⟨-, -, hvs⟩ := hw
        simp only [pathKind] at hk
        split at hk
        · rename_i k1 hk1
          obtain ⟨y, hy, hyk⟩ := valOks_get hvs hk1
          obtain ⟨x, hx, hxk⟩ := valOk_path ps k1 k y hyk hk
          exact ⟨x, by simp [Val.get?, Val.part?, hy, hx], hxk⟩
        · cases hk
      | _ => exact hw.elim
    | _ => simp [pathKind] at hk


/-- A value of a shape has a part of the shape that `heavyPath` gives (stage O4). -/
theorem valOk_heavyPath : ∀ (ps : List Nat) (k0 k : VTy) (w : Val), ValOk k0 w →
    heavyPath k0 ps = some k → ∃ x, w.get? ps = some x ∧ ValOk k x
  | [], k0, k, w, hw, hk => by
    simp only [heavyPath, Option.some.injEq] at hk
    subst hk; exact ⟨w, rfl, hw⟩
  | j :: ps, k0, k, w, hw, hk => by
    have hstep : ∀ (ks : List VTy) (vs : List Val), ValOks ks vs → w.part? j = vs[j]? →
        (match ks[j]? with
          | some k => heavyPath k ps
          | none => none) = some k → ∃ x, w.get? (j :: ps) = some x ∧ ValOk k x := by
      intro ks vs hvs hp hk
      split at hk
      · rename_i k1 hk1
        obtain ⟨y, hy, hyk⟩ := valOks_get hvs hk1
        obtain ⟨x, hx, hxk⟩ := valOk_heavyPath ps k1 k y hyk hk
        exact ⟨x, by simp [Val.get?, hp, hy, hx], hxk⟩
      · cases hk
    cases k0 with
    | tuple ks =>
      cases w with
      | tuple vs => exact hstep ks vs hw rfl hk
      | _ => exact hw.elim
    | strct a ks =>
      cases w with
      | strct a' vs l => exact hstep ks vs hw.2.2 rfl hk
      | _ => exact hw.elim
    | lin a ks =>
      cases w with
      | strct a' vs l => exact hstep ks vs hw.2 rfl hk
      | _ => exact hw.elim
    | _ => simp [heavyPath] at hk

theorem heavyPath_append : ∀ (k : VTy) (qs js : List Nat),
    heavyPath k (qs ++ js) = (heavyPath k qs).bind (fun k' => heavyPath k' js)
  | k, [], js => by simp [heavyPath]
  | k, q :: qs, js => by
    cases k with
    | tuple ks | strct _ ks | lin _ ks =>
      simp only [List.cons_append, heavyPath]
      cases ks[q]? <;> simp [heavyPath_append]
    | _ => simp [heavyPath]

/-- A value of the shape of an owning local has the parts of the local (stages O4 and
O5). -/
theorem heavyPart_own {tys : Tys} {bd : Body} {l : LocalId} {ps : List Nat} {e k : VTy}
    {w : Val} (hk : ownOf tys bd l = some k) (hw : ValOk k w) (hp : VecPath tys bd l ps e)
    (he : e.vecPart = true) : HeavyPart w ps e := by
  rcases hp with ⟨-, _, hv, -⟩ | ⟨k', hk', hpk⟩
  · rw [vecOf_of_own hk] at hv; cases hv
  · rw [hk] at hk'; cases hk'
    exact ⟨he, k, heavy_of_own hk hpk he, hw, hpk⟩

/-- A target `x` with a value of a good receiver has its cell, and the cell has a part of
the shape of the receiver at its path (stage O4). -/
theorem vecIn_target {tys : Tys} {bd : Body} {s : State} {f : Frame} {c i : Cells}
    (hinv : FrameInv tys bd s f c i) {x : LocalId} {b : Addr} {ps : List Nat} {k : VTy}
    {P : Prop} (hxe : VecPath tys bd x ps k) (hk : k.heavy) (hxi : i.has x = true)
    (hxc : f.cells[x]? = some none ∨ (f.cells[x]? = some (some b) ∧ P)) :
    f.cells[x]? = some (some b) ∧ VecIn s b ps k := by
  have hT : ∃ (a : Addr), f.cells[x]? = some (some a) ∧ VecIn s a ps k := by
    rcases hxe with ⟨rfl, e, he, rfl⟩ | ⟨k0, hk0, hp⟩
    · obtain ⟨a, u, ha, hv⟩ := hinv.vecs x hxi (by simp [he])
      exact ⟨a, ha, (vecIn_nil hk).mpr ⟨u, hv⟩⟩
    · obtain ⟨a, w, ha, hw, hwk, -⟩ := hinv.owns x k0 hxi hk0
      exact ⟨a, ha, w, hw, hk.vecPart, k0, heavy_of_own hk0 hp hk.vecPart, hwk, hp⟩
  obtain ⟨a, ha, hin⟩ := hT
  rcases hxc with hc | ⟨hc, -⟩
  · rw [ha] at hc; cases hc
  · rw [ha] at hc; cases hc; exact ⟨ha, hin⟩

/-- The loop of `evalPlace` on `Field` and `Variant` steps from a value of shape
`pk`: no UB, the state stays, and the place has a value of the shape at the end. -/
theorem path_loop (F : Proj → Ptr → M (ForInStep Ptr)) (s : State) (a : Addr) (v : Val)
    (hv : s.heap[a]? = some (some v))
    (hField : ∀ i p, StateT.run (ExceptT.run (F (.Field i) p)) s =
      (.ok (.yield ⟨p.addr, p.path ++ [i]⟩), s))
    (hVar : ∀ k p w, StateT.run (ExceptT.run (load p)) s = (.ok w, s) →
      (∃ a' j' ws, w = .enm a' j' ws) → Safe (F (.Variant k) p) s fun r s' => s' = s ∧ r = .yield p ∧ ∃ a' ws, w = .enm a' k ws) :
    ∀ (r : List Proj) (p : Ptr) (pk : PK) (w : Val) (k : VTy), p.addr = a →
      v.get? p.path = some w → PKOk pk w → projKind pk r = some k →
      Safe (forIn r p F) s fun q s' => s' = s ∧ q.addr = a ∧ ∃ w', v.get? q.path = some w' ∧
        ValOk k w' := by
  intro r
  induction r with
  | nil =>
    intro p pk w k hp hw hpk hk
    cases pk with
    | ty k' =>
      simp only [projKind, Option.some.injEq] at hk
      subst hk
      exact ⟨rfl, hp, w, hw, hpk⟩
    | var ks => simp [projKind] at hk
  | cons pr r ih =>
    intro p pk w k hp hw hpk hk
    have hfield : ∀ (ks : List VTy) (ws : List Val) (j : Nat), ValOks ks ws →
        w.part? j = ws[j]? → (match ks[j]? with
          | some k => projKind (.ty k) r
          | none => none) = some k →
        Safe (forIn (Proj.Field j :: r) p F) s fun q s' => s' = s ∧ q.addr = a ∧
          ∃ w', v.get? q.path = some w' ∧ ValOk k w' := by
      intro ks ws j hks hpart hk
      split at hk
      · rename_i k' hk'
        obtain ⟨x, hx, hxk⟩ := valOks_get hks hk'
        unfold Safe
        simp only [List.forIn_cons, run_bind, hField]
        exact ih _ (.ty k') x k hp (by rw [get?_append, hw]; simp [hpart, hx]) hxk hk
      · cases hk
    cases pr with
    | Field j =>
      cases pk with
      | ty k0 =>
        cases k0 with
        | tuple ks =>
          cases w with
          | tuple ws => exact hfield ks ws j hpk rfl hk
          | _ => exact hpk.elim
        | strct a0 ks =>
          cases w with
          | strct a' ws l => exact hfield ks ws j hpk.2.2 rfl hk
          | _ => exact hpk.elim
        | lin a0 ks =>
          cases w with
          | strct a' ws l => exact hfield ks ws j hpk.2 rfl hk
          | _ => exact hpk.elim
        | _ => simp [projKind] at hk
      | var ks =>
        obtain ⟨a', j', ws, rfl, hws⟩ := hpk
        exact hfield ks ws j hws rfl hk
    | Variant j =>
      cases pk with
      | ty k0 =>
        cases k0 with
        | enm a0 kss =>
          simp only [projKind] at hk
          split at hk
          · rename_i ks hks
            have hl : StateT.run (ExceptT.run (load p)) s = (.ok w, s) := by
              obtain ⟨pa, pp⟩ := p
              simp only at hp; subst hp
              exact run_load_path s pa v w pp hv hw
            rw [List.forIn_cons]
            have hen : ∃ a' j' ws, w = .enm a' j' ws := by
              cases w with
              | enm a' j' ws => exact ⟨a', j', ws, rfl⟩
              | _ => exact hpk.elim
            refine safe_bind _ _ s _ _ (hVar j p w hl hen) ?_
            rintro x s' ⟨rfl, rfl, a', ws, rfl⟩
            obtain ⟨-, hvo⟩ := hpk
            exact ih p (.var ks) _ k hp hw ⟨a', j, ws, rfl, variantOk_get hvo hks⟩ hk
          · cases hk
        | _ => simp [projKind] at hk
      | var ks => simp [projKind] at hk
    | _ => cases pk <;> (try rename_i k0; try cases k0) <;> simp [projKind] at hk

/-- The place `l.ps` of a plain local with `Field` and `Variant` steps: no UB, the
state stays, and the place has a value of the shape that `projKind` gives. -/
theorem evalPlace_path (s : State) (f : Frame) (l : LocalId) (a : Addr) (v : Val) (n : Nat)
    (ht : TopIs s f) (hl : PlainLocal f l a) (hv : s.heap[a]? = some (some v))
    (ps : Array Proj) (k0 k : VTy) (hv0 : ValOk k0 v) (hk : projKind (.ty k0) ps.toList = some k) :
    Safe (evalPlace.go (n + 1) ⟨l, ps⟩) s fun q s' => s' = s ∧ q.addr = a ∧
      ∃ w, v.get? q.path = some w ∧ ValOk k w := by
  unfold evalPlace.go
  simp only [bind_pure]
  unfold Safe
  simp only [run_bind, run_top s f ht, hl.copyEnv, hl.view]
  simp only [run_cellOf s f l a ht hl.cell, run_pure]
  refine path_loop _ s a v hv (fun i p => rfl) ?_ ps.toList ⟨a, []⟩ (.ty k0) v k rfl rfl hv0 hk
  rintro j p w hw ⟨a', j', ws, rfl⟩
  unfold Safe
  simp only [run_bind, hw]
  · 
    by_cases hj : j = j'
    · subst hj
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, run_pure]
      exact ⟨trivial, trivial, a', ws, rfl⟩
    · have : (j != j') = true := by simpa using hj
      simp only [this, ↓reduceIte, run_bind]
      trivial

/-- The place `(*r).ps` of a plain reference local `r` that holds a reference to the
part at path `qs` of cell `b`, with `Field` and `Variant` steps after the dereference:
no UB, the state stays, and the place is in `b` with a value of the shape that
`projKind` gives. -/
theorem evalPlace_deref (s : State) (f : Frame) (r : LocalId) (a b : Addr) (qs : List Nat)
    (w x : Val) (n : Nat)
    (ht : TopIs s f) (hl : PlainLocal f r a) (hv : s.heap[a]? = some (some (.ref ⟨b, qs⟩)))
    (hw : s.heap[b]? = some (some w)) (hx : w.get? qs = some x) (ps : Array Proj)
    (rest : List Proj)
    (hps : ps.toList = .Deref .Ref :: rest) (k0 k : VTy) (hw0 : ValOk k0 x)
    (hk : projKind (.ty k0) rest = some k) :
    Safe (evalPlace.go (n + 1) ⟨r, ps⟩) s fun q s' => s' = s ∧ q.addr = b ∧
      ∃ w', w.get? q.path = some w' ∧ ValOk k w' := by
  unfold evalPlace.go
  simp only [bind_pure]
  unfold Safe
  simp only [run_bind, run_top s f ht, hl.copyEnv, hl.view]
  simp only [run_cellOf s f r a ht hl.cell, run_pure, hps, List.forIn_cons]
  simp only [run_bind, run_load s a _ hv]
  refine path_loop _ s b w hw (fun i p => rfl) ?_ rest ⟨b, qs⟩ (.ty k0) x k rfl hx hw0 hk
  rintro j p w' hw' ⟨a', j', ws, rfl⟩
  unfold Safe
  simp only [run_bind, hw']
  · by_cases hj : j = j'
    · subst hj
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, run_pure]
      exact ⟨trivial, trivial, a', ws, rfl⟩
    · have : (j != j') = true := by simpa using hj
      simp only [this, ↓reduceIte, run_bind]
      trivial

/-- A copy of `(*r).ps` reads a value of the shape that `projKind` gives. -/
theorem readOperand_deref (s : State) (f : Frame) (r : LocalId) (a b : Addr) (qs : List Nat)
    (w x : Val)
    (ht : TopIs s f) (hl : PlainLocal f r a) (hv : s.heap[a]? = some (some (.ref ⟨b, qs⟩)))
    (hw : s.heap[b]? = some (some w)) (hx : w.get? qs = some x) (ps : Array Proj)
    (rest : List Proj)
    (hps : ps.toList = .Deref .Ref :: rest) (k0 k : VTy) (hw0 : ValOk k0 x)
    (hk : projKind (.ty k0) rest = some k) :
    Safe (readOperand (.Copy ⟨r, ps⟩)) s fun x s' => s' = s ∧ ValOk k x := by
  refine (safe_congr _ (evalPlace.go (99999 + 1) ⟨r, ps⟩ >>= load) s _ rfl).mpr ?_
  refine safe_bind _ _ s _ _
    (evalPlace_deref s f r a b qs w x 99999 ht hl hv hw hx ps rest hps k0 k hw0 hk) ?_
  rintro ⟨qa, qp⟩ s' ⟨rfl, hqa, w', hw', hwk⟩
  simp only at hqa; subst hqa
  unfold Safe
  rw [run_load_path s' qa w w' qp hw hw']
  exact ⟨rfl, hwk⟩

/-- A copy of a place of a plain local with `Field` and `Variant` steps reads a value
of the shape that `projKind` gives. -/
theorem readOperand_path (s : State) (f : Frame) (l : LocalId) (a : Addr) (v : Val)
    (ht : TopIs s f) (hl : PlainLocal f l a) (hv : s.heap[a]? = some (some v))
    (ps : Array Proj) (k0 k : VTy) (hv0 : ValOk k0 v) (hk : projKind (.ty k0) ps.toList = some k) :
    Safe (readOperand (.Copy ⟨l, ps⟩)) s fun x s' => s' = s ∧ ValOk k x := by
  refine (safe_congr _ (evalPlace.go (99999 + 1) ⟨l, ps⟩ >>= load) s _ rfl).mpr ?_
  refine safe_bind _ _ s _ _ (evalPlace_path s f l a v 99999 ht hl hv ps k0 k hv0 hk) ?_
  rintro ⟨qa, qp⟩ s' ⟨rfl, hqa, w, hw, hwk⟩
  simp only at hqa; subst hqa
  unfold Safe
  rw [run_load_path s' qa v w qp hv hw]
  exact ⟨rfl, hwk⟩
end Weft.Safety
