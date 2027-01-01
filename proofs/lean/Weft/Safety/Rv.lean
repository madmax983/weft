/-
The rvalues of the scalar fragment (Track M, stage M5).

`rvKind` gives the kind of an rvalue whose operands are copies of whole scalar
locals with a value, or integer and bool constants. `rvKind_safe` shows that such an
rvalue has no UB, keeps the state and gives a value of its kind.
-/
import Weft.Safety.Path
import Weft.Safety.Show

namespace Weft.Safety

open Weft.Sem Weft.IR

/-- An arithmetic operator: it gives an integer. The other operators give a bool. -/
def _root_.Weft.IR.BinOp.arith : BinOp → Bool
  | .Add | .Sub | .Mul | .Div | .Rem => true
  | _ => false

/-- The shape of a place of the fragment in init state `i`: a local with a value, then
`Field` and `Variant` steps; a local of an owning shape with a value, then steps to a
part of a flat shape (M6 part 6: a copy of a part with a `Vec` would copy its buffer);
(stage M6) a reference local with a value, a dereference, then `Field` and `Variant`
steps; or (stage O4) the same with a reference to a heavy shape, whose targets have a
value, to a part of a flat shape. -/
def placeKind (tys : Tys) (bd : Body) (i : Cells) (p : Place) : Option VTy :=
  if i.has p.local then
    match kindOf tys bd p.local with
    | some k0 => projKind (.ty k0) p.proj.toList
    | none =>
      match ownOf tys bd p.local with
      | some k0 =>
        match projKind (.ty k0) p.proj.toList with
        | some k => if k.flat then some k else none
        | none => none
      | none =>
        match refKindOf tys bd p.local, p.proj.toList with
        | some k0, .Deref .Ref :: rest => projKind (.ty k0) rest
        | none, .Deref .Ref :: rest =>
          match vrefOf tys bd p.local with
          | some k0 =>
            if ((targets tys bd).getD p.local []).all i.has then
              match projKind (.ty k0) rest with
              | some k => if k.flat then some k else none
              | none => none
            else none
          | none => none
        | _, _ => none
  else none

/-- The kind of an operand of the fragment in init state `i`. -/
def opKind (tys : Tys) (bd : Body) (i : Cells) : Operand → Option VTy
  | .Copy p => placeKind tys bd i p
  | .Const (.Int _ _) => some .int
  | .Const (.Bool _) => some .bool
  | .Const .Unit => some .unit
  | .Const (.Str _) => some .str
  | .Const (.Duration _) => some .dur
  | _ => none

/-- The kind of the value of operator `op` on two values of kind `kx`: an
arithmetic operator on integers gives an integer, a comparison of two integers or
two bools gives a bool, and `==` or `!=` of two data values of a flat kind gives a bool
(stage Q). -/
def binKind (op : BinOp) (kx : VTy) : Option VTy :=
  if op.arith then
    (if kx = .int then some .int
     else if kx = .str ∧ op = .Add then some .str
     else if kx = .dur ∧ (op = .Add ∨ op = .Sub) then some .dur
     else none)
  else (if kx = .int ∨ kx = .bool ∨ kx = .str ∨ kx = .dur then some .bool
    else if (op = .Eq ∨ op = .Ne) ∧ kx.flat then some .bool else none)

/-- An operand of the fragment whose text `showVal` gives with no UB. -/
def showOk (tys : Tys) (bd : Body) (i : Cells) (o : Operand) : Bool :=
  match opKind tys bd i o with
  | some k => k.adtsIn tys && decide k.flat
  | none => false

/-- The kind of an rvalue of the fragment in init state `i`. -/
def rvKind (tys : Tys) (bd : Body) (i : Cells) : Rvalue → Option VTy
  | .Use o => opKind tys bd i o
  | .Unary .Neg _ o => if opKind tys bd i o = some .int then some .int else none
  | .Unary .Not _ o => if opKind tys bd i o = some .bool then some .bool else none
  | .Binary op _ x y =>
    match opKind tys bd i x, opKind tys bd i y with
    | some kx, some ky => if kx = ky then binKind op kx else none
    | _, _ => none
  | .Aggregate .Tuple ops => (ops.toList.mapM (opKind tys bd i)).map .tuple
  | .Aggregate (.Struct t) ops =>
    match vtyOf tys 16 (.mk t []) with
    | some (.strct a ks) =>
      if ops.toList.mapM (opKind tys bd i) = some ks then some (.strct a ks) else none
    | _ => none
  | .Aggregate (.Variant t j) ops =>
    match vtyOf tys 16 (.mk t []) with
    | some (.enm a kss) =>
      match kss[j]? with
      | some ks => if ops.toList.mapM (opKind tys bd i) = some ks then some (.enm a kss) else none
      | none => none
    | _ => none
  | .Discriminant p =>
    match placeKind tys bd i p with
    | some (.enm ..) | some .bool | some .int => some .int
    | _ => none
  | .Concat ops => if ops.toList.all (showOk tys bd i) then some .str else none
  -- The length of a `Vec` in a value of a heavy shape (stage O6).
  | .Len p =>
    match heavyPlace tys bd i (elemsPlace p) with
    | some (.vec _) => some .int
    | _ => none
  -- The iterator of a range of integers (stage O6).
  | .Iter (.Range x y) =>
    if opKind tys bd i x = some .int ∧ opKind tys bd i y = some .int then some .rng else none
  | _ => none

theorem opKind_safe {tys : Tys} {bd : Body} {s : State} {f : Frame} {c i : Cells}
    (hinv : FrameInv tys bd s f c i) (o : Operand) (k : VTy)
    (h : opKind tys bd i o = some k) :
    Safe (readOperand o) s fun v s' => s' = s ∧ ValOk k v := by
  match o, h with
  | .Copy ⟨l, proj⟩, h =>
    simp only [opKind, placeKind] at h
    split at h
    · rename_i hi
      cases hk0 : kindOf tys bd l with
      | none =>
        rw [hk0] at h
        simp only at h
        cases ho : ownOf tys bd l with
        | some k0 =>
          rw [ho] at h
          simp only at h
          cases hkf : projKind (.ty k0) proj.toList with
          | none => rw [hkf] at h; cases h
          | some kf =>
            rw [hkf] at h
            simp only at h
            split at h
            · cases h
              obtain ⟨a, v, ha, hv, hvk, -⟩ := hinv.owns l k0 hi ho
              exact readOperand_path s f l a v hinv.top (plain_of_inv hinv ha) hv proj k0 k hvk hkf
            · cases h
        | none =>
        rw [ho] at h
        simp only at h
        split at h
        · rename_i k0 rest hr hps
          obtain ⟨a, v, ha, hv, hra⟩ := hinv.refs l hi (by simp [hr])
          rcases hra with hra | ⟨k1, -, buf, j, xs, y, -, hk1, hvb, -, hw, hy, hyk, -⟩
          rotate_left
          · rw [hr] at hk1; cases hk1; subst hvb
            exact readOperand_deref s f l a buf [j] _ y hinv.top (plain_of_inv hinv ha) hv hw
              (by simp [Val.get?, Val.part?, hy]) proj rest hps k0 k hyk h
          obtain ⟨k1, b, qs, w, kr, hk1, hvb, hw, hwk, hpk, -, -⟩ := hra
          rw [hr] at hk1; cases hk1; subst hvb
          obtain ⟨x, hx, hxk⟩ := valOk_path qs kr k0 w hwk hpk
          exact readOperand_deref s f l a b qs w x hinv.top (plain_of_inv hinv ha) hv hw hx proj
            rest hps k0 k hxk h
        · rename_i rest hr hps
          split at h
          · rename_i k0 hvr
            split at h
            · rename_i ht
              have ht' := List.all_eq_true.mp ht
              split at h
              · rename_i k1 hpk
                split at h
                · cases h
                  obtain ⟨a, v, ha, hv, hra⟩ := hinv.vrefs l hi (by simp [hvr])
                  obtain ⟨b, qs, rfl, w, hw, -, kr, -, hwk, hph⟩ : ∃ (b : Addr) (qs : List Nat),
                      v = .ref ⟨b, qs⟩ ∧ VecIn s b qs k0 := by
                    rcases hra with ⟨k', x, b, qs, hk', hxt, hxe, rfl, hxc⟩ |
                      ⟨k', b, qs, hk', rfl, hin, -⟩ <;> rw [hvr] at hk' <;> cases hk'
                    · exact ⟨b, qs, rfl, (vecIn_target hinv hxe (vrefOf_heavy hvr) (ht' x hxt) hxc).2⟩
                    · exact ⟨b, qs, rfl, hin⟩
                  obtain ⟨x, hx, hxk⟩ := valOk_heavyPath qs kr k0 w hwk hph
                  exact readOperand_deref s f l a b qs w x hinv.top (plain_of_inv hinv ha) hv hw hx
                    proj rest hps k0 k hxk hpk
                · cases h
              · cases h
            · cases h
          · cases h
        · cases h
      | some k0 =>
        rw [hk0] at h
        obtain ⟨a, v, k', ha, hv, hk', hvk⟩ := hinv.init l hi (refKindOf_of_kind hk0) (vecOf_of_kind hk0) (vrefOf_of_kind hk0) (ownOf_of_kind hk0) (fnOf_of_kind hk0) (kontOf_of_kind hk0) (scpOf_of_kind hk0) (tskOf_of_kind hk0) (itrOf_of_kind hk0) (srefOf_of_kind hk0)
        rw [hk0] at hk'
        cases hk'
        exact readOperand_path s f l a v hinv.top (plain_of_inv hinv ha) hv proj k0 k hvk h
    · cases h
  | .Const (.Int _ _), h => cases h; exact ⟨rfl, trivial⟩
  | .Const (.Bool _), h => cases h; exact ⟨rfl, trivial⟩
  | .Move _, h => cases h
  | .Const .Unit, h => cases h; exact ⟨rfl, trivial⟩
  | .Const (.Str _), h => cases h; exact ⟨rfl, trivial⟩
  | .Const (.Duration _), h => cases h; exact ⟨rfl, trivial⟩
  | .Const (.Fn _ _), h => cases h

/-- A value that `valEq` compares with no read of the heap, to depth `n` (stage Q): a
scalar, a capability, an iterator, or a tuple, struct or enum of such values. -/
def EqD : Nat → Val → Prop
  | _, .int _ | _, .bool _ | _, .unit | _, .str _ | _, .dur _ | _, .cap _ _ | _, .iter _ => True
  | n + 1, .tuple vs | n + 1, .strct _ vs _ | n + 1, .enm _ _ vs => ∀ x ∈ vs, EqD n x
  | _, _ => False

theorem eqD_mono : ∀ (n m : Nat) (v : Val), EqD n v → n ≤ m → EqD m v := by
  intro n
  induction n with
  | zero => intro m v h _; cases v <;> simp_all [EqD]
  | succ n ih =>
    intro m v h hm
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    cases v with
    | tuple vs => exact fun x hx => ih m x (h x hx) (by omega)
    | strct a vs l => exact fun x hx => ih m x (h x hx) (by omega)
    | enm a k vs => exact fun x hx => ih m x (h x hx) (by omega)
    | _ => simp_all [EqD]

mutual
theorem eqD_of_valOk : ∀ (k : VTy) (v : Val), k.noVec = true → ValOk k v → EqD k.depth v
  | .int, v, _, h | .bool, v, _, h | .unit, v, _, h | .str, v, _, h | .dur, v, _, h
  | .cap _, v, _, h => by
    cases v <;> first | exact h.elim | simp [EqD]
  | .rng, v, _, h => by obtain ⟨_, _, rfl⟩ := valOk_rng.mp h; simp [EqD]
  | .kont, _, hn, _ | .tsk _, _, hn, _ | .scp, _, hn, _ => by simp [VTy.noVec] at hn
  | .tuple ks, v, hn, h => by
    cases v <;> try exact h.elim
    rename_i vs
    exact fun x hx => eqD_of_valOks ks vs hn h x hx
  | .strct a ks, v, hn, h => by
    cases v <;> try exact h.elim
    rename_i a' vs l
    obtain ⟨rfl, -, h⟩ := h
    exact fun x hx => eqD_of_valOks ks vs hn h x hx
  | .enm a kss, v, hn, h => by
    cases v <;> try exact h.elim
    rename_i a' j vs
    exact fun x hx => eqD_of_variantOk kss j vs hn h.2 x hx
  | .vec _, _, hn, _ | .lin _ _, _, hn, _ => by simp [VTy.noVec] at hn
theorem eqD_of_valOks : ∀ (ks : List VTy) (vs : List Val), noVecs ks = true → ValOks ks vs →
    ∀ x ∈ vs, EqD (depths ks) x
  | [], [], _, _, x, hx => by cases hx
  | k :: ks, v :: vs, hn, h, x, hx => by
    simp only [noVecs, Bool.and_eq_true] at hn
    rcases List.mem_cons.mp hx with rfl | hx
    · exact eqD_mono _ _ _ (eqD_of_valOk k x hn.1 h.1)
        (by simp only [depths]; exact Nat.le_max_left _ _)
    · exact eqD_mono _ _ _ (eqD_of_valOks ks vs hn.2 h.2 x hx)
        (by simp only [depths]; exact Nat.le_max_right _ _)
  | [], _ :: _, _, h, _, _ | _ :: _, [], _, h, _, _ => h.elim
theorem eqD_of_variantOk : ∀ (kss : List (List VTy)) (j : Nat) (vs : List Val),
    noVecss kss = true → VariantOk kss j vs → ∀ x ∈ vs, EqD (depthss kss) x
  | [], _, _, _, h, _, _ => h.elim
  | ks :: kss, 0, vs, hn, h, x, hx => by
    simp only [noVecss, Bool.and_eq_true] at hn
    exact eqD_mono _ _ _ (eqD_of_valOks ks vs hn.1 h x hx)
      (by simp only [depthss]; exact Nat.le_max_left _ _)
  | ks :: kss, j + 1, vs, hn, h, x, hx => by
    simp only [noVecss, Bool.and_eq_true] at hn
    exact eqD_mono _ _ _ (eqD_of_variantOk kss j vs hn.2 h x hx)
      (by simp only [depthss]; exact Nat.le_max_right _ _)
end

theorem run_derefVal_eqD {n : Nat} {v : Val} (h : EqD n v) (s : State) :
    StateT.run (ExceptT.run (derefVal v)) s = (.ok v, s) := by
  cases n <;> cases v <;> first | rfl | exact h.elim

/-- The loop of `valEq` over the pairs of parts keeps the state. -/
theorem safe_eqLoop (fuel : Nat) (zs : List (Val × Val)) (s : State)
    (h : ∀ p ∈ zs, Safe (valEq.go fuel p.1 p.2) s fun _ s' => s' = s) :
    Safe (forIn zs ((none : Option Bool), ()) fun x (_ : Option Bool × Unit) =>
      match x with
      | (x, y) => do
        let d ← valEq.go fuel x y
        if d = true then pure (ForInStep.yield ((none : Option Bool), ()))
        else pure (ForInStep.done (some false, ()))) s fun _ s' => s' = s := by
  induction zs with
  | nil => exact safe_pure _ _ _ rfl
  | cons p zs ih =>
    rw [List.forIn_cons]
    obtain ⟨x, y⟩ := p
    refine safe_bind _ _ s _ (fun r s' => s' = s ∧ (r = .yield (none, ()) ∨ r = .done (some false, ()))) ?_ ?_
    · refine safe_bind _ _ s _ _ (h _ (List.mem_cons_self ..)) ?_
      rintro d s2 hs2
      rw [hs2]
      split
      · exact safe_pure _ _ _ ⟨rfl, .inl rfl⟩
      · exact safe_pure _ _ _ ⟨rfl, .inr rfl⟩
    rintro r s1 ⟨hs1, hr | hr⟩ <;> rw [hs1] <;> subst hr
    · exact ih fun q hq => h q (List.mem_cons_of_mem _ hq)
    · exact safe_pure _ _ _ rfl

/-- `valEq` of two values of `EqD` has no UB and keeps the state (stage Q). -/
theorem valEq_go_safe : ∀ (fuel n : Nat) (a b : Val) (s : State), EqD n a → EqD n b →
    Safe (valEq.go fuel a b) s fun _ s' => s' = s
  | 0, _, _, _, _, _, _ => by unfold valEq.go; exact trivial
  | fuel + 1, n, a, b, s, ha, hb => by
    unfold valEq.go
    refine safe_bind _ _ s _ (fun v s' => v = a ∧ s' = s) (by unfold Safe; rw [run_derefVal_eqD ha]; exact ⟨rfl, rfl⟩) ?_
    rintro _ s1 ⟨rfl, hs1⟩
    rw [hs1]
    refine safe_bind _ _ s _ (fun v s' => v = b ∧ s' = s) (by unfold Safe; rw [run_derefVal_eqD hb]; exact ⟨rfl, rfl⟩) ?_
    rintro _ s2 ⟨rfl, hs2⟩
    rw [hs2]
    split
    all_goals first
      | exact safe_pure _ _ _ rfl
      | exact trivial
      | skip
    all_goals first
      | (cases n <;> exact ha.elim)
      | skip
    all_goals
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := by
        cases n with
        | zero => exact ha.elim
        | succ m => exact ⟨m, rfl⟩
      split
      · exact safe_pure _ _ _ rfl
      refine safe_bind _ _ s _ _ (safe_eqLoop fuel _ s fun p hp =>
        valEq_go_safe fuel m p.1 p.2 s (ha _ (List.of_mem_zip hp).1) (hb _ (List.of_mem_zip hp).2)) ?_
      rintro r s' hs'
      rw [hs']
      obtain ⟨o, u⟩ := r
      cases o <;> exact safe_pure _ _ _ rfl
/-- An operator on two values of kind `k`: no UB, and a value of the kind that
`rvKind` gives. -/
theorem binary_kind (op : BinOp) (t : Option IntTy) (kx : VTy) (a b : Val) (s : State)
    (ha : ValOk kx a) (hb : ValOk kx b) (k : VTy)
    (hk : binKind op kx = some k) :
    Safe (binary op t a b) s fun v s' => s' = s ∧ ValOk k v := by
  unfold binKind at hk
  have ck : ∀ i, Safe (checkInt t i) s fun v s' => s' = s ∧ ValOk .int v := fun i =>
    safe_mono _ s _ _ (checkInt_safe t i s) fun _ _ ⟨h1, h2⟩ => ⟨h1, by rw [h2]; trivial⟩
  by_cases hkb : kx = .bool
  · subst hkb
    obtain ⟨x, rfl⟩ := valOk_bool.mp ha
    obtain ⟨y, rfl⟩ := valOk_bool.mp hb
    cases op <;> simp [BinOp.arith] at hk <;> subst hk
    all_goals first
      | exact (safe_congr _ (pure _) s _ rfl).mpr (safe_pure _ s _ ⟨rfl, trivial⟩)
      | exact trivial
  by_cases hki : kx = .int
  · subst hki
    obtain ⟨x, rfl⟩ := valOk_int.mp ha
    obtain ⟨y, rfl⟩ := valOk_int.mp hb
    cases op <;> simp [BinOp.arith] at hk <;> subst hk
    all_goals first
      | exact (safe_congr _ (checkInt t _) s _ rfl).mpr (ck _)
      | exact (safe_congr _ (pure _) s _ rfl).mpr (safe_pure _ s _ ⟨rfl, trivial⟩)
      | skip
    · refine (safe_congr _ (if y == 0 then fault "division by zero" else checkInt t (x.tdiv y))
        s _ rfl).mpr ?_
      split
      · exact safe_fault _ _ _
      · exact ck _
    · refine (safe_congr _ (if y == 0 then fault "division by zero" else checkInt t (x.tmod y))
        s _ rfl).mpr ?_
      split
      · exact safe_fault _ _ _
      · exact ck _
  by_cases hks : kx = .str
  · subst hks
    obtain ⟨x, rfl⟩ := valOk_str.mp ha
    obtain ⟨y, rfl⟩ := valOk_str.mp hb
    cases op <;> simp [BinOp.arith] at hk <;> subst hk
    all_goals first
      | exact (safe_congr _ (pure _) s _ rfl).mpr (safe_pure _ s _ ⟨rfl, trivial⟩)
      | exact trivial
  by_cases hkd : kx = .dur
  · subst hkd
    obtain ⟨x, rfl⟩ := valOk_dur.mp ha
    obtain ⟨y, rfl⟩ := valOk_dur.mp hb
    cases op <;> simp [BinOp.arith] at hk <;> subst hk
    all_goals first
      | exact (safe_congr _ (pure _) s _ rfl).mpr (safe_pure _ s _ ⟨rfl, trivial⟩)
      | exact trivial
      | skip
    refine (safe_congr _ (if y > x then fault "integer overflow" else pure (Val.dur (x - y)))
      s _ rfl).mpr ?_
    split
    · exact safe_fault _ _ _
    · exact safe_pure _ s _ ⟨rfl, trivial⟩
  split at hk
  · simp_all
  split at hk
  · simp_all
  split at hk
  · rename_i hq
    cases hk
    have hea := eqD_of_valOk kx a hq.2.2 ha
    have heb := eqD_of_valOk kx b hq.2.2 hb
    rcases hq.1 with rfl | rfl
    · show Safe (valEq a b >>= fun r => pure (Val.bool r)) s _
      refine safe_bind _ _ s _ _ (valEq_go_safe deepFuel _ a b s hea heb) ?_
      rintro r s1 hs1
      exact safe_pure _ _ _ ⟨hs1, trivial⟩
    · show Safe (valEq a b >>= fun r => pure (Val.bool !r)) s _
      refine safe_bind _ _ s _ _ (valEq_go_safe deepFuel _ a b s hea heb) ?_
      rintro r s1 hs1
      exact safe_pure _ _ _ ⟨hs1, trivial⟩
  · cases hk

theorem placeKind_safe {tys : Tys} {bd : Body} {s : State} {f : Frame} {c i : Cells}
    (hinv : FrameInv tys bd s f c i) (p : Place) (k : VTy)
    (h : placeKind tys bd i p = some k) :
    Safe (evalPlace p >>= load) s fun v s' => s' = s ∧ ValOk k v :=
  opKind_safe hinv (.Copy p) k h

theorem opKinds_safe {tys : Tys} {bd : Body} {s : State} {f : Frame} {c i : Cells}
    (hinv : FrameInv tys bd s f c i) :
    ∀ (os : List Operand) (ks : List VTy), os.mapM (opKind tys bd i) = some ks →
      Safe (os.mapM readOperand) s fun vs s' => s' = s ∧ ValOks ks vs
  | [], ks, h => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    exact safe_pure _ _ _ ⟨rfl, trivial⟩
  | o :: os, ks, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.pure_def] at h
    cases hk : opKind tys bd i o with
    | none => rw [hk] at h; cases h
    | some k =>
      rw [hk] at h
      cases hks : os.mapM (opKind tys bd i) with
      | none => rw [hks] at h; cases h
      | some ks' =>
        rw [hks] at h
        simp only [Option.bind_some, Option.some.injEq] at h
        subst h
        rw [List.mapM_cons]
        refine safe_bind _ _ s _ _ (opKind_safe hinv o k hk) ?_
        rintro v s1 ⟨hs1, hv⟩
        subst hs1
        refine safe_bind _ _ s1 _ _ (opKinds_safe hinv os ks' hks) ?_
        rintro vs s2 ⟨hs2, hvs⟩
        subst hs2
        exact safe_pure _ _ _ ⟨rfl, hv, hvs⟩

theorem variantOk_of_get : ∀ {kss : List (List VTy)} {j : Nat} {vs : List Val} {ks : List VTy},
    kss[j]? = some ks → ValOks ks vs → VariantOk kss j vs
  | [], _, _, _, h, _ => by cases h
  | ks' :: kss, 0, vs, ks, hk, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
    subst hk; exact h
  | ks' :: kss, j + 1, vs, ks, hk, h => by
    simp only [List.getElem?_cons_succ] at hk
    exact variantOk_of_get (kss := kss) (j := j) hk h

/-- A type with the shape of a struct is a definition of the table with no linear
record. -/
theorem vtyOf_strct {tys : Tys} {n : Nat} {t : TyId} {a : AdtId} {ks : List VTy}
    (h : vtyOf tys n (.mk t []) = some (.strct a ks)) :
    ∃ args d, tys.tys[t]? = some (.Adt a args) ∧ tys.adts[a]? = some d ∧ d.linear = false := by
  cases n with
  | zero => cases h
  | succ n =>
    unfold vtyOf STy.unfold at h
    cases ht : tys.tys[t]? with
    | none => simp [ht] at h
    | some ty =>
      cases ty with
      | Adt a0 args =>
        simp only [ht] at h
        cases hd : tys.adts[a0]? with
        | none => simp [hd] at h
        | some d =>
          cases hl : d.linear with
          | true =>
            simp only [hd, hl, ↓reduceIte] at h
            split at h
            · split at h
              · cases h
              · simp [Option.map_eq_some_iff] at h
            · simp at h
            · split at h
              · generalize List.map (fun x => STy.mk x []) args.toList = L at h
                rcases L with _ | ⟨e, _ | _⟩ <;> simp [Option.map_eq_some_iff] at h
              · simp at h
          | false =>
            simp only [hd, hl, Bool.false_eq_true, ↓reduceIte] at h
            split at h
            · split at h
              · cases h
              · simp only [Option.map_eq_some_iff, VTy.strct.injEq] at h
                obtain ⟨_, _, rfl, _⟩ := h
                exact ⟨args, d, rfl, hd, hl⟩
            · simp [Option.map_eq_some_iff] at h
            · split at h
              · generalize List.map (fun x => STy.mk x []) args.toList = L at h
                rcases L with _ | ⟨e, _ | _⟩ <;> simp [Option.map_eq_some_iff] at h
              · split at h
                · cases h
                · split at h <;> (try split at h) <;> (try split at h) <;> (try split at h) <;>
                    (try split at h) <;> (try split at h) <;> simp_all [Option.map_eq_some_iff]
      | Param i => simp [ht] at h
      | Iter _ => simp only [ht] at h; split at h <;> cases h
      | _ => simp [ht, Option.map_eq_some_iff] at h

/-- A type with the shape of an enum is a definition of the table. -/
theorem vtyOf_enm {tys : Tys} {n : Nat} {t : TyId} {a : AdtId} {kss : List (List VTy)}
    (h : vtyOf tys n (.mk t []) = some (.enm a kss)) :
    ∃ args, tys.tys[t]? = some (.Adt a args) := by
  cases n with
  | zero => cases h
  | succ n =>
    unfold vtyOf STy.unfold at h
    cases ht : tys.tys[t]? with
    | none => simp [ht] at h
    | some ty =>
      cases ty with
      | Adt a0 args =>
        simp only [ht] at h
        cases hd : tys.adts[a0]? with
        | none => simp [hd] at h
        | some d =>
          cases hl : d.linear with
          | true =>
            simp only [hd, hl, ↓reduceIte] at h
            split at h
            · split at h
              · cases h
              · simp [Option.map_eq_some_iff] at h
            · simp at h
            · split at h
              · generalize List.map (fun x => STy.mk x []) args.toList = L at h
                rcases L with _ | ⟨e, _ | _⟩ <;> simp [Option.map_eq_some_iff] at h
              · simp at h
          | false =>
            simp only [hd, hl, Bool.false_eq_true, ↓reduceIte] at h
            split at h
            · split at h
              · cases h
              · simp [Option.map_eq_some_iff] at h
            · simp only [Option.map_eq_some_iff, VTy.enm.injEq] at h
              obtain ⟨_, _, rfl, _⟩ := h
              exact ⟨args, rfl⟩
            · split at h
              · generalize List.map (fun x => STy.mk x []) args.toList = L at h
                rcases L with _ | ⟨e, _ | _⟩ <;> simp [Option.map_eq_some_iff] at h
              · split at h
                · cases h
                · split at h <;> (try split at h) <;> (try split at h) <;> (try split at h) <;>
                    (try split at h) <;> (try split at h) <;> simp_all [Option.map_eq_some_iff]
      | Param i => simp [ht] at h
      | Iter _ => simp only [ht] at h; split at h <;> cases h
      | _ => simp [ht, Option.map_eq_some_iff] at h

/-- An rvalue of the fragment has no UB, keeps the state and gives a value of its
kind. -/
theorem rvKind_safe (env : Env) {tys : Tys} {bd : Body} {s : State} {f : Frame}
    {c i : Cells} (htys : env.tys = tys) (hinv : FrameInv tys bd s f c i) (rv : Rvalue) (k : VTy)
    (h : rvKind tys bd i rv = some k) :
    Safe (evalRvalue env rv) s fun v s' => s' = s ∧ ValOk k v := by
  match rv, h with
  | .Use o, h => exact opKind_safe hinv o k h
  | .Binary op t x y, h =>
    simp only [rvKind] at h
    split at h
    · rename_i kx ky hx hy
      split at h
      · rename_i he
        have he' : kx = ky := by simpa using he
        subst he'
        refine (safe_congr _ (readOperand x >>= fun a => readOperand y >>= fun b =>
          binary op t a b) s _ rfl).mpr ?_
        refine safe_bind _ _ s _ _ (opKind_safe hinv x kx hx) ?_
        rintro a s1 ⟨hs1, ha⟩
        rw [hs1]
        refine safe_bind _ _ s _ _ (opKind_safe hinv y kx hy) ?_
        rintro b s2 ⟨hs2, hb⟩
        rw [hs2]
        exact binary_kind op t kx a b s ha hb k h
      · cases h
    · cases h
  | .Unary .Neg t o, h =>
    simp only [rvKind] at h
    split at h
    · rename_i ho
      cases h
      have ho' : opKind tys bd i o = some .int := ho
      refine (safe_congr _ (readOperand o >>= fun a => derefVal a >>= fun w =>
        match w with
        | .int x => checkInt t (-x)
        | _ => ub "a negation of a value that is not an integer") s _ rfl).mpr ?_
      refine safe_bind _ _ s _ _ (opKind_safe hinv o .int ho') ?_
      rintro a s1 ⟨hs1, ha⟩
      rw [hs1]
      obtain ⟨x, rfl⟩ := valOk_int.mp ha
      refine (safe_congr _ (checkInt t (-x)) s _ rfl).mpr ?_
      exact safe_mono _ s _ _ (checkInt_safe t (-x) s) fun _ _ ⟨h1, h2⟩ =>
        ⟨h1, by rw [h2]; trivial⟩
    · cases h
  | .Unary .Not t o, h =>
    simp only [rvKind] at h
    split at h
    · rename_i ho
      cases h
      have ho' : opKind tys bd i o = some .bool := ho
      refine (safe_congr _ (readOperand o >>= fun a => derefVal a >>= fun w =>
        match w with
        | .bool b => (pure (.bool !b) : M Val)
        | _ => ub "a `not` of a value that is not a bool") s _ rfl).mpr ?_
      refine safe_bind _ _ s _ _ (opKind_safe hinv o .bool ho') ?_
      rintro a s1 ⟨hs1, ha⟩
      rw [hs1]
      obtain ⟨x, rfl⟩ := valOk_bool.mp ha
      exact ⟨rfl, trivial⟩
    · cases h
  | .Ref _, h => cases h
  | .Aggregate ak ops, h =>
    cases ak with
    | Tuple =>
      simp only [rvKind, Option.map_eq_some_iff] at h
      obtain ⟨ks, hks, rfl⟩ := h
      simp only [evalRvalue]
      refine safe_bind _ _ s _ _ (opKinds_safe hinv _ ks hks) ?_
      rintro vs s1 ⟨hs1, hvs⟩
      subst hs1
      exact safe_pure _ _ _ ⟨rfl, hvs⟩
    | Struct t =>
      simp only [rvKind] at h
      split at h
      · rename_i a ks heq
        split at h
        · rename_i hks
          cases h
          obtain ⟨args, d, ht, hd, hl⟩ := vtyOf_strct heq
          subst htys
          simp only [evalRvalue]
          refine safe_bind _ _ s _ _ (opKinds_safe hinv _ ks hks) ?_
          rintro vs s1 ⟨hs1, hvs⟩
          subst hs1
          unfold Safe
          simp only [run_bind, adtOf, ht, hd, hl, Bool.false_eq_true, ↓reduceIte, run_pure]
          exact ⟨trivial, rfl, rfl, hvs⟩
        · cases h
      · cases h
    | Variant t j =>
      simp only [rvKind] at h
      split at h
      · rename_i a kss heq
        split at h
        · rename_i ks hj
          split at h
          · rename_i hks
            cases h
            obtain ⟨args, ht⟩ := vtyOf_enm heq
            subst htys
            simp only [evalRvalue]
            refine safe_bind _ _ s _ _ (opKinds_safe hinv _ ks hks) ?_
            rintro vs s1 ⟨hs1, hvs⟩
            subst hs1
            unfold Safe
            simp only [run_bind, adtOf, ht, run_pure]
            exact ⟨trivial, rfl, variantOk_of_get hj hvs⟩
          · cases h
        · cases h
      · cases h
    | Array => simp [rvKind] at h
    | Vec => simp [rvKind] at h
    | Closure _ => simp [rvKind] at h
  | .Discriminant p, h =>
    simp only [rvKind] at h
    have key : ∀ k0, placeKind tys bd i p = some k0 → (∃ a kss, k0 = .enm a kss) ∨ k0 = .bool ∨
        k0 = .int → Safe (evalRvalue env (.Discriminant p)) s fun v s' => s' = s ∧ ValOk .int v := by
      intro k0 hk0 hsh
      simp only [evalRvalue, ← bind_assoc]
      rw [bind_assoc]
      refine safe_bind _ _ s _ _ (placeKind_safe hinv p k0 hk0) ?_
      rintro w s1 ⟨hs1, hw⟩
      subst hs1
      rcases hsh with ⟨a, kss, rfl⟩ | rfl | rfl
      · cases w with
        | enm a' j ws => exact ⟨rfl, trivial⟩
        | _ => exact hw.elim
      · obtain ⟨b, rfl⟩ := valOk_bool.mp hw; exact ⟨rfl, trivial⟩
      · obtain ⟨x, rfl⟩ := valOk_int.mp hw; exact ⟨rfl, trivial⟩
    split at h <;> (try cases h)
    · exact key _ (by assumption) (Or.inl ⟨_, _, rfl⟩)
    · exact key _ (by assumption) (Or.inr (Or.inl rfl))
    · exact key _ (by assumption) (Or.inr (Or.inr rfl))
  | .Concat ops, h =>
    simp only [rvKind] at h
    split at h
    · rename_i hall
      cases h
      simp only [evalRvalue, ← Array.forIn_toList]
      refine safe_bind _ _ s _ _ (safe_forIn_keep _ _ _ s ?_) ?_
      · intro o ho acc
        have hso := List.all_eq_true.mp hall o ho
        simp only [showOk] at hso
        split at hso
        · rename_i k hk
          refine safe_bind _ _ s _ _ (opKind_safe hinv o k hk) ?_
          rintro v s1 ⟨hs1, hv⟩
          subst hs1
          simp only [Bool.and_eq_true] at hso
          refine safe_bind _ _ s1 _ _ (showVal_safe env _ k v true 0 s1 hv (htys ▸ hso.1)) ?_
          rintro _ s2 hs2
          subst hs2
          exact safe_pure _ _ _ ⟨rfl, _, rfl⟩
        · cases hso
      · rintro _ s1 hs1
        subst hs1
        exact safe_pure _ _ _ ⟨rfl, trivial⟩
    · cases h
  | .Iter (.Range x y), h =>
    simp only [rvKind] at h
    split at h
    · rename_i hxy
      cases h
      simp only [evalRvalue]
      refine safe_bind _ _ s _ _ (opKind_safe hinv x .int hxy.1) ?_
      rintro a s1 ⟨hs1, ha⟩
      rw [hs1]
      obtain ⟨m, rfl⟩ := valOk_int.mp ha
      refine safe_bind _ _ s _ (fun r s' => s' = s ∧ r = m) ⟨rfl, rfl⟩ ?_
      rintro _ s2 ⟨hs2, rfl⟩
      rw [hs2]
      refine safe_bind _ _ s _ _ (opKind_safe hinv y .int hxy.2) ?_
      rintro b s3 ⟨hs3, hb⟩
      rw [hs3]
      obtain ⟨n, rfl⟩ := valOk_int.mp hb
      exact ⟨rfl, trivial⟩
    · cases h
  | .Iter (.Elems _), h => cases h
  | .Len p, h =>
    simp only [rvKind] at h
    split at h <;> cases h
    rename_i e hp
    refine (safe_congr _ ((evalPlace (elemsPlace p) >>= load >>= elemsOf) >>= fun r =>
      pure (Val.int (r.2.2 - r.2.1))) s _ (by simp only [evalRvalue, bind_assoc]; rfl)).mpr ?_
    refine safe_bind _ _ s _ _ (elems_safe hinv _ e hp) ?_
    rintro r s' ⟨hs, -⟩
    exact safe_pure _ _ _ ⟨hs, trivial⟩
  | .ClosureIs _ _, h => cases h

end Weft.Safety
