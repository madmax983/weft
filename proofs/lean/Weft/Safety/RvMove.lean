/-
Moves of whole locals in the rvalues of the fragment (Track M, stage M5).

`opKindM` adds `Move l` of a whole local with a value to the operands of `opKind`.
A move leaves no value in the cell and takes the local out of the init state, so an
rvalue with moves changes the state. `rvKindM` reads its operands from left to
right, each in the init state after the operands before it. `rvKindM_step`: such an
rvalue has no UB, gives a value of its shape, keeps the frame invariant with the init
state after its ops, and changes only cells of the frame.
-/
import Weft.Safety.Uses

namespace Weft.Safety

open Weft.Sem Weft.IR

variable {O : Addr → Prop}

/-- The shape of an operand of the fragment in init state `i`, with moves of whole
locals. No reference local with a value can point to a local that is moved
(stage M6, `freeOf`). -/
def opKindM (tys : Tys) (bd : Body) (i : Cells) : Operand → Option VTy
  | .Move p =>
    if p.proj.isEmpty && i.has p.local && freeOf (targets tys bd) i p.local && !keptL bd p.local &&
        !upvarL bd p.local then
      kindOf tys bd p.local
    else none
  | o => opKind tys bd i o

/-- The shapes of operands read from left to right. -/
def opsKindM (tys : Tys) (bd : Body) : Cells → List Operand → Option (List VTy)
  | _, [] => some []
  | i, o :: os =>
    match opKindM tys bd i o, opsKindM tys bd (i.run o.initOps) os with
    | some k, some ks => some (k :: ks)
    | _, _ => none

/-- The shape of an rvalue of the fragment in init state `i`, with moves. -/
def rvKindM (tys : Tys) (bd : Body) (i : Cells) : Rvalue → Option VTy
  | .Use o => opKindM tys bd i o
  | .Unary .Neg _ o => if opKindM tys bd i o = some .int then some .int else none
  | .Unary .Not _ o => if opKindM tys bd i o = some .bool then some .bool else none
  | .Binary op _ x y =>
    match opKindM tys bd i x, opKindM tys bd (i.run x.initOps) y with
    | some kx, some ky => if kx = ky then binKind op kx else none
    | _, _ => none
  | .Aggregate .Tuple ops => (opsKindM tys bd i ops.toList).map .tuple
  | .Aggregate (.Struct t) ops =>
    match vtyOf tys 16 (.mk t []) with
    | some (.strct a ks) =>
      if opsKindM tys bd i ops.toList = some ks then some (.strct a ks) else none
    | _ => none
  | .Aggregate (.Variant t j) ops =>
    match vtyOf tys 16 (.mk t []) with
    | some (.enm a kss) =>
      match kss[j]? with
      | some ks => if opsKindM tys bd i ops.toList = some ks then some (.enm a kss) else none
      | none => none
    | _ => none
  | .Concat ops =>
    match opsKindM tys bd i ops.toList with
    | some ks => if ks.all (fun k => k.adtsIn tys && decide k.flat) then some .str else none
    | none => none
  | rv => rvKind tys bd i rv

theorem run_kill_use (i : Cells) (l : LocalId) :
    i.run (Operand.initOps (.Move ⟨l, #[]⟩)) = i.run [.kill l] := by
  simp [Operand.initOps, Place.readOps, Cells.run, Cells.step]

/-- An operand of the fragment, with moves: no UB, a value of its shape, the
invariant with the init state after its ops, and a footprint in the frame. -/
theorem opKindM_step {tys : Tys} {bd : Body} {s : State} {f : Frame} {c i : Cells}
    (hinv : FrameInv tys bd s f c i) (o : Operand) (k : VTy) (h : opKindM tys bd i o = some k) :
    Safe (readOperand o) s fun v s' =>
      ValOk k v ∧ FrameInv tys bd s' f c (i.run o.initOps) ∧ Foot f O s s' := by
  cases o with
  | Move p =>
    obtain ⟨l, proj⟩ := p
    simp only [opKindM] at h
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true] at hc
      obtain ⟨⟨⟨⟨hp, hi⟩, hfree⟩, hkp⟩, hup⟩ := hc
      have hp' : proj = #[] := by simpa using hp
      subst hp'
      obtain ⟨a, v, k', ha, hv, hk', hvk, hinv', hfoot⟩ :=
        move_inv hinv l hi (refKindOf_of_kind h) (vecOf_of_kind h) (vrefOf_of_kind h) (ownOf_of_kind h) (fnOf_of_kind h) (kontOf_of_kind h) (scpOf_of_kind h) (tskOf_of_kind h) (itrOf_of_kind h) (srefOf_of_kind h) hfree (by simpa using hkp) (by simpa using hup)
      rw [h] at hk'; cases hk'
      unfold Safe
      rw [run_readOperand_move s f l a v hinv.top (plain_of_inv hinv ha) hv, run_kill_use]
      exact ⟨hvk, hinv', hfoot⟩
    · cases h
  | Copy p =>
    have h' : opKind tys bd i (.Copy p) = some k := h
    refine safe_mono _ s _ _ (opKind_safe hinv _ k h') fun v s' ⟨hs, hv⟩ => ?_
    subst hs
    rw [run_usesOnly i _ (usesOnly_opInit _ k h')]
    exact ⟨hv, hinv, foot_refl f _⟩
  | Const cst =>
    have h' : opKind tys bd i (.Const cst) = some k := h
    refine safe_mono _ s _ _ (opKind_safe hinv _ k h') fun v s' ⟨hs, hv⟩ => ?_
    subst hs
    rw [run_usesOnly i _ (usesOnly_opInit _ k h')]
    exact ⟨hv, hinv, foot_refl f _⟩

/-- The read of an operand of the fragment that does not move local `kl` keeps the value
of the cell of `kl` (MM-d1). -/
theorem opKindM_keepCell {tys : Tys} {bd : Body} {s : State} {f : Frame} {c i : Cells}
    (hinv : FrameInv tys bd s f c i) (o : Operand) (k : VTy) (h : opKindM tys bd i o = some k)
    (kl : LocalId) (a : Addr) (ha : f.cells[kl]? = some (some a))
    (hm : ∀ p, o = .Move p → p.local ≠ kl) :
    Safe (readOperand o) s fun _ s' => s'.heap[a]? = s.heap[a]? := by
  cases o with
  | Move p =>
    obtain ⟨l, proj⟩ := p
    have hlk : l ≠ kl := hm _ rfl
    simp only [opKindM] at h
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true] at hc
      obtain ⟨⟨⟨⟨hp, hi⟩, hfree⟩, hkp⟩, hup⟩ := hc
      have hp' : proj = #[] := by simpa using hp
      subst hp'
      obtain ⟨b, v, k', hb, hv, -, -, -, -⟩ :=
        move_inv (O := fun _ => True) hinv l hi (refKindOf_of_kind h) (vecOf_of_kind h) (vrefOf_of_kind h) (ownOf_of_kind h) (fnOf_of_kind h) (kontOf_of_kind h) (scpOf_of_kind h) (tskOf_of_kind h) (itrOf_of_kind h) (srefOf_of_kind h) hfree (by simpa using hkp) (by simpa using hup)
      unfold Safe
      rw [run_readOperand_move s f l b v hinv.top (plain_of_inv hinv hb) hv]
      show (storeCell s b .moved).heap[a]? = s.heap[a]?
      rw [storeCell_heap]
      have hne : ¬ (b = a ∧ b < s.heap.size) := fun ⟨e, _⟩ =>
        hlk (hinv.distinct l kl a (e ▸ hb) ha)
      simp only [hne, ↓reduceIte]
    · cases h
  | Copy p =>
    have h' : opKind tys bd i (.Copy p) = some k := h
    exact safe_mono _ s _ _ (opKind_safe hinv _ k h') fun v s' ⟨hs, _⟩ => by subst hs; rfl
  | Const cst =>
    have h' : opKind tys bd i (.Const cst) = some k := h
    exact safe_mono _ s _ _ (opKind_safe hinv _ k h') fun v s' ⟨hs, _⟩ => by subst hs; rfl

/-- `opKindM_keepCell` under a guard `P`. -/
theorem opKindM_keepCellIf {tys : Tys} {bd : Body} {s : State} {f : Frame} {c i : Cells}
    (hinv : FrameInv tys bd s f c i) (o : Operand) (k : VTy) (h : opKindM tys bd i o = some k)
    (kl : LocalId) (a : Addr) (ha : f.cells[kl]? = some (some a)) (P : Prop)
    (hm : P → ∀ p, o = .Move p → p.local ≠ kl) :
    Safe (readOperand o) s fun _ s' => P → s'.heap[a]? = s.heap[a]? := by
  by_cases hP : P
  · exact safe_mono _ s _ _ (opKindM_keepCell hinv o k h kl a ha (hm hP)) fun _ _ h' _ => h'
  · exact safe_mono _ s _ _ (opKindM_step (O := fun _ => True) hinv o k h)
      fun _ _ _ hp => absurd hp hP

/-- Operands of the fragment, read from left to right. -/
theorem opsKindM_step {tys : Tys} {bd : Body} {f : Frame} {c : Cells} :
    ∀ (os : List Operand) (i : Cells) (s : State) (ks : List VTy),
      FrameInv tys bd s f c i → opsKindM tys bd i os = some ks →
      Safe (os.mapM readOperand) s fun vs s' =>
        ValOks ks vs ∧ FrameInv tys bd s' f c (i.run (os.flatMap Operand.initOps)) ∧ Foot f O s s'
  | [], i, s, ks, hinv, h => by
    simp only [opsKindM, Option.some.injEq] at h
    subst h
    exact safe_pure _ _ _ ⟨trivial, hinv, foot_refl f s⟩
  | o :: os, i, s, ks, hinv, h => by
    simp only [opsKindM] at h
    split at h
    · rename_i k ks' hk hks
      cases h
      rw [List.mapM_cons]
      refine safe_bind _ _ s _ _ (opKindM_step (O := O) hinv o k hk) ?_
      rintro v s1 ⟨hv, hinv1, hf1⟩
      refine safe_bind _ _ s1 _ _ (opsKindM_step os _ s1 ks' hinv1 hks) ?_
      rintro vs s2 ⟨hvs, hinv2, hf2⟩
      refine safe_pure _ _ _ ⟨⟨hv, hvs⟩, ?_, foot_trans hf1 hf2⟩
      rw [List.flatMap_cons, Cells.run, List.foldl_append]
      exact hinv2
    · cases h


/-- The read of operands of the fragment, where no operand moves local `kl`, keeps the
value of the cell of `kl` (stage N). -/
theorem opsKindM_keepCell {tys : Tys} {bd : Body} {f : Frame} {c : Cells} (kl : LocalId)
    (a : Addr) (ha : f.cells[kl]? = some (some a)) :
    ∀ (os : List Operand) (i : Cells) (s : State) (ks : List VTy),
      FrameInv tys bd s f c i → opsKindM tys bd i os = some ks →
      (∀ o ∈ os, ∀ p, o = .Move p → p.local ≠ kl) →
      Safe (os.mapM readOperand) s fun _ s' => s'.heap[a]? = s.heap[a]?
  | [], i, s, ks, hinv, h, _ => by
    simp only [opsKindM, Option.some.injEq] at h
    subst h
    exact safe_pure _ _ _ rfl
  | o :: os, i, s, ks, hinv, h, hm => by
    simp only [opsKindM] at h
    split at h
    · rename_i k ks' hk hks
      cases h
      rw [List.mapM_cons]
      refine safe_bind _ _ s _ _ (safe_and _ _ _ _ (opKindM_step (O := fun _ => True) hinv o k hk)
        (opKindM_keepCell hinv o k hk kl a ha (hm o List.mem_cons_self))) ?_
      rintro v s1 ⟨⟨-, hinv1, -⟩, he1⟩
      refine safe_bind _ _ s1 _ _ (opsKindM_keepCell kl a ha os _ s1 ks' hinv1 hks
        (fun o' ho' => hm o' (List.mem_cons_of_mem _ ho'))) ?_
      rintro vs s2 he2
      exact safe_pure _ _ _ (he2.trans he1)
    · cases h

/-- A loop that goes on at each element, with an invariant `P` on the elements that are
left and the state. -/
theorem safe_forIn_list {α β} (F : α → β → M (ForInStep β)) (P : List α → State → Prop)
    (Q : State → Prop)
    (hF : ∀ x xs s, P (x :: xs) s → ∀ b, Safe (F x b) s fun r s' => P xs s' ∧ ∃ b', r = .yield b')
    (hnil : ∀ s, P [] s → Q s) :
    ∀ (xs : List α) (b : β) (s : State), P xs s → Safe (forIn xs b F) s fun _ s' => Q s'
  | [], _, s, h => safe_pure _ _ _ (hnil s h)
  | x :: xs, b, s, h => by
    rw [List.forIn_cons]
    refine safe_bind _ _ s _ _ (hF x xs s h b) ?_
    rintro r s1 ⟨h1, b', rfl⟩
    exact safe_forIn_list F P Q hF hnil xs b' s1 h1

/-- The operands of a string interpolation (`Concat`), with moves: each one is read
and shown in turn. The frame invariant holds with the init state after the ops of the
operands that are read. -/
theorem concat_step (env : Env) {tys : Tys} {bd : Body} {f : Frame} {c : Cells}
    (htys : env.tys = tys) (s0 : State) (iE : Cells) (F : Operand → String → M (ForInStep String))
    (hFdef : ∀ o acc, F o acc = (readOperand o >>= fun v => showVal env v true 0 >>= fun t =>
      pure (.yield (acc ++ t)))) :
    ∀ (os : List Operand) (acc : String) (s : State) (i : Cells) (ks : List VTy),
      FrameInv tys bd s f c i → opsKindM tys bd i os = some ks →
      ks.all (fun k => k.adtsIn tys && decide k.flat) = true →
      i.run (os.flatMap Operand.initOps) = iE → Foot f O s0 s →
      Safe (forIn os acc F) s fun _ s' => FrameInv tys bd s' f c iE ∧ Foot f O s0 s' := by
  intro os acc s i ks hinv hks hall hE hf
  refine safe_forIn_list F (fun os s => ∃ i ks, FrameInv tys bd s f c i ∧
      opsKindM tys bd i os = some ks ∧ ks.all (fun k => k.adtsIn tys && decide k.flat) = true ∧
      i.run (os.flatMap Operand.initOps) = iE ∧ Foot f O s0 s)
    (fun s => FrameInv tys bd s f c iE ∧ Foot f O s0 s) ?_ ?_ os acc s ⟨i, ks, hinv, hks, hall, hE, hf⟩
  · rintro o os s ⟨i, ks, hinv, hks, hall, hE, hf⟩ b
    simp only [opsKindM] at hks
    split at hks
    · rename_i k ks' hk hks'
      cases hks
      simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hall
      rw [hFdef]
      refine safe_bind _ _ s _ _ (opKindM_step (O := O) hinv o k hk) ?_
      rintro v s1 ⟨hv, hinv1, hf1⟩
      refine safe_bind _ _ s1 _ _ (showVal_safe env _ k v true 0 s1 hv (htys ▸ hall.1.1)) ?_
      rintro _ s2 hs2
      subst hs2
      refine safe_pure _ _ _ ⟨⟨i.run o.initOps, ks', hinv1, hks', hall.2, ?_, foot_trans hf hf1⟩, _, rfl⟩
      rw [← hE, List.flatMap_cons]; simp only [Cells.run, List.foldl_append]
    · cases hks
  · rintro s ⟨i, ks, hinv, hks, -, hE, hf⟩
    simp only [List.flatMap_nil] at hE
    rw [show i.run [] = i from rfl] at hE
    exact ⟨hE ▸ hinv, hf⟩

/-- An rvalue with no move: the step form of `rvKind_safe`. -/
theorem rvKind_step (env : Env) {tys : Tys} {bd : Body} {s : State} {f : Frame} {c i : Cells}
    (htys : env.tys = tys) (hinv : FrameInv tys bd s f c i) (rv : Rvalue) (k : VTy)
    (h : rvKind tys bd i rv = some k) :
    Safe (evalRvalue env rv) s fun v s' =>
      ValOk k v ∧ FrameInv tys bd s' f c (i.run rv.initOps) ∧ Foot f O s s' := by
  refine safe_mono _ s _ _ (rvKind_safe env htys hinv rv k h) fun v s' ⟨hs, hv⟩ => ?_
  subst hs
  rw [run_usesOnly i _ (usesOnly_rvInit rv k h)]
  exact ⟨hv, hinv, foot_refl f _⟩

/-- An rvalue of the fragment, with moves: no UB, a value of its shape, the frame
invariant with the init state after its ops, and a footprint in the frame. -/
theorem rvKindM_step (env : Env) {tys : Tys} {bd : Body} {s : State} {f : Frame}
    {c i : Cells} (htys : env.tys = tys) (hinv : FrameInv tys bd s f c i) (rv : Rvalue)
    (k : VTy) (h : rvKindM tys bd i rv = some k) :
    Safe (evalRvalue env rv) s fun v s' =>
      ValOk k v ∧ FrameInv tys bd s' f c (i.run rv.initOps) ∧ Foot f O s s' := by
  match rv, h with
  | .Use o, h =>
    simp only [rvKindM] at h
    simp only [evalRvalue]
    exact opKindM_step hinv o k h
  | .Unary .Neg t o, h =>
    simp only [rvKindM] at h
    split at h
    · rename_i ho
      cases h
      simp only [evalRvalue]
      refine safe_bind _ _ s _ _ (opKindM_step (O := O) hinv o .int ho) ?_
      rintro a s1 ⟨ha, hinv1, hf1⟩
      obtain ⟨x, rfl⟩ := valOk_int.mp ha
      refine (safe_congr _ (checkInt t (-x)) s1 _ rfl).mpr ?_
      exact safe_mono _ s1 _ _ (checkInt_safe t (-x) s1) fun _ _ ⟨h1, h2⟩ => by
        subst h1; rw [h2]; exact ⟨trivial, hinv1, hf1⟩
    · cases h
  | .Unary .Not t o, h =>
    simp only [rvKindM] at h
    split at h
    · rename_i ho
      cases h
      simp only [evalRvalue]
      refine safe_bind _ _ s _ _ (opKindM_step (O := O) hinv o .bool ho) ?_
      rintro a s1 ⟨ha, hinv1, hf1⟩
      obtain ⟨x, rfl⟩ := valOk_bool.mp ha
      exact ⟨trivial, hinv1, hf1⟩
    · cases h
  | .Binary op t x y, h =>
    simp only [rvKindM] at h
    split at h
    · rename_i kx ky hx hy
      split at h
      · rename_i he
        have he' : kx = ky := by simpa using he
        subst he'
        simp only [evalRvalue]
        refine safe_bind _ _ s _ _ (opKindM_step (O := O) hinv x kx hx) ?_
        rintro a s1 ⟨ha, hinv1, hf1⟩
        refine safe_bind _ _ s1 _ _ (opKindM_step (O := O) hinv1 y kx hy) ?_
        rintro b s2 ⟨hb, hinv2, hf2⟩
        refine safe_mono _ s2 _ _ (binary_kind op t kx a b s2 ha hb k h) fun v s3 ⟨h3, hv⟩ => ?_
        subst h3
        refine ⟨hv, ?_, foot_trans hf1 hf2⟩
        simp only [Rvalue.initOps, Cells.run, List.foldl_append]
        exact hinv2
      · cases h
    · cases h
  | .Aggregate ak ops, h =>
    cases ak with
    | Tuple =>
      simp only [rvKindM, Option.map_eq_some_iff] at h
      obtain ⟨ks, hks, rfl⟩ := h
      simp only [evalRvalue]
      refine safe_bind _ _ s _ _ (opsKindM_step (O := O) _ i s ks hinv hks) ?_
      rintro vs s1 ⟨hvs, hinv1, hf1⟩
      exact safe_pure _ _ _ ⟨hvs, hinv1, hf1⟩
    | Struct t =>
      simp only [rvKindM] at h
      split at h
      · rename_i a ks heq
        split at h
        · rename_i hks
          cases h
          obtain ⟨args, d, ht, hd, hl⟩ := vtyOf_strct heq
          subst htys
          simp only [evalRvalue]
          refine safe_bind _ _ s _ _ (opsKindM_step (O := O) _ i s ks hinv hks) ?_
          rintro vs s1 ⟨hvs, hinv1, hf1⟩
          unfold Safe
          simp only [run_bind, adtOf, ht, hd, hl, Bool.false_eq_true, ↓reduceIte, run_pure]
          exact ⟨⟨rfl, rfl, hvs⟩, hinv1, hf1⟩
        · cases h
      · cases h
    | Variant t j =>
      simp only [rvKindM] at h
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
            refine safe_bind _ _ s _ _ (opsKindM_step (O := O) _ i s ks hinv hks) ?_
            rintro vs s1 ⟨hvs, hinv1, hf1⟩
            unfold Safe
            simp only [run_bind, adtOf, ht, run_pure]
            exact ⟨⟨rfl, variantOk_of_get hj hvs⟩, hinv1, hf1⟩
          · cases h
        · cases h
      · cases h
    | Array => exact rvKind_step env htys hinv _ k h
    | Vec => exact rvKind_step env htys hinv _ k h
    | Closure _ => exact rvKind_step env htys hinv _ k h
  | .Ref p, h => exact rvKind_step env htys hinv _ k h
  | .Iter src, h => exact rvKind_step env htys hinv _ k h
  | .Len p, h => exact rvKind_step env htys hinv _ k h
  | .Discriminant p, h => exact rvKind_step env htys hinv _ k h
  | .ClosureIs p cs, h => exact rvKind_step env htys hinv _ k h
  | .Concat ops, h =>
    simp only [rvKindM] at h
    split at h
    · rename_i ks hks
      split at h
      · rename_i hall
        cases h
        simp only [evalRvalue, ← Array.forIn_toList]
        refine safe_bind _ _ s _ _ (concat_step (O := O) env htys s (i.run (Rvalue.initOps (.Concat ops))) _
          (fun _ _ => rfl) ops.toList "" s i ks hinv hks hall (by simp [Rvalue.initOps, operandsInit])
          (foot_refl f s)) ?_
        rintro _ s1 ⟨hinv1, hf1⟩
        exact safe_pure _ _ _ ⟨trivial, hinv1, hf1⟩
      · cases h
    · cases h

end Weft.Safety
