/-
The values of the cells of an unwinding (Track M, stage U1).

The unwinder (`unwindFrame`, `UnwindValue`) takes the linear parts out of the value of a
cell (`extractLinear`) and drops the rest. Before stage U1 a cell of an unwinding held a
value with no linear id at all (`NoLin`): no `Vec`, no owning value with `Vec` parts and no
closure that owns cells. Now a cell can hold such a value (`NoLinT`): the value has no
linear id, and its `Vec` parts and closures are opaque. The buffers of a cell hold elements
with no linear id (`OwnInv.nolin`), so the value with its buffers has no linear id
(`NoLinH`), and `extractLinear` finds nothing and keeps the state
(`run_extractLinear_noLinH`).
-/
import Weft.Safety.Stmt

namespace Weft.Safety

open Weft.Sem Weft.IR

/-- A value with no linear id to depth `n`, where a `Vec` and a closure are opaque: the
value does not show their buffers and cells (stage U1). -/
def NoLinT : Nat → Val → Prop
  | _, .int _ | _, .bool _ | _, .unit | _, .str _ | _, .dur _ | _, .moved | _, .ref _
  | _, .fnItem _ | _, .closure _ _ _ _ | _, .cap _ _ | _, .kont _ | _, .scope _
  | _, .vec _ _ | _, .iter _ => True
  | n + 1, .tuple vs | n + 1, .enm _ _ vs => ∀ x ∈ vs, NoLinT n x
  | n + 1, .strct _ vs l => l = none ∧ ∀ x ∈ vs, NoLinT n x
  | _, _ => False

/-- A value with no linear id to depth `n` in heap `h`: the values in the buffers of its
`Vec` parts and in the cells of its closures also have none (stage U1). -/
def NoLinH (h : Array (Option Val)) : Nat → Val → Prop
  | _, .int _ | _, .bool _ | _, .unit | _, .str _ | _, .dur _ | _, .moved | _, .ref _
  | _, .fnItem _ | _, .closure _ _ [] _ | _, .cap _ _ | _, .kont _ | _, .scope _
  | _, .iter _ => True
  | n + 1, .tuple vs | n + 1, .enm _ _ vs | n + 1, .list _ vs => ∀ x ∈ vs, NoLinH h n x
  | n + 1, .strct _ vs l => l = none ∧ ∀ x ∈ vs, NoLinH h n x
  | n + 1, .vec c _ => ∀ w, h[c]? = some (some w) → NoLinH h n w
  | n + 1, .closure _ _ os _ => ∀ c ∈ os, ∀ w, h[c]? = some (some w) → NoLinH h n w
  | _, _ => False

@[simp] theorem noLinT_iter (n : Nat) (x : IterSt) :
    NoLinT n (.iter x) := by
  cases n <;> cases x <;> simp [NoLinT]

@[simp] theorem noLinH_iter (h : Array (Option Val)) (n : Nat) (x : IterSt) :
    NoLinH h n (.iter x) := by
  cases n <;> cases x <;> simp [NoLinH]

theorem noLinT_mono : ∀ (n m : Nat) (v : Val), NoLinT n v → n ≤ m → NoLinT m v := by
  intro n
  induction n with
  | zero => intro m v h _; cases v <;> simp_all [NoLinT]
  | succ n ih =>
    intro m v h hm
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    cases v with
    | tuple vs => exact fun x hx => ih m x (h x hx) (by omega)
    | strct a vs l => exact ⟨h.1, fun x hx => ih m x (h.2 x hx) (by omega)⟩
    | enm a k vs => exact fun x hx => ih m x (h x hx) (by omega)
    | _ => simp_all [NoLinT]

theorem noLinH_mono (hp : Array (Option Val)) :
    ∀ (n m : Nat) (v : Val), NoLinH hp n v → n ≤ m → NoLinH hp m v := by
  intro n
  induction n with
  | zero =>
    intro m v h _
    cases v <;> try simp_all [NoLinH]
    rename_i os _
    cases os with
    | nil => cases m <;> simp [NoLinH]
    | cons => simp [NoLinH] at h
  | succ n ih =>
    intro m v h hm
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    cases v with
    | tuple vs => exact fun x hx => ih m x (h x hx) (by omega)
    | strct a vs l => exact ⟨h.1, fun x hx => ih m x (h.2 x hx) (by omega)⟩
    | enm a k vs => exact fun x hx => ih m x (h x hx) (by omega)
    | list t vs => exact fun x hx => ih m x (h x hx) (by omega)
    | vec c t => exact fun w hw => ih m w (h w hw) (by omega)
    | closure c cs os e =>
      cases os with
      | nil => simp [NoLinH]
      | cons o os => exact fun y hy w hw => ih m w (h y hy w hw) (by omega)
    | _ => simp_all [NoLinH]

/-- A value with no linear id has none in each heap. -/
theorem noLinH_of_noLinD (hp : Array (Option Val)) :
    ∀ (n : Nat) (v : Val), NoLinD n v → NoLinH hp n v := by
  intro n
  induction n with
  | zero =>
    intro v h
    cases v <;> simp_all [NoLinD, NoLinH]
  | succ n ih =>
    intro v h
    cases v with
    | tuple vs => exact fun x hx => ih x (h x hx)
    | strct a vs l => exact ⟨h.1, fun x hx => ih x (h.2 x hx)⟩
    | enm a k vs => exact fun x hx => ih x (h x hx)
    | closure c cs os e =>
      cases os with
      | nil => simp [NoLinH]
      | cons _ _ => simp [NoLinD] at h
    | _ => simp_all [NoLinD, NoLinH]

/-- A value with no linear id that is not opaque has none. -/
theorem noLinT_of_noLinD : ∀ (n : Nat) (v : Val), NoLinD n v → NoLinT n v := by
  intro n
  induction n with
  | zero => intro v h; cases v <;> simp_all [NoLinD, NoLinT]
  | succ n ih =>
    intro v h
    cases v with
    | tuple vs => exact fun x hx => ih x (h x hx)
    | strct a vs l => exact ⟨h.1, fun x hx => ih x (h.2 x hx)⟩
    | enm a k vs => exact fun x hx => ih x (h x hx)
    | _ => simp_all [NoLinD, NoLinT]

/-- A part of a list of values with buffers has buffers among them. -/
theorem treeBufsL_mem {h : Array (Option Val)} {n : Nat} {L : List Val} {bx : List Addr}
    (hb : treeBufsL h n L = some bx) {x : Val} (hx : x ∈ L) :
    ∃ bs, treeBufs h n x = some bs ∧ ∀ y ∈ bs, y ∈ bx := by
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
  obtain ⟨bs, h1, h2⟩ := treeBufsL_get h n L bx hb j hj
  exact ⟨bs, h1, fun y hy => h2.subset hy⟩

/-- The cells that a closure owns, with their buffers, are among the buffers of the
closure value (`treeBufsO`). -/
theorem treeBufsO_mem (h : Array (Option Val)) (n : Nat) :
    ∀ (os : List Addr) (bx : List Addr), treeBufsO h n os = some bx → ∀ o ∈ os,
      ∃ b t xs, h[o]? = some (some (.vec b t)) ∧ h[b]? = some (some (.list t xs)) ∧ b ∈ bx ∧
        t.all VTy.noVec = true ∧ ∀ x ∈ xs, ∃ bs, treeBufs h n x = some bs ∧ ∀ y ∈ bs, y ∈ bx
  | [], _, _, o, ho => absurd ho (by simp)
  | o :: os, bx, hb, o', ho' => by
    obtain ⟨b, t, xs, L, r, hob, hxs, hL, hr, rfl, htg⟩ := treeBufsO_cons h n o os bx hb
    rcases List.mem_cons.mp ho' with rfl | ho'
    · refine ⟨b, t, xs, hob, hxs, by simp, htg, fun x hx => ?_⟩
      obtain ⟨bs, h1, h2⟩ := treeBufsL_mem hL hx
      exact ⟨bs, h1, fun y hy => by simp [h2 y hy]⟩
    · obtain ⟨b', t', xs', h1, h2, h3, h3', h4⟩ := treeBufsO_mem h n os r hr o' ho'
      exact ⟨b', t', xs', h1, h2, by simp [h3], h3', fun x hx => by
        obtain ⟨bs, e1, e2⟩ := h4 x hx
        exact ⟨bs, e1, fun y hy => by simp [e2 y hy]⟩⟩

/-- A `Vec` whose buffer holds flat elements with no linear id has none. -/
theorem noLinH_vec0 (hp : Array (Option Val)) (m : Nat) (c : Addr) (t : Option VTy) (bx : List Addr)
    (htb : treeBufs hp m (.vec c t) = some bx)
    (hfl : ∀ b ∈ bx, ∀ {t : Option VTy} xs, hp[b]? = some (some (.list t xs)) → ∀ x ∈ xs, ElemF t x) :
    NoLinH hp (flatDepth + 3) (.vec c t) := by
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by cases m <;> simp_all [treeBufs]⟩
  simp only [treeBufs] at htb
  split at htb
  · rename_i xs hxs
    cases hL : treeBufsL hp m xs with
    | none => rw [hL] at htb; cases htb
    | some L =>
      rw [hL] at htb
      simp only [Option.map_some, Option.some.injEq] at htb
      subst htb
      intro w hw
      have hxs := bufOf_eq.mp hxs
      rw [hxs] at hw; cases hw
      exact fun x hx => noLinH_mono hp flatDepth _ _
        (noLinH_of_noLinD hp _ x (hfl c (by simp) xs hxs x hx).1) (by simp [flatDepth])
  · cases htb

/-- A closure whose cells hold `Vec`s with flat elements with no linear id has none. -/
theorem noLinH_clo0 (hp : Array (Option Val)) (m : Nat) (c : ClosureId) (cs os : List Addr)
    (e : HEnv) (bx : List Addr) (htb : treeBufs hp m (.closure c cs os e) = some bx)
    (hfl : ∀ b ∈ bx, ∀ {t : Option VTy} xs, hp[b]? = some (some (.list t xs)) → ∀ x ∈ xs, ElemF t x) :
    NoLinH hp (flatDepth + 3) (.closure c cs os e) := by
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by cases m <;> simp_all [treeBufs]⟩
  simp only [treeBufs] at htb
  cases os with
  | nil => simp [NoLinH]
  | cons o0 os0 =>
  intro o ho w hw
  obtain ⟨b, t, xs, h1, h2, h3, -, -⟩ := treeBufsO_mem hp m (o0 :: os0) bx htb o ho
  rw [h1] at hw; cases hw
  intro w' hw'
  rw [h2] at hw'; cases hw'
  exact fun x hx => noLinH_mono hp flatDepth _ _
    (noLinH_of_noLinD hp _ x (hfl b h3 xs h2 x hx).1) (by simp [flatDepth])

/-- An opaque value with no linear id has none in a heap whose buffers of the value hold
flat elements with no linear id: the depth grows by the depth of a buffer. -/
theorem noLinH_of_noLinT0 (hp : Array (Option Val)) :
    ∀ (n m : Nat) (v : Val) (bx : List Addr), NoLinT n v → treeBufs hp m v = some bx →
      (∀ b ∈ bx, ∀ {t : Option VTy} xs, hp[b]? = some (some (.list t xs)) → ∀ x ∈ xs, ElemF t x) →
      NoLinH hp (n + flatDepth + 3) v := by
  intro n
  induction n with
  | zero =>
    intro m v bx h htb hfl
    cases v with
    | vec c t => exact noLinH_mono hp _ _ _ (noLinH_vec0 hp m c t bx htb hfl) (by omega)
    | closure c cs os e => exact noLinH_mono hp _ _ _ (noLinH_clo0 hp m c cs os e bx htb hfl) (by omega)
    | _ => simp_all [NoLinT, NoLinH]
  | succ n ih =>
    intro m v bx h htb hfl
    cases v with
    | vec c t => exact noLinH_mono hp _ _ _ (noLinH_vec0 hp m c t bx htb hfl) (by omega)
    | closure c cs os e => exact noLinH_mono hp _ _ _ (noLinH_clo0 hp m c cs os e bx htb hfl) (by omega)
    | tuple vs | enm a k vs =>
      obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by cases m <;> simp_all [treeBufs]⟩
      rw [show n + 1 + flatDepth + 3 = (n + flatDepth + 3) + 1 by omega]
      simp only [treeBufs] at htb
      intro x hx
      obtain ⟨bs, h1, h2⟩ := treeBufsL_mem htb hx
      exact ih m x bs (h x hx) h1 fun b hb => hfl b (h2 b hb)
    | strct a vs l =>
      obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by cases m <;> simp_all [treeBufs]⟩
      rw [show n + 1 + flatDepth + 3 = (n + flatDepth + 3) + 1 by omega]
      simp only [treeBufs] at htb
      refine ⟨h.1, fun x hx => ?_⟩
      obtain ⟨bs, h1, h2⟩ := treeBufsL_mem htb hx
      exact ih m x bs (h.2 x hx) h1 fun b hb => hfl b (h2 b hb)
    | _ => simp_all [NoLinT, NoLinH]

/-- `extractLinear` of a value with no linear id in the heap of the state takes nothing
out and keeps the state: it stores the value of each buffer and owned cell back. -/
theorem run_extractLinear_noLinH : ∀ (n fuel : Nat) (v : Val) (s : State), NoLinH s.heap n v →
    n < fuel → StateT.run (ExceptT.run (extractLinear.go fuel v)) s = (.ok (v, []), s) := by
  intro n
  induction n with
  | zero =>
    intro fuel v s hv hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    cases v <;> simp_all [NoLinH] <;> first | rfl | (subst hv; rfl) | skip
    rename_i os _
    cases os with
    | nil => rfl
    | cons => simp [NoLinH] at hv
  | succ n ih =>
    intro fuel v s hv hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have hm : ∀ vs : List Val, (∀ x ∈ vs, NoLinH s.heap n x) →
        ∀ x ∈ vs, StateT.run (ExceptT.run (extractLinear.go f x)) s = (.ok (x, []), s) :=
      fun vs h x hx => ih f x s (h x hx) (by omega)
    cases v with
    | tuple vs =>
      simp only [extractLinear.go, run_bind, run_extract_many f vs s (hm vs hv), run_pure]
      simp
    | enm a k vs =>
      simp only [extractLinear.go, run_bind, run_extract_many f vs s (hm vs hv), run_pure]
      simp
    | list t vs =>
      simp only [extractLinear.go, run_bind, run_extract_many f vs s (hm vs hv), run_pure]
      simp
    | strct a vs l =>
      obtain ⟨rfl, hv⟩ := hv
      simp only [extractLinear.go, run_bind, run_extract_many f vs s (hm vs hv), run_pure]
      simp
    | vec c t =>
      simp only [extractLinear.go, run_bind, run_get]
      split
      · rename_i inner hc
        simp only [run_bind, ih f inner s (hv inner hc) (by omega),
          run_store_cell s c inner inner hc, storeCell_same s c inner hc]
        rfl
      · rfl
    | closure c cs os e =>
      simp only [extractLinear.go, run_bind]
      rw [run_forIn_noop s os [] _ ?_]
      · rfl
      intro o ho b
      have hv' : ∀ w, s.heap[o]? = some (some w) → NoLinH s.heap n w := by
        cases os with
        | nil => cases ho
        | cons => exact hv o ho
      simp only [run_bind, run_get]
      split
      · rename_i inner hc
        simp only [run_bind, ih f inner s (hv' inner hc) (by omega),
          run_store_cell s o inner inner hc, storeCell_same s o inner hc, List.append_nil]
        rfl
      · rfl
    | _ => simp_all [NoLinH] <;> rfl

/-- An opaque value with no linear id is not a task handle. -/
theorem NoLinT.notTask {n : Nat} {v : Val} (h : NoLinT n v) : ∀ t, v ≠ .task t := by
  intro t e; subst e; cases n <;> simp [NoLinT] at h

mutual
/-- A value of a shape with no linear struct has no linear id outside its buffers. -/
theorem noLinT_of_valOk : ∀ (k : VTy) (v : Val), k.linFree = true → ValOk k v →
    NoLinT k.depth v
  | .tuple ks, v, hn, h => by
    cases v <;> try exact h.elim
    rename_i vs
    exact fun x hx => noLinT_of_valOks ks vs hn h x hx
  | .strct a ks, v, hn, h => by
    cases v <;> try exact h.elim
    rename_i a' vs l
    obtain ⟨rfl, -, h⟩ := h
    exact ⟨rfl, fun x hx => noLinT_of_valOks ks vs hn h x hx⟩
  | .enm a kss, v, hn, h => by
    cases v <;> try exact h.elim
    rename_i a' j vs
    exact fun x hx => noLinT_of_variantOk kss j vs hn h.2 x hx
  | .lin _ _, _, hn, _ | .tsk _, _, hn, _ => by simp [VTy.linFree] at hn
  | .int, v, _, h | .bool, v, _, h | .unit, v, _, h | .str, v, _, h | .dur, v, _, h
  | .cap _, v, _, h | .kont, v, _, h | .scp, v, _, h | .vec _, v, _, h => by
    cases v <;> first | exact h.elim | simp [NoLinT]
  | .rng, v, _, h => by obtain ⟨_, _, rfl⟩ := valOk_rng.mp h; simp
theorem noLinT_of_valOks : ∀ (ks : List VTy) (vs : List Val), linFrees ks = true →
    ValOks ks vs → ∀ x ∈ vs, NoLinT (depths ks) x
  | [], [], _, _, x, hx => by cases hx
  | k :: ks, v :: vs, hn, h, x, hx => by
    simp only [linFrees, Bool.and_eq_true] at hn
    rcases List.mem_cons.mp hx with rfl | hx
    · exact noLinT_mono _ _ _ (noLinT_of_valOk k x hn.1 h.1)
        (by simp only [depths]; exact Nat.le_max_left _ _)
    · exact noLinT_mono _ _ _ (noLinT_of_valOks ks vs hn.2 h.2 x hx)
        (by simp only [depths]; exact Nat.le_max_right _ _)
  | [], _ :: _, _, h, _, _ | _ :: _, [], _, h, _, _ => h.elim
theorem noLinT_of_variantOk : ∀ (kss : List (List VTy)) (j : Nat) (vs : List Val),
    linFreess kss = true → VariantOk kss j vs → ∀ x ∈ vs, NoLinT (depthss kss) x
  | [], _, _, _, h, _, _ => h.elim
  | ks :: kss, 0, vs, hn, h, x, hx => by
    simp only [linFreess, Bool.and_eq_true] at hn
    exact noLinT_mono _ _ _ (noLinT_of_valOks ks vs hn.1 h x hx)
      (by simp only [depthss]; exact Nat.le_max_left _ _)
  | ks :: kss, j + 1, vs, hn, h, x, hx => by
    simp only [linFreess, Bool.and_eq_true] at hn
    exact noLinT_mono _ _ _ (noLinT_of_variantOk kss j vs hn.2 h x hx)
      (by simp only [depthss]; exact Nat.le_max_right _ _)
end

mutual
/-- A shape for the elements of a buffer with no linear part (`VTy.plainOwn`) has no
linear struct (stage NB). -/
theorem linFree_of_plainOwn : ∀ k : VTy, k.plainOwn = true → k.linFree = true
  | .tuple ks, h | .strct _ ks, h => by
    simp only [VTy.plainOwn, VTy.linFree] at h ⊢; exact linFrees_of_plainOwns ks h
  | .enm _ kss, h => by
    simp only [VTy.plainOwn, VTy.linFree] at h ⊢; exact linFreess_of_noVecss kss h
  | .lin _ _, h | .tsk _, h | .kont, h | .scp, h => by simp [VTy.plainOwn] at h
  | .int, _ | .bool, _ | .unit, _ | .str, _ | .dur, _ | .cap _, _ | .rng, _ | .vec _, _ => rfl
theorem linFrees_of_plainOwns : ∀ ks : List VTy, plainOwns ks = true → linFrees ks = true
  | [], _ => rfl
  | k :: ks, h => by
    simp only [plainOwns, linFrees, Bool.and_eq_true] at h ⊢
    exact ⟨linFree_of_plainOwn k h.1, linFrees_of_plainOwns ks h.2⟩
theorem linFree_of_noVec : ∀ k : VTy, k.noVec = true → k.linFree = true
  | .tuple ks, h | .strct _ ks, h => by
    simp only [VTy.noVec, VTy.linFree] at h ⊢; exact linFrees_of_noVecs ks h
  | .enm _ kss, h => by
    simp only [VTy.noVec, VTy.linFree] at h ⊢; exact linFreess_of_noVecss kss h
  | .lin _ _, h | .tsk _, h | .kont, h | .scp, h | .vec _, h => by simp [VTy.noVec] at h
  | .int, _ | .bool, _ | .unit, _ | .str, _ | .dur, _ | .cap _, _ | .rng, _ => rfl
theorem linFrees_of_noVecs : ∀ ks : List VTy, noVecs ks = true → linFrees ks = true
  | [], _ => rfl
  | k :: ks, h => by
    simp only [noVecs, linFrees, Bool.and_eq_true] at h ⊢
    exact ⟨linFree_of_noVec k h.1, linFrees_of_noVecs ks h.2⟩
theorem linFreess_of_noVecss : ∀ kss : List (List VTy), noVecss kss = true → linFreess kss = true
  | [], _ => rfl
  | ks :: kss, h => by
    simp only [noVecss, linFreess, Bool.and_eq_true] at h ⊢
    exact ⟨linFrees_of_noVecs ks h.1, linFreess_of_noVecss kss h.2⟩
end

mutual
/-- A shape for the elements of a buffer with no linear part has `Vec` parts with flat
elements (stage NB). -/
theorem ownOk_of_plainOwn : ∀ k : VTy, k.plainOwn = true → k.ownOk = true
  | .tuple ks, h | .strct _ ks, h => by
    simp only [VTy.plainOwn, VTy.ownOk] at h ⊢; exact ownOks_of_plainOwns ks h
  | .enm _ kss, h => by simpa [VTy.plainOwn, VTy.ownOk] using h
  | .vec e, h => by simpa [VTy.plainOwn, VTy.ownOk] using h
  | .lin _ _, h | .tsk _, h | .kont, h | .scp, h => by simp [VTy.plainOwn] at h
  | .int, _ | .bool, _ | .unit, _ | .str, _ | .dur, _ | .cap _, _ | .rng, _ => rfl
theorem ownOks_of_plainOwns : ∀ ks : List VTy, plainOwns ks = true → ownOks ks = true
  | [], _ => rfl
  | k :: ks, h => by
    simp only [plainOwns, ownOks, Bool.and_eq_true] at h ⊢
    exact ⟨ownOk_of_plainOwn k h.1, ownOks_of_plainOwns ks h.2⟩
end

/-- The depth to which the value of a `Vec` in a heap with heavy elements has no linear id
(stage NB): the depth of a flat buffer, and one more buffer. -/
def heavyLinDepth : Nat := 2 * flatDepth + 5

/-- A `Vec` whose buffer holds elements of `ElemOk` has no linear id (stage NB). A heavy
element has none outside its buffers, and its buffers hold flat elements. -/
theorem noLinH_vec (hp : Array (Option Val)) (m : Nat) (c : Addr) (t : Option VTy) (bx : List Addr)
    (htb : treeBufs hp m (.vec c t) = some bx)
    (hfl : ∀ b ∈ bx, ∀ {t : Option VTy} xs, hp[b]? = some (some (.list t xs)) → ∀ x ∈ xs, ElemOk t x) :
    NoLinH hp heavyLinDepth (.vec c t) := by
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by cases m <;> simp_all [treeBufs]⟩
  simp only [treeBufs] at htb
  split at htb
  · rename_i xs hxs
    cases hL : treeBufsL hp m xs with
    | none => rw [hL] at htb; cases htb
    | some L =>
      rw [hL] at htb
      simp only [Option.map_some, Option.some.injEq] at htb
      subst htb
      intro w hw
      have hxs := bufOf_eq.mp hxs
      rw [hxs] at hw; cases hw
      intro x hx
      rcases hfl c (by simp) xs hxs x hx with ⟨hn, -⟩ | ⟨k, rfl, hk, hv⟩
      · exact noLinH_mono hp flatDepth _ _ (noLinH_of_noLinD hp _ x hn) (by simp [flatDepth])
      · obtain ⟨bs, h1, h2⟩ := treeBufsL_mem hL hx
        have hE : ∀ y ∈ bs, ∀ {t : Option VTy} xs, hp[y]? = some (some (.list t xs)) →
            ∀ x ∈ xs, ElemOk t x := fun y hy => hfl y (List.mem_cons_of_mem _ (h2 y hy))
        have hT := tagsFlat_tree hp k m x bs hv (ownOk_of_plainOwn k hk.2.1) h1 hE
        have := noLinH_of_noLinT0 hp k.depth m x bs
          (noLinT_of_valOk k x (linFree_of_plainOwn k hk.2.1) hv) h1
          fun y hy _ ys hys z hz => (hE y hy ys hys z hz).elemF (hT y hy ys hys)
        exact noLinH_mono hp _ _ _ this (by have := hk.1; simp only [flatDepth] at this ⊢; omega)
  · cases htb

/-- A closure whose cells hold `Vec`s has no linear id: the `Vec`s have flat tags
(`treeBufsO`), so their elements are flat. -/
theorem noLinH_clo (hp : Array (Option Val)) (m : Nat) (c : ClosureId) (cs os : List Addr)
    (e : HEnv) (bx : List Addr) (htb : treeBufs hp m (.closure c cs os e) = some bx)
    (hfl : ∀ b ∈ bx, ∀ {t : Option VTy} xs, hp[b]? = some (some (.list t xs)) → ∀ x ∈ xs, ElemOk t x) :
    NoLinH hp (flatDepth + 3) (.closure c cs os e) := by
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by cases m <;> simp_all [treeBufs]⟩
  simp only [treeBufs] at htb
  cases os with
  | nil => simp [NoLinH]
  | cons o0 os0 =>
  intro o ho w hw
  obtain ⟨b, t, xs, h1, h2, h3, htg, -⟩ := treeBufsO_mem hp m (o0 :: os0) bx htb o ho
  rw [h1] at hw; cases hw
  intro w' hw'
  rw [h2] at hw'; cases hw'
  have ht : ∀ k, t = some k → k.noVec = true := by
    intro k hk; subst hk; simpa using htg
  exact fun x hx => noLinH_mono hp flatDepth _ _
    (noLinH_of_noLinD hp _ x ((hfl b h3 xs h2 x hx).noLin ht)) (by simp [flatDepth])

/-- An opaque value with no linear id has none in a heap whose buffers of the value hold
elements of `ElemOk` (stage NB): the depth grows by the depth of two buffers. -/
theorem noLinH_of_noLinT (hp : Array (Option Val)) :
    ∀ (n m : Nat) (v : Val) (bx : List Addr), NoLinT n v → treeBufs hp m v = some bx →
      (∀ b ∈ bx, ∀ {t : Option VTy} xs, hp[b]? = some (some (.list t xs)) → ∀ x ∈ xs, ElemOk t x) →
      NoLinH hp (n + heavyLinDepth) v := by
  intro n
  induction n with
  | zero =>
    intro m v bx h htb hfl
    cases v with
    | vec c t => exact noLinH_mono hp _ _ _ (noLinH_vec hp m c t bx htb hfl) (by omega)
    | closure c cs os e =>
      exact noLinH_mono hp _ _ _ (noLinH_clo hp m c cs os e bx htb hfl) (by simp [heavyLinDepth]; omega)
    | _ => simp_all [NoLinT, NoLinH]
  | succ n ih =>
    intro m v bx h htb hfl
    cases v with
    | vec c t => exact noLinH_mono hp _ _ _ (noLinH_vec hp m c t bx htb hfl) (by omega)
    | closure c cs os e =>
      exact noLinH_mono hp _ _ _ (noLinH_clo hp m c cs os e bx htb hfl)
        (by simp [heavyLinDepth]; omega)
    | tuple vs | enm a k vs =>
      obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by cases m <;> simp_all [treeBufs]⟩
      rw [show n + 1 + heavyLinDepth = (n + heavyLinDepth) + 1 by omega]
      simp only [treeBufs] at htb
      intro x hx
      obtain ⟨bs, h1, h2⟩ := treeBufsL_mem htb hx
      exact ih m x bs (h x hx) h1 fun b hb => hfl b (h2 b hb)
    | strct a vs l =>
      obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by cases m <;> simp_all [treeBufs]⟩
      rw [show n + 1 + heavyLinDepth = (n + heavyLinDepth) + 1 by omega]
      simp only [treeBufs] at htb
      refine ⟨h.1, fun x hx => ?_⟩
      obtain ⟨bs, h1, h2⟩ := treeBufsL_mem htb hx
      exact ih m x bs (h.2 x hx) h1 fun b hb => hfl b (h2 b hb)
    | _ => simp_all [NoLinT, NoLinH]

/-- `extractLinear` of the value of a cell of `OwnInv` (in a state `t` where the cell
and its buffers keep their values of `S`) takes nothing out and keeps the state, if the
value has no linear id outside its buffers (stage U1). -/
theorem run_extractLinear_cell {S t : State} {a : Addr} {v : Val} (hown : OwnInv S)
    (hc : IsCell S a) (hv : t.heap[a]? = some (some v)) (ht : t.heap[a]? = S.heap[a]?)
    (hsame : SameAt S.heap t.heap (bufsAt S.heap a)) (hn : NoLinT flatDepth v) :
    StateT.run (ExceptT.run (extractLinear v)) t = (.ok (v, []), t) := by
  obtain ⟨htb, -⟩ := dropCell_bufs S t a v hown hc hv ht hsame hn.notTask
  have hH := noLinH_of_noLinT t.heap flatDepth treeDepth v _ hn htb fun b hb _ xs hxs x hx =>
    hown.nolin a b hc hb xs (by rw [← hsame b hb]; exact hxs) x hx
  exact run_extractLinear_noLinH _ deepFuel v t hH (by simp [flatDepth, heavyLinDepth, deepFuel])

/-- The cell value of a local that the unwinder drops (`unwL`) has no linear id outside
its buffers (stage U1). -/
theorem cellVal_unw {tys : Tys} {bd : Body} {l : LocalId} {v : Val} (h : CellVal tys bd l v)
    (hu : unwL tys bd l = true) : NoLinT flatDepth v := by
  simp only [unwL, Bool.and_eq_true, Bool.not_eq_true'] at hu
  rcases h with ⟨h, -⟩ | ⟨-, b, _, rfl⟩ | ⟨k, hk, hv⟩ | ⟨-, c, cs, os, e, rfl⟩ | ⟨ht, -⟩
  · exact noLinT_of_noLinD _ _ h
  · simp [NoLinT]
  · rw [hk] at hu
    exact noLinT_mono _ _ _ (noLinT_of_valOk k v hu.2 hv) (ownOf_spec hk).2.2.1
  · simp [NoLinT]
  · rw [hu.1] at ht; cases ht

end Weft.Safety
