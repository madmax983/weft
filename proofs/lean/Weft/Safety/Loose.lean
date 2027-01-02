/-
Loose values (Track M, stage M6 part 4, step E2).

The arguments of a call are read from left to right before the callee frame has its
cells. A `Vec` argument is moved out of a cell of the caller: for a time no cell owns
its buffers. `Loose s vs` says that the buffers of the values `vs` are all different,
no cell owns them, they are not cells, they are in the heap and they are not kept.
A read of an argument keeps this for the values so far (`loose_moveOut`). At the
entry of the callee, the new cells own the buffers of the values
(`own_extend_loose`).
-/
import Weft.Safety.Linear

namespace Weft.Safety

open Weft.Sem Weft.IR

/-- The buffers of `vs ++ [x]`. -/
theorem treeBufsL_snoc' (h : Array (Option Val)) (n : Nat) :
    ∀ (xs : List Val) (x : Val) (bs cs : List Addr), treeBufsL h n xs = some bs →
      treeBufs h n x = some cs → treeBufsL h n (xs ++ [x]) = some (bs ++ cs)
  | [], x, bs, cs, hb, hx => by
    simp only [treeBufsL, Option.some.injEq] at hb
    subst hb
    simp [treeBufsL, hx]
  | y :: ys, x, bs, cs, hb, hx => by
    obtain ⟨a, b, ha, hb', rfl⟩ := treeBufsL_cons h n y ys bs hb
    have := treeBufsL_snoc' h n ys x b cs hb' hx
    simp only [List.cons_append, treeBufsL, ha, this, List.append_assoc]

/-- The linear ids of the values `vs` (M8). -/
def linIds (vs : List Val) : List Nat := vs.filterMap linIdOf

/-- The linear ids of the values `vs` are all different, have a record, and no cell
holds them (M8). -/
def LooseIds (s : State) (vs : List Val) : Prop :=
  (linIds vs).Nodup ∧ ∀ n ∈ linIds vs, n < s.lins.size ∧ (∀ a, IsCell s a → cellId s.heap a ≠ some n) ∧
    ∃ st, s.lins[n]? = some (st, true)

/-- The buffers of the values `vs` are all different and no cell owns them; their linear
ids are in no cell. -/
def Loose (s : State) (vs : List Val) : Prop :=
  ∃ bx, treeBufsL s.heap treeDepth vs = some bx ∧ bx.Nodup ∧
    (∀ a, IsCell s a → ∀ y ∈ bx, y ∉ bufsAt s.heap a) ∧
    (∀ y ∈ bx, ¬ IsCell s y ∧ y < s.heap.size ∧ s.kept.getD y false = false) ∧
    (∀ y ∈ bx, s.capture.getD y false = false) ∧ LooseIds s vs ∧ BufsFlat s bx

theorem loose_nil (s : State) : Loose s [] := by
  refine ⟨[], by simp [treeBufsL], List.nodup_nil, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [LooseIds, linIds, BufsFlat]

/-- A list with no linear id has loose ids. -/
theorem looseIds_nil_ids {s : State} {vs : List Val} (h : linIds vs = []) : LooseIds s vs :=
  ⟨by rw [h]; exact List.nodup_nil, fun n hn => by rw [h] at hn; cases hn⟩

theorem looseIds_vec {s : State} {b : Addr} {t : Option VTy} : LooseIds s [.vec b t] := looseIds_nil_ids rfl

theorem linIds_snoc (vs : List Val) (v : Val) :
    linIds (vs ++ [v]) = linIds vs ++ (match linIdOf v with | some n => [n] | none => []) := by
  simp only [linIds, List.filterMap_append, List.filterMap_cons, List.filterMap_nil]
  cases linIdOf v <;> rfl

/-- The linear id of the value at index `j` is one of the ids of the list. -/
theorem mem_linIds : ∀ (L : List Val) (j : Nat) (hj : j < L.length) (n : Nat),
    linIdOf L[j] = some n → n ∈ linIds L
  | [], _, hj, _, _ => by simp at hj
  | v :: L, 0, _, n, h => by
    simp only [List.getElem_cons_zero] at h
    simp [linIds, h]
  | v :: L, j + 1, hj, n, h => by
    simp only [List.getElem_cons_succ] at h
    have := mem_linIds L j (by simpa using hj) n h
    simp only [linIds, List.filterMap_cons] at this ⊢
    cases linIdOf v <;> simp_all

/-- Two values of a list with all-different ids and the same id are at one index. -/
theorem linIds_inj : ∀ (L : List Val), (linIds L).Nodup → ∀ (j j' : Nat) (hj : j < L.length)
    (hj' : j' < L.length) (n : Nat), linIdOf L[j] = some n → linIdOf L[j'] = some n → j = j'
  | [], _, _, _, hj, _, _, _, _ => by simp at hj
  | v :: L, hn, j, j', hj, hj', n, h, h' => by
    have hn' : (linIds L).Nodup := by
      simp only [linIds, List.filterMap_cons] at hn
      cases e : linIdOf v <;> simp only [e] at hn
      · exact hn
      · exact (List.nodup_cons.mp hn).2
    cases j with
    | zero =>
      cases j' with
      | zero => rfl
      | succ j' =>
        simp only [List.getElem_cons_zero] at h
        simp only [List.getElem_cons_succ] at h'
        have hm := mem_linIds L j' (by simpa using hj') n h'
        simp only [linIds, List.filterMap_cons, h] at hn
        exact absurd hm (List.nodup_cons.mp hn).1
    | succ j =>
      cases j' with
      | zero =>
        simp only [List.getElem_cons_zero] at h'
        simp only [List.getElem_cons_succ] at h
        have hm := mem_linIds L j (by simpa using hj) n h
        simp only [linIds, List.filterMap_cons, h'] at hn
        exact absurd hm (List.nodup_cons.mp hn).1
      | succ j' =>
        simp only [List.getElem_cons_succ] at h h'
        exact congrArg (· + 1) (linIds_inj L hn' j j' (by simpa using hj) (by simpa using hj') n h h')

/-- A read of an operand from `s` to `s'` with value `v`: the state is the same and `v`
has no buffers, or `v` is the value of a cell, and the cell holds `.moved` after it. The
buffers of the cell have flat tags (stage NB). -/
def MoveOut (s : State) (v : Val) (s' : State) : Prop :=
  (s' = s ∧ treeBufs s.heap treeDepth v = some [] ∧ linIdOf v = none) ∨
    ∃ c, IsCell s c ∧ c < s.heap.size ∧ s.heap[c]? = some (some v) ∧ (∀ t, v ≠ .task t) ∧
      s' = storeCell s c .moved ∧ TagsFlat s.heap (bufsAt s.heap c)

theorem lins_moveOut {s s' : State} {v : Val} (h : MoveOut s v s') : s'.lins = s.lins := by
  rcases h with ⟨rfl, -⟩ | ⟨c, -, -, -, -, rfl, -⟩
  · rfl
  · rfl

/-- A read keeps the values so far loose, with the new value at the end. -/
theorem loose_moveOut {s s' : State} {pre : List Val} {v : Val} (h : OwnInv s)
    (hL : Loose s pre) (hm : MoveOut s v s') : Loose s' (pre ++ [v]) := by
  obtain ⟨bx, hbx, hn, hd, ho, hcp, ⟨hids, hidc⟩, hfl⟩ := hL
  rcases hm with ⟨rfl, hv, hvl⟩ | ⟨c, hc, hcz, hv, hnt, rfl, hT⟩
  · exact ⟨bx ++ [], treeBufsL_snoc' _ _ _ _ _ _ hbx hv, by simpa using hn,
      fun a ha y hy => hd a ha y (by simpa using hy), fun y hy => ho y (by simpa using hy),
      fun y hy => hcp y (by simpa using hy), ⟨by rw [linIds_snoc, hvl]; simpa using hids,
      fun n hn' => hidc n (by rw [linIds_snoc, hvl] at hn'; simpa using hn')⟩,
      fun y hy => hfl y (by simpa using hy)⟩
  · rcases h.treeC c hc v hv with ⟨bc, hbc⟩ | ⟨tk, htk⟩
    rotate_left
    · exact absurd htk (hnt tk)
    have hB : bufsAt s.heap c = bc := bufsAt_some hv hbc
    have hcO : ∀ y ∈ bc, ¬ IsCell s y ∧ y < s.heap.size ∧ s.kept.getD y false = false :=
      fun y hy => h.out c y hc (hB ▸ hy)
    have hs1 : ∀ y, y ≠ c → (storeCell s c .moved).heap[y]? = s.heap[y]? := by
      intro y hy
      rw [storeCell_heap]; simp [Ne.symm hy]
    have hBc : bufsAt (storeCell s c .moved).heap c = [] :=
      bufsAt_store_self hc hcz (flat_tree _ flat_moved) (by simp)
    have hBo : ∀ y, IsCell s y → y ≠ c → bufsAt (storeCell s c .moved).heap y = bufsAt s.heap y :=
      fun y hy ne => bufsAt_store_other h hy hc ne
    have hnc : ∀ y ∈ bx ++ bc, ¬ IsCell s y := by
      intro y hy
      rcases List.mem_append.mp hy with hy | hy
      · exact (ho y hy).1
      · exact (hcO y hy).1
    -- The id of `v` was in cell `c` only; after the move no cell holds it.
    have hcid : ∀ a n, IsCell s a → cellId (storeCell s c .moved).heap a = some n →
        cellId s.heap a = some n ∧ a ≠ c := by
      intro a n ha hn
      rw [cellId_store s c a _ hcz] at hn
      by_cases e : a = c
      · simp [e, linIdOf] at hn
      · simp only [e, ↓reduceIte] at hn; exact ⟨hn, e⟩
    have hfl' : BufsFlat (storeCell s c .moved) (bx ++ bc) := by
      intro y hy _ xs hxs
      rw [hs1 y fun e => hnc y hy (e ▸ hc)] at hxs
      rcases List.mem_append.mp hy with hy | hy
      · exact hfl y hy xs hxs
      · exact h.elemF hc (hB ▸ hy) hT hxs
    refine ⟨bx ++ bc, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_⟩, hfl'⟩
    rotate_left 5
    · rw [linIds_snoc]
      cases e : linIdOf v with
      | none => simpa using hids
      | some n =>
        refine List.nodup_append.mpr ⟨hids, (by simp), ?_⟩
        intro x hx y hy exy
        simp only [List.mem_singleton] at hy
        subst hy; subst exy
        exact (hidc x hx).2.1 c hc (by rw [cellId_some hv]; exact e)
    · intro n hn'
      rw [linIds_snoc] at hn'
      rcases List.mem_append.mp hn' with hn' | hn'
      · obtain ⟨h1, h2, h3⟩ := hidc n hn'
        exact ⟨h1, fun a ha ha' => h2 a ha (hcid a n ha ha').1, h3⟩
      · cases e : linIdOf v with
        | none => rw [e] at hn'; cases hn'
        | some m =>
          rw [e] at hn'
          simp only [List.mem_singleton] at hn'
          subst hn'
          have hcm : cellId s.heap c = some n := by rw [cellId_some hv]; exact e
          refine ⟨h.lid c n hc hcm, fun a ha ha' => ?_, h.lflag c n hc hcm⟩
          obtain ⟨h1, h2⟩ := hcid a n ha ha'
          exact h2 (h.luniq a c n ha hc h1 hcm)
    · have hbx' : treeBufsL (storeCell s c .moved).heap treeDepth pre = some bx :=
        treeBufsL_congr _ _ _ _ _ hbx fun y hy => hs1 y fun e => (ho y hy).1 (e ▸ hc)
      have hbc' : treeBufs (storeCell s c .moved).heap treeDepth v = some bc :=
        treeBufs_congr _ _ _ _ _ hbc fun y hy => hs1 y fun e => (hcO y hy).1 (e ▸ hc)
      exact treeBufsL_snoc' _ _ _ _ _ _ hbx' hbc'
    · refine List.nodup_append.mpr ⟨hn, hB ▸ h.nodup c hc, ?_⟩
      intro y hy z hz e
      subst e
      exact hd c hc y hy (hB ▸ hz)
    · intro a ha y hy hm
      have ha' : IsCell s a := ha
      by_cases e : a = c
      · subst e; rw [hBc] at hm; cases hm
      · rw [hBo a ha' e] at hm
        rcases List.mem_append.mp hy with hy | hy
        · exact hd a ha' y hy hm
        · exact h.disj c a hc ha' (Ne.symm e) y (hB ▸ hy) hm
    · intro y hy
      have hyc := hnc y hy
      have : y < s.heap.size ∧ s.kept.getD y false = false := by
        rcases List.mem_append.mp hy with hy | hy
        · exact (ho y hy).2
        · exact (hcO y hy).2
      exact ⟨hyc, by simpa [storeCell] using this.1, this.2⟩
    · intro y hy
      show s.capture.getD y false = false
      rcases List.mem_append.mp hy with hy | hy
      · exact hcp y hy
      · exact h.capB c y hc (hB ▸ hy)

/-- The buffers of the value at index `j` are a part of the buffers of the list. -/
theorem treeBufsL_get (h : Array (Option Val)) (n : Nat) :
    ∀ (L : List Val) (bx : List Addr), treeBufsL h n L = some bx → ∀ (j : Nat) (hj : j < L.length),
      ∃ bs, treeBufs h n L[j] = some bs ∧ bs.Sublist bx
  | [], _, _, j, hj => absurd hj (by simp)
  | x :: xs, bx, hb, j, hj => by
    obtain ⟨a, b, ha, hb', rfl⟩ := treeBufsL_cons h n x xs bx hb
    cases j with
    | zero => exact ⟨a, ha, List.sublist_append_left _ _⟩
    | succ k =>
      obtain ⟨bs, hbs, hsub⟩ := treeBufsL_get h n xs b hb' k (by simpa using hj)
      exact ⟨bs, hbs, hsub.trans (List.sublist_append_right _ _)⟩

/-- The values at two different indexes have no buffer in common. -/
theorem treeBufsL_disj (h : Array (Option Val)) (n : Nat) :
    ∀ (L : List Val) (bx : List Addr), treeBufsL h n L = some bx → bx.Nodup →
      ∀ (j j' : Nat) (hj : j < L.length) (hj' : j' < L.length), j ≠ j' →
      ∀ b1 b2, treeBufs h n L[j] = some b1 → treeBufs h n L[j'] = some b2 →
      ∀ y ∈ b1, y ∉ b2
  | [], _, _, _, j, _, hj, _, _, _, _, _, _ => absurd hj (by simp)
  | x :: xs, bx, hb, hn, j, j', hj, hj', ne, b1, b2, h1, h2 => by
    obtain ⟨a, b, ha, hb', rfl⟩ := treeBufsL_cons h n x xs bx hb
    obtain ⟨hna, hnb, hab⟩ := List.nodup_append.mp hn
    cases j with
    | zero =>
      cases j' with
      | zero => exact absurd rfl ne
      | succ k' =>
        simp only [List.getElem_cons_zero] at h1
        rw [ha] at h1; cases h1
        obtain ⟨bs, hbs, hsub⟩ := treeBufsL_get h n xs b hb' k' (by simpa using hj')
        simp only [List.getElem_cons_succ] at h2
        rw [hbs] at h2; cases h2
        intro y hy hy2
        exact hab y hy y (hsub.subset hy2) rfl
    | succ k =>
      cases j' with
      | zero =>
        simp only [List.getElem_cons_zero] at h2
        rw [ha] at h2; cases h2
        obtain ⟨bs, hbs, hsub⟩ := treeBufsL_get h n xs b hb' k (by simpa using hj)
        simp only [List.getElem_cons_succ] at h1
        rw [hbs] at h1; cases h1
        intro y hy hy2
        exact hab y hy2 y (hsub.subset hy) rfl
      | succ k' =>
        simp only [List.getElem_cons_succ] at h1 h2
        exact treeBufsL_disj h n xs b hb' hnb k k' (by simpa using hj) (by simpa using hj')
          (fun e => ne (by rw [e])) b1 b2 h1 h2

/-- A state whose new allocations hold the loose values `L`, in order, keeps the
invariant when its new cells are new allocations: each new cell owns the buffers of
its value. -/
theorem own_extend_loose {s S : State} (h : OwnInv s) (L : List Val) (hL : Loose s L)
    (hsz : S.heap.size = s.heap.size + L.length)
    (hold : ∀ a : Addr, a < s.heap.size →
      S.heap[a]? = s.heap[a]? ∧ S.kept.getD a false = s.kept.getD a false)
    (hnew : ∀ (j : Nat) (hj : j < L.length), S.heap[s.heap.size + j]? = some (some L[j]))
    (hc : ∀ a, IsCell S a → IsCell s a ∨ s.heap.size ≤ a)
    (hlt : ∀ a, IsCell s a → a < s.heap.size)
    (hcO : ∀ a : Addr, a < s.heap.size → S.capture.getD a false = s.capture.getD a false)
    (hcN : ∀ a : Addr, s.heap.size ≤ a → S.capture.getD a false = false)
    (hcsz : S.capture.size = S.heap.size) (hlz : LinsUp s S)
    (hkL : ∀ (j : Nat) (hj : j < L.length), KontV S L[j])
    (hcz : s.conts.size ≤ S.conts.size := by own_cz) : OwnInv S := by
  obtain ⟨bx, hbx, hn, hd, ho, hcp, ⟨hids, hidc⟩, hfl⟩ := hL
  -- The buffers of the loose values are old addresses: they keep their values.
  have hsame : ∀ y ∈ bx, S.heap[y]? = s.heap[y]? := fun y hy => (hold y (ho y hy).2.1).1
  -- The buffers of a new allocation: those of its value.
  have newB : ∀ (j : Nat) (hj : j < L.length), ∃ bs,
      treeBufs S.heap treeDepth L[j] = some bs ∧ bs.Sublist bx ∧
      bufsAt S.heap (s.heap.size + j) = bs ∧ treeBufs s.heap treeDepth L[j] = some bs := by
    intro j hj
    obtain ⟨bs, hbs, hsub⟩ := treeBufsL_get _ _ L bx hbx j hj
    have hbs' : treeBufs S.heap treeDepth L[j] = some bs :=
      treeBufs_congr _ _ _ _ _ hbs fun y hy => hsame y (hsub.subset hy)
    exact ⟨bs, hbs', hsub, bufsAt_some (hnew j hj) hbs', hbs⟩
  -- Arithmetic on addresses (`omega` does not see through `Addr`).
  have arith : ∀ x : Nat, s.heap.size ≤ x → x < S.heap.size →
      x - s.heap.size < L.length ∧ x = s.heap.size + (x - s.heap.size) :=
    fun x h1 h2 => by omega
  have arith2 : ∀ x : Nat, x < s.heap.size → x < S.heap.size := fun x h1 => by omega
  have oldB : ∀ a, IsCell s a → bufsAt S.heap a = bufsAt s.heap a := by
    intro a ha
    have hla := hlt a ha
    cases hv' : s.heap[a]? with
    | none => simp only [bufsAt, (hold a hla).1, hv']
    | some o =>
      cases o with
      | none => simp only [bufsAt, (hold a hla).1, hv']
      | some w =>
        rcases h.treeC a ha w hv' with ⟨bs, hbs⟩ | ⟨tk, htk⟩
        rotate_left
        · subst htk; simp [bufsAt, (hold a hla).1, hv', treeDepth, treeBufs]
        have hb0 := bufsAt_some hv' hbs
        rw [hb0]
        refine bufsAt_some (by rw [(hold a hla).1]; exact hv') ?_
        exact treeBufs_congr _ _ _ _ _ hbs fun b hb =>
          (hold b (h.out a b ha (hb0 ▸ hb)).2.1).1
  -- A buffer of a cell of `S`: a buffer of an old cell, or of a new allocation.
  have memB : ∀ a, IsCell S a → ∀ y ∈ bufsAt S.heap a, (IsCell s a ∧ y ∈ bufsAt s.heap a) ∨
      (∃ j, ∃ hj : j < L.length, a = s.heap.size + j ∧ ∃ bs,
        treeBufs s.heap treeDepth L[j] = some bs ∧ y ∈ bs ∧ bs.Sublist bx) := by
    intro a ha y hy
    rcases hc a ha with h1 | h2
    · exact Or.inl ⟨h1, oldB a h1 ▸ hy⟩
    · rcases Nat.lt_or_ge a S.heap.size with h3 | h3
      · obtain ⟨hj, ea⟩ := arith a h2 h3
        obtain ⟨bs, -, hsub, hB, hbs⟩ := newB _ hj
        rw [ea, hB] at hy
        exact Or.inr ⟨_, hj, ea, bs, hbs, hy, hsub⟩
      · simp [bufsAt, Array.getElem?_eq_none h3] at hy
  -- The linear id of a cell of `S`: that of an old cell, or of a loose value.
  have idC : ∀ a n, IsCell S a → cellId S.heap a = some n →
      (IsCell s a ∧ cellId s.heap a = some n) ∨
        (∃ j, ∃ hj : j < L.length, a = s.heap.size + j ∧ linIdOf L[j] = some n) := by
    intro a n ha hn
    rcases hc a ha with h1 | h2
    · exact Or.inl ⟨h1, by rw [← cellId_congr (hold a (hlt a h1)).1]; exact hn⟩
    · rcases Nat.lt_or_ge a S.heap.size with h3 | h3
      · obtain ⟨hj, ea⟩ := arith a h2 h3
        refine Or.inr ⟨_, hj, ea, ?_⟩
        rw [ea, cellId_some (hnew _ hj)] at hn; exact hn
      · simp [cellId, Array.getElem?_eq_none h3] at hn
  refine ⟨fun a ha v hv => ?_, fun a ha => ?_, fun a a' ha ha' ne y hy hy' => ?_,
    fun a y ha hy => ?_, fun a ha => ?_, fun a y ha hy => ?_, hcsz, fun a n ha hn => ?_,
    fun a n ha hn => ?_, fun a b n ha hb hna hnb => ?_, fun a y ha hy _ xs hxs => ?_,
    fun a k ha hv => ?_⟩
  rotate_left 6
  · rcases idC a n ha hn with ⟨h1, h2⟩ | ⟨j, hj, -, h2⟩
    · exact Nat.lt_of_lt_of_le (h.lid a n h1 h2) hlz.size
    · exact Nat.lt_of_lt_of_le (hidc n (mem_linIds L j hj n h2)).1 hlz.size
  · rcases idC a n ha hn with ⟨h1, h2⟩ | ⟨j, hj, -, h2⟩
    · obtain ⟨st, e⟩ := h.lflag a n h1 h2; exact hlz.flag e
    · obtain ⟨st, e⟩ := (hidc n (mem_linIds L j hj n h2)).2.2; exact hlz.flag e
  · rcases idC a n ha hna with ⟨h1, h2⟩ | ⟨j, hj, ea, h2⟩ <;>
      rcases idC b n hb hnb with ⟨h1', h2'⟩ | ⟨j', hj', eb, h2'⟩
    · exact h.luniq a b n h1 h1' h2 h2'
    · exact absurd h2 ((hidc n (mem_linIds L j' hj' n h2')).2.1 a h1)
    · exact absurd h2' ((hidc n (mem_linIds L j hj n h2)).2.1 b h1')
    · rw [ea, eb, linIds_inj L hids j j' hj hj' n h2 h2']
  · rcases memB a ha y hy with ⟨h1, hy1⟩ | ⟨j, hj, -, bs, -, hyb, hsub⟩
    · rw [(hold y (h.out a y h1 hy1).2.1).1] at hxs; exact h.nolin a y h1 hy1 xs hxs
    · have hyb' := hsub.subset hyb
      rw [hsame y hyb'] at hxs; exact fun z hz => (hfl y hyb' xs hxs z hz).ok
  · rcases hc a ha with h1 | h2
    · rw [(hold a (hlt a h1)).1] at hv
      exact Nat.lt_of_lt_of_le (h.kont a k h1 hv) hcz
    · have h3 : a < S.heap.size := lt_of_getElem? hv
      obtain ⟨hj, ea⟩ := arith a h2 h3
      rw [ea, hnew _ hj] at hv
      simp only [Option.some.injEq] at hv
      exact hkL _ hj k hv
  · rcases hc a ha with h1 | h2
    · have hla := hlt a h1
      rw [(hold a hla).1] at hv
      rcases h.treeC a h1 v hv with ⟨bs, hbs⟩ | ⟨tk, htk⟩
      rotate_left
      · exact .inr ⟨tk, htk⟩
      have hb0 := bufsAt_some hv hbs
      rw [treeBufs_congr _ _ _ _ _ hbs fun b hb => (hold b (h.out a b h1 (hb0 ▸ hb)).2.1).1]
      exact .inl rfl
    · have h3 : a < S.heap.size := lt_of_getElem? hv
      obtain ⟨hj, ea⟩ := arith a h2 h3
      obtain ⟨bs, hbs', -, -, -⟩ := newB _ hj
      rw [ea, hnew _ hj] at hv
      cases hv
      rw [hbs']; exact .inl rfl
  · rcases hc a ha with h1 | h2
    · rw [oldB a h1]; exact h.nodup a h1
    · rcases Nat.lt_or_ge a S.heap.size with h3 | h3
      · obtain ⟨hj, ea⟩ := arith a h2 h3
        obtain ⟨bs, -, hsub, hB, -⟩ := newB _ hj
        rw [ea, hB]; exact hsub.nodup hn
      · simp [bufsAt, Array.getElem?_eq_none h3]
  · rcases memB a ha y hy with ⟨h1, hy1⟩ | ⟨j, hj, rfl, bs, hbs, hyb, hsub⟩ <;>
      rcases memB a' ha' y hy' with ⟨h1', hy1'⟩ | ⟨j', hj', rfl, bs', hbs', hyb', hsub'⟩
    · exact h.disj a a' h1 h1' ne y hy1 hy1'
    · exact hd a h1 y (hsub'.subset hyb') hy1
    · exact hd a' h1' y (hsub.subset hyb) hy1'
    · exact treeBufsL_disj _ _ L bx hbx hn j j' hj hj' (fun e => ne (by rw [e])) bs bs' hbs hbs'
        y hyb hyb'
  · have key : ¬ IsCell s y ∧ y < s.heap.size ∧ s.kept.getD y false = false := by
      rcases memB a ha y hy with ⟨h1, hy1⟩ | ⟨j, hj, -, bs, -, hyb, hsub⟩
      · exact h.out a y h1 hy1
      · exact ho y (hsub.subset hyb)
    obtain ⟨o1, o2, o3⟩ := key
    refine ⟨fun hcy => ?_, arith2 y o2, by rw [(hold y o2).2]; exact o3⟩
    rcases hc y hcy with h1 | h2
    · exact o1 h1
    · exact absurd o2 (Nat.not_lt.mpr h2)
  · rcases hc a ha with h1 | h2
    · rw [hcO a (hlt a h1)]; exact h.capC a h1
    · exact hcN a h2
  · rcases memB a ha y hy with ⟨h1, hy1⟩ | ⟨j, hj, -, bs, -, hyb, hsub⟩
    · rw [hcO y (h.out a y h1 hy1).2.1]; exact h.capB a y h1 hy1
    · have hyb' := hsub.subset hyb
      rw [hcO y (ho y hyb').2.1]; exact hcp y hyb'

end Weft.Safety
