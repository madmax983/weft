/-
The elements of a `Vec`: checked indexes (Track M, stage E1).

A read of `v[i]` is `Bounds v i` and then a statement with the place `v[i]`. The bounds
check gives a fault for an index out of range, and it keeps the state. So right after it
the index is in range (`Guard`): the place `v` names a `Vec` whose buffer holds a list, and
the cell of `i` holds an integer below the length of the list. `guardsAt` gives the checks
that stand directly before a statement, and `At` holds their facts (`GuardsOk`).

`placePtr` is the pointer of a place with `Field` and `Variant` steps after an optional
dereference: the check and the read find the same `Vec`. `index_safe` shows that a place
with a checked index has a value of the shape that `ixKind` gives.
-/
import Weft.Safety.Path

namespace Weft.Safety

open Weft.Sem Weft.IR

/-- One step of the loop of `evalPlace` after the root of the place. -/
def placeStep (pr : Proj) (p : Ptr) : M (ForInStep Ptr) := do
  match pr with
  | .Field i => pure (.yield { p with path := p.path ++ [i] })
  | .Variant k =>
    match ← load p with
    | .enm _ k' _ => if k != k' then fault "this value is another variant: it has no such field"
                     pure (.yield p)
    | _ => ub "a variant step on a value that is not an enum"
  | .Deref .Ref =>
    match ← load p with
    | .ref q => pure (.yield q)
    | .slice .. => pure (.yield p)
    | _ => ub "a dereference of a value that is not a reference"
  | .Index l =>
    let i ← intOf (← load ⟨← cellOf l, []⟩)
    match ← derefVal (← load p) with
    | .vec a _ =>
      if i < 0 then fault "a negative index"
      pure (.yield ⟨a, [i.toNat]⟩)
    | .slice a lo _ =>
      if i < 0 then fault "a negative index"
      pure (.yield ⟨a, [lo + i.toNat]⟩)
    | _ => ub "an index of a value that is not a Vec"
  | _ => unsupported "a step that is not in the fragment"

/-- The steps that `placeStep` knows. -/
def ixProj : Proj → Bool
  | .Field _ | .Variant _ | .Deref .Ref | .Index _ => true
  | _ => false

theorem run_forIn_congr {α β} (xs : List α) (F G : α → β → M (ForInStep β))
    (h : ∀ a ∈ xs, ∀ b s, StateT.run (ExceptT.run (F a b)) s = StateT.run (ExceptT.run (G a b)) s) :
    ∀ (b : β) (s : State), StateT.run (ExceptT.run (forIn xs b F)) s =
      StateT.run (ExceptT.run (forIn xs b G)) s := by
  induction xs with
  | nil => intro b s; rfl
  | cons a xs ih =>
    intro b s
    simp only [List.forIn_cons, run_bind, h a (List.mem_cons_self ..) b s]
    split
    · rename_i r s1 _
      cases r with
      | done b => rfl
      | yield b => exact ih (fun a ha => h a (List.mem_cons_of_mem _ ha)) b s1
    · rfl

/-- The place of a plain local: the loop of `placeStep` from its cell. -/
theorem run_evalPlace_steps (s : State) (f : Frame) (l : LocalId) (a : Addr) (n : Nat)
    (ht : TopIs s f) (hl : PlainLocal f l a) (ps : Array Proj)
    (hps : ∀ pr ∈ ps.toList, ixProj pr = true) :
    StateT.run (ExceptT.run (evalPlace.go (n + 1) ⟨l, ps⟩)) s =
      StateT.run (ExceptT.run (forIn ps.toList (⟨a, []⟩ : Ptr) placeStep)) s := by
  unfold evalPlace.go
  simp only [bind_pure]
  simp only [run_bind, run_top s f ht, hl.copyEnv, hl.view]
  simp only [run_cellOf s f l a ht hl.cell, run_pure]
  refine run_forIn_congr _ _ _ (fun pr hpr p s => ?_) _ _
  cases pr with
  | Field i => rfl
  | Variant k =>
    simp only [placeStep, run_bind]
    split
    · rename_i v _ _
      cases v with
      | enm _ j _ => by_cases h : (k != j) = true <;> simp only [h] <;> rfl
      | _ => rfl
    · rfl
  | Deref d =>
    cases d with
    | Ref =>
      simp only [placeStep, run_bind]
      split
      · rename_i v _ _; cases v <;> rfl
      · rfl
    | _ => cases hps _ hpr
  | Index l =>
    simp only [placeStep, run_bind]
    split
    · split
      · split
        · split
          · split
            · rename_i i _ _ _ _ _ _ _ _ v _ _
              cases v <;> first | rfl | (by_cases h : i < 0 <;> simp only [h] <;> rfl)
            · rfl
          · rfl
        · rfl
      · rfl
    · rfl
  | _ => cases hps _ hpr

/-- The path of the `Field` steps of `r`. -/
def fieldsOf : List Proj → List Nat
  | [] => []
  | .Field j :: r => j :: fieldsOf r
  | _ :: r => fieldsOf r

/-- Each step of a path with a shape is a step of the fragment. -/
theorem projKind_steps : ∀ (r : List Proj) (pk : PK) (k : VTy), projKind pk r = some k →
    ∀ pr ∈ r, ixProj pr = true
  | [], _, _, _, _, h => by cases h
  | pr :: r, pk, k, hk, x, hx => by
    unfold projKind at hk
    split at hk
    · rename_i he; cases he
    all_goals try (cases hk; done)
    all_goals
      rename_i he
      injection he with h1 h2
      subst h1 h2
      split at hk
      · rcases List.mem_cons.mp hx with rfl | hx
        · rfl
        · exact projKind_steps r _ k hk x hx
      · cases hk

theorem run_placeStep_field (s : State) (i : Nat) (p : Ptr) :
    StateT.run (ExceptT.run (placeStep (.Field i) p)) s = (.ok (.yield ⟨p.addr, p.path ++ [i]⟩), s) := rfl

/-- The loop of `evalPlace` on `Field` and `Variant` steps `r` from a value of shape `pk`,
with steps `more` after them: the pointer after `r` is the path of the fields of `r`, and it
has a value of the shape. -/
theorem steps_path (s : State) (a : Addr) (v : Val) (hv : s.heap[a]? = some (some v))
    (more : List Proj) (Q : Ptr → State → Prop) :
    ∀ (r : List Proj) (ps : List Nat) (pk : PK) (w : Val) (k : VTy),
      v.get? ps = some w → PKOk pk w → projKind pk r = some k →
      (∀ w', v.get? (ps ++ fieldsOf r) = some w' → ValOk k w' →
        Safe (forIn more (⟨a, ps ++ fieldsOf r⟩ : Ptr) placeStep) s Q) →
      Safe (forIn (r ++ more) (⟨a, ps⟩ : Ptr) placeStep) s Q := by
  intro r
  induction r with
  | nil =>
    intro ps pk w k hw hpk hk hQ
    cases pk with
    | ty k' =>
      simp only [projKind, Option.some.injEq] at hk
      subst hk
      simp only [fieldsOf, List.append_nil] at hQ
      exact hQ w hw hpk
    | var ks => simp [projKind] at hk
  | cons pr r ih =>
    intro ps pk w k hw hpk hk hQ
    have hfield : ∀ (ks : List VTy) (ws : List Val) (j : Nat), pr = .Field j → ValOks ks ws →
        w.part? j = ws[j]? → (match ks[j]? with
          | some k => projKind (.ty k) r
          | none => none) = some k →
        Safe (forIn (Proj.Field j :: r ++ more) (⟨a, ps⟩ : Ptr) placeStep) s Q := by
      rintro ks ws j rfl hks hpart hk
      split at hk
      · rename_i k' hk'
        obtain ⟨x, hx, hxk⟩ := valOks_get hks hk'
        unfold Safe
        simp only [List.cons_append, List.forIn_cons, run_bind, run_placeStep_field]
        refine ih (ps ++ [j]) (.ty k') x k (by rw [get?_append, hw]; simp [hpart, hx]) hxk hk ?_
        simp only [fieldsOf] at hQ
        simp only [List.append_assoc, List.singleton_append]
        exact hQ
      · cases hk
    cases pr with
    | Field j =>
      cases pk with
      | ty k0 =>
        cases k0 with
        | tuple ks =>
          cases w with
          | tuple ws => exact hfield ks ws j rfl hpk rfl hk
          | _ => exact hpk.elim
        | strct a0 ks =>
          cases w with
          | strct a' ws l => exact hfield ks ws j rfl hpk.2.2 rfl hk
          | _ => exact hpk.elim
        | lin a0 ks =>
          cases w with
          | strct a' ws l => exact hfield ks ws j rfl hpk.2 rfl hk
          | _ => exact hpk.elim
        | _ => simp [projKind] at hk
      | var ks =>
        obtain ⟨a', j', ws, rfl, hws⟩ := hpk
        exact hfield ks ws j rfl hws rfl hk
    | Variant j =>
      cases pk with
      | ty k0 =>
        cases k0 with
        | enm a0 kss =>
          simp only [projKind] at hk
          split at hk
          · rename_i ks hks
            cases w with
            | enm a' j' ws =>
              rw [List.cons_append, List.forIn_cons]
              refine safe_bind _ _ s _ (fun x s' => s' = s ∧ x = .yield ⟨a, ps⟩ ∧ j = j') ?_ ?_
              · unfold Safe
                simp only [placeStep, run_bind, run_load_path s a v _ ps hv hw]
                by_cases hj : j = j'
                · subst hj
                  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, run_pure]
                  exact ⟨trivial, trivial, trivial⟩
                · have : (j != j') = true := by simpa using hj
                  simp only [this, ↓reduceIte, run_bind]
                  trivial
              · rintro _ _ ⟨rfl, rfl, rfl⟩
                exact ih ps (.var ks) _ k hw ⟨a', j, ws, rfl, variantOk_get hpk.2 hks⟩ hk hQ
            | _ => exact hpk.elim
          · cases hk
        | _ => simp [projKind] at hk
      | var ks => simp [projKind] at hk
    | _ => cases pk <;> (try rename_i k0; try cases k0) <;> simp [projKind] at hk

/-- The pointer of place `p` with `Field` and `Variant` steps, after an optional
dereference of the local, in heap `h` for a frame with the cells `cs`. -/
def placePtr (h : Array (Option Val)) (cs : Array (Option Addr)) (p : Place) : Option Ptr :=
  match cs[p.local]? with
  | some (some a) =>
    match p.proj.toList with
    | .Deref .Ref :: rest =>
      match h[a]? with
      | some (some (.ref q)) => some ⟨q.addr, q.path ++ fieldsOf rest⟩
      | _ => none
    | r => some ⟨a, fieldsOf r⟩
  | _ => none

/-- A place `l.pre` of `heavyPlace` with steps `more` after it: the pointer after `pre` is
`placePtr`, and it has a value of the shape in a cell of a frame. -/
theorem heavyPlace_steps {tys : Tys} {bd : Body} {s : State} {f : Frame} {c i : Cells}
    (hinv : FrameInv tys bd s f c i) (l : LocalId) (pre more : List Proj) (k : VTy)
    (h : heavyPlace tys bd i ⟨l, pre.toArray⟩ = some k)
    (hmore : ∀ pr ∈ more, ixProj pr = true) (Q : Ptr → State → Prop)
    (hQ : ∀ (b : Addr) (qs : List Nat) (w x : Val),
      placePtr s.heap f.cells ⟨l, pre.toArray⟩ = some ⟨b, qs⟩ → IsCell s b →
      s.heap[b]? = some (some w) → w.get? qs = some x → ValOk k x →
      Safe (forIn more (⟨b, qs⟩ : Ptr) placeStep) s Q) :
    Safe (evalPlace ⟨l, (pre ++ more).toArray⟩) s Q := by
  unfold heavyPlace at h
  split at h
  · rename_i hi
    simp only at hi h
    split at h
    · rename_i k0 hk0
      obtain ⟨a, w, ha, hw, hwk⟩ := heavy_cell hinv hi hk0
      refine (safe_congr _ _ s _ (run_evalPlace_steps s f l a 99999 hinv.top
        (plain_of_inv hinv ha) _ fun pr hpr => ?_)).mpr ?_
      · rcases List.mem_append.mp hpr with hpr | hpr
        · exact projKind_steps _ _ _ h pr hpr
        · exact hmore pr hpr
      refine steps_path s a w hw more Q pre [] (.ty k0) w k rfl hwk h fun x hx hxk => ?_
      refine hQ a _ w x ?_ (isCell_top hinv.top ha) hw hx hxk
      simp only [placePtr, ha, List.nil_append]
      split
      · rename_i rest
        cases k0 <;> simp [projKind] at h
      · rfl
    · split at h
      · rename_i k0 rest hr
        split at h
        · rename_i ht
          obtain ⟨a, v, ha, hv, hra⟩ := hinv.vrefs l hi (by simp [hr])
          obtain ⟨b, qs, rfl, ⟨w, hw, -, kr, -, hwk, hph⟩, hcb, -⟩ :=
            vref_cell hinv hr hra (List.all_eq_true.mp ht)
          obtain ⟨x, hx, hxk⟩ := valOk_heavyPath qs kr k0 w hwk hph
          refine (safe_congr _ _ s _ (run_evalPlace_steps s f l a 99999 hinv.top
            (plain_of_inv hinv ha) _ fun pr hpr => ?_)).mpr ?_
          · rcases List.mem_cons.mp hpr with rfl | hpr
            · rfl
            rcases List.mem_append.mp hpr with hpr | hpr
            · exact projKind_steps _ _ _ h pr hpr
            · exact hmore pr hpr
          simp only [List.cons_append, List.forIn_cons]
          refine safe_bind _ _ s _ (fun x s' => s' = s ∧ x = .yield ⟨b, qs⟩) ?_ ?_
          · unfold Safe
            simp only [placeStep, run_bind, run_load s a _ hv, run_pure]
            exact ⟨trivial, trivial⟩
          rintro _ _ ⟨rfl, rfl⟩
          refine steps_path _ b w hw more Q rest qs (.ty k0) x k hx hxk h fun y hy hyk => ?_
          exact hQ b _ w y (by simp only [placePtr, ha, hv]) hcb hw hy hyk
        · cases h
      · cases h
  · cases h

/-- The checked index `g = (p, j)` in heap `h` for a frame with the cells `cs`: `p` names a
`Vec`, and the cell of `j` holds an index of an element of its buffer. -/
def Guard (h : Array (Option Val)) (cs : Array (Option Addr)) (g : Place × LocalId) : Prop :=
  ∃ (b : Addr) (qs : List Nat) (w : Val) (a : Addr) (t : Option VTy) (xs : List Val) (c : Addr)
    (m : Int), placePtr h cs g.1 = some ⟨b, qs⟩ ∧ h[b]? = some (some w) ∧
    w.get? qs = some (.vec a t) ∧ h[a]? = some (some (.list t xs)) ∧
    cs[g.2]? = some (some c) ∧ h[c]? = some (some (.int m)) ∧ 0 ≤ m ∧ m.toNat < xs.length

/-- The first `Index` step of a place: the steps before it, its local and the steps after
it. -/
def splitIx : List Proj → Option (List Proj × LocalId × List Proj)
  | [] => none
  | .Index j :: r => some ([], j, r)
  | pr :: r => (splitIx r).map fun x => (pr :: x.1, x.2)

theorem splitIx_eq : ∀ {r pre post : List Proj} {j : LocalId},
    splitIx r = some (pre, j, post) → r = pre ++ .Index j :: post
  | [], _, _, _, h => by cases h
  | pr :: r, pre, post, j, h => by
    unfold splitIx at h
    split at h
    · cases h
    · rename_i he; cases he; cases h; rfl
    · rename_i he
      cases he
      obtain ⟨⟨a, b⟩, h1, h2⟩ := Option.map_eq_some_iff.mp h
      cases h2
      rw [splitIx_eq h1]; rfl

/-- The shape of a place with one `Index` step that is a checked index of `G`: a part of an
element of a `Vec` in a value of a heavy shape. -/
def ixKind (tys : Tys) (bd : Body) (i : Cells) (G : List (Place × LocalId)) (p : Place) :
    Option VTy :=
  match splitIx p.proj.toList with
  | some (pre, j, post) =>
    if G.any (fun g => g.1.local == p.local && decide (g.1.proj.toList = pre) && g.2 == j) then
      match heavyPlace tys bd i ⟨p.local, pre.toArray⟩ with
      | some (.vec e) => projKind (.ty e) post
      | _ => none
    else none
  | none => none

/-- A place with a checked index has no UB: it is a part of its shape in an element of the
buffer of a `Vec`, which is a part of the value of a cell of a frame. -/
theorem index_safe {tys : Tys} {bd : Body} {s : State} {f : Frame} {c i : Cells}
    (hinv : FrameInv tys bd s f c i) (G : List (Place × LocalId))
    (hG : ∀ g ∈ G, Guard s.heap f.cells g) (p : Place) (k : VTy)
    (h : ixKind tys bd i G p = some k) :
    Safe (evalPlace p) s fun q s' => s' = s ∧
      ∃ w x, s.heap[q.addr]? = some (some w) ∧ w.get? q.path = some x ∧ ValOk k x := by
  obtain ⟨l, px⟩ := p
  unfold ixKind at h
  split at h
  · rename_i pre j post hsp
    split at h
    · rename_i hgm
      split at h
      · rename_i e he
        have hpx : px = (pre ++ .Index j :: post).toArray := by
          rw [← splitIx_eq hsp]
        subst hpx
        have hg : Guard s.heap f.cells (⟨l, pre.toArray⟩, j) := by
          obtain ⟨⟨⟨l', pr⟩, j'⟩, hm, hb⟩ := List.any_eq_true.mp hgm
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hb
          obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hb
          exact hG _ hm
        refine heavyPlace_steps hinv l pre _ _ he (fun pr hpr => ?_) _ fun b qs w x hp hcb hw hx hxk => ?_
        · rcases List.mem_cons.mp hpr with rfl | hpr
          · rfl
          · exact projKind_steps _ _ _ h pr hpr
        obtain ⟨b', qs', w', a, t, xs, c, m, hp', hw', hg', ha, hcj, hcm, hm0, hml⟩ := hg
        rw [hp] at hp'; cases hp'
        rw [hw] at hw'; cases hw'
        rw [hx] at hg'; cases hg'
        simp only [ValOk] at hxk
        subst hxk
        have hab : a ∈ bufsAt s.heap b := by
          rcases hinv.own.treeC b hcb w hw with ⟨bs, hbs⟩ | ⟨tk, htk⟩
          · rw [bufsAt_some hw hbs]; exact (get_vec_tree _ qs _ w bs a _ hbs hx).1
          · subst htk; cases qs <;> simp [Val.get?, Val.part?] at hx
        have hyk := (hinv.own.nolin b a hcb hab xs ha xs[m.toNat] (List.getElem_mem hml)).valOk rfl
        rw [List.forIn_cons]
        refine safe_bind _ _ s _ (fun x s' => s' = s ∧ x = .yield ⟨a, [m.toNat]⟩) ?_ ?_
        · unfold Safe
          have hd : StateT.run (ExceptT.run (derefVal (.vec a (some e)))) s =
              (.ok (.vec a (some e)), s) := rfl
          have hd2 : StateT.run (ExceptT.run (intOf (.int m))) s = (.ok m, s) := rfl
          simp only [placeStep, run_bind, run_cellOf s f j c hinv.top hcj, run_load s c _ hcm, hd2,
            run_load_path s b w _ qs hw hx, hd, show ¬ m < 0 by omega, ↓reduceIte, run_pure]
          exact ⟨trivial, trivial⟩
        rintro _ _ ⟨hs, rfl⟩
        rw [hs]
        have := steps_path s a _ ha [] (fun q s' => s' = s ∧
          ∃ w x, s.heap[q.addr]? = some (some w) ∧ w.get? q.path = some x ∧ ValOk k x)
          post [m.toNat] (.ty e) xs[m.toNat] k (by simp [Val.get?, Val.part?, hml]) hyk h
          fun x hx hxk => ⟨rfl, _, x, ha, hx, hxk⟩
        rw [List.append_nil] at this
        exact this
      · cases h
    · cases h
  · cases h

end Weft.Safety
