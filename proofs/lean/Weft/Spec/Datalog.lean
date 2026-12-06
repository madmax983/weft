/-
Datalog in Lean (Track M, stage M3): the syntax of the spec, its stratified model,
and an evaluator with the proof that it computes that model.

* The syntax (`Rule`, `Spec`) is a deep embedding. `spec2lean` writes the rules of
  `spec/weft.dl` as values of it (`Weft/Spec/Gen.lean`).
* The meaning of one stratum (`Model L rs`) is the least interpretation that holds
  the lower relations `L` and that is closed under the rules `rs`. A negated atom
  reads `L`. The meaning of a spec (`StratModel`) applies the strata in order.
* The evaluator (`Spec.eval`) checks the rules (`Rule.wf`: range restriction, no `_`
  outside positive atoms) and the strata (`Spec.stratOk`), then runs each stratum to
  a fixpoint. `eval_correct`: when it gives a database, the database holds exactly
  the tuples of `StratModel`.

The evaluator is naive (each round runs all rules on all tuples). The proof does
not depend on that: a faster join only needs `cands` with the two properties of
`fire_sound` and `fire_complete`.
-/
import Std.Data.HashMap
import Std.Data.HashSet

namespace Weft.Spec

/-! ## Syntax -/

/-- A value of a fact: an integer or a symbol. -/
inductive Value where
  | int (i : Int)
  | sym (s : String)
  deriving DecidableEq, Hashable, Repr, Inhabited

abbrev Tuple := List Value

inductive Term where
  | var (x : String)
  | wild
  | val (v : Value)
  deriving DecidableEq, Repr, Inhabited

structure Atom where
  rel : String
  args : List Term
  deriving DecidableEq, Repr, Inhabited

inductive Lit where
  | pos (a : Atom)
  | neg (a : Atom)
  | eq (l r : Term)
  | ne (l r : Term)
  deriving DecidableEq, Repr, Inhabited

structure Rule where
  head : Atom
  body : List Lit
  deriving DecidableEq, Repr, Inhabited

/-- A spec: the rules, the strata in evaluation order, and the arity of each
relation. -/
structure Spec where
  rules : List Rule
  strata : List (List String)
  arities : List (String × Nat)
  deriving Repr, Inhabited

/-! ## Meaning -/

/-- An interpretation: the tuples of each relation. -/
abbrev Interp := String → Tuple → Prop

/-- A value for each variable. -/
abbrev Valuation := String → Value

def Term.eval (θ : Valuation) : Term → Value
  | .var x => θ x
  | .val v => v
  | .wild => .int 0

/-- Term `a` can stand for value `v` under `θ`. `_` stands for each value. -/
def Term.Fits (θ : Valuation) : Term → Value → Prop
  | .var x, v => θ x = v
  | .wild, _ => True
  | .val c, v => c = v

/-- The arguments `as` can stand for tuple `t` under `θ`. -/
def Fits (θ : Valuation) : List Term → Tuple → Prop
  | [], [] => True
  | a :: as, v :: vs => a.Fits θ v ∧ Fits θ as vs
  | _, _ => False

/-- The tuple of an atom with no `_`. -/
def Atom.tuple (θ : Valuation) (a : Atom) : Tuple := a.args.map (Term.eval θ)

/-- Literal `l` holds under `θ`: a positive atom in `I`, a negated atom not in the
lower relations `L`. -/
def Lit.Holds (L I : Interp) (θ : Valuation) : Lit → Prop
  | .pos a => ∃ t, I a.rel t ∧ Fits θ a.args t
  | .neg a => ¬ ∃ t, L a.rel t ∧ Fits θ a.args t
  | .eq l r => l.eval θ = r.eval θ
  | .ne l r => l.eval θ ≠ r.eval θ

/-- `I` is closed under the rules `rs`. -/
def Closed (L : Interp) (rs : List Rule) (I : Interp) : Prop :=
  ∀ r ∈ rs, ∀ θ : Valuation, (∀ l ∈ r.body, l.Holds L I θ) → I r.head.rel (r.head.tuple θ)

/-- The least interpretation that holds `L` and is closed under `rs`. -/
def Model (L : Interp) (rs : List Rule) : Interp :=
  fun rel t => ∀ I : Interp, (∀ r u, L r u → I r u) → Closed L rs I → I rel t

theorem model_base {L : Interp} {rs : List Rule} {r : String} {t : Tuple} (h : L r t) :
    Model L rs r t :=
  fun _ hL _ => hL r t h

theorem model_least {L I : Interp} {rs : List Rule} (hL : ∀ r u, L r u → I r u)
    (hC : Closed L rs I) {r : String} {t : Tuple} (h : Model L rs r t) : I r t :=
  h I hL hC

theorem holds_mono {L I J : Interp} {θ : Valuation} {l : Lit} (hIJ : ∀ r u, I r u → J r u)
    (h : l.Holds L I θ) : l.Holds L J θ := by
  cases l with
  | pos a =>
    obtain ⟨t, hm, hf⟩ := h
    exact ⟨t, hIJ _ _ hm, hf⟩
  | neg _ => exact h
  | eq _ _ => exact h
  | ne _ _ => exact h

theorem model_closed {L : Interp} {rs : List Rule} : Closed L rs (Model L rs) := by
  intro r hr θ hb I hL hC
  apply hC r hr θ
  intro l hl
  exact holds_mono (fun _ _ h => h I hL hC) (hb l hl)

/-- The rules of a stratum: the rules whose head is in it. -/
def rulesOf (rs : List Rule) (st : List String) : List Rule :=
  rs.filter (fun r => st.contains r.head.rel)

/-- The stratified model: each stratum in order, on the result of the strata
before it. -/
def StratModel (rs : List Rule) : List (List String) → Interp → Interp
  | [], L => L
  | st :: rest, L => StratModel rs rest (Model L (rulesOf rs st))

/-! ## The checks of a spec -/

def Term.vars : Term → List String
  | .var x => [x]
  | _ => []

def Term.isWild : Term → Bool
  | .wild => true
  | _ => false

def Atom.vars (a : Atom) : List String := a.args.flatMap Term.vars

/-- The positive atoms of a body, in order. -/
def posAtoms (body : List Lit) : List Atom :=
  body.filterMap fun
    | .pos a => some a
    | _ => none

/-- The variables that the positive atoms of a body bind. -/
def posVars (body : List Lit) : List String := (posAtoms body).flatMap Atom.vars

/-- A term outside a positive atom: not `_`, and its variable is bound. -/
def termOk (pv : List String) (t : Term) : Bool :=
  !t.isWild && t.vars.all (pv.contains ·)

/-- A rule is range restricted: each variable of the head, of a negated atom and of
a comparison is in a positive atom, and only positive atoms have `_`. -/
def Rule.wf (r : Rule) : Bool :=
  let pv := posVars r.body
  r.head.args.all (termOk pv) &&
    r.body.all fun
      | .pos _ => true
      | .neg a => a.args.all (termOk pv)
      | .eq l k | .ne l k => termOk pv l && termOk pv k

/-- The index of the first stratum that holds `rel`. -/
def stratumOf (sts : List (List String)) (rel : String) : Option Nat :=
  sts.findIdx? (·.contains rel)

/-- The strata are a stratification of the rules: each relation is in at most one
stratum, the head of each rule is in a stratum, a positive atom of a derived relation
is in the stratum of the head or before it, and a negated atom of a derived relation
is before it. -/
def Spec.stratOk (s : Spec) : Bool :=
  let names := s.strata.flatten
  let defined (rel : String) : Bool := s.rules.any (·.head.rel == rel)
  names.all (fun n => names.count n == 1) &&
    s.rules.all fun r =>
      match stratumOf s.strata r.head.rel with
      | none => false
      | some h =>
        r.body.all fun
          | .pos a => !defined a.rel || (stratumOf s.strata a.rel).any (· ≤ h)
          | .neg a => !defined a.rel || (stratumOf s.strata a.rel).any (· < h)
          | _ => true

/-! ## The database -/

abbrev Rel := Std.HashSet Tuple
abbrev DB := Std.HashMap String Rel

def DB.rel (d : DB) (r : String) : Rel := d.getD r ∅

/-- The interpretation of a database. -/
def DB.Mem (d : DB) : Interp := fun r t => t ∈ d.rel r

def DB.add (d : DB) (r : String) (t : Tuple) : DB := d.insert r ((d.rel r).insert t)

theorem DB.mem_add {d : DB} {r r' : String} {t t' : Tuple} :
    (d.add r t).Mem r' t' ↔ (r = r' ∧ t = t') ∨ d.Mem r' t' := by
  unfold DB.Mem DB.add DB.rel
  rw [Std.HashMap.getD_insert]
  by_cases h : r = r'
  · subst h
    simp only [beq_self_eq_true, ite_true, Std.HashSet.mem_insert, beq_iff_eq, true_and]
  · have : (r == r') = false := by simpa using h
    simp [this, h]

/-- Adds a list of tuples. -/
def DB.addAll (d : DB) (ts : List (String × Tuple)) : DB :=
  ts.foldl (fun d p => d.add p.1 p.2) d

theorem DB.mem_addAll {ts : List (String × Tuple)} :
    ∀ {d : DB} {r : String} {t : Tuple}, (d.addAll ts).Mem r t ↔ (r, t) ∈ ts ∨ d.Mem r t := by
  induction ts with
  | nil => intro d r t; simp [DB.addAll]
  | cons p ps ih =>
    intro d r t
    have : (d.addAll (p :: ps)) = (d.add p.1 p.2).addAll ps := rfl
    rw [this, ih, DB.mem_add]
    obtain ⟨p1, p2⟩ := p
    constructor
    · rintro (h | (⟨h1, h2⟩ | h))
      · exact Or.inl (List.mem_cons_of_mem _ h)
      · subst h1; subst h2; exact Or.inl (List.mem_cons_self ..)
      · exact Or.inr h
    · rw [List.mem_cons]
      rintro ((h | h) | h)
      · cases h; exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inr h)

/-- A database from a list of facts. -/
def DB.ofFacts (fs : List (String × Tuple)) : DB := (∅ : DB).addAll fs

theorem DB.mem_ofFacts {fs : List (String × Tuple)} {r : String} {t : Tuple} :
    (DB.ofFacts fs).Mem r t ↔ (r, t) ∈ fs := by
  unfold DB.ofFacts
  rw [DB.mem_addAll]
  simp [DB.Mem, DB.rel]

/-! ## Substitutions and matching -/

/-- A partial valuation, built by matching atoms against tuples. -/
abbrev Subst := List (String × Value)

/-- `σ` agrees with `θ`. -/
def Le (σ : Subst) (θ : Valuation) : Prop := ∀ x v, σ.lookup x = some v → θ x = v

/-- `σ'` extends `σ`. -/
def Ext (σ σ' : Subst) : Prop := ∀ x v, σ.lookup x = some v → σ'.lookup x = some v

/-- `σ` binds `x`. -/
def Bound (σ : Subst) (x : String) : Prop := (σ.lookup x).isSome = true

theorem lookup_cons' {x y : String} {v : Value} {σ : Subst} :
    ((y, v) :: σ).lookup x = if x = y then some v else σ.lookup x := by
  by_cases h : x = y
  · subst h; simp [List.lookup]
  · have : (x == y) = false := by simpa using h
    simp [List.lookup, this, h]

theorem Ext.refl' {σ : Subst} : Ext σ σ := fun _ _ h => h

theorem Ext.trans' {a b c : Subst} (h1 : Ext a b) (h2 : Ext b c) : Ext a c :=
  fun x v h => h2 x v (h1 x v h)

theorem Le.of_ext {σ σ' : Subst} {θ : Valuation} (he : Ext σ σ') (hl : Le σ' θ) : Le σ θ :=
  fun x v h => hl x v (he x v h)

theorem Bound.of_ext {σ σ' : Subst} {x : String} (he : Ext σ σ') (hb : Bound σ x) :
    Bound σ' x := by
  unfold Bound at *
  cases h : σ.lookup x with
  | none => rw [h] at hb; cases hb
  | some v => rw [he x v h]; rfl

/-- Matches term `a` against value `v`. -/
def matchTerm (σ : Subst) : Term → Value → Option Subst
  | .var x, v =>
    match σ.lookup x with
    | some w => if w = v then some σ else none
    | none => some ((x, v) :: σ)
  | .wild, _ => some σ
  | .val c, v => if c = v then some σ else none

/-- Matches the arguments of an atom against a tuple. -/
def matchArgs (σ : Subst) : List Term → Tuple → Option Subst
  | [], [] => some σ
  | a :: as, v :: vs =>
    match matchTerm σ a v with
    | some σ' => matchArgs σ' as vs
    | none => none
  | _, _ => none

theorem matchTerm_sound {σ σ' : Subst} {a : Term} {v : Value} (h : matchTerm σ a v = some σ') :
    Ext σ σ' ∧ ∀ θ, Le σ' θ → a.Fits θ v := by
  cases a with
  | var x =>
    simp only [matchTerm] at h
    cases hx : σ.lookup x with
    | some w =>
      rw [hx] at h
      by_cases hwv : w = v
      · simp only [hwv, ite_true, Option.some.injEq] at h
        subst h
        exact ⟨Ext.refl', fun θ hl => by simp only [Term.Fits]; rw [hl x w hx, hwv]⟩
      · simp [hwv] at h
    | none =>
      rw [hx] at h
      simp only [Option.some.injEq] at h
      subst h
      refine ⟨fun y u hy => ?_, fun θ hl => hl x v (by simp)⟩
      rw [lookup_cons']
      by_cases hyx : y = x
      · subst hyx; rw [hx] at hy; cases hy
      · simp [hyx, hy]
  | wild =>
    simp only [matchTerm, Option.some.injEq] at h
    subst h
    exact ⟨Ext.refl', fun _ _ => trivial⟩
  | val c =>
    simp only [matchTerm] at h
    by_cases hc : c = v
    · simp only [hc, ite_true, Option.some.injEq] at h
      subst h
      exact ⟨Ext.refl', fun _ _ => hc⟩
    · simp [hc] at h

theorem matchArgs_sound : ∀ {as : List Term} {σ σ' : Subst} {t : Tuple},
    matchArgs σ as t = some σ' → Ext σ σ' ∧ ∀ θ, Le σ' θ → Fits θ as t
  | [], σ, σ', [], h => by
    simp only [matchArgs, Option.some.injEq] at h
    subst h; exact ⟨Ext.refl', fun _ _ => trivial⟩
  | [], _, _, _ :: _, h => by simp [matchArgs] at h
  | _ :: _, _, _, [], h => by simp [matchArgs] at h
  | a :: as, σ, σ', v :: vs, h => by
    simp only [matchArgs] at h
    cases h1 : matchTerm σ a v with
    | none => rw [h1] at h; cases h
    | some σ1 =>
      rw [h1] at h
      obtain ⟨e1, f1⟩ := matchTerm_sound h1
      obtain ⟨e2, f2⟩ := matchArgs_sound h
      exact ⟨Ext.trans' e1 e2, fun θ hl => ⟨f1 θ (Le.of_ext e2 hl), f2 θ hl⟩⟩

theorem matchTerm_complete {σ : Subst} {θ : Valuation} {a : Term} {v : Value}
    (hl : Le σ θ) (hf : a.Fits θ v) :
    ∃ σ', matchTerm σ a v = some σ' ∧ Ext σ σ' ∧ Le σ' θ ∧ ∀ x ∈ a.vars, Bound σ' x := by
  cases a with
  | var x =>
    simp only [Term.Fits] at hf
    cases hx : σ.lookup x with
    | some w =>
      have hw : w = v := by rw [← hl x w hx, hf]
      refine ⟨σ, ?_, Ext.refl', hl, ?_⟩
      · simp [matchTerm, hx, hw]
      · intro y hy
        simp [Term.vars] at hy
        subst hy
        simp [Bound, hx]
    | none =>
      refine ⟨(x, v) :: σ, by simp [matchTerm, hx], ?_, ?_, ?_⟩
      · intro y u hy
        rw [lookup_cons']
        by_cases hyx : y = x
        · subst hyx; rw [hx] at hy; cases hy
        · simp [hyx, hy]
      · intro y u hy
        rw [lookup_cons'] at hy
        by_cases hyx : y = x
        · subst hyx; simp at hy; rw [← hy]; exact hf
        · simp [hyx] at hy; exact hl y u hy
      · intro y hy
        simp [Term.vars] at hy
        subst hy
        simp [Bound]
  | wild =>
    exact ⟨σ, rfl, Ext.refl', hl, by simp [Term.vars]⟩
  | val c =>
    simp only [Term.Fits] at hf
    exact ⟨σ, by simp [matchTerm, hf], Ext.refl', hl, by simp [Term.vars]⟩

theorem matchArgs_complete : ∀ {as : List Term} {σ : Subst} {θ : Valuation} {t : Tuple},
    Le σ θ → Fits θ as t →
    ∃ σ', matchArgs σ as t = some σ' ∧ Ext σ σ' ∧ Le σ' θ ∧
      ∀ x ∈ as.flatMap Term.vars, Bound σ' x
  | [], σ, _, [], hl, _ => ⟨σ, rfl, Ext.refl', hl, by simp⟩
  | [], _, _, _ :: _, _, hf => by simp [Fits] at hf
  | _ :: _, _, _, [], _, hf => by simp [Fits] at hf
  | a :: as, σ, θ, v :: vs, hl, hf => by
    obtain ⟨f1, f2⟩ := hf
    obtain ⟨σ1, h1, e1, l1, b1⟩ := matchTerm_complete hl f1
    obtain ⟨σ2, h2, e2, l2, b2⟩ := matchArgs_complete l1 f2
    refine ⟨σ2, ?_, Ext.trans' e1 e2, l2, ?_⟩
    · simp [matchArgs, h1, h2]
    · intro x hx
      rw [List.flatMap_cons, List.mem_append] at hx
      rcases hx with hx | hx
      · exact Bound.of_ext e2 (b1 x hx)
      · exact b2 x hx

/-! ## Joins -/

/-- Extends each substitution with each match of atom `a` against its candidate
tuples. -/
def joinAtom (cands : String → List Tuple) (σs : List Subst) (a : Atom) : List Subst :=
  σs.flatMap fun σ => (cands a.rel).filterMap fun t => matchArgs σ a.args t

/-- The substitutions that match all atoms. -/
def joinAll (cands : String → List Tuple) (as : List Atom) : List Subst :=
  as.foldl (joinAtom cands) [[]]

/-- Each atom of `as` matches a candidate under each extension of `σ`. -/
def Sat (cands : String → List Tuple) (σ : Subst) (as : List Atom) : Prop :=
  ∀ a ∈ as, ∃ t ∈ cands a.rel, ∀ θ, Le σ θ → Fits θ a.args t

theorem Sat.of_ext {cands : String → List Tuple} {σ σ' : Subst} {as : List Atom}
    (h : Sat cands σ as) (he : Ext σ σ') : Sat cands σ' as := by
  intro a ha
  obtain ⟨t, ht, hf⟩ := h a ha
  exact ⟨t, ht, fun θ hl => hf θ (Le.of_ext he hl)⟩

theorem joinFold_sound {cands : String → List Tuple} : ∀ (rest : List Atom)
    (σs : List Subst) (done : List Atom), (∀ σ ∈ σs, Sat cands σ done) →
    ∀ σ ∈ rest.foldl (joinAtom cands) σs, Sat cands σ (done ++ rest)
  | [], σs, done, h => by simpa using h
  | a :: rest, σs, done, h => by
    intro σ hσ
    have := joinFold_sound rest (joinAtom cands σs a) (done ++ [a]) ?_ σ hσ
    · simpa using this
    · intro σ' hσ'
      simp only [joinAtom, List.mem_flatMap, List.mem_filterMap] at hσ'
      obtain ⟨σ0, h0, t, ht, hm⟩ := hσ'
      obtain ⟨he, hf⟩ := matchArgs_sound hm
      intro b hb
      rw [List.mem_append] at hb
      rcases hb with hb | hb
      · exact (Sat.of_ext (h σ0 h0) he) b hb
      · simp at hb; subst hb; exact ⟨t, ht, hf⟩

theorem joinAll_sound {cands : String → List Tuple} {as : List Atom} {σ : Subst}
    (h : σ ∈ joinAll cands as) : Sat cands σ as := by
  have := joinFold_sound as [[]] [] (by simp [Sat]) σ h
  simpa using this

theorem joinFold_complete {cands : String → List Tuple} {θ : Valuation} : ∀ (rest : List Atom)
    (σs : List Subst) (σ : Subst) (vs : List String), σ ∈ σs → Le σ θ →
    (∀ x ∈ vs, Bound σ x) → (∀ a ∈ rest, ∃ t ∈ cands a.rel, Fits θ a.args t) →
    ∃ σ' ∈ rest.foldl (joinAtom cands) σs, Le σ' θ ∧
      ∀ x ∈ vs ++ rest.flatMap Atom.vars, Bound σ' x
  | [], σs, σ, vs, hm, hl, hb, _ => ⟨σ, hm, hl, by simpa using hb⟩
  | a :: rest, σs, σ, vs, hm, hl, hb, hr => by
    obtain ⟨t, ht, hf⟩ := hr a (List.mem_cons_self ..)
    obtain ⟨σ1, h1, e1, l1, b1⟩ := matchArgs_complete hl hf
    have hm1 : σ1 ∈ joinAtom cands σs a := by
      simp only [joinAtom, List.mem_flatMap, List.mem_filterMap]
      exact ⟨σ, hm, t, ht, h1⟩
    obtain ⟨σ', h', l', b'⟩ := joinFold_complete rest (joinAtom cands σs a) σ1
      (vs ++ a.vars) hm1 l1
      (by
        intro x hx
        rw [List.mem_append] at hx
        rcases hx with hx | hx
        · exact Bound.of_ext e1 (hb x hx)
        · exact b1 x hx)
      (fun b hb => hr b (List.mem_cons_of_mem _ hb))
    refine ⟨σ', h', l', ?_⟩
    intro x hx
    apply b'
    simp only [List.flatMap_cons, List.mem_append] at hx ⊢
    rcases hx with hx | hx | hx
    · exact Or.inl (Or.inl hx)
    · exact Or.inl (Or.inr hx)
    · exact Or.inr hx

theorem joinAll_complete {cands : String → List Tuple} {θ : Valuation} {as : List Atom}
    (hr : ∀ a ∈ as, ∃ t ∈ cands a.rel, Fits θ a.args t) :
    ∃ σ ∈ joinAll cands as, Le σ θ ∧ ∀ x ∈ as.flatMap Atom.vars, Bound σ x := by
  obtain ⟨σ, h, l, b⟩ := joinFold_complete as [[]] [] [] (by simp) (by simp [Le]) (by simp) hr
  exact ⟨σ, h, l, by simpa using b⟩

/-! ## Firing a rule -/

/-- The value of a term under a partial valuation. `_` has no value. -/
def Term.evalP (σ : Subst) : Term → Option Value
  | .var x => σ.lookup x
  | .val v => some v
  | .wild => none

/-- The tuple of a list of terms under a partial valuation. -/
def tupleP (σ : Subst) : List Term → Option Tuple
  | [] => some []
  | a :: as =>
    match a.evalP σ, tupleP σ as with
    | some v, some vs => some (v :: vs)
    | _, _ => none

theorem evalP_sound {σ : Subst} {θ : Valuation} {a : Term} {v : Value} (hl : Le σ θ)
    (h : a.evalP σ = some v) : v = a.eval θ ∧ a.isWild = false := by
  cases a with
  | var x => exact ⟨(hl x v h).symm, rfl⟩
  | val c => simp only [Term.evalP, Option.some.injEq] at h; exact ⟨h.symm, rfl⟩
  | wild => cases h

theorem evalP_complete {σ : Subst} {θ : Valuation} {a : Term} (hl : Le σ θ)
    (hw : a.isWild = false) (hb : ∀ x ∈ a.vars, Bound σ x) : a.evalP σ = some (a.eval θ) := by
  cases a with
  | var x =>
    have := hb x (by simp [Term.vars])
    unfold Bound at this
    cases hx : σ.lookup x with
    | none => rw [hx] at this; cases this
    | some v => simp only [Term.evalP, Term.eval, hx, hl x v hx]
  | val c => rfl
  | wild => cases hw

theorem tupleP_sound {σ : Subst} {θ : Valuation} : ∀ {as : List Term} {t : Tuple},
    Le σ θ → tupleP σ as = some t → t = as.map (Term.eval θ) ∧ ∀ a ∈ as, a.isWild = false
  | [], t, _, h => by simp only [tupleP, Option.some.injEq] at h; subst h; simp
  | a :: as, t, hl, h => by
    simp only [tupleP] at h
    cases h1 : a.evalP σ with
    | none => rw [h1] at h; cases h
    | some v =>
      cases h2 : tupleP σ as with
      | none => rw [h1, h2] at h; cases h
      | some vs =>
        rw [h1, h2] at h
        simp only [Option.some.injEq] at h
        subst h
        obtain ⟨e1, w1⟩ := evalP_sound hl h1
        obtain ⟨e2, w2⟩ := tupleP_sound hl h2
        refine ⟨by simp [e1, e2], ?_⟩
        intro b hb
        rcases List.mem_cons.mp hb with hb | hb
        · subst hb; exact w1
        · exact w2 b hb

theorem tupleP_complete {σ : Subst} {θ : Valuation} : ∀ {as : List Term},
    Le σ θ → (∀ a ∈ as, a.isWild = false ∧ ∀ x ∈ a.vars, Bound σ x) →
    tupleP σ as = some (as.map (Term.eval θ))
  | [], _, _ => rfl
  | a :: as, hl, h => by
    obtain ⟨w, b⟩ := h a (List.mem_cons_self ..)
    have h1 := evalP_complete hl w b
    have h2 := tupleP_complete (as := as) hl (fun c hc => h c (List.mem_cons_of_mem _ hc))
    simp [tupleP, h1, h2]

theorem fits_iff {θ : Valuation} : ∀ {as : List Term} {t : Tuple},
    (∀ a ∈ as, a.isWild = false) → (Fits θ as t ↔ t = as.map (Term.eval θ))
  | [], [], _ => by simp [Fits]
  | [], _ :: _, _ => by simp [Fits]
  | _ :: _, [], _ => by simp [Fits]
  | a :: as, v :: vs, hw => by
    have ih := fits_iff (θ := θ) (as := as) (t := vs) (fun b hb => hw b (List.mem_cons_of_mem _ hb))
    have ha : a.Fits θ v ↔ v = a.eval θ := by
      have := hw a (List.mem_cons_self ..)
      cases a with
      | var x => simp only [Term.Fits, Term.eval]; exact eq_comm
      | val c => simp only [Term.Fits, Term.eval]; exact eq_comm
      | wild => cases this
    simp only [Fits, List.map_cons, List.cons.injEq, ha, ih]

/-- A literal other than a positive atom holds under `σ` (`L`: the lower
relations). -/
def litOk (L : DB) (σ : Subst) : Lit → Bool
  | .pos _ => true
  | .neg a =>
    match tupleP σ a.args with
    | some t => !(L.rel a.rel).contains t
    | none => false
  | .eq l k =>
    match l.evalP σ, k.evalP σ with
    | some x, some y => x == y
    | _, _ => false
  | .ne l k =>
    match l.evalP σ, k.evalP σ with
    | some x, some y => x != y
    | _, _ => false

/-- The head tuples that rule `r` gives: each match of its positive atoms against
the candidates `cands` where the other literals hold. -/
def fire (L : DB) (cands : String → List Tuple) (r : Rule) : List Tuple :=
  (joinAll cands (posAtoms r.body)).filterMap fun σ =>
    if r.body.all (litOk L σ) then tupleP σ r.head.args else none

theorem mem_posAtoms {body : List Lit} {a : Atom} : a ∈ posAtoms body ↔ Lit.pos a ∈ body := by
  unfold posAtoms
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨l, hl, he⟩
    cases l <;> simp at he
    subst he; exact hl
  · intro h; exact ⟨_, h, rfl⟩

/-- Each tuple that `fire` gives is the head of the rule under a valuation where
the body holds, if each candidate is in `I`. -/
theorem fire_sound {L : DB} {I : Interp} {cands : String → List Tuple} {r : Rule} {u : Tuple}
    (hc : ∀ rel t, t ∈ cands rel → I rel t) (h : u ∈ fire L cands r) :
    ∃ θ : Valuation, (∀ l ∈ r.body, l.Holds L.Mem I θ) ∧ u = r.head.tuple θ := by
  simp only [fire, List.mem_filterMap] at h
  obtain ⟨σ, hσ, hu⟩ := h
  by_cases hall : r.body.all (litOk L σ) = true
  · simp only [hall, ↓reduceIte] at hu
    let θ : Valuation := fun x => (σ.lookup x).getD default
    have hl : Le σ θ := fun x v hx => by simp [θ, hx]
    have hsat := joinAll_sound hσ
    refine ⟨θ, ?_, (tupleP_sound hl hu).1⟩
    intro l hlb
    have hok := List.all_eq_true.mp hall l hlb
    cases l with
    | pos a =>
      obtain ⟨t, ht, hf⟩ := hsat a (mem_posAtoms.mpr hlb)
      exact ⟨t, hc _ _ ht, hf θ hl⟩
    | neg a =>
      simp only [litOk] at hok
      cases ht : tupleP σ a.args with
      | none => rw [ht] at hok; cases hok
      | some t =>
        rw [ht] at hok
        obtain ⟨he, hw⟩ := tupleP_sound hl ht
        rintro ⟨t', hm, hf⟩
        rw [fits_iff hw] at hf
        subst hf; subst he
        simp only [Bool.not_eq_true', Std.HashSet.contains_eq_false_iff_not_mem] at hok
        exact hok hm
    | eq l k =>
      simp only [litOk] at hok
      cases h1 : l.evalP σ with
      | none => rw [h1] at hok; cases hok
      | some x =>
        cases h2 : k.evalP σ with
        | none => rw [h1, h2] at hok; cases hok
        | some y =>
          rw [h1, h2] at hok
          simp only [beq_iff_eq] at hok
          show l.eval θ = k.eval θ
          rw [← (evalP_sound hl h1).1, ← (evalP_sound hl h2).1, hok]
    | ne l k =>
      simp only [litOk] at hok
      cases h1 : l.evalP σ with
      | none => rw [h1] at hok; cases hok
      | some x =>
        cases h2 : k.evalP σ with
        | none => rw [h1, h2] at hok; cases hok
        | some y =>
          rw [h1, h2] at hok
          simp only [bne_iff_ne, ne_eq] at hok
          show l.eval θ ≠ k.eval θ
          rw [← (evalP_sound hl h1).1, ← (evalP_sound hl h2).1]
          exact hok
  · simp [hall] at hu

theorem termOk_spec {pv : List String} {t : Term} (h : termOk pv t = true) :
    t.isWild = false ∧ ∀ x ∈ t.vars, x ∈ pv := by
  simp only [termOk, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true,
    List.contains_iff_mem] at h
  exact h

/-- If the body of a range restricted rule holds under `θ`, and the candidates hold
the tuples of `I`, then `fire` gives the head tuple under `θ`. -/
theorem fire_complete {L : DB} {I : Interp} {cands : String → List Tuple} {r : Rule}
    {θ : Valuation} (hwf : r.wf = true) (hc : ∀ rel t, I rel t → t ∈ cands rel)
    (hb : ∀ l ∈ r.body, l.Holds L.Mem I θ) : r.head.tuple θ ∈ fire L cands r := by
  have hpos : ∀ a ∈ posAtoms r.body, ∃ t ∈ cands a.rel, Fits θ a.args t := by
    intro a ha
    obtain ⟨t, hm, hf⟩ := hb (.pos a) (mem_posAtoms.mp ha)
    exact ⟨t, hc _ _ hm, hf⟩
  obtain ⟨σ, hσ, hl, hbd⟩ := joinAll_complete hpos
  simp only [Rule.wf, Bool.and_eq_true, List.all_eq_true] at hwf
  obtain ⟨hhead, hbody⟩ := hwf
  have okTerm : ∀ t, termOk (posVars r.body) t = true →
      t.isWild = false ∧ ∀ x ∈ t.vars, Bound σ x := by
    intro t ht
    obtain ⟨w, vs⟩ := termOk_spec ht
    exact ⟨w, fun x hx => hbd x (vs x hx)⟩
  simp only [fire, List.mem_filterMap]
  refine ⟨σ, hσ, ?_⟩
  have hall : r.body.all (litOk L σ) = true := by
    apply List.all_eq_true.mpr
    intro l hlb
    have hw := hbody l hlb
    have hh := hb l hlb
    cases l with
    | pos a => rfl
    | neg a =>
      simp only [List.all_eq_true] at hw
      have ht := tupleP_complete hl (fun t ht => okTerm t (hw t ht))
      simp only [litOk, ht, Bool.not_eq_true', Std.HashSet.contains_eq_false_iff_not_mem]
      intro hm
      apply hh
      refine ⟨_, hm, ?_⟩
      rw [fits_iff (fun t ht => (okTerm t (hw t ht)).1)]
    | eq l k =>
      simp only [Bool.and_eq_true] at hw
      obtain ⟨w1, b1⟩ := okTerm l hw.1
      obtain ⟨w2, b2⟩ := okTerm k hw.2
      simp only [litOk, evalP_complete hl w1 b1, evalP_complete hl w2 b2, beq_iff_eq]
      exact hh
    | ne l k =>
      simp only [Bool.and_eq_true] at hw
      obtain ⟨w1, b1⟩ := okTerm l hw.1
      obtain ⟨w2, b2⟩ := okTerm k hw.2
      simp only [litOk, evalP_complete hl w1 b1, evalP_complete hl w2 b2, bne_iff_ne, ne_eq]
      exact hh
  simp only [hall, ↓reduceIte]
  exact tupleP_complete hl (fun t ht => okTerm t (hhead t ht))

/-! ## The fixpoint of a stratum -/

/-- The tuples that one round of the rules `rs` gives on `S` (`L`: the lower
relations). -/
def round (L S : DB) (rs : List Rule) : List (String × Tuple) :=
  rs.flatMap fun r => (fire L (fun rel => (S.rel rel).toList) r).map (r.head.rel, ·)

/-- `S` holds each tuple of `ts`. -/
def DB.hasAll (S : DB) (ts : List (String × Tuple)) : Bool :=
  ts.all fun p => (S.rel p.1).contains p.2

/-- Runs rounds until a round gives no new tuple, at most `n` rounds. -/
def fix (L : DB) (rs : List Rule) : Nat → DB → Option DB
  | 0, _ => none
  | n + 1, S =>
    let ts := round L S rs
    if S.hasAll ts then some S else fix L rs n (S.addAll ts)

theorem mem_round {L S : DB} {rs : List Rule} {rel : String} {t : Tuple} :
    (rel, t) ∈ round L S rs ↔
      ∃ r ∈ rs, r.head.rel = rel ∧ t ∈ fire L (fun rel => (S.rel rel).toList) r := by
  simp only [round, List.mem_flatMap, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨r, hr, u, hu, h1, h2⟩
    subst h1; subst h2
    exact ⟨r, hr, rfl, hu⟩
  · rintro ⟨r, hr, h1, hu⟩
    exact ⟨r, hr, t, hu, h1, rfl⟩

/-- `fix` computes the model of a stratum: when it gives a database, the database
holds exactly the tuples of `Model L rs`. -/
theorem fix_correct {L : DB} {rs : List Rule} (hwf : ∀ r ∈ rs, r.wf = true) :
    ∀ (n : Nat) (S S' : DB), (∀ r t, L.Mem r t → S.Mem r t) →
      (∀ r t, S.Mem r t → Model L.Mem rs r t) → fix L rs n S = some S' →
      ∀ r t, S'.Mem r t ↔ Model L.Mem rs r t
  | 0, _, _, _, _, h => by cases h
  | n + 1, S, S', hLS, hSM, h => by
    simp only [fix] at h
    have hcand : ∀ rel t, t ∈ (S.rel rel).toList ↔ S.Mem rel t := by
      intro rel t; simp [DB.Mem, Std.HashSet.mem_toList]
    by_cases hall : S.hasAll (round L S rs) = true
    · simp only [hall, ↓reduceIte, Option.some.injEq] at h
      subst h
      intro r t
      refine ⟨hSM r t, fun hm => model_least hLS ?_ hm⟩
      intro rule hr θ hb
      have hf := fire_complete (hwf rule hr) (fun rel t h => (hcand rel t).mpr h) hb
      have hin : (rule.head.rel, rule.head.tuple θ) ∈ round L S rs :=
        mem_round.mpr ⟨rule, hr, rfl, hf⟩
      have := List.all_eq_true.mp hall _ hin
      simpa [DB.Mem, Std.HashSet.contains_iff_mem] using this
    · simp only [hall] at h
      apply fix_correct hwf n (S.addAll (round L S rs)) S' _ _ h
      · intro r t ht; exact DB.mem_addAll.mpr (Or.inr (hLS r t ht))
      · intro r t ht
        rcases DB.mem_addAll.mp ht with hr | hr
        · obtain ⟨rule, hrule, hrel, hu⟩ := mem_round.mp hr
          obtain ⟨θ, hb, he⟩ := fire_sound (fun rel t h => (hcand rel t).mp h) hu
          subst hrel; subst he
          exact model_closed rule hrule θ
            (fun l hl => holds_mono (fun r u h => hSM r u h) (hb l hl))
        · exact hSM r t hr

/-! ## The evaluator -/

/-- Runs the strata in order. -/
def evalStrata (rs : List Rule) (fuel : Nat) : List (List String) → DB → Option DB
  | [], d => some d
  | st :: rest, d =>
    match fix d (rulesOf rs st) fuel d with
    | some d' => evalStrata rs fuel rest d'
    | none => none

theorem evalStrata_correct {rs : List Rule} {fuel : Nat} (hwf : ∀ r ∈ rs, r.wf = true) :
    ∀ (sts : List (List String)) (d d' : DB), evalStrata rs fuel sts d = some d' →
      ∀ r t, d'.Mem r t ↔ StratModel rs sts d.Mem r t
  | [], d, d', h => by
    simp only [evalStrata, Option.some.injEq] at h
    subst h; intro r t; exact Iff.rfl
  | st :: rest, d, d', h => by
    simp only [evalStrata] at h
    cases h1 : fix d (rulesOf rs st) fuel d with
    | none => rw [h1] at h; cases h
    | some d1 =>
      rw [h1] at h
      have hw : ∀ r ∈ rulesOf rs st, r.wf = true := fun r hr =>
        hwf r (List.mem_filter.mp hr).1
      have hfix := fix_correct hw fuel d d1 (fun _ _ h => h) (fun _ _ h => model_base h) h1
      have heq : d1.Mem = Model d.Mem (rulesOf rs st) :=
        funext fun r => funext fun t => propext (hfix r t)
      have := evalStrata_correct hwf rest d1 d' h
      rw [heq] at this
      exact this

/-- The evaluator: checks the rules and the strata, then runs the strata on the
facts. `fuel` bounds the rounds of each stratum. -/
def Spec.eval (s : Spec) (facts : List (String × Tuple)) (fuel : Nat := 100000) : Option DB :=
  if s.rules.all Rule.wf && s.stratOk then
    evalStrata s.rules fuel s.strata (DB.ofFacts facts)
  else none

/-- The main theorem of M3: when the evaluator gives a database, it holds exactly
the tuples of the stratified model of the spec on the facts. -/
theorem eval_correct {s : Spec} {facts : List (String × Tuple)} {fuel : Nat} {d : DB}
    (h : s.eval facts fuel = some d) :
    ∀ r t, d.Mem r t ↔ StratModel s.rules s.strata (fun r t => (r, t) ∈ facts) r t := by
  unfold Spec.eval at h
  by_cases hc : (s.rules.all Rule.wf && s.stratOk) = true
  · simp only [hc, ↓reduceIte] at h
    simp only [Bool.and_eq_true, List.all_eq_true] at hc
    have := evalStrata_correct hc.1 s.strata _ d h
    have heq : (DB.ofFacts facts).Mem = fun r t => (r, t) ∈ facts :=
      funext fun r => funext fun t => propext DB.mem_ofFacts
    rw [heq] at this
    exact this
  · simp [hc] at h

end Weft.Spec
