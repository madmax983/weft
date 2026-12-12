/-
Reads of environment fields (Track M, stage M7 part 2).

A closure body reads a capture through the view of its environment local:
`l = copy env.j`. The view gives cell `j` of the closure value, a kept cell of a frame
below with a value of the kind of field `j` (`ViewVals`). The read copies that value
(a flat kind) to the cell of `l`.
-/
import Weft.Safety.FnStmt

namespace Weft.Safety

open Weft.Sem Weft.IR

variable {O : Addr → Prop}

/-- The place `env.j` of an environment local with a view: cell `j` of the view. -/
theorem run_evalPlace_view (s : State) (f : Frame) (e : LocalId) (caps : Array Addr) (j : Nat)
    (n : Nat) (ht : TopIs s f) (hce : f.copyEnvs = []) (hv : f.views.lookup e = some caps)
    (hj : j < caps.size) :
    StateT.run (ExceptT.run (evalPlace.go (n + 1) ⟨e, #[.Field j]⟩)) s =
      (.ok ⟨caps[j], []⟩, s) := by
  unfold evalPlace.go
  simp only [run_bind, run_top s f ht, hce, List.lookup, hv, Array.getElem?_eq_getElem hj]
  rfl

/-- A copy of `env.j` reads cell `j` of the view. -/
theorem run_readOperand_view (s : State) (f : Frame) (e : LocalId) (caps : Array Addr) (j : Nat)
    (ht : TopIs s f) (hce : f.copyEnvs = []) (hv : f.views.lookup e = some caps)
    (hj : j < caps.size) (w : Val) (hw : s.heap[caps[j]]? = some (some w)) :
    StateT.run (ExceptT.run (readOperand (.Copy ⟨e, #[.Field j]⟩))) s = (.ok w, s) := by
  simp only [readOperand, evalPlace, deepFuel_succ, run_bind,
    run_evalPlace_view s f e caps j 99999 ht hce hv hj, run_load s _ w hw]

/-- A field of the environment with a kind is a field of the environment. -/
theorem envKindB_lt {tys : Tys} {bd : Body} {j : Nat} {k : VTy}
    (h : envKindB tys bd j = some k) : j < envSizeB tys bd := by
  unfold envKindB at h
  unfold envSizeB
  split at h
  · rename_i c _
    unfold envKind at h
    unfold envSize
    cases he : tys.envs[c]? with
    | none => rw [he] at h; simp at h
    | some fs =>
      rw [he] at h
      cases hj : fs[j]? with
      | none => simp [hj] at h
      | some _ => simpa using lt_of_getElem? hj
  · cases h

/-- `ViewVals` depends only on the views of the frame and on the heap. -/
theorem viewVals_congr {tys : Tys} {bd : Body} {s s' : State} {f g : Frame}
    (h : ViewVals tys bd s f) (hv : g.views = f.views) (hh : s'.heap = s.heap) :
    ViewVals tys bd s' g :=
  ⟨fun l hl => hv ▸ h.has l hl, fun l caps hl => by
    rw [hv] at hl; rw [hh]; exact h.vals l caps hl⟩

/-- The kind of an operand of the fragment in a frame with views: `copy env.j` of an
environment local has the kind of field `j` (`envKindB`, a flat kind); another operand
has its kind of `opKind`. -/
def opKindV (tys : Tys) (bd : Body) (i : Cells) : Operand → Option VTy
  | .Copy ⟨e, ps⟩ =>
    if isEnvL bd e then
      match ps.toList with
      | [.Field j] => envKindB tys bd j
      | _ => none
    else opKind tys bd i (.Copy ⟨e, ps⟩)
  | o => opKind tys bd i o

/-- An operand of `opKindV` reads a value of its kind and keeps the state. -/
theorem opKindV_safe {tys : Tys} {bd : Body} {s : State} {f : Frame} {c i : Cells}
    (hinv : FrameInv tys bd s f c i) (hvw : ViewVals tys bd s f) (o : Operand) (k : VTy)
    (h : opKindV tys bd i o = some k) :
    Safe (readOperand o) s fun v s' => s' = s ∧ ValOk k v := by
  match o, h with
  | .Copy ⟨e, ps⟩, h =>
    simp only [opKindV] at h
    split at h
    · rename_i he
      split at h
      · rename_i j hps
        have hps' : ps = #[.Field j] := by
          have := congrArg List.toArray hps
          simpa using this
        subst hps'
        obtain ⟨caps, hcaps⟩ := Option.ne_none_iff_exists'.mp (hvw.has e he)
        obtain ⟨hcsz, hval⟩ := hvw.vals e caps hcaps
        have hj : j < caps.size := hcsz ▸ envKindB_lt h
        obtain ⟨k1, w, hk1, hw, hwk⟩ := hval j hj
        rw [h] at hk1; cases hk1
        unfold Safe
        rw [run_readOperand_view s f e caps j hinv.top hinv.noEnv.1 hcaps hj w hw]
        exact ⟨rfl, hwk⟩
      · cases h
    · exact opKind_safe hinv _ k h
  | .Move p, h => exact opKind_safe hinv _ k h
  | .Const c, h => exact opKind_safe hinv _ k h

/-- An operand of `opKindV` moves no local. -/
theorem usesOnly_opKindV {tys : Tys} {bd : Body} {i : Cells} {o : Operand} {k : VTy}
    (h : opKindV tys bd i o = some k) : UsesOnly o.initOps := by
  match o, h with
  | .Copy p, _ => exact usesOnly_readOps p
  | .Const _, _ => intro op hop; cases hop
  | .Move p, h => simp [opKindV, opKind] at h

/-- The kind of an rvalue of the fragment in a frame with views: a use, a unary or a
binary operator on operands of `opKindV`. -/
def rvKindV (tys : Tys) (bd : Body) (i : Cells) : Rvalue → Option VTy
  | .Use o => opKindV tys bd i o
  | .Unary .Neg _ o => if opKindV tys bd i o = some .int then some .int else none
  | .Unary .Not _ o => if opKindV tys bd i o = some .bool then some .bool else none
  | .Binary op _ x y =>
    match opKindV tys bd i x, opKindV tys bd i y with
    | some kx, some ky => if kx = ky then binKind op kx else none
    | _, _ => none
  | _ => none

/-- An rvalue of `rvKindV` gives a value of its kind and keeps the state. -/
theorem rvKindV_safe (env : Env) {tys : Tys} {bd : Body} {s : State} {f : Frame}
    {c i : Cells} (hinv : FrameInv tys bd s f c i) (hvw : ViewVals tys bd s f) (rv : Rvalue)
    (k : VTy) (h : rvKindV tys bd i rv = some k) :
    Safe (evalRvalue env rv) s fun v s' => s' = s ∧ ValOk k v := by
  match rv, h with
  | .Use o, h => exact opKindV_safe hinv hvw o k h
  | .Binary op t x y, h =>
    simp only [rvKindV] at h
    split at h
    · rename_i kx ky hx hy
      split at h
      · rename_i he
        have he' : kx = ky := by simpa using he
        subst he'
        refine (safe_congr _ (readOperand x >>= fun a => readOperand y >>= fun b =>
          binary op t a b) s _ rfl).mpr ?_
        refine safe_bind _ _ s _ _ (opKindV_safe hinv hvw x kx hx) ?_
        rintro a s1 ⟨hs1, ha⟩
        rw [hs1]
        refine safe_bind _ _ s _ _ (opKindV_safe hinv hvw y kx hy) ?_
        rintro b s2 ⟨hs2, hb⟩
        rw [hs2]
        exact binary_kind op t kx a b s ha hb k h
      · cases h
    · cases h
  | .Unary .Neg t o, h =>
    simp only [rvKindV] at h
    split at h
    · rename_i ho
      cases h
      refine (safe_congr _ (readOperand o >>= fun a => derefVal a >>= fun w =>
        match w with
        | .int x => checkInt t (-x)
        | _ => ub "a negation of a value that is not an integer") s _ rfl).mpr ?_
      refine safe_bind _ _ s _ _ (opKindV_safe hinv hvw o .int ho) ?_
      rintro a s1 ⟨hs1, ha⟩
      rw [hs1]
      obtain ⟨x, rfl⟩ := valOk_int.mp ha
      refine (safe_congr _ (checkInt t (-x)) s _ rfl).mpr ?_
      exact safe_mono _ s _ _ (checkInt_safe t (-x) s) fun _ _ ⟨h1, h2⟩ =>
        ⟨h1, by rw [h2]; trivial⟩
    · cases h
  | .Unary .Not t o, h =>
    simp only [rvKindV] at h
    split at h
    · rename_i ho
      cases h
      refine (safe_congr _ (readOperand o >>= fun a => derefVal a >>= fun w =>
        match w with
        | .bool b => (pure (.bool !b) : M Val)
        | _ => ub "a `not` of a value that is not a bool") s _ rfl).mpr ?_
      refine safe_bind _ _ s _ _ (opKindV_safe hinv hvw o .bool ho) ?_
      rintro a s1 ⟨hs1, ha⟩
      rw [hs1]
      obtain ⟨x, rfl⟩ := valOk_bool.mp ha
      exact ⟨rfl, trivial⟩
    · cases h

/-- An rvalue of `rvKindV` moves no local. -/
theorem usesOnly_rvKindV {tys : Tys} {bd : Body} {i : Cells} {rv : Rvalue} {k : VTy}
    (h : rvKindV tys bd i rv = some k) : UsesOnly rv.initOps := by
  match rv, h with
  | .Use o, h => exact usesOnly_opKindV h
  | .Unary .Neg _ o, h =>
    simp only [rvKindV] at h
    split at h
    · rename_i ho; exact usesOnly_opKindV ho
    · cases h
  | .Unary .Not _ o, h =>
    simp only [rvKindV] at h
    split at h
    · rename_i ho; exact usesOnly_opKindV ho
    · cases h
  | .Binary _ _ x y, h =>
    simp only [rvKindV] at h
    split at h
    · rename_i kx ky hx hy
      exact usesOnly_append (usesOnly_opKindV hx) (usesOnly_opKindV hy)
    · cases h

/-- An assignment of the fragment that reads environment fields (M7 part 2): an rvalue
of `rvKindV` of the kind of the local. -/
def envRvOk (tys : Tys) (bd : Body) (i : Cells) (l : LocalId) (rv : Rvalue) : Bool :=
  match rvKindV tys bd i rv, kindOf tys bd l with
  | some k, some k' => k == k'
  | _, _ => false

/-- An assignment of `envRvOk` to a whole local: no UB, the frame invariant with the
init ops of the statement, and a footprint in the frame. -/
theorem env_assign_step (env : Env) {tys : Tys} {bd : Body} {s : State} {f : Frame}
    {c i : Cells} (hinv : FrameInv tys bd s f c i) (hvw : ViewVals tys bd s f) (l : LocalId)
    (rv : Rvalue) (hcl : c.has l = true) (hsz : l < i.size) (h : envRvOk tys bd i l rv = true) :
    Safe (execStmt env bd (.Assign ⟨l, #[]⟩ rv)) s fun _ s' =>
      FrameInv tys bd s' f c (i.run (StmtKind.initOps (.Assign ⟨l, #[]⟩ rv))) ∧
        Foot f O s s' := by
  unfold envRvOk at h
  split at h
  · rename_i k k' hk hk'
    have hkk : k = k' := by simpa using h
    subst hkk
    have hops : StmtKind.initOps (.Assign ⟨l, #[]⟩ rv) = rv.initOps ++ setOps l := by
      simp [StmtKind.initOps, Place.writeOps]
    have hi1 : i.run rv.initOps = i := run_usesOnly i _ (usesOnly_rvKindV hk)
    rw [hops, show ∀ (u : Cells) (a b : List CellOp), u.run (a ++ b) = (u.run a).run b from
      fun _ _ _ => List.foldl_append .., hi1]
    refine assign_gen env tys bd s f c i l rv k hcl hk' hsz ?_
    refine safe_mono _ s _ _ (rvKindV_safe env hinv hvw rv k hk) ?_
    rintro v s' ⟨hs, hv⟩
    rw [hs]
    exact ⟨hv, hinv, foot_refl f s⟩
  · cases h

end Weft.Safety
