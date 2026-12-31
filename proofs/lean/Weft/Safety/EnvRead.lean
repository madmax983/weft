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

/-- The place `(*env.j).js` of an environment local with a view, where cell `j` of the
view holds a reference `⟨b, ps⟩`: the part at `ps ++ js` of cell `b` (M7 part 3). -/
theorem run_evalPlace_viewDeref (s : State) (f : Frame) (e : LocalId) (caps : Array Addr)
    (j : Nat) (n : Nat) (ht : TopIs s f) (hce : f.copyEnvs = [])
    (hv : f.views.lookup e = some caps) (hj : j < caps.size) (b : Addr) (ps : List Nat)
    (hc : s.heap[caps[j]]? = some (some (.ref ⟨b, ps⟩))) (rest : List Proj) (js : List Nat)
    (hp : derefPath rest = some js) :
    StateT.run (ExceptT.run (evalPlace.go (n + 1) ⟨e, (Proj.Field j :: rest).toArray⟩)) s =
      (.ok ⟨b, ps ++ js⟩, s) := by
  cases rest with
  | nil => simp [derefPath] at hp
  | cons pr rest =>
    cases pr with
    | Deref d =>
      cases d with
      | Ref =>
        simp only [derefPath] at hp
        unfold evalPlace.go
        simp only [bind_pure, run_bind, run_top s f ht, hce, List.lookup, hv,
          Array.getElem?_eq_getElem hj]
        simp only [run_pure, List.forIn_cons]
        simp only [run_bind, run_load s _ _ hc, run_pure]
        rw [fields_loop _ s (fun i p => rfl) rest js ⟨b, ps⟩ hp]
      | _ => simp [derefPath] at hp
    | _ => simp [derefPath] at hp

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

/-- A field of the environment of closure `c` with a type is a field of the
environment. -/
theorem envIdx_lt {tys : Tys} {c : ClosureId} {j : Nat} {t : Option TyId}
    (h : (tys.envs[c]?).bind (·[j]?) = some t) : j < envSize tys c := by
  unfold envSize
  cases hc : tys.envs[c]? with
  | none => simp [hc] at h
  | some fs =>
    simp only [hc, Option.bind_some] at h
    simpa using lt_of_getElem? h

/-- A field of the environment with a shape is a field of the environment. -/
theorem envFieldB_lt {tys : Tys} {bd : Body} {j : Nat} {e : EnvF}
    (h : envFieldB tys bd j = some e) : j < envSizeB tys bd := by
  unfold envFieldB at h
  unfold envSizeB
  split at h
  · unfold envField at h
    split at h
    · rename_i k hk
      unfold envKind at hk
      split at hk
      · rename_i t ht; exact envIdx_lt ht
      · cases hk
    · split at h
      · rename_i k hk
        unfold envRefKind at hk
        split at hk
        · rename_i t ht; exact envIdx_lt ht
        · cases hk
      · split at h
        · rename_i k hk
          unfold envVRefKind at hk
          split at hk
          · rename_i t ht; exact envIdx_lt ht
          · cases hk
        · split at h
          · rename_i k hk
            unfold envVecKind at hk
            split at hk
            · rename_i t ht; exact envIdx_lt ht
            · cases hk
          · simp only [Option.map_eq_some_iff] at h
            obtain ⟨k, hk, -⟩ := h
            unfold envSRefKind at hk
            split at hk
            · rename_i t ht; exact envIdx_lt ht
            · cases hk
  · cases h

/-- `ViewVals` depends only on the views of the frame and on the heap. -/
theorem viewVals_congr {tys : Tys} {bd : Body} {s s' : State} {f g : Frame}
    (h : ViewVals tys bd s f) (hv : g.views = f.views) (hh : s'.heap = s.heap)
    (hcp : s'.capture = s.capture := by first | rfl | (unfold withTop; split <;> rfl))
    (hfh : ∀ b, ForkHeld s b → ForkHeld s' b := by fork_held) :
    ViewVals tys bd s' g :=
  ⟨fun l hl => hv ▸ h.has l hl, fun l caps hl => h.keys l caps (hv ▸ hl), fun l caps hl => by
    rw [hv] at hl
    obtain ⟨hsz, hj⟩ := h.vals l caps hl
    exact ⟨hsz, fun j hjl => by
      obtain ⟨e, he, hfv⟩ := hj j hjl
      exact ⟨e, he, hfv.congr hh hcp hfh⟩⟩⟩

/-- The kind of an operand of the fragment in a frame with views: `copy env.j` of an
environment local has the kind of field `j` (`envKindB`, a flat kind); another operand
has its kind of `opKind`. -/
def opKindV (tys : Tys) (bd : Body) (i : Cells) : Operand → Option VTy
  | .Copy ⟨e, ps⟩ =>
    if isEnvL bd e then
      match ps.toList with
      | [.Field j] => envKindB tys bd j
      | .Field j :: rest =>
        match envRefB tys bd j, derefPath rest with
        | some k, some js => pathKind k js
        | _, _ => none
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
        obtain ⟨e1, hk1, hfv⟩ := hval j hj
        rw [envFieldB_of_kindB h] at hk1; cases hk1
        obtain ⟨w, hw, hwk⟩ := hfv
        unfold Safe
        rw [run_readOperand_view s f e caps j hinv.top hinv.noEnv.1 hcaps hj w hw]
        exact ⟨rfl, hwk⟩
      · rename_i j rest _ hps
        split at h
        · rename_i kr js hkr hjs
          have hps' : ps = (Proj.Field j :: rest).toArray := by
            have := congrArg List.toArray hps
            simpa using this
          subst hps'
          obtain ⟨caps, hcaps⟩ := Option.ne_none_iff_exists'.mp (hvw.has e he)
          obtain ⟨hcsz, hval⟩ := hvw.vals e caps hcaps
          have hef : envFieldB tys bd j = some (.ref kr) := by
            unfold envRefB at hkr
            split at hkr
            · rename_i k' hk'; cases hkr; exact hk'
            · cases hkr
          have hj : j < caps.size := hcsz ▸ envFieldB_lt hef
          obtain ⟨e1, hk1, hfv⟩ := hval j hj
          rw [hef] at hk1; cases hk1
          obtain ⟨b, qs, w, hc, hw, k0, hwk0, hpk, -⟩ := hfv
          have hpath : pathKind k0 (qs ++ js) = some k := by
            rw [pathKind_append, hpk]; exact h
          obtain ⟨x, hx, hxk⟩ := valOk_path _ k0 k w hwk0 hpath
          unfold Safe
          have e1 : readOperand (.Copy ⟨e, (Proj.Field j :: rest).toArray⟩) =
              (evalPlace.go (deepFuel - 1 + 1) ⟨e, (Proj.Field j :: rest).toArray⟩ >>= load) := by
            simp only [readOperand, evalPlace, deepFuel_succ]
          rw [e1, run_bind, run_evalPlace_viewDeref s f e caps j _ hinv.top hinv.noEnv.1 hcaps hj
            b qs hc rest js hjs]
          dsimp only
          rw [run_load_path s b w x _ hw hx]
          exact ⟨rfl, hxk⟩
        · cases h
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

/-- An operand that `print` can show in a frame with views: an operand of `opKindV` of
a flat kind (M7 part 6: a field of the environment). -/
def showOkV (tys : Tys) (bd : Body) (i : Cells) (o : Operand) : Bool :=
  match opKindV tys bd i o with
  | some k => k.adtsIn tys && decide k.flat
  | none => false

theorem usesOnly_showInitV {tys : Tys} {bd : Body} {i : Cells} (os : List Operand)
    (h : os.all (showOkV tys bd i) = true) : UsesOnly (os.flatMap Operand.initOps) := by
  intro op hop
  obtain ⟨o, ho, hop⟩ := List.mem_flatMap.mp hop
  have hs := List.all_eq_true.mp h o ho
  simp only [showOkV] at hs
  split at hs
  · rename_i k hk; exact usesOnly_opKindV hk op hop
  · cases hs

/-- The reads of the operands of a `print` in a frame with views keep the state and
give flat values. -/
theorem opsShowV_safe {tys : Tys} {bd : Body} {s : State} {f : Frame} {c i : Cells}
    (hinv : FrameInv tys bd s f c i) (hvw : ViewVals tys bd s f) :
    ∀ (os : List Operand), os.all (showOkV tys bd i) = true →
      Safe (os.mapM readOperand) s fun vs s' => s' = s ∧
        ∀ v ∈ vs, ∃ k, ValOk k v ∧ k.adtsIn tys = true ∧ k.flat
  | [], _ => safe_pure _ _ _ ⟨rfl, fun _ h => by cases h⟩
  | o :: os, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    obtain ⟨ho, hos⟩ := h
    simp only [showOkV] at ho
    split at ho
    · rename_i k hk
      simp only [Bool.and_eq_true, decide_eq_true_eq] at ho
      rw [List.mapM_cons]
      refine safe_bind _ _ s _ _ (opKindV_safe hinv hvw o k hk) ?_
      rintro v s1 ⟨hs1, hv⟩
      subst hs1
      refine safe_bind _ _ s1 _ _ (opsShowV_safe hinv hvw os hos) ?_
      rintro vs s2 ⟨hs2, hvs⟩
      subst hs2
      refine safe_pure _ _ _ ⟨rfl, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨k, hv, ho.1, ho.2⟩
      · exact hvs x hx
    · cases ho

/-- A `print` of operands whose reads keep the state and give flat values has no UB; it
changes only the output. -/
theorem print_vals_safe (env : Env) {tys : Tys} {bd : Body} {s : State} (htys : env.tys = tys)
    (ops : Array Operand)
    (h : Safe (ops.toList.mapM readOperand) s fun vs s' => s' = s ∧
      ∀ v ∈ vs, ∃ k, ValOk k v ∧ k.adtsIn tys = true ∧ k.flat) :
    Safe (execStmt env bd (.Print ops)) s fun _ s' => ∃ o, s' = { s with out := o } := by
  simp only [execStmt]
  refine safe_bind _ _ s _ _ h ?_
  rintro vs s1 ⟨hs1, hvs⟩
  subst hs1
  refine safe_bind _ _ s1 _ _ (safe_mapM_keep _ _ s1 fun v hv => ?_) ?_
  · obtain ⟨k, hk, ha, -⟩ := hvs v hv
    exact showVal_safe env _ k v true 0 s1 hk (htys ▸ ha)
  · rintro parts s2 hs2
    subst hs2
    refine safe_bind _ _ s2 _ (fun _ s' => ∃ o, s' = { s2 with out := o }) ?_ ?_
    · exact ⟨_, rfl⟩
    · rintro _ s3 ⟨o, rfl⟩
      refine safe_bind _ _ _ _ _ (safe_forIn_keep _ _ _ _ fun v hv _ => ?_) ?_
      rotate_left
      · rintro _ s4 rfl
        exact safe_pure _ _ _ ⟨o, rfl⟩
      obtain ⟨k, hk, -, hd⟩ := hvs v hv
      unfold Safe
      simp only [run_bind, run_dropVal_flat v _ (flat_of_valOk hk hd), run_pure]
      simp

/-- A `print` of operands of `showOkV` has no UB; it changes only the output. -/
theorem printV_safe (env : Env) {tys : Tys} {bd : Body} {s : State} {f : Frame} {c i : Cells}
    (htys : env.tys = tys) (hinv : FrameInv tys bd s f c i) (hvw : ViewVals tys bd s f)
    (ops : Array Operand) (h : ops.toList.all (showOkV tys bd i) = true) :
    Safe (execStmt env bd (.Print ops)) s fun _ s' => ∃ o, s' = { s with out := o } :=
  print_vals_safe env htys ops (opsShowV_safe hinv hvw _ h)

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
    (rv : Rvalue) (hcl : c.has l = true) (hsz : l < i.size) (hu : upvarL bd l = false)
    (h : envRvOk tys bd i l rv = true) :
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
    refine assign_gen env tys bd s f c i l rv k hcl hk' hsz hu ?_
    refine safe_mono _ s _ _ (rvKindV_safe env hinv hvw rv k hk) ?_
    rintro v s' ⟨hs, hv⟩
    rw [hs]
    exact ⟨hv, hinv, foot_refl f s⟩
  · cases h

/-- The targets of the reference fields of the views of the top frame `f` (M7 part 3):
cells of a frame below `f`, not cells of `f`. Also no cell of a parent task at a fork
(`ForkHeld`) is a cell of `f` (stage C2). -/
def ViewRefs (tys : Tys) (bd : Body) (s : State) (f : Frame) : Prop :=
  (∀ l caps, f.views.lookup l = some caps → ∀ (j : Nat) (hj : j < caps.size) (k : EnvF) (b : Addr)
    (ps : List Nat), envFieldB tys bd j = some k → k.isRef = true →
    s.heap[caps[j]]? = some (some (.ref ⟨b, ps⟩)) →
    (∀ x : LocalId, f.cells[x]? ≠ some (some b)) ∧
      ∃ w ∈ s.frames.tail, ∃ y : LocalId, w.cellOf y = some b) ∧
  ∀ b, ForkHeld s b → ∀ x : LocalId, f.cells[x]? ≠ some (some b)

/-- `ViewRefs` depends only on the views and the cells of the frame, the heap and the
frames below. -/
theorem viewRefs_congr {tys : Tys} {bd : Body} {s s' : State} {f g : Frame}
    (h : ViewRefs tys bd s f) (hv : g.views = f.views) (hc : g.cells = f.cells)
    (hh : s'.heap = s.heap) (ht : s'.frames.tail = s.frames.tail)
    (hfh : ∀ b, ForkHeld s' b → ForkHeld s b) : ViewRefs tys bd s' g := by
  refine ⟨fun l caps hl j hj k b ps hek hrf hb => ?_, fun b hb x => by rw [hc]; exact h.2 b (hfh b hb) x⟩
  rw [hv] at hl; rw [hh] at hb; rw [hc, ht]
  exact h.1 l caps hl j hj k b ps hek hrf hb

/-- The target kind of a reference field is flat. -/
theorem envRefB_flat {tys : Tys} {bd : Body} {j : Nat} {k : VTy}
    (h : envRefB tys bd j = some k) : k.flat := by
  unfold envRefB at h
  split at h
  · rename_i k' he
    cases h
    unfold envFieldB at he
    split at he
    · unfold envField at he
      split at he
      · cases he
      · split at he
        · rename_i k1 hk1
          cases he
          unfold envRefKind at hk1
          split at hk1
          · split at hk1
            · split at hk1
              · split at hk1
                · cases hk1; assumption
                · cases hk1
              · cases hk1
            · cases hk1
          · cases hk1
        · split at he
          · cases he
          · split at he
            · cases he
            · simp only [Option.map_eq_some_iff] at he
              obtain ⟨k1, -, he1⟩ := he
              cases he1
    · cases he
  · cases h

/-- A reborrow of a reference field of the environment (M7 part 3): `&(*env.j).js`, with
`Field` steps `js` to a part of the target shape of `r`; a non-empty path asks for a
unique target shape. -/
def envRefOk (tys : Tys) (bd : Body) (r : LocalId) : Rvalue → Bool
  | .Ref ⟨e, px⟩ =>
    isEnvL bd e &&
      match px.toList with
      | .Field j :: rest =>
        match envRefB tys bd j, derefPath rest, refKindOf tys bd r with
        | some kr, some js, some k => pathKind kr js == some k && (js.isEmpty || kr.uniq)
        | _, _, _ => false
      | _ => false
  | _ => false

/-- The place `(*env.j).js` with `Field` steps only does not end with `[]`. -/
theorem elemsBase_envDeref (e : LocalId) (j : Nat) (rest : List Proj) (js : List Nat)
    (hjs : derefPath rest = some js) :
    elemsBase ⟨e, (Proj.Field j :: rest).toArray⟩ = none :=
  elemsBase_fields e _ (fun pr hq e' => by
    subst e'
    simp only [List.mem_cons] at hq
    rcases hq with h0 | h0
    · cases h0
    · cases rest with
      | nil => simp [derefPath] at hjs
      | cons p0 rest' =>
        cases p0 with
        | Deref d =>
          cases d with
          | Ref =>
            simp only [derefPath] at hjs
            rcases List.mem_cons.mp h0 with h1 | h1
            · cases h1
            · obtain ⟨_, hj'⟩ := fieldPath_last hjs _ h1; cases hj'
          | _ => simp [derefPath] at hjs
        | _ => simp [derefPath] at hjs)

/-- An rvalue of `envRefOk` gives a good reference for `r`, with no change of the
state: a reference to a cell of a frame below. -/
theorem env_ref_rv_step (env : Env) {tys : Tys} {bd : Body} {s : State} {f : Frame}
    {c i : Cells} (hinv : FrameInv tys bd s f c i) (hvw : ViewVals tys bd s f)
    (hvr : ViewRefs tys bd s f) (r : LocalId) (rv : Rvalue) (h : envRefOk tys bd r rv = true) :
    Safe (evalRvalue env rv) s fun v s' =>
      RefAt tys bd s' f r v ∧ FrameInv tys bd s' f c (i.run rv.initOps) ∧ Foot f O s s' := by
  cases rv with
  | Ref p =>
    obtain ⟨e, px⟩ := p
    have hi : i.run (Rvalue.initOps (.Ref ⟨e, px⟩)) = i := by
      simp only [Rvalue.initOps]
      exact run_usesOnly i _ (usesOnly_readOps _)
    simp only [envRefOk, Bool.and_eq_true] at h
    obtain ⟨he, h⟩ := h
    split at h
    · rename_i j rest hpx
      split at h
      · rename_i kr js k hkr hjs hk
        simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at h
        obtain ⟨hpk, hu⟩ := h
        have hpx' : px = (Proj.Field j :: rest).toArray := by
          have := congrArg List.toArray hpx
          simpa using this
        subst hpx'
        obtain ⟨caps, hcaps⟩ := Option.ne_none_iff_exists'.mp (hvw.has e he)
        obtain ⟨hcsz, hval⟩ := hvw.vals e caps hcaps
        have hef : envFieldB tys bd j = some (.ref kr) := by
          unfold envRefB at hkr
          split at hkr
          · rename_i k' hk'; cases hkr; exact hk'
          · cases hkr
        have hj : j < caps.size := hcsz ▸ envFieldB_lt hef
        obtain ⟨e1, hk1, hfv⟩ := hval j hj
        rw [hef] at hk1; cases hk1
        obtain ⟨b, qs, w, hc, hw, k0, hwk0, hpq, hu0⟩ := hfv
        obtain ⟨hnf, hbelow⟩ := hvr.1 e caps hcaps j hj (.ref kr) b qs hef rfl hc
        have hb : elemsBase ⟨e, (Proj.Field j :: rest).toArray⟩ = none :=
          elemsBase_envDeref e j rest js hjs
        unfold Safe
        simp only [evalRvalue, hb, evalPlace, deepFuel_succ, run_bind,
          run_evalPlace_viewDeref s f e caps j 99999 hinv.top hinv.noEnv.1 hcaps hj b qs hc rest
            js hjs, run_pure, hi]
        refine ⟨.inl ⟨k, b, qs ++ js, w, k0, hk, rfl, hw, hwk0, ?_, ?_, Or.inr ⟨hnf, hbelow⟩⟩, hinv,
          foot_refl f s⟩
        · rw [pathKind_append, hpq]; exact hpk
        · rcases hu0 with rfl | h0
          · simp only [pathKind, Option.some.injEq] at hpq
            subst hpq
            rcases hu with hj | hj
            · left; simpa using hj
            · right; exact ⟨hj, envRefB_flat hkr⟩
          · right; exact h0
      · cases h
    · cases h
  | _ => simp [envRefOk] at h

/-- An assignment of an rvalue of `envRefOk` to a whole reference local with a cell. -/
theorem env_ref_assign_step (env : Env) {tys : Tys} {bd : Body} {s : State} {f : Frame}
    {c i : Cells} (hinv : FrameInv tys bd s f c i) (hvw : ViewVals tys bd s f)
    (hvr : ViewRefs tys bd s f) (r : LocalId) (rv : Rvalue) (hcl : c.has r = true)
    (hsz : r < i.size) (hu : upvarL bd r = false) (h : envRefOk tys bd r rv = true) :
    Safe (execStmt env bd (.Assign ⟨r, #[]⟩ rv)) s fun _ s' =>
      FrameInv tys bd s' f c (i.run (StmtKind.initOps (.Assign ⟨r, #[]⟩ rv))) ∧
        Foot f O s s' :=
  ref_assign_of env r rv hcl hsz hu (env_ref_rv_step (O := O) env hinv hvw hvr r rv h)

/-- The target shape of field `j` of the environment of body `bd`, for a field that holds
a reference to a value of a heavy shape (M7 part 3, stage O4). -/
def envVRefB (tys : Tys) (bd : Body) (j : Nat) : Option VTy :=
  match envFieldB tys bd j with
  | some (.vref k) => some k
  | _ => none

/-- A receiver from a field of the environment (M7 part 3): `&(*env.j).js`, where field
`j` holds a reference to a value of a heavy shape and the part at `js` has the shape of
the receiver local `r` (stage O4). -/
def envVRefOk (tys : Tys) (bd : Body) (r : LocalId) : Rvalue → Bool
  | .Ref ⟨e, px⟩ =>
    isEnvL bd e &&
      match px.toList with
      | .Field j :: rest =>
        match envVRefB tys bd j, derefPath rest, vrefOf tys bd r with
        | some k0, some js, some k => heavyPath k0 js == some k
        | _, _, _ => false
      | _ => false
  | _ => false

/-- An rvalue of `envVRefOk` gives a reference to a part of a cell of a frame below, with
no change of the state. -/
theorem env_vref_rv_step (env : Env) {tys : Tys} {bd : Body} {s : State} {f : Frame}
    {c i : Cells} (hinv : FrameInv tys bd s f c i) (hvw : ViewVals tys bd s f)
    (hvr : ViewRefs tys bd s f) (r : LocalId) (rv : Rvalue) (h : envVRefOk tys bd r rv = true) :
    Safe (evalRvalue env rv) s fun v s' => VRefBelow tys bd s' f r v ∧ s' = s := by
  cases rv with
  | Ref p =>
    obtain ⟨e, px⟩ := p
    simp only [envVRefOk, Bool.and_eq_true] at h
    obtain ⟨he, h⟩ := h
    split at h
    · rename_i j rest hpx
      split at h
      · rename_i k0 js k hk hjs hk'
        simp only [beq_iff_eq] at h
        have hpx' : px = (Proj.Field j :: rest).toArray := by
          have := congrArg List.toArray hpx
          simpa using this
        subst hpx'
        obtain ⟨caps, hcaps⟩ := Option.ne_none_iff_exists'.mp (hvw.has e he)
        obtain ⟨hcsz, hval⟩ := hvw.vals e caps hcaps
        have hef : envFieldB tys bd j = some (.vref k0) := by
          unfold envVRefB at hk
          split at hk
          · rename_i k2 hk2; cases hk; exact hk2
          · cases hk
        have hj : j < caps.size := hcsz ▸ envFieldB_lt hef
        obtain ⟨e1, hk1, hfv⟩ := hval j hj
        rw [hef] at hk1; cases hk1
        obtain ⟨b, qs, hc, hbv⟩ := hfv
        obtain ⟨hnf, hbelow⟩ := hvr.1 e caps hcaps j hj (.vref k0) b qs hef rfl hc
        have hb : elemsBase ⟨e, (Proj.Field j :: rest).toArray⟩ = none :=
          elemsBase_envDeref e j rest js hjs
        unfold Safe
        simp only [evalRvalue, hb, evalPlace, deepFuel_succ, run_bind,
          run_evalPlace_viewDeref s f e caps j 99999 hinv.top hinv.noEnv.1 hcaps hj b qs hc
            rest js hjs, run_pure]
        exact ⟨⟨k, b, qs ++ js, hk', rfl, hbv.append (vrefOf_heavy hk').vecPart h, hnf, hbelow⟩,
          trivial⟩
      · cases h
    · cases h
  | _ => simp [envVRefOk] at h

/-- An assignment of an rvalue of `envVRefOk` to a whole receiver local with a cell. -/
theorem env_vref_assign_step (env : Env) {tys : Tys} {bd : Body} {s : State} {f : Frame}
    {c i : Cells} (hinv : FrameInv tys bd s f c i) (hvw : ViewVals tys bd s f)
    (hvr : ViewRefs tys bd s f) (r : LocalId) (rv : Rvalue) (hcl : c.has r = true)
    (hsz : r < i.size) (hu : upvarL bd r = false) (h : envVRefOk tys bd r rv = true) :
    Safe (execStmt env bd (.Assign ⟨r, #[]⟩ rv)) s fun _ s' =>
      FrameInv tys bd s' f c (i.run (StmtKind.initOps (.Assign ⟨r, #[]⟩ rv))) ∧
        Foot f O s s' := by
  have hi : i.run rv.initOps = i := by
    cases rv with
    | Ref p => simp only [Rvalue.initOps]; exact run_usesOnly i _ (usesOnly_readOps _)
    | _ => simp [envVRefOk] at h
  exact vref_assign_of env hinv r rv hcl hsz hu hi
    (safe_mono _ s _ _ (env_vref_rv_step env hinv hvw hvr r rv h) fun _ _ hv => ⟨.inr hv.1, hv.2⟩)

end Weft.Safety
