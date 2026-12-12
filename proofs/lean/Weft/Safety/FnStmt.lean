/-
The statements that give a function local a value (Track M, stage M7 part 1,
`docs/plan/lean-soundness.md` 4.4g).

`fnRvOk` accepts, for a whole function local `l`, a constant function, a closure
aggregate with no operand, or a copy or a move of a whole function local with a value,
where each source of the rvalue is a source of `l` (`fnSrcs`). `fn_assign_step`: such
an assignment has no UB and keeps the frame invariant; `l` then holds a function value
of its sources (`FrameInv.fns`).

A closure aggregate needs the closure declaration to have no capture (`CloOk`): the
machine compares the number of operands with the number of captures.
-/
import Weft.Safety.VecMove

namespace Weft.Safety

open Weft.Sem Weft.IR

variable {O : Addr → Prop}

/-- Each closure aggregate of rvalue `rv` has a declaration with one capture for each
operand, and each capture is `Kept` (M7 part 2). -/
def CloOk (env : Env) (rv : Rvalue) : Prop :=
  ∀ c ops, rv = .Aggregate (.Closure c) ops →
    ∃ d, env.prog.closures[c]? = some d ∧ d.captures.size = ops.size ∧
      ∀ cap ∈ d.captures.toList, cap.mode = .Kept

/-- Each assignment of statement `st` has an rvalue of `CloOk`. -/
def StmtClo (env : Env) (st : StmtKind) : Prop :=
  ∀ p rv, st = .Assign p rv → CloOk env rv

/-- The sources of local `l`. -/
abbrev srcsOf (tys : Tys) (bd : Body) (l : LocalId) : List FnSrc := (fnSrcs tys bd).getD l []

/-- The operands of a closure aggregate of closure `c` with kept captures (M7 parts 2
and 3): one operand for each field of the environment; operand `j` is a copy of a whole
local `x` with a value, of the shape of field `j` (a value of a flat kind, or a reference
to one), that a closure aggregate of `c` in the body captures. -/
def cloOpsOk (tys : Tys) (bd : Body) (i : Cells) (c : ClosureId) (ops : Array Operand) : Bool :=
  ops.size == envSize tys c && (List.range ops.size).all fun j =>
    match ops[j]? with
    | some (.Copy ⟨x, p⟩) =>
      p.isEmpty && i.has x && capL bd c x &&
        (match envField tys c j with
         | some (.val k) => kindOf tys bd x == some k
         | some (.ref k) => refKindOf tys bd x == some k
         | some (.vref e) => vrefOf tys bd x == some e
         | none => false)
    | _ => false

theorem cloOpsOk_size {tys : Tys} {bd : Body} {i : Cells} {c : ClosureId} {ops : Array Operand}
    (h : cloOpsOk tys bd i c ops = true) : ops.size = envSize tys c := by
  simp only [cloOpsOk, Bool.and_eq_true, beq_iff_eq] at h; exact h.1

theorem cloOpsOk_at {tys : Tys} {bd : Body} {i : Cells} {c : ClosureId} {ops : Array Operand}
    (h : cloOpsOk tys bd i c ops = true) (j : Nat) (hj : j < ops.size) :
    ∃ (x : LocalId) (e : EnvF), ops[j] = .Copy ⟨x, #[]⟩ ∧ i.has x = true ∧ capL bd c x = true ∧
      LocalFits tys bd x e ∧ envField tys c j = some e := by
  simp only [cloOpsOk, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  have hj' := h.2 j hj
  rw [Array.getElem?_eq_getElem hj] at hj'
  split at hj'
  · rename_i x p he
    simp only [Bool.and_eq_true, Array.isEmpty_iff] at hj'
    obtain ⟨⟨⟨hp, hi⟩, hc⟩, hk⟩ := hj'
    subst hp
    split at hk
    · rename_i k hf
      exact ⟨x, .val k, Option.some.inj he, hi, hc, (by simpa using hk : kindOf tys bd x = some k), hf⟩
    · rename_i k hf
      exact ⟨x, .ref k, Option.some.inj he, hi, hc, (by simpa using hk : refKindOf tys bd x = some k), hf⟩
    · rename_i k hf
      exact ⟨x, .vref k, Option.some.inj he, hi, hc, (by simpa using hk : vrefOf tys bd x = some k), hf⟩
    · cases hk
  · cases hj'

/-- The state with the `kept` flag of cell `a` set (`mkClosure`, a kept capture). -/
def keptSet (s : State) (a : Addr) : State := { s with kept := s.kept.set! a true }

/-- The cell of the whole local of a copy operand in frame `f` (0 for other operands). -/
def opCell (f : Frame) : Operand → Addr
  | .Copy ⟨l, _⟩ => ((f.cells[l]?).bind id).getD 0
  | _ => 0

theorem topIs_keptSet {s : State} {f : Frame} (h : TopIs s f) (a : Addr) :
    TopIs (keptSet s a) f := h

theorem run_forIn_kept {α : Type} (f : Frame) (L : List α) (acc : Array Addr × Array Addr)
    (F : α → Array Addr × Array Addr → M (ForInStep (Array Addr × Array Addr)))
    (P : α → Addr)
    (hF : ∀ x ∈ L, ∀ acc s, TopIs s f → StateT.run (ExceptT.run (F x acc)) s =
      (.ok (.yield (acc.1.push (P x), acc.2)), keptSet s (P x)))
    (s : State) (ht : TopIs s f) :
    StateT.run (ExceptT.run (forIn L acc F)) s =
      (.ok (acc.1 ++ (L.map P).toArray, acc.2), L.foldl (fun s x => keptSet s (P x)) s) := by
  induction L generalizing acc s with
  | nil => rfl
  | cons x L ih =>
    simp only [List.forIn_cons, run_bind, hF x (List.mem_cons_self ..) acc s ht, List.foldl_cons]
    rw [ih _ (fun y hy => hF y (List.mem_cons_of_mem _ hy)) _ (topIs_keptSet ht _)]
    simp

theorem topIs_keptFold {f : Frame} (xs : List Operand) (s : State) (h : TopIs s f) :
    TopIs (xs.foldl (fun s o => keptSet s (opCell f o)) s) f := by
  induction xs generalizing s with
  | nil => exact h
  | cons o xs ih => exact ih _ (topIs_keptSet h _)

/-- A closure aggregate of kept captures of whole plain locals: the closure value with
the cells of the locals, and each cell is kept. -/
theorem run_mkClosure_kept (env : Env) (s : State) (f : Frame) (c : ClosureId) (d : ClosureDecl)
    (ops : List Operand) (ht : TopIs s f) (hd : env.prog.closures[c]? = some d)
    (hz : d.captures.size = ops.length) (hm : ∀ cap ∈ d.captures.toList, cap.mode = .Kept)
    (ho : ∀ o ∈ ops, ∃ x a, o = .Copy ⟨x, #[]⟩ ∧ PlainLocal f x a) :
    StateT.run (ExceptT.run (mkClosure env c ops)) s =
      (.ok (.closure c (ops.map (opCell f)) [] f.henv),
        ops.foldl (fun s o => keptSet s (opCell f o)) s) := by
  have hlen : d.captures.toList.length = ops.length := by simpa using hz
  simp only [mkClosure, hd, hz, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, run_bind]
  rw [run_forIn_kept f _ _ _ (fun x => opCell f x.2) ?hF s ht]
  case hF =>
    rintro ⟨cap, o⟩ hx acc s' ht'
    have hcm : cap.mode = .Kept := hm cap (List.of_mem_zip hx).1
    obtain ⟨x, a, rfl, hpl⟩ := ho o (List.of_mem_zip hx).2
    simp only [hcm, evalPlace, deepFuel_succ, run_bind, run_evalPlace_local s' f x a 99999 ht' hpl]
    have hc : opCell f (.Copy ⟨x, #[]⟩) = a := by simp [opCell, hpl.cell]
    simp only [List.isEmpty, Bool.not_true, Bool.false_eq_true, ↓reduceIte, run_bind, hc]
    rfl
  have hsnd : (d.captures.toList.zip ops).map Prod.snd = ops := List.map_snd_zip (by omega)
  have hmap : List.map (fun x => opCell f x.snd) (d.captures.toList.zip ops) =
      ops.map (opCell f) := by
    conv => rhs; rw [← hsnd]
    rw [List.map_map]; rfl
  have hfold : List.foldl (fun s x => keptSet s (opCell f x.snd)) s (d.captures.toList.zip ops) =
      ops.foldl (fun s o => keptSet s (opCell f o)) s := by
    conv => rhs; rw [← hsnd]
    rw [List.foldl_map]
  simp only [hmap, hfold, run_top _ f (topIs_keptFold ops s ht)]
  simp
  rfl

theorem kept_keptSet (s : State) (a b : Addr) (h : b ≠ a) :
    (keptSet s a).kept.getD b false = s.kept.getD b false := by
  simp only [keptSet, Array.set!_eq_setIfInBounds, Array.getD_eq_getD_getElem?,
    Array.getElem?_setIfInBounds]
  simp [Ne.symm h]

theorem own_keptSet {s : State} {a : Addr} (h : OwnInv s) (ha : IsCell s a) :
    OwnInv (keptSet s a) :=
  ⟨h.tree, h.nodup, h.disj, fun a' b ha' hb => by
    obtain ⟨h1, h2, h3⟩ := h.out a' b ha' hb
    have hne : b ≠ a := fun e => h1 (e ▸ ha)
    exact ⟨h1, h2, by rw [kept_keptSet s a b hne]; exact h3⟩,
    h.capC, h.capB, h.csz⟩

/-- Setting the `kept` flag of the cell of a local that a closure aggregate of the body
captures keeps the frame invariant. -/
theorem inv_keptSet {tys : Tys} {bd : Body} {s : State} {f : Frame} {c i : Cells}
    (h : FrameInv tys bd s f c i) {x : LocalId} {a : Addr} (hx : f.cells[x]? = some (some a))
    (hk : keptL bd x = true) : FrameInv tys bd (keptSet s a) f c i := by
  refine ⟨h.top, h.noEnv, fun l b hb => ?_, h.distinct, h.cell, h.init, h.refs,
    by simpa [keptSet] using h.ksz, h.fsz, h.csz, own_keptSet h.own (isCell_top h.top hx),
    h.vecs, h.vrefs, h.owns, h.fns⟩
  obtain ⟨hk', hv⟩ := h.live l b hb
  refine ⟨?_, hv⟩
  by_cases e : b = a
  · subst e; exact .inr (h.distinct l x b hb hx ▸ hk)
  · rw [kept_keptSet s a b e]; exact hk'

theorem foot_keptSet {f : Frame} {s : State} {x : LocalId} {a : Addr}
    (hx : f.cells[x]? = some (some a)) : Foot f O s (keptSet s a) :=
  ⟨Nat.le_refl _, fun b _ hb _ => ⟨Or.inl rfl, kept_keptSet s a b (fun e => hb x (e ▸ hx)), rfl⟩, rfl,
    calm_same rfl rfl⟩

/-- The kept flags of a list of copies of whole locals that closure aggregates of the
body capture: the frame invariant holds, and the footprint is the frame. -/
theorem inv_keptFold {tys : Tys} {bd : Body} {f : Frame} {c i : Cells} (L : List Operand)
    (hL : ∀ o ∈ L, ∃ x a, o = .Copy ⟨x, #[]⟩ ∧ f.cells[x]? = some (some a) ∧ keptL bd x = true)
    (s : State) (h : FrameInv tys bd s f c i) :
    FrameInv tys bd (L.foldl (fun s o => keptSet s (opCell f o)) s) f c i ∧
      Foot f O s (L.foldl (fun s o => keptSet s (opCell f o)) s) := by
  induction L generalizing s with
  | nil => exact ⟨h, foot_refl f s⟩
  | cons o L ih =>
    obtain ⟨x, a, rfl, hx, hk⟩ := hL o (List.mem_cons_self ..)
    have hc : opCell f (.Copy ⟨x, #[]⟩) = a := by simp [opCell, hx]
    simp only [List.foldl_cons, hc]
    obtain ⟨h1, h2⟩ := ih (fun o ho => hL o (List.mem_cons_of_mem _ ho)) _ (inv_keptSet h hx hk)
    exact ⟨h1, foot_trans (foot_keptSet hx) h2⟩

/-- An rvalue that gives a function value of the sources of the function local `l`. -/
def fnRvOk (tys : Tys) (bd : Body) (i : Cells) (l : LocalId) : Rvalue → Bool
  | .Use (.Const (.Fn f _)) => fnOf tys bd l && (srcsOf tys bd l).contains (.item f)
  | .Aggregate (.Closure c) ops =>
    fnOf tys bd l && cloOpsOk tys bd i c ops && (srcsOf tys bd l).contains (.clo c)
  | .Use (.Copy ⟨x, px⟩) =>
    px.isEmpty && fnOf tys bd l && fnOf tys bd x && i.has x &&
      (srcsOf tys bd x).all (fun y => (srcsOf tys bd l).contains y) &&
      ((targets tys bd).getD x []).all (fun y => ((targets tys bd).getD l []).contains y)
  | .Use (.Move ⟨x, px⟩) =>
    px.isEmpty && fnOf tys bd l && fnOf tys bd x && i.has x &&
      (srcsOf tys bd x).all (fun y => (srcsOf tys bd l).contains y) &&
      ((targets tys bd).getD x []).all (fun y => ((targets tys bd).getD l []).contains y) &&
      freeOf (targets tys bd) i x
  | _ => false

theorem fnRvOk_fn {tys : Tys} {bd : Body} {i : Cells} {l : LocalId} {rv : Rvalue}
    (h : fnRvOk tys bd i l rv = true) : fnOf tys bd l = true := by
  unfold fnRvOk at h
  split at h <;> simp_all

/-- A store of a function value of the sources of the function local `l` to its cell
keeps the frame invariant, and `l` has a value after it. -/
theorem fn_store_inv {tys : Tys} {bd : Body} {s : State} {f : Frame} {c i : Cells}
    (h : FrameInv tys bd s f c i) (l : LocalId) (a : Addr) (ha : f.cells[l]? = some (some a))
    (hfn : fnOf tys bd l = true) (r : Val) (hr : FnVal (srcsOf tys bd l) r)
    (hko : KeptOk tys bd f i (CapOk tys bd s f i l) r) (hsz : l < i.size) :
    FrameInv tys bd (storeCell s a r) f c (i.run (setOps l)) := by
  have hiS : ∀ x : LocalId, (i.run (setOps l)).has x = true → x ≠ l → i.has x = true :=
    fun x hx hne => by rw [has_setOps i l x hsz] at hx; simpa [Ne.symm hne] using hx
  have hvS : (vecOf tys bd l).isSome = true → (i.run (setOps l)).has l = true →
      ∃ u, r = .vec u := fun hv => by rw [vecOf_of_fn hfn] at hv; cases hv
  have hasz : a < s.heap.size := addr_lt h ha
  have hrf : Flat r := hr.flat
  refine ⟨topIs_storeCell s f a r h.top, h.noEnv, ?_, h.distinct, h.cell, ?_, ?_,
    by simpa [storeCell] using h.ksz, by rw [size_run]; exact h.fsz,
    by rw [size_run]; exact h.csz,
    own_store_flat h.own (isCell_top h.top ha) hasz hrf,
    vecs_storeCell h ha hasz (.inl (vecOf_of_fn hfn)) (fun l' hl' hne => by
      rw [has_setOps i l l' hsz] at hl'; simpa [Ne.symm hne] using hl'),
    vrefs_storeCell h ha hasz (.inl (vrefOf_of_fn hfn)) (fun l' hl' hne => by
      rw [has_setOps i l l' hsz] at hl'; simpa [Ne.symm hne] using hl')
      (fun _ _ _ _ hv => by rw [vecOf_of_fn hfn] at hv; cases hv),
    owns_storeCell h ha hasz (.inl (ownOf_of_fn hfn)) (fun l' hl' hne => by
      rw [has_setOps i l l' hsz] at hl'; simpa [Ne.symm hne] using hl'), ?_⟩
  · intro l' a' ha'
    obtain ⟨hk', v', hv', hf'⟩ := h.live l' a' ha'
    refine ⟨hk', ?_⟩
    rw [heap_storeCell s a a' r hasz]
    by_cases he : a = a'
    · subst he; exact ⟨r, by simp, .inl hrf⟩
    · simp only [he, ↓reduceIte]; exact ⟨v', hv', hf'⟩
  · intro l' hl' hn hvn hvr ho hf
    rw [has_setOps i l l' hsz] at hl'
    by_cases he : l = l'
    · subst he; rw [hfn] at hf; cases hf
    · simp only [he, ↓reduceIte] at hl'
      obtain ⟨a', v', k', ha', hv', hk', hvk⟩ := h.init l' hl' hn hvn hvr ho hf
      refine ⟨a', v', k', ha', ?_, hk', hvk⟩
      rw [heap_storeCell s a a' r hasz]
      have : a ≠ a' := fun hh => he (h.distinct l l' a ha (hh ▸ ha'))
      simp only [this, ↓reduceIte]; exact hv'
  · intro r' hr' hrk
    have hne : l ≠ r' := fun e => by subst e; rw [refKindOf_of_fn hfn] at hrk; cases hrk
    rw [has_setOps i l r' hsz] at hr'
    simp only [hne, ↓reduceIte] at hr'
    obtain ⟨b, v, hb, hv, hra⟩ := h.refs r' hr' hrk
    have hab : a ≠ b := fun hh => hne (h.distinct l r' a ha (hh ▸ hb))
    refine ⟨b, v, hb, by rw [heap_storeCell s a b r hasz]; simp [hab, hv],
      refAt_heap hra rfl ?_ ?_⟩
    · intro b' _ _ hb' _
      have : a ≠ b' := fun hh => hb' l (hh ▸ ha)
      refine keeps_of_eq ?_; rw [heap_storeCell s a b' r hasz]; simp [this]
    · intro x _ a' k' w hxa hxk hw hwk
      rw [heap_storeCell s a a' r hasz]
      by_cases he : a = a'
      · subst he
        have : x = l := h.distinct x l a hxa ha
        subst this
        rw [kindOf_of_fn hfn] at hxk; cases hxk
      · simp only [he, ↓reduceIte]; exact ⟨w, hw, hwk⟩
  · intro l' hl' hf'
    rw [has_setOps i l l' hsz] at hl'
    by_cases he : l = l'
    · subst he
      exact ⟨a, r, ha, by simp [heap_storeCell s a a r hasz], hr,
        hko.mono (fun _ x _ _ _ _ hx hxa => ⟨hxa, has_setOps_mono hsz hx⟩)
          fun _ _ _ hC => hC.storeCell h ha hasz hiS hvS⟩
    · simp only [he, ↓reduceIte] at hl'
      obtain ⟨a', v', ha', hv', hvk, hko'⟩ := h.fns l' hl' hf'
      refine ⟨a', v', ha', ?_, hvk, hko'.mono (fun _ x _ _ _ _ hx hxa =>
        ⟨hxa, has_setOps_mono hsz hx⟩) fun _ _ _ hC => hC.storeCell h ha hasz hiS hvS⟩
      rw [heap_storeCell s a a' r hasz]
      have : a ≠ a' := fun hh => he (h.distinct l l' a ha (hh ▸ ha'))
      simp only [this, ↓reduceIte]; exact hv'

/-- An assignment of a function value to a whole function local: the rvalue gives a
function value of the sources of the local and a state with the invariant; the store
keeps the invariant, and the footprint is the frame. -/
theorem assign_fn_gen (env : Env) (tys : Tys) (bd : Body) (s : State) (f : Frame) (c i1 : Cells)
    (l : LocalId) (rv : Rvalue) (hcl : c.has l = true)
    (hfn : fnOf tys bd l = true) (hsz : l < i1.size)
    (hrv : Safe (evalRvalue env rv) s fun v s' =>
      FnVal (srcsOf tys bd l) v ∧ KeptOk tys bd f i1 (CapOk tys bd s' f i1 l) v ∧
        FrameInv tys bd s' f c i1 ∧ Foot f O s s') :
    Safe (execStmt env bd (.Assign ⟨l, #[]⟩ rv)) s fun _ s'' =>
      FrameInv tys bd s'' f c (i1.run (setOps l)) ∧ Foot f O s s'' := by
  have e : StateT.run (ExceptT.run (execStmt env bd (.Assign ⟨l, #[]⟩ rv))) s =
      StateT.run (ExceptT.run (evalRvalue env rv >>= fun v =>
        evalPlace ⟨l, #[]⟩ >>= fun p => load p >>= fun old => dropVal old >>= fun _ =>
          store p v)) s := rfl
  refine (safe_congr _ _ s _ e).mpr ?_
  refine safe_bind _ _ s _ _ hrv ?_
  rintro v s' ⟨hv, hko, hinv, hfoot⟩
  obtain ⟨a, ha⟩ := hinv.cell l hcl
  obtain ⟨-, old, ho, hflat⟩ := hinv.live l a ha
  unfold Safe
  simp only [run_bind, evalPlace, deepFuel_succ,
    run_evalPlace_local s' f l a 99999 hinv.top (plain_of_inv hinv ha),
    run_load s' a old ho, run_dropVal_flat old s' (hflat.flat (vecOf_of_fn hfn) (ownOf_of_fn hfn)),
    run_store_cell s' a old v ho]
  exact ⟨fn_store_inv hinv l a ha hfn v hv hko hsz, foot_trans hfoot (foot_storeCell f s' l a v ha)⟩

/-- An rvalue of `fnRvOk`: no UB, a function value of the sources of `l`, the invariant
with the init ops of the rvalue, and a footprint in the frame. -/
theorem fn_rv_step (env : Env) {tys : Tys} {bd : Body} {s : State} {f : Frame} {c i : Cells}
    (hinv : FrameInv tys bd s f c i) (l : LocalId) (rv : Rvalue)
    (h : fnRvOk tys bd i l rv = true) (hclo : CloOk env rv) :
    Safe (evalRvalue env rv) s fun v s' =>
      FnVal (srcsOf tys bd l) v ∧
        KeptOk tys bd f (i.run rv.initOps) (CapOk tys bd s' f (i.run rv.initOps) l) v ∧
        FrameInv tys bd s' f c (i.run rv.initOps) ∧ Foot f O s s' := by
  cases rv with
  | Use o =>
    cases o with
    | Const cst =>
      cases cst with
      | Fn fn t =>
        simp only [fnRvOk, Bool.and_eq_true, List.contains_iff_mem] at h
        unfold Safe
        simp only [evalRvalue, readOperand, run_pure]
        exact ⟨.inl ⟨fn, rfl, h.2⟩, trivial,
          by simpa [Rvalue.initOps, Operand.initOps, Cells.run] using hinv, foot_refl f s⟩
      | _ => simp [fnRvOk] at h
    | Copy p =>
      obtain ⟨x, px⟩ := p
      simp only [fnRvOk, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at h
      obtain ⟨⟨⟨⟨⟨hp, -⟩, hfx⟩, hi⟩, hsub⟩, htg⟩ := h
      have hp' : px = #[] := by simpa using hp
      subst hp'
      obtain ⟨a, v, ha, hv, hfv, hko⟩ := hinv.fns x hi hfx
      unfold Safe
      have e : evalRvalue env (.Use (.Copy ⟨x, #[]⟩)) = readOperand (.Copy ⟨x, #[]⟩) := rfl
      rw [e, run_readOperand_copy s f x a v hinv.top (plain_of_inv hinv ha) hv]
      have hops : i.run (Rvalue.initOps (.Use (.Copy ⟨x, #[]⟩))) = i :=
        run_usesOnly i _ (by
          intro op hop
          simp [Rvalue.initOps, Operand.initOps, Place.readOps] at hop
          exact ⟨x, hop⟩)
      rw [hops]
      exact ⟨hfv.mono hsub, hko.mono (fun _ _ _ _ _ _ hx hxa => ⟨hxa, hx⟩)
        fun _ _ _ hC => hC.retarget htg, hinv, foot_refl f s⟩
    | Move p =>
      obtain ⟨x, px⟩ := p
      simp only [fnRvOk, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at h
      obtain ⟨⟨⟨⟨⟨⟨hp, -⟩, hfx⟩, hi⟩, hsub⟩, htg⟩, hfree⟩ := h
      have hp' : px = #[] := by simpa using hp
      subst hp'
      obtain ⟨a, v, ha, hv, hfv, hko⟩ := hinv.fns x hi hfx
      obtain ⟨hinv', hfoot⟩ := kill_inv (O := O) hinv x hi a ha hfree (.inl (notFits_of_fn hfx))
      unfold Safe
      have e : evalRvalue env (.Use (.Move ⟨x, #[]⟩)) = readOperand (.Move ⟨x, #[]⟩) := rfl
      rw [e, run_readOperand_move s f x a v hinv.top (plain_of_inv hinv ha) hv]
      have hops : Rvalue.initOps (.Use (.Move ⟨x, #[]⟩)) = Operand.initOps (.Move ⟨x, #[]⟩) := rfl
      rw [hops, run_kill_use]
      refine ⟨hfv.mono hsub, hko.mono (fun _ y _ _ _ hky hy hya => ⟨hya, ?_⟩)
        fun _ _ _ hC => (hC.storeCell hinv ha (addr_lt hinv ha)
          (fun y hy hne => by rw [has_kill i x y (lt_of_has hi)] at hy; simpa [Ne.symm hne] using hy)
          (fun hv => by rw [vecOf_of_fn hfx] at hv; cases hv)).retarget htg, hinv', hfoot⟩
      have hyx : y ≠ x := by
        obtain ⟨e', he'⟩ := hky
        intro e; subst e; rw [fnOf_of_fits he'] at hfx; cases hfx
      rw [has_kill i x y (lt_of_has hi)]; simp [Ne.symm hyx, hy]
  | Aggregate k ops =>
    cases k with
    | Closure cl =>
      simp only [fnRvOk, Bool.and_eq_true, List.contains_iff_mem] at h
      obtain ⟨⟨-, hops⟩, hm⟩ := h
      obtain ⟨d, hd, hz, hkm⟩ := hclo cl ops rfl
      -- Each operand is a copy of a whole local with a cell.
      have hcell : ∀ (j : Nat) (hj : j < ops.size), ∃ (x : LocalId) (k : EnvF) (a : Addr),
          ops[j] = .Copy ⟨x, #[]⟩ ∧ i.has x = true ∧ capL bd cl x = true ∧
          LocalFits tys bd x k ∧ envField tys cl j = some k ∧ f.cells[x]? = some (some a) := by
        intro j hj
        obtain ⟨x, k, he, hi, hc, hk, hek⟩ := cloOpsOk_at hops j hj
        cases k with
        | val k =>
          obtain ⟨a, -, -, ha, -, -, -⟩ := hinv.init x hi (refKindOf_of_kind hk)
            (vecOf_of_kind hk) (vrefOf_of_kind hk) (ownOf_of_kind hk) (fnOf_of_kind hk)
          exact ⟨x, .val k, a, he, hi, hc, hk, hek, ha⟩
        | ref k =>
          have hk' : refKindOf tys bd x = some k := hk
          obtain ⟨a, -, ha, -, -⟩ := hinv.refs x hi (by simp [hk'])
          exact ⟨x, .ref k, a, he, hi, hc, hk, hek, ha⟩
        | vref k =>
          have hk' : vrefOf tys bd x = some k := hk
          obtain ⟨a, -, ha, -, -⟩ := hinv.vrefs x hi (by simp [hk'])
          exact ⟨x, .vref k, a, he, hi, hc, hk, hek, ha⟩
      have hmem : ∀ o ∈ ops.toList, ∃ (x : LocalId) (a : Addr), o = .Copy ⟨x, #[]⟩ ∧
          f.cells[x]? = some (some a) ∧ keptL bd x = true := by
        intro o ho
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ho
        rw [Array.length_toList] at hj
        obtain ⟨x, k, a, he, -, hc, -, -, ha⟩ := hcell j hj
        exact ⟨x, a, by rw [Array.getElem_toList]; exact he, ha, keptL_of_capL hc⟩
      have hpl : ∀ o ∈ ops.toList, ∃ (x : LocalId) (a : Addr), o = .Copy ⟨x, #[]⟩ ∧
          PlainLocal f x a := by
        intro o ho
        obtain ⟨x, a, he, ha, -⟩ := hmem o ho
        exact ⟨x, a, he, plain_of_inv hinv ha⟩
      have hinit : i.run (Rvalue.initOps (.Aggregate (.Closure cl) ops)) = i := by
        refine run_usesOnly i _ fun op hop => ?_
        simp only [Rvalue.initOps, operandsInit, List.mem_flatMap] at hop
        obtain ⟨o, ho, hop⟩ := hop
        obtain ⟨x, a, rfl, -⟩ := hmem o ho
        simp [Operand.initOps, Place.readOps] at hop
        exact ⟨x, hop⟩
      unfold Safe
      have e : evalRvalue env (.Aggregate (.Closure cl) ops) = mkClosure env cl ops.toList := rfl
      rw [e, run_mkClosure_kept env s f cl d ops.toList hinv.top hd (by simpa using hz) hkm hpl,
        hinit]
      obtain ⟨hinv', hfoot⟩ := inv_keptFold (O := O) ops.toList hmem s hinv
      refine ⟨.inr ⟨cl, _, f.henv, rfl, hm⟩, ⟨?_, fun j hj => ?_⟩, hinv', hfoot⟩
      · simp [cloOpsOk_size hops]
      · have hj' : j < ops.size := by simpa using hj
        obtain ⟨x, k, a, he, hi, hc, hk, hek, ha⟩ := hcell j hj'
        refine .inl ⟨x, k, hc, ?_, hi, hk, hek⟩
        have : (ops.toList.map (opCell f))[j] = a := by
          simp only [List.getElem_map, Array.getElem_toList, he]
          simp [opCell, ha]
        rw [this]; exact ha
    | _ => simp [fnRvOk] at h
  | _ => simp [fnRvOk] at h

/-- An assignment of an rvalue of `fnRvOk` to a whole function local with a cell: no
UB, the frame invariant with the init ops of the statement, and a footprint in the
frame. -/
theorem fn_assign_step (env : Env) {tys : Tys} {bd : Body} {s : State} {f : Frame}
    {c i : Cells} (hinv : FrameInv tys bd s f c i) (l : LocalId) (rv : Rvalue)
    (hcl : c.has l = true) (hsz : l < i.size) (h : fnRvOk tys bd i l rv = true)
    (hclo : CloOk env rv) :
    Safe (execStmt env bd (.Assign ⟨l, #[]⟩ rv)) s fun _ s' =>
      FrameInv tys bd s' f c (i.run (StmtKind.initOps (.Assign ⟨l, #[]⟩ rv))) ∧
        Foot f O s s' := by
  have hops : StmtKind.initOps (.Assign ⟨l, #[]⟩ rv) = rv.initOps ++ setOps l := by
    simp [StmtKind.initOps, Place.writeOps]
  have hrun : i.run (rv.initOps ++ setOps l) = (i.run rv.initOps).run (setOps l) := by
    simp only [Cells.run, List.foldl_append]
  rw [hops, hrun]
  exact assign_fn_gen env tys bd s f c _ l rv hcl (fnRvOk_fn h) (by rw [size_run]; exact hsz)
    (fn_rv_step env hinv l rv h hclo)

end Weft.Safety
