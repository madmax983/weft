/-
The `perform` step (Track M, stage M9 step B.2).

A `perform` of a `once` operation through a capability local finds the mark of a
handler on the stack. The frames from the mark up become a fresh continuation, and the
frame of the clause body goes on top of a clause mark (`stack_perform`). The stack then
has the invariant `FreshInv`. `stack_step` is the main theorem of the stack: each step
keeps `StackInv`.
-/
import Weft.Safety.ReturnT
import Weft.Safety.ResumeMulti
import Weft.Safety.ResumeNest
import Weft.Safety.Assert
import Weft.Safety.FreshCall

namespace Weft.Safety

open Weft.Sem Weft.IR

theorem run_derefVal_cap (e : EffectId) (id : Nat) (s : State) :
    StateT.run (ExceptT.run (derefVal (.cap e id))) s = (.ok (.cap e id), s) := rfl

/-- `argCells` changes only the heap and its tables. -/
theorem argCells_shape (cb : Body) (args : List Val) (s : State) :
    ∃ h st k c, (argCells cb args s).2 =
      { s with heap := h, strong := st, kept := k, capture := c } := by
  have : ∀ (xs : List (LocalId × Val)) (p : Array (Option Addr) × State),
      ∃ h st k c, (xs.foldl (fun p x => argStep x p) p).2 =
        { p.2 with heap := h, strong := st, kept := k, capture := c } := by
    intro xs
    induction xs with
    | nil => intro p; exact ⟨_, _, _, _, rfl⟩
    | cons x xs ih =>
      intro p
      simp only [List.foldl_cons]
      obtain ⟨h, st, k, c, e⟩ := ih (argStep x p)
      rw [e]
      unfold argStep
      split
      · exact ⟨h, st, k, c, rfl⟩
      · exact ⟨h, st, k, c, rfl⟩
  exact this _ _

theorem contFrames_push (t : State) (r : ContRec) (fs : List SFrame) (hst : r.st = .fresh := by rfl)
    (ho : r.owner = t.cur := by rfl) :
    contFrames { t with conts := t.conts.push r, frames := fs } = contFrames t ++ r.frames := by
  unfold contFrames
  simp [Array.toList_push, List.flatMap_append, freshFrT, freshFr, hst, ho]

/-- A `perform` pushes a fresh record: the templates and the other tasks stay. -/
theorem templFrames_performState (t : State) (idx : Nat) {m : Bool} :
    templFrames (performState t idx m) = templFrames t := by
  unfold performState templFrames
  simp [Array.toList_push, List.flatMap_append, templFr]

/-- A `perform` pushes a record of the running task: the held frames stay (U5g.3). -/
theorem heldFrames_performState (t : State) (idx : Nat) {m : Bool} :
    heldFrames (performState t idx m) = heldFrames t := by
  unfold performState heldFrames
  simp [Array.toList_push, List.flatMap_append, freshFrO]

theorem taskFrames_performState (t : State) (idx : Nat) {m : Bool} :
    taskFrames (performState t idx m) = taskFrames t := by
  unfold taskFrames otherTaskFrames
  rw [templFrames_performState, heldFrames_performState]; rfl

/-- A cell after `performState` is a cell before it. -/
theorem isCell_performState {t : State} {idx : Nat} {a : Addr} {m : Bool}
    (h : IsCell (performState t idx m) a) : IsCell t a := by
  rcases h with ⟨w, hw, l, hl⟩ | ⟨w, hw, l, hl⟩
  · exact .inl ⟨w, List.mem_of_mem_drop hw, l, hl⟩
  · rcases List.mem_append.mp hw with hw | hw
    · unfold performState at hw
      rw [contFrames_push t _ _ rfl rfl] at hw
      rcases List.mem_append.mp hw with hw | hw
      · exact .inr ⟨w, park_of_cont hw, l, hl⟩
      · exact .inl ⟨w, List.mem_of_mem_take hw, l, hl⟩
    · rw [taskFrames_performState] at hw
      exact .inr ⟨w, List.mem_append_right _ hw, l, hl⟩

/-- The rest of a `perform` of the effect `e`, after the arguments `vs`: the check that
the mark of the capability `viaCap` (if the `perform` goes through a capability) is on the
stack, the wait, and `perform`. -/
def performRest (env : Env) (e : EffectId) (viaCap : Option Nat) (op : OpIdx) (vs : List Val)
    (dest : Place) (n : BlockId) : M Unit := do
  let f ← top
  if let some id := viaCap then
    let strict := env.prog.first_copy.all (f.body < ·)
    let onStack := (← get).frames.any fun x => match x with
      | .handle i _ _ => i == id
      | _ => false
    if strict && !isStd env e && !onStack then
      let d := env.tys.effects[e]?
      let en := (d.map (·.name)).getD ""
      let on := ((d.bind (·.ops[op]?)).map (·.name)).getD ""
      fault s!"a capability left its handler: the handler of `{en}.{on}` is not on this task"
  await dest (some n)
  perform env e op vs f.henv

theorem run_perform_term (env : Env) (bd : Body) (s : State) (f : Frame) (ws : List SFrame)
    (x : LocalId) (op : OpIdx) (args : Array Operand) (dest : Place) (n : BlockId)
    (u : Option BlockId) (a : Addr) (e : EffectId) (id : Nat) (hfr : s.frames = .code f :: ws)
    (hpl : PlainLocal f x a) (hv : s.heap[a]? = some (some (.cap e id))) :
    StateT.run (ExceptT.run (execTerm env bd (.Perform (.Local ⟨x, #[]⟩) op args dest n u))) s =
      StateT.run (ExceptT.run (args.toList.mapM readOperand >>= fun vs =>
        performRest env e (some id) op vs dest n)) s := by
  unfold execTerm
  simp only [run_bind, evalPlace, deepFuel_succ, run_evalPlace_local s f x a 99999 ⟨ws, hfr⟩ hpl,
    run_load s a _ hv]
  simp only [run_derefVal_cap, run_bind, run_pure, performRest, run_get]
  rfl

theorem run_perform_row (env : Env) (bd : Body) (s : State) (e : EffectId) (op : OpIdx)
    (args : Array Operand) (dest : Place) (n : BlockId) (u : Option BlockId) :
    StateT.run (ExceptT.run (execTerm env bd (.Perform (.Row e) op args dest n u))) s =
      StateT.run (ExceptT.run (args.toList.mapM readOperand >>= fun vs =>
        performRest env e none op vs dest n)) s := by
  unfold execTerm
  simp only [run_bind, run_pure, performRest]

/-- A `perform` through a capability field `env.j` of the environment local: the capability
is the value of view cell `j` (a `Cap` capture). -/
theorem run_perform_env (env : Env) (bd : Body) (s : State) (f : Frame) (x : LocalId) (j : Nat)
    (caps : Array Addr) (op : OpIdx) (args : Array Operand) (dest : Place) (n : BlockId)
    (u : Option BlockId) (e : EffectId) (id : Nat) (ht : TopIs s f) (hce : f.copyEnvs = [])
    (hv : f.views.lookup x = some caps) (hj : j < caps.size)
    (hw : s.heap[caps[j]]? = some (some (.cap e id))) :
    StateT.run (ExceptT.run (execTerm env bd (.Perform (.Local ⟨x, #[.Field j]⟩) op args dest n u))) s =
      StateT.run (ExceptT.run (args.toList.mapM readOperand >>= fun vs =>
        performRest env e (some id) op vs dest n)) s := by
  unfold execTerm
  simp only [run_bind, evalPlace, deepFuel_succ, run_evalPlace_view s f x caps j 99999 ht hce hv hj,
    run_load s _ _ hw]
  simp only [run_derefVal_cap, run_bind, run_pure, performRest, run_get]
  rfl

/-- The run of a `perform` up to its arguments: the load of the capability, if any. The
init state after the capability operand is the init state before it. -/
theorem perform_cap_run {tys : Tys} (env : Env) (bd : Body) (s : State) (f : Frame) (ws : List SFrame)
    (cap : CapOperand) (op : OpIdx) (args : Array Operand) (dest : Place) (n : BlockId)
    (u : Option BlockId) (e : EffectId) (c i : Cells) (hfr : s.frames = .code f :: ws)
    (hinv : FrameInv tys bd s f c i) (hvw : ViewVals tys bd s f) (hcap : CapAt tys bd i cap e) :
    ∃ via : Option Nat,
      StateT.run (ExceptT.run (execTerm env bd (.Perform cap op args dest n u))) s =
        StateT.run (ExceptT.run (args.toList.mapM readOperand >>= fun vs =>
          performRest env e via op vs dest n)) s ∧
      FrameInv tys bd s f c (i.run (capOps cap)) := by
  rcases hcap with rfl | ⟨x, rfl, hkx, hix⟩ | ⟨x, j, rfl, hx, hkj⟩
  · exact ⟨none, run_perform_row env bd s e op args _ n u, hinv⟩
  · obtain ⟨a, v, k0, ha, hv, hk0, hvk⟩ := hinv.init x hix (refKindOf_of_kind hkx)
      (vecOf_of_kind hkx) (vrefOf_of_kind hkx) (ownOf_of_kind hkx) (fnOf_of_kind hkx)
      (kontOf_of_kind hkx) (scpOf_of_kind hkx) (tskOf_of_kind hkx) (itrOf_of_kind hkx) (srefOf_of_kind hkx)
    rw [hkx] at hk0; cases hk0
    obtain ⟨id, rfl⟩ : ∃ id, v = .cap e id := by
      cases v <;> simp [ValOk] at hvk
      rename_i e' id
      exact ⟨id, by rw [hvk]⟩
    exact ⟨some id, run_perform_term env bd s f ws x op args dest n u a e id hfr
      (plain_of_inv hinv ha) hv, hinv⟩
  · have hkb : envKindB tys bd j = some (.cap e) := by
      unfold envCapB at hkj
      split at hkj
      · rename_i e' he; cases hkj; exact he
      · cases hkj
    obtain ⟨caps, hcaps⟩ := Option.ne_none_iff_exists'.mp (hvw.has x hx)
    obtain ⟨hcsz, hval⟩ := hvw.vals x caps hcaps
    have hj : j < caps.size := hcsz ▸ envKindB_lt hkb
    obtain ⟨e1, hk1, hfv⟩ := hval j hj
    rw [envFieldB_of_kindB hkb] at hk1; cases hk1
    obtain ⟨w, hw, hwk⟩ := hfv
    obtain ⟨id, rfl⟩ : ∃ id, w = .cap e id := by
      cases w <;> simp [ValOk] at hwk
      rename_i e' id
      exact ⟨id, by rw [hwk]⟩
    refine ⟨some id, run_perform_env env bd s f x j caps op args dest n u e id hinv.top
      hinv.noEnv.1 hcaps hj hw, ?_⟩
    have : i.run (capOps (.Local ⟨x, #[.Field j]⟩)) = i :=
      run_usesOnly i _ (by intro o ho; simp [capOps, Place.readOps] at ho; exact ⟨x, ho⟩)
    rw [this]; exact hinv

/-- The rest of a `perform` has no UB when the `perform` from the state after the wait
has no UB: the check of the mark of the capability faults or does nothing. -/
theorem safe_performRest (env : Env) (e : EffectId) (viaCap : Option Nat) (op : OpIdx) (vs : List Val)
    (dest : Place) (n : BlockId) (s : State) (f : Frame) (ht : TopIs s f)
    (Q : Unit → State → Prop)
    (h : Safe (perform env e op vs f.henv) (withTop s { f with pending := some ⟨dest, some n⟩ }) Q) :
    Safe (performRest env e viaCap op vs dest n) s Q := by
  unfold performRest
  refine safe_bind _ _ s _ (fun f' s' => f = f' ∧ s = s') (by unfold Safe; rw [run_top s f ht]; simp) ?_
  intro f' s' hh; obtain ⟨e1, e2⟩ := hh; subst e1; subst e2
  have hw : Safe (do await dest (some n); perform env e op vs f.henv) s Q := by
    unfold await Safe
    simp only [run_bind, run_top s f ht, run_setTop s f _ ht]
    exact h
  cases viaCap with
  | none => exact hw
  | some id =>
      refine safe_bind _ _ s _ (fun t s' => s = t ∧ s = s') (by unfold Safe; simp) ?_
      intro t s' hh; obtain ⟨e1, e2⟩ := hh; subst e1; subst e2
      dsimp only
      split
      · exact safe_bind _ _ s _ (fun _ _ => False) (safe_fault _ _ _) fun _ _ h => h.elim
      · unfold await Safe
        simp only [run_bind, run_top s f ht, run_setTop s f _ ht]
        exact h

/-- An operation that no handler takes, of an effect that is not a standard effect: a
fault, not UB. -/
theorem safe_rootOp (env : Env) (e : EffectId) (op : OpIdx) (vs : List Val) (s : State)
    (Q : Unit → State → Prop) (d : EffectDecl) (hd : env.tys.effects[e]? = some d)
    (hstd : isStd env e = false) : Safe (rootOp env e op vs) s Q := by
  unfold rootOp Safe
  simp only [run_bind, hd, hstd, Bool.not_false, ↓reduceIte]
  trivial

/-- A `perform` whose result the root handler can give (M9): an operation of a standard
effect, with the result in a whole local of the kind of the value of the root handler.
`RootOk` adds that no handler of the program takes the effect. -/
def RootD (env : Env) (tys : Tys) (bd : Body) (e : EffectId) (d : EffectDecl) (op : OpIdx)
    (dest : Place) : Prop :=
  isStd env e = true ∧ ∃ l k, dest = ⟨l, #[]⟩ ∧ kindOf tys bd l = some k ∧ RootKind d op k

theorem RootOk.d {env : Env} {tys : Tys} {bd : Body} {e : EffectId} {d : EffectDecl}
    {op : OpIdx} {dest : Place} (h : RootOk env tys bd e d op dest) :
    RootD env tys bd e d op dest :=
  ⟨h.1, h.2.2⟩

/-- The search for a handler does not read the top code frame. -/
theorem findH_code {ws : List SFrame} {g g' : Frame} {e : EffectId} {op : OpIdx} :
    ∀ H, findH (.code g :: ws) e op H = findH (.code g' :: ws) e op H
  | [] => rfl
  | (e', h) :: hs => by
    have ih := findH_code (ws := ws) (g := g) (g' := g') (e := e) (op := op) hs
    unfold findH
    simp only [List.findIdx?_cons, isMark, Bool.false_eq_true, ↓reduceIte, ih]
    cases ws.findIdx? (isMark h) with
    | none => rfl
    | some i => simp only [Option.map_some, List.getElem?_cons_succ]

/-- The top frame is at a `perform` that the root handler takes (M9): no handler on the
stack takes the operation (`findH`), and the root handler gives a value of the kind of the
result (`RootD`). -/
def RootAt (env : Env) (tys : Tys) (ann : BodyId → CellAnn × CellAnn) (s : State) : Prop :=
  ∃ f ws bd blk cap op args dest n u i0 e d, s.frames = .code f :: ws ∧
    env.prog.bodies[f.body]? = some bd ∧ bd.blocks[f.block]? = some blk ∧
    f.stmt = blk.stmts.size ∧ blk.term.kind = .Perform cap op args dest n u ∧
    (ann f.body).2[f.block]? = some (some i0) ∧
    CapAt tys bd (i0.run (stmtsInit blk blk.stmts.size)) cap e ∧
    env.tys.effects[e]? = some d ∧ RootD env tys bd e d op dest ∧
    ∀ g, findH (.code g :: ws) e op f.henv = none

/-- The run of a `perform` that the root handler takes, from the end of a block of the
top frame (M9, U5g): the root handler faults, or the frame goes on at the next block of
the `perform`. The flow does not change when that block comes after the block. -/
theorem root_frame (env : Env) (tys : Tys) (B : BodyId → Prop)
    (ann : BodyId → CellAnn × CellAnn) (hP : ProgFrag env tys B ann) (s : State) (f : Frame)
    (ws : List SFrame) (bd : Body) (hfr : s.frames = .code f :: ws) (hB : B f.body)
    (hb : env.prog.bodies[f.body]? = some bd) (hat : At env tys bd (ann f.body).1 (ann f.body).2 s f)
    (hch : f.chain = false) (hvw : ViewVals tys bd s f) (blk : Block) (cap : CapOperand) (op : OpIdx)
    (args : Array Operand)
    (dest : Place) (n : BlockId) (u : Option BlockId) (i0' : Cells) (e : EffectId) (d : EffectDecl)
    (hblk : bd.blocks[f.block]? = some blk) (hst : f.stmt = blk.stmts.size)
    (hkd : blk.term.kind = .Perform cap op args dest n u)
    (hi0' : (ann f.body).2[f.block]? = some (some i0'))
    (hcapR : CapAt tys bd (i0'.run (stmtsInit blk blk.stmts.size)) cap e)
    (hdR : env.tys.effects[e]? = some d) (hRo : RootD env tys bd e d op dest)
    (hfh : ∀ g, findH (.code g :: ws) e op f.henv = none)
    (t : Weft.Sem.Task) (ht : s.tasks[s.cur]? = some t) :
    Safe (step env) s fun _ s' =>
      ((∃ g, At env tys bd (ann f.body).1 (ann f.body).2 s' g ∧ NewCells f g s ∧
        g.body = f.body ∧ g.chain = f.chain ∧ Moved bd f g ∧ g.block = n) ∧
      FootP f (fun b => ∃ a : Addr, IsCellS s a ∧ b ∈ bufsAt s.heap a) s s') ∧
      (f.block < n → s'.flow = s.flow) := by
  have hfrag := (frag_unique hP f.body bd hB hb).1
  have htys := hat.tyEq
  obtain ⟨hb2, hr, ⟨blk', c0, i0, hblk', hc0, hi0, hcl, -, hinv⟩, -⟩ := id hat
  rw [hblk] at hblk'; cases hblk'
  rw [hi0] at hi0'
  have hii : i0 = i0' := by injection hi0' with h; injection h
  subst hii
  rw [hst] at hinv
  obtain ⟨e', ks, d', hcap, hks, hdE, -⟩ :=
    hP.perform f.body bd hB hb f.block blk c0 i0 hblk hc0 hi0 _ op args _ n u hkd
  have hee := capAt_unique hcapR hcap
  subst hee
  rw [hdR] at hdE; cases hdE
  obtain ⟨hstd, l, k, rfl, hkl, hrk⟩ := hRo
  -- The run of the terminator up to the arguments: the load of the capability, if any.
  obtain ⟨via, hrun, hinvC⟩ : ∃ via : Option Nat,
      StateT.run (ExceptT.run (execTerm env bd (.Perform cap op args ⟨l, #[]⟩ n u))) s =
        StateT.run (ExceptT.run (args.toList.mapM readOperand >>= fun vs =>
          performRest env e via op vs ⟨l, #[]⟩ n)) s ∧
      FrameInv tys bd s f (c0.run (stmtsOps bd blk blk.stmts.size))
        ((i0.run (stmtsInit blk blk.stmts.size)).run (capOps cap)) := by
    exact perform_cap_run env bd s f ws cap op args ⟨l, #[]⟩ n u e _ _ hfr hinv hvw hcap
  refine (safe_congr _ _ s _ (run_step_code env s f ws bd blk hfr hb hblk)).mpr ?_
  simp only [show ¬ f.stmt < blk.stmts.size by omega, ↓reduceDIte, hkd]
  refine (safe_congr _ _ s _ hrun).mpr ?_
  refine safe_bind _ _ s _ _ (opsKindM_step
    (O := fun b => ∃ a : Addr, IsCellS s a ∧ b ∈ bufsAt s.heap a) args.toList _ s ks hinvC hks) ?_
  rintro vs s1 ⟨-, hinv1, hft⟩
  refine safe_performRest env e via op vs ⟨l, #[]⟩ n s1 f hinv1.top _ ?_
  have hs1f : s1.frames = .code f :: ws := by
    obtain ⟨xs, hxs⟩ := hinv1.top
    have htl := hft.2.2.1
    rw [hxs, hfr] at htl
    simp only [List.tail_cons] at htl
    rw [hxs, htl]
  have hW : (withTop s1 { f with pending := some ⟨⟨l, #[]⟩, some n⟩ }).frames =
      .code { f with pending := some ⟨⟨l, #[]⟩, some n⟩ } :: ws := by
    unfold withTop; rw [hs1f]
  have hfh := hfh { f with pending := some ⟨⟨l, #[]⟩, some n⟩ }
  have hcm1 : Calm s s1 := hft.2.2.2.1
  have hsv := hcm1.1
  simp only [schedView, Prod.mk.injEq] at hsv
  unfold perform findHandler Safe
  simp only [run_bind, run_get, run_pure, hW, hfh]
  refine safe_rootOp_root env e op vs _ d t hdR hstd
    (by unfold withTop; rw [hs1f]; show s1.tasks[s1.cur]? = some t; rw [hsv.1, hsv.2.1]; exact ht)
    k hrk _ fun v hv => ?_
  refine safe_mono _ _ _ _ (perform_tail (O := fun b => ∃ a : Addr, IsCellS s a ∧ b ∈ bufsAt s.heap a)
    env tys bd _ _ s1 f ws hfrag hb hr htys blk c0 i0 hblk hc0 hi0 hcl cap op args l n u hkd
    hs1f hch hinv1 k hkl v hv) ?_
  rintro _ s' ⟨⟨g, hg, hgc, hgb, hgch, hgm, hgn⟩, hf4, hfl⟩
  exact ⟨⟨⟨g, hg, fun l' a h => Or.inl ⟨l', by rw [← hgc]; exact h, fun hm => hgm.2.2.2.2 ▸ hm⟩,
    hgb, hgch, hgm, hgn⟩,
    footP_trans hft hf4⟩, fun hlt => (hfl hlt).trans hcm1.2.1⟩


/-- A step of a frame at a `perform` that the root handler takes (M9) has no UB: the
root handler faults, or it gives back a unit or a `Duration` and the frame goes on at
its next block. -/
theorem root_step (env : Env) (tys : Tys) (B : BodyId → Prop)
    (ann : BodyId → CellAnn × CellAnn) (hP : ProgFrag env tys B ann) (s : State)
    (h0 : StackInv0 env tys B ann s) (hnf : NoFresh s) (hR : RootAt env tys ann s)
    (t : Weft.Sem.Task) (ht : s.tasks[s.cur]? = some t) (hO : Others s) :
    Safe (step env) s fun _ s' => ((StackInv0 env tys B ann s' ∧ CalmP s s') ∧ OthersStep s s') ∧
      FlowPM env tys s s' := by
  have hnc := hnf.frames
  obtain ⟨f, ws, bd, hfr, hB, hb, hat, hch, hc, hd, hvw, hpm, hid, hfo, htk⟩ := h0
  obtain ⟨f', ws', bd', blk, cap, op, args, dest, n, u, i0', e, d, hfr', hb', hblk, hst, hkd,
    hi0', hcapR, hdR, hRo, hfh⟩ := hR
  rw [hfr] at hfr'
  have e1 := List.cons.inj hfr'
  injection e1.1 with e3
  subst e3; have e2 := e1.2; subst e2
  rw [hb] at hb'; cases hb'
  refine stack_frame env tys B ann s f ws bd hfr hB hb hat hch hc hd hvw
    (entry_lite hP hB hb hblk (by omega) fun _ fn ty args' dest' caps n' u' d' cb hk' _ _ => by
      rw [hkd] at hk'; cases hk') hid hfo hO (frag_unique hP f.body bd hB hb).1.entry htk.1
    (.inl (notRegion_of_term htk hb hblk (by rw [hkd]; simp [RegionTerm])))
    (fun h => absurd (h blk hblk) (by omega)) ?_
  exact safe_mono _ _ _ _ (root_frame env tys B ann hP s f ws bd hfr hB hb hat hch hvw.vals blk cap op args
    dest n u i0' e d hblk hst hkd hi0' hcapR hdR hRo hfh t ht) fun _ _ h =>
    ⟨h.1.1.imp fun _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩, h.1.2⟩

/-- A frame that is not a handler mark does not change the search for a handler
(U5g). -/
theorem findH_cons_none {ws : List SFrame} {x : SFrame} {e : EffectId} {op : OpIdx}
    (hx : ∀ h, isMark h x = false) : ∀ H, findH ws e op H = none → findH (x :: ws) e op H = none
  | [] => fun _ => rfl
  | (e', h) :: hs => by
    intro hn
    have ih := findH_cons_none (ws := ws) (e := e) (op := op) hx hs
    unfold findH at hn ⊢
    by_cases he : (e' != e) = true
    · simp only [he, ↓reduceIte] at hn ⊢; exact ih hn
    · simp only [he, Bool.false_eq_true, ↓reduceIte] at hn ⊢
      rw [List.findIdx?_cons, hx h]
      cases hi : ws.findIdx? (isMark h) with
      | none =>
        simp only [hi] at hn
        simp only [Bool.false_eq_true, ↓reduceIte, Option.map_none]
        exact ih hn
      | some idx =>
        simp only [hi] at hn
        simp only [Bool.false_eq_true, ↓reduceIte, Option.map_some, List.getElem?_cons_succ]
        cases hw : ws[idx]? with
        | none => simp only [hw] at hn ⊢; exact ih hn
        | some w =>
          simp only [hw] at hn ⊢
          cases w with
          | handle _ cls outer =>
            simp only at hn ⊢
            cases hc : cls.find? (·.op == op) with
            | none => simp only [hc] at hn ⊢; exact ih hn
            | some cl => simp only [hc] at hn; cases hn
          | _ => simp only at hn ⊢; exact ih hn

/-- A `perform` that the root handler takes, at the end of a block of a clause frame whose
continuation is fresh (U5g): the clause frame goes on at its next block, which comes after
the block (`RootFwd`), so the quantum does not end, and `FreshInv` stays. -/
theorem stack_fresh_fwd (env : Env) (tys : Tys) (B : BodyId → Prop)
    (ann : BodyId → CellAnn × CellAnn) (hP : ProgFrag env tys B ann) (s : State)
    (hs : FreshInv env tys B ann s) (hO : Others s)
    (hk0 : ¬ ∀ f ws, s.frames = .code f :: ws → ∀ bd blk, env.prog.bodies[f.body]? = some bd →
      bd.blocks[f.block]? = some blk → f.stmt < blk.stmts.size)
    (hrt : ∃ f ws bd blk, s.frames = .code f :: ws ∧ env.prog.bodies[f.body]? = some bd ∧
        bd.blocks[f.block]? = some blk ∧ (RootT env bd blk.term.kind ∨ IsJump blk.term.kind))
    (t : Weft.Sem.Task) (ht : s.tasks[s.cur]? = some t) :
    Safe (step env) s fun _ s' => (FreshInv env tys B ann s' ∧ Calm s s') ∧ OthersStep s s' := by
  obtain ⟨f, ws, bd, k, r, f0, Q, i, c, o, g, fs, vk, N, ids, n0, hfr, hws, hB, hb, hat, hch, hvw,
    hpm, hid, hfo, hd, hra, hwg, hhe, hcg, hk, hrst, hrm, hrf, hcf, hoth, hpk, hcq, hcl0, hQu, hkc,
    hmr, hW, hnk, hki, hnb, hkow, hoids⟩ := hs
  obtain ⟨f1, ws1, bd1, blk, hfr1, hb1, hblk, hrT⟩ := hrt
  rw [hfr] at hfr1
  have e1 := List.cons.inj hfr1
  injection e1.1 with e3
  subst e3; have e2 := e1.2; subst e2
  rw [hb] at hb1; cases hb1
  obtain ⟨-, -, ⟨blk', c0, i0, hblk', hc0, hi0, hcl, hle, hinv⟩, -⟩ := id hat
  rw [hblk] at hblk'; cases hblk'
  have hst : f.stmt = blk.stmts.size := Nat.le_antisymm hle (Nat.not_lt.mp fun hlt =>
    hk0 fun f' ws' hf' bd' blk' hb' hblk' => by
      rw [hfr] at hf'
      have e4 := List.cons.inj hf'
      injection e4.1 with e5
      subst e5
      rw [hb] at hb'; cases hb'
      rw [hblk] at hblk'; cases hblk'
      exact hlt)
  have hfrag := (frag_unique hP f.body bd hB hb).1
  -- The step goes to a next block after the block, and the frame there is before its
  -- `resume` or the clause is a clause of `RetAbort`.
  obtain ⟨hstep, hpre⟩ : Safe (step env) s (fun _ s' =>
      ((∃ g', At env tys bd (ann f.body).1 (ann f.body).2 s' g' ∧ NewCells f g' s ∧
        g'.body = f.body ∧ g'.chain = f.chain ∧ Moved bd f g' ∧
        ((∃ P, P g'.block ∧ PreRes env tys bd (ann f.body).2 vk P) ∨ RetAbort env tys B (ann f.body).2 bd) ∧
        f.block < g'.block) ∧
        FootP f (fun b => ∃ a : Addr, IsCellS s a ∧ b ∈ bufsAt s.heap a) s s') ∧ s'.flow = s.flow) ∧
      (f.block ≠ bd.entry ∨ ∀ (j : Nat) (e : VTy), envFieldB tys bd j ≠ some (.vec e)) := by
    rcases hrT with hrT | hj
    rotate_left
    · -- A `Goto` or a `Switch` (U5g.7): the clause is before its `resume`.
      have hjn : ∀ m ∈ blk.term.kind.normalSuccs, f.block < m ∧
          ((∃ P, P m ∧ PreRes env tys bd (ann f.body).2 vk P) ∨ RetAbort env tys B (ann f.body).2 bd) := by
        rcases hra with ⟨P, hPb, hPre⟩ | hab
        · rcases hPre.1 f.block blk hPb hblk with ⟨blk2, _, _, _, _, _, _, hblk2, -, hterm, -⟩ |
            ⟨-, ⟨n, hk', hlt, hPn⟩ | ⟨on, arms, o', hk', hlt, hPo, hPa⟩ |
              ⟨⟨⟨_, _, _, _, _, _, _, _, hk', -⟩, -⟩, -⟩ | ⟨_, _, _, _, _, _, _, _, hk', -⟩ |
              ⟨_, _, _, _, _, _, hk', -⟩ | ⟨_, _, _, _, _, _, _, _, _, hk', -⟩⟩
          · rw [hblk] at hblk2; cases hblk2
            rcases hj with ⟨_, h⟩ | ⟨_, _, _, h⟩ <;> rw [h] at hterm <;> cases hterm
          · intro m hm
            rw [hk'] at hm
            simp only [TermKind.normalSuccs, List.mem_singleton] at hm
            subst hm
            exact ⟨hlt, .inl ⟨P, hPn, hPre⟩⟩
          · intro m hm
            rw [hk'] at hm
            simp only [TermKind.normalSuccs, List.mem_append, List.mem_map, List.mem_singleton] at hm
            rcases hm with ⟨q, hq, rfl⟩ | rfl
            · exact ⟨(hPa q hq).1, .inl ⟨P, (hPa q hq).2, hPre⟩⟩
            · exact ⟨hlt, .inl ⟨P, hPo, hPre⟩⟩
          · rcases hj with ⟨_, h⟩ | ⟨_, _, _, h⟩ <;> rw [h] at hk' <;> cases hk'
          · rcases hj with ⟨_, h⟩ | ⟨_, _, _, h⟩ <;> rw [h] at hk' <;> cases hk'
          · rcases hj with ⟨_, h⟩ | ⟨_, _, _, h⟩ <;> rw [h] at hk' <;> cases hk'
          · rcases hj with ⟨_, h⟩ | ⟨_, _, _, h⟩ <;> rw [h] at hk' <;> cases hk'
        · exfalso
          rcases hab.1.not_call hblk hcl (fun _ _ _ _ _ _ e => by
              rcases hj with ⟨_, h'⟩ | ⟨_, _, _, h'⟩ <;> rw [h'] at e <;> cases e) with
            h | ⟨⟨_, _, _, _, _, _, _, _, h, -⟩, -⟩ <;>
            rcases hj with ⟨_, h'⟩ | ⟨_, _, _, h'⟩ <;> rw [h'] at h <;> cases h
      refine ⟨safe_mono _ s _ _ (jump_at (O := (fun b => ∃ a : Addr, IsCellS s a ∧ b ∈ bufsAt s.heap a)) env tys bd _ _ s f hfrag
        hat blk hblk hst hj fun m hm => (hjn m hm).1) fun _ s' h => ?_, ?_⟩
      · obtain ⟨⟨⟨g', h1, h2, h3, h4, h5, h6⟩, hf⟩, hfl⟩ := h
        exact ⟨⟨⟨g', h1, h2, h3, h4, h5, (hjn _ h6).2, (hjn _ h6).1⟩, hf⟩, hfl⟩
      · exact entry_lite hP hB hb hblk hle fun _ fn ty args' dest' caps n' u' d' cb hk' _ _ => by
          rcases hj with ⟨_, h⟩ | ⟨_, _, _, h⟩ <;> simp [h] at hk'
    obtain ⟨cap, op, args, dest, n, u, e, d, hkd, hce, hdR, hstd, hnF, hnoh⟩ := hrT
    have hce0 := hce
    obtain ⟨e', ks, d', hcap, -, hdE, hcase⟩ :=
      hP.perform f.body bd hB hb f.block blk c0 i0 hblk hc0 hi0 cap op args dest n u hkd
    have htys := hat.tyEq
    rw [htys, capE_of_capAt hcap] at hce
    cases hce
    rw [hdR] at hdE; cases hdE
    have hRo : RootOk env tys bd e d op dest := by
      rcases hcase with ⟨l, vk, -, rfl, hkl, -, ⟨-, hs' | hFR | hSR⟩ | ⟨-, hs', -⟩, -⟩ | hFO | hRo
      · rw [hstd] at hs'; cases hs'
      · exact absurd hFR.2.1 hnF
      · exact ⟨hstd, hnoh, l, vk, rfl, hkl, hSR.2⟩
      · rw [hstd] at hs'; cases hs'
      · exact absurd hFO.2.1 hnF
      · exact hRo
    -- The clause frame is before its `resume` (`PreRes`, U5g.7) or it is a clause of
    -- `RetAbort`. The next block comes after the block, and the frame there has the same
    -- case.
    have hfw : f.block < n ∧ ((∃ P, P n ∧ PreRes env tys bd (ann f.body).2 vk P) ∨
        RetAbort env tys B (ann f.body).2 bd) := by
      rcases hra with ⟨P, hPb, hPre⟩ | hab
      · rcases hPre.1 f.block blk hPb hblk with ⟨blk2, _, _, _, _, _, _, hblk2, -, hterm, -⟩ |
          ⟨-, ⟨_, hk', -⟩ | ⟨_, _, _, hk', -⟩ | ⟨hRF, hPn⟩ | ⟨_, _, _, _, _, _, _, _, hk', -⟩ |
            ⟨_, _, _, _, _, _, hk', -, -, hnop, -⟩ | ⟨_, _, _, _, _, _, _, _, _, hk', -⟩⟩
        · rw [hblk] at hblk2; cases hblk2; rw [hkd] at hterm; cases hterm
        · rw [hkd] at hk'; cases hk'
        · rw [hkd] at hk'; cases hk'
        · exact ⟨hRF.2 cap op args dest n u hkd, .inl ⟨P, hPn cap op args dest n u hkd, hPre⟩⟩
        · rw [hkd] at hk'; cases hk'
        · rw [hkd] at hk'; cases hk'
          rw [(hnop _ hce0).1] at hstd; cases hstd
        · rw [hkd] at hk'; cases hk'
      · refine ⟨?_, .inr hab⟩
        rcases hab.1.not_call hblk hcl (fun _ _ _ _ _ _ e => by rw [hkd] at e; cases e) with h | h
        · rw [hkd] at h; cases h
        · exact h.2 cap op args dest n u hkd
    obtain ⟨hfw, hnext⟩ := hfw
    have hpre := entry_lite hP hB hb hblk hle fun _ fn ty args' dest' caps n' u' d' cb hk' _ _ => by
      rw [hkd] at hk'; cases hk'
    have hstep := root_frame env tys B ann hP s f ws bd hfr hB hb hat hch hvw.vals blk cap op args dest n u
      i0 e d hblk hst hkd hi0 hcap hdR hRo.d
      (fun g' => by
        rw [hws, hhe]
        exact findH_cons_none (fun _ => rfl) _ (findH_cons_none (fun _ => rfl) _
          (findH_noHandler hcg e op g hRo.2.1)))
      t ht
    refine ⟨safe_mono _ s _ _ hstep fun _ s' h => ?_, hpre⟩
    obtain ⟨⟨⟨g', h1, h2, h3, h4, h5, h6⟩, hf⟩, hfl⟩ := h
    exact ⟨⟨⟨g', h1, h2, h3, h4, h5, by rw [h6]; exact hnext, by rw [h6]; exact hfw⟩, hf⟩, hfl hfw⟩
  -- With a nested record, the block ends with a `Goto` in the pre region (`NestTerm`), and
  -- the frame keeps its continuation cell.
  have hKN : Safe (step env) s fun _ s' => ∀ g' xs, s'.frames = .code g' :: xs → N ≠ [] →
      KontCell bd s' g' k ∧ (g'.block = f.block ∨ g'.block ∈ preRegion bd) := by
    by_cases hN : N ≠ []
    · obtain ⟨hkc0, hnb0, hpr0, -⟩ := hnb hN
      have hnt := (hnb0.2.2.2 f.block blk hpr0 hblk).2 (fun ko arg dest n u e => by
        rcases hrT with ⟨_, _, _, _, _, _, _, _, h, -⟩ | ⟨_, h⟩ | ⟨_, _, _, h⟩ <;> rw [h] at e <;>
          cases e)
      generalize hkd : blk.term.kind = tk at hnt hrT
      cases tk with
      | Goto b =>
        refine safe_mono _ s _ _ (region_goto_kont env s f ws blk b k hfr hb hblk hst hkd
          hat.noRegion hkc0) fun _ s' h g' xs hg _ => ?_
        obtain ⟨-, hgn, hkc'⟩ := h g' xs hg
        refine ⟨hkc', hgn.imp id fun hm => ?_⟩
        rw [hkd] at hm
        simp [TermKind.succs, TermKind.normalSuccs, TermKind.unwindSucc] at hm
        rw [hm]
        exact hnt.1 b (by simp [TermKind.normalSuccs])
      | Perform cap op args dest n u =>
        exfalso
        obtain ⟨-, e, he, hns, -⟩ := hnt
        rcases hrT with ⟨cap', op', args', dest', n', u', e', d', h, hce, -, hst', -⟩ | ⟨_, h⟩ |
            ⟨_, _, _, h⟩ <;> cases h
        rw [he] at hce; cases hce
        rw [hns] at hst'; cases hst'
      | _ =>
        exfalso
        rcases hrT with ⟨_, _, _, _, _, _, _, _, h, -⟩ | ⟨_, h⟩ | ⟨_, _, _, h⟩ <;>
          (cases h <;> exact hnt.2.elim)
    · exact safe_mono _ s _ _ hstep fun _ _ _ _ _ _ h => absurd h hN
  refine safe_mono _ s _ _ (safe_and _ _ _ _ hstep hKN) ?_
  rintro _ s' ⟨⟨⟨⟨g', hat', hnew, hgb, hgc, hgv, hnext, hgblt⟩, hftP⟩, hfl⟩, hkN⟩
  have hft : Foot f (fun b => ∃ a : Addr, IsCellS s a ∧ b ∈ bufsAt s.heap a) s s' :=
    ⟨hftP.1, hftP.2.1, hftP.2.2.1, ⟨hftP.2.2.2.1.1, hfl, hftP.2.2.2.1.2.2⟩, hftP.2.2.2.2⟩
  -- The frames below the clause frame and the parked frames.
  have hLlt : ∀ w ∈ SFrame.code f0 :: (Q ++ .handle i c o :: .code g :: fs), ∀ (l : LocalId)
      (a : Addr), w.cellOf l = some a → a < s.heap.size := by
    intro w hw l a ha
    rcases List.mem_cons.mp hw with rfl | hw
    · obtain ⟨-, -, _, _, _, -, hinv0⟩ := parkedT_inv hpk
      exact addr_lt hinv0 ((cellOf_code _ l a).mp ha)
    · exact hcq.lt w hw l a ha
  have hNlt := NestW.lt n0 hW
  have hWL : ∀ w ∈ ws ++ contFrames s,
      w = .clause k ∨ w ∈ N ∨ w ∈ SFrame.code f0 :: (Q ++ .handle i c o :: .code g :: fs) := by
    intro w hw
    rw [hws, hcf, hrf] at hw
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw ⊢
    rcases hw with (h | h | h) | h | (h | h | h)
    · exact .inl h
    · exact .inr (.inr (.inr (.inr (.inr (.inl h)))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr h)))))
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr (.inl h)))
    · exact .inr (.inr (.inr (.inr (.inl h))))
  have hLW : ∀ w ∈ SFrame.code f0 :: (Q ++ .handle i c o :: .code g :: fs), w ∈ ws ++ contFrames s :=
    fun w hw => by
      rcases List.mem_append.mp (fresh_mem (f0 := f0) (Q := Q) (i := i) (c := c) (o := o) hws hrf
        w hw) with h | h
      · exact List.mem_append_left _ h
      · rw [hcf]; exact List.mem_append_right _ (List.mem_append_right _ h)
  have hWlt : ∀ w ∈ ws ++ contFrames s, ∀ (l : LocalId) (a : Addr), w.cellOf l = some a →
      a < s.heap.size := by
    intro w hw l a ha
    rcases hWL w hw with rfl | hw' | hw'
    · simp [SFrame.cellOf] at ha
    · exact hNlt w hw' l a ha
    · exact hLlt w hw' l a ha
  have hcell : ∀ w ∈ ws ++ contFrames s, ∀ (l : LocalId) (a : Addr), w.cellOf l = some a →
      IsCell s a := by
    intro w hw l a ha
    rcases List.mem_append.mp hw with hw | hw
    · exact .inl ⟨w, by rw [hfr]; exact List.mem_cons_of_mem _ hw, l, ha⟩
    · exact .inr ⟨w, park_of_cont hw, l, ha⟩
  have hdis : ∀ w ∈ ws ++ contFrames s, Disj (.code f) w := fun w hw =>
    (List.pairwise_cons.mp hd).1 w ((fresh_rest_mem hws w).mp hw)
  have hlt0 : ∀ a, IsCell s a → a < s.heap.size := by
    rintro a (⟨w, hw, x, hx⟩ | ⟨w, hw, x, hx⟩)
    · rw [hfr] at hw
      rcases List.mem_cons.mp hw with rfl | hw'
      · exact addr_lt hinv ((cellOf_code f x a).mp hx)
      · exact hWlt w (List.mem_append_left _ hw') x a hx
    · rcases List.mem_append.mp hw with hw | hw
      · exact hWlt w (List.mem_append_right _ hw) x a hx
      · exact (hO w hw x a hx).1
  have _hcm : Calm s s' := hft.2.2.2.1
  have hcs : ContsSame s s' := _hcm.conts
  have hcfe : contFrames s' = contFrames s := hcs.frames
  obtain ⟨-, -, ⟨blk1, c1, i1, hblk1, hc1, hi1, hcl1, hle1, hinv1⟩, -⟩ := id hat'
  obtain ⟨xs, hxs⟩ := hinv1.top
  have htl := hft.2.2.1
  rw [hxs, hfr] at htl
  simp only [List.tail_cons] at htl
  subst htl
  have hks : s'.kept.size ≤ s'.heap.size := hinv1.ksz
  have hown' := hinv1.own
  have hnotO : ∀ a, IsCell s a → ¬ ∃ a' : Addr, IsCellS s a' ∧ a ∈ bufsAt s.heap a' := by
    rintro a hca ⟨a', ha', hm⟩
    exact (hinv.own.out a' a ha'.isCell hm).1 hca
  have hOS : OthersStep s s' :=
    ⟨othersKept_of_foot hfr hO hnotO hft (fun _ _ _ => ⟨rfl, rfl⟩) rfl hinv.own (notTaskBuf_of_own hinv.own hO) (fun _ _ _ => rfl),
      cellsFrom_top hfr hxs hnew hcfe, bgKeep_of_footP hinv.own hfr
        (fun b ⟨a, ha, hm⟩ => hinv.own.capB a b ha.isCell hm) hft.p, markFrom_top hfr hxs hcfe _hcm.expired⟩
  suffices h0 : FreshInv env tys B ann s' from ⟨⟨h0, _hcm⟩, hOS⟩
  -- A cell of a frame below or of a parked frame keeps its value or its shape.
  have hob : OthersHoldB s s' := othersHoldB_of_view hinv.own hOS.1 _hcm.1
  have hbelow : ∀ w ∈ xs ++ contFrames s, ∀ (l : LocalId) (a : Addr), w.cellOf l = some a →
      Keeps s s' a ∧ s'.kept.getD a false = s.kept.getD a false := by
    intro w hw l a ha
    refine (fun h => ⟨h.1, h.2.1⟩) (hft.2.1 a (hWlt w hw l a ha) ?_
      (hnotO a (hcell w hw l a ha)))
    intro l' hnl hl'
    exact hdis w hw l' l a (ownCell_code hnl hl') ha
  have hcap := foot_capture hinv.own hfr
    (fun b ⟨a, ha, hm⟩ => hinv.own.capB a b ha.isCell hm) hft
  have hlk : ∀ w ∈ xs ++ contFrames s, ∀ (l : LocalId) (a : Addr), w.cellOf l = some a →
      LinKeepAt s s' a := fun w hw l a ha =>
    linKeep_below hfr hft.2.2.2.2 rfl hw ha (hWlt w hw l a ha)
      (fun l' hnl hl' => hdis w hw l' l a (ownCell_code hnl hl') ha)
      (hnotO a (hcell w hw l a ha))
  have hsubW : ∀ w ∈ xs ++ contFrames s, w ∈ s'.frames ∨ w ∈ contFrames s' := by
    intro w hw
    rcases List.mem_append.mp hw with hw | hw
    · exact .inl (by rw [hxs]; exact List.mem_cons_of_mem _ hw)
    · exact .inr (by rw [hcfe]; exact hw)
  obtain ⟨hwg', hcg', ⟨r', hk', hrst', hrm', hrf'⟩, hoth', hpk', hcq'⟩ :=
    fresh_below (hob := hob) hwg hcg hk hrst hoth hpk hcq (fun w hw => hbelow w (hLW w hw)) hcap hks hown'
      (fun w hw => hsubW w (hLW w hw)) (fun w hw => hlk w (hLW w hw)) hcs _hcm.nextId _hcm.scopesLe
      (.inl _hcm.rootOf)
  have hNs : ∀ w ∈ N ++ r.frames ++ SFrame.code g :: fs, w ∈ xs ++ contFrames s := by
    intro w hw
    rcases List.mem_append.mp hw with hw | hw
    · rw [hcf]; exact List.mem_append_right _ hw
    · rw [hws]; exact List.mem_append_left _ (List.mem_cons_of_mem _ hw)
  have hW' := NestW.keep (hob := hob) n0 hW (fun w hw => hbelow w (hNs w hw)) hcap hks hown'
    (fun w hw => hsubW w (hNs w hw)) (fun w hw => hlk w (hNs w hw)) hcs.grow _hcm.nextId
    _hcm.scopesLe (.inl _hcm.rootOf) _hcm.simsLe
  refine ⟨g', xs, bd, k, r', f0, Q, i, c, o, g, fs, vk, N, ids, n0, hxs, hws, hgb ▸ hB, hgb ▸ hb,
    hgb ▸ hat', hgc ▸ hch,
    views_keep (hot := fun _ => hob) hvw hgv.1 hnew.raw (fun w hw y a hy => (hbelow w (List.mem_append_left _ hw) y a hy).1)
      hcap, ?_, fun p hp => Nat.lt_of_lt_of_le (hid p (hgv.2.2.1 ▸ hp)) _hcm.nextId,
    hgv.2.1.trans hfo, ?_, hnext.imp (fun ⟨P, hp, hpr⟩ => ⟨P, hp, by rw [hgb]; exact hpr⟩) (by rw [hgb]; exact id),
    hgb ▸ hwg', hgv.2.2.1.trans hhe, hcg', hk', hrst',
    (by rw [hrm', hrf']; first | exact hrm | (rw [hgb]; exact hrm) | (rw [← hgb]; exact hrm)), hrf'.trans hrf,
    hcfe.trans (hcf.trans (by rw [hrf'])), hoth', (by rw [hgb]; exact hpk'), hcq',
    hgb ▸ hcl0, hQu,
    fun hl => absurd (hl.1.trans hl.2.1) (Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) hgblt)),
    fun hm => .inl (fresh_ret hra hblk
      (fun ko arg dest n u e => by
        rcases hrT with ⟨_, _, _, _, _, _, _, _, h, -⟩ | ⟨_, h⟩ | ⟨_, _, _, h⟩ <;> rw [h] at e <;>
          cases e)
      (fun cal args dest caps n u e => by
        rcases hrT with ⟨_, _, _, _, _, _, _, _, h, -⟩ | ⟨_, h⟩ | ⟨_, _, _, h⟩ <;> rw [h] at e <;>
          cases e) hm), by rw [hrf']; exact hW', hnk, hki, fun hne => by
      obtain ⟨hkc', hgr⟩ := hkN g' xs hxs hne
      refine ⟨hkc', (hnb hne).2.1, ?_, (hnb hne).2.2.2⟩
      rcases hgr with e | h
      · exact absurd e (Nat.ne_of_gt hgblt)
      · exact h, hcs.owner hk hk' hkow, hoids.keep hcs⟩
  · -- `PreMove`: the frame goes to the next block, which is not the entry block.
    rcases hpre with h | h
    · rcases hgv.2.2.2.1 with ⟨h', -⟩ | ⟨blk2, hblk2, hs2, -⟩
      · exact .inl (by rw [h']; exact h)
      · exact .inl fun he => (frag_unique hP f.body bd hB hb).1.entry _ _ hblk2 (he ▸ hs2)
    · exact .inr (entryLoose_noVec h)
  · rw [hcfe]
    refine List.pairwise_cons.mpr ⟨?_, (List.pairwise_cons.mp hd).2⟩
    intro w hw l₁ l₂ a h₁ h₂
    have hw := (fresh_rest_mem hws w).mpr hw
    rcases hnew.own h₁ with ⟨l', hl'⟩ | hge
    · exact hdis w hw l' l₂ a hl' h₂
    · exact absurd (hWlt w hw l₂ a h₂) (Nat.not_lt.mpr hge)

/-- A `perform` (M9 step B.2) from a stack with no fresh continuation has no UB. It
faults, or the frames from the mark up become a fresh continuation and the frame of the
clause goes on top of a clause mark: the stack has the invariant `FreshInv`. -/
theorem stack_perform (env : Env) (tys : Tys) (B : BodyId → Prop)
    (ann : BodyId → CellAnn × CellAnn) (hP : ProgFrag env tys B ann) (s : State)
    (h0 : StackInv0 env tys B ann s) (hnf : NoFresh s) (hap : AtPerform env s)
    (hnr : ¬ RootAt env tys ann s) (t : Weft.Sem.Task) (ht : s.tasks[s.cur]? = some t)
    (hO : Others s) :
    Safe (step env) s fun _ s' =>
      ((FreshInv env tys B ann s' ∨ (UnwF env s' ∧ AllAbort env tys B)) ∧ Still s s') ∧ OthersStep s s' := by
  have hnc := hnf.frames
  obtain ⟨f, ws, bd, hfr, hB, hb, hat, hch, hc, hd, hvw, hpm, hid, hfo, htk⟩ := h0
  obtain ⟨f', ws', bd', blk, cap, op, args, dest, n, u, hfr', hb', hblk, hst, hkd⟩ := hap
  rw [hfr] at hfr'
  have e1 := List.cons.inj hfr'
  injection e1.1 with e3
  subst e3; have e2 := e1.2; subst e2
  rw [hb] at hb'; cases hb'
  have htys := hat.tyEq
  obtain ⟨-, -, ⟨blk', c0, i0, hblk', hc0, hi0, hcl, -, hinv⟩, -⟩ := id hat
  rw [hblk] at hblk'; cases hblk'
  rw [hst] at hinv
  obtain ⟨e, ks, d, hcap, hks, hdE, hbr⟩ :=
    hP.perform f.body bd hB hb f.block blk c0 i0 hblk hc0 hi0 _ op args _ n u hkd
  have hnot : d.name = "Fail" → ¬ OnAbT env bd blk.term.kind := fun hn => by
    rw [hkd]; exact not_onAbT_fail htys hcap hdE hn
  -- A `perform` that the root handler takes is not a step of this theorem.
  replace hbr := hbr.imp_right fun h => h.resolve_right fun hRo =>
    hnr ⟨f, ws, bd, blk, cap, op, args, dest, n, u, i0, e, d, hfr, hb, hblk, hst, hkd, hi0, hcap,
      hdE, hRo.d, fun g => findH_noHandler hc e op g hRo.2.1⟩
  -- The run of the terminator up to the arguments: the load of the capability, if any.
  obtain ⟨via, hrun, hinvC⟩ : ∃ via : Option Nat,
      StateT.run (ExceptT.run (execTerm env bd (.Perform cap op args dest n u))) s =
        StateT.run (ExceptT.run (args.toList.mapM readOperand >>= fun vs =>
          performRest env e via op vs dest n)) s ∧
      FrameInv tys bd s f (c0.run (stmtsOps bd blk blk.stmts.size))
        ((i0.run (stmtsInit blk blk.stmts.size)).run (capOps cap)) := by
    exact perform_cap_run env bd s f ws cap op args dest n u e _ _ hfr hinv hvw.vals hcap
  have hlt0 : ∀ a, IsCell s a → a < s.heap.size := by
    rintro a (⟨w, hw, y, hy⟩ | ⟨w, hw, y, hy⟩)
    · rw [hfr] at hw
      rcases List.mem_cons.mp hw with rfl | hw'
      · exact addr_lt hinv ((cellOf_code f y a).mp hy)
      · exact chain_lt _ f.body hc w hw' y a hy
    · exact lt_park hnc hO hw hy
  refine (safe_congr _ _ s _ (run_step_code env s f ws bd blk hfr hb hblk)).mpr ?_
  simp only [show ¬ f.stmt < blk.stmts.size by omega, ↓reduceDIte, hkd]
  refine (safe_congr _ _ s _ hrun).mpr ?_
  refine safe_bind _ _ s _ _ (opsKindM_step
    (O := fun b => ∃ a : Addr, IsCellS s a ∧ b ∈ bufsAt s.heap a) args.toList _ s ks hinvC hks) ?_
  rintro vs s1 ⟨hvs, hinv1, hft⟩
  refine safe_performRest env e via op vs dest n s1 f hinv1.top _ ?_
  have hs1f : s1.frames = .code f :: ws := by
    obtain ⟨xs, hxs⟩ := hinv1.top
    have htl := hft.2.2.1
    rw [hxs, hfr] at htl
    simp only [List.tail_cons] at htl
    rw [hxs, htl]
  generalize hf1 : ({ f with pending := some ⟨dest, some n⟩ } : Frame) = f1
  have hf1l : f1.lent = f.lent := by rw [← hf1]
  have hw2 : withTop s1 f1 = { s1 with frames := .code f1 :: ws } := by
    unfold withTop; rw [hs1f]
  rw [hw2]
  generalize hs2 : ({ s1 with frames := .code f1 :: ws } : State) = s2
  have hf1h : f1.henv = f.henv := by rw [← hf1]
  have hs2f : s2.frames = .code f1 :: ws := by rw [← hs2]
  cases hfh : findH s2.frames e op f.henv with
  | none =>
    unfold perform findHandler Safe
    simp only [run_bind, run_get, run_pure, hfh]
    have hcase : isStd env e = false ∨ FailRoot env tys B e d ks := by
      rcases hbr with ⟨l, vk, -, hdl, hkl, -, ⟨-, hstd | hFR | hSR⟩ | ⟨-, hstd, -⟩, -⟩ | hF
      · exact .inl hstd
      · exact .inr hFR
      · -- No handler on the stack takes the operation: the root handler takes it, a step of
        -- `root_step`.
        subst hdl
        exact (hnr ⟨f, ws, bd, blk, cap, op, args, ⟨l, #[]⟩, n, u, i0, e, d, hfr, hb, hblk, hst,
          hkd, hi0, hcap, hdE, ⟨hSR.1, l, vk, rfl, hkl, hSR.2⟩, fun g => by
            rw [← hfh, hs2f]; exact findH_code _⟩).elim
      · exact .inl hstd
      · exact .inr ⟨hF.1, hF.2.1, hF.2.2.2.1, hF.2.2.2.2⟩
    rcases hcase with hstd | ⟨hstd, hn, hadt, hab⟩
    · exact safe_rootOp env e op vs s2 _ d hdE hstd
    -- A `perform` of `Fail` that no handler on the stack takes: the task aborts, and its
    -- frames are the frames of an unwinding.
    have hcm1 : Calm s s1 := hft.2.2.2.1
    have hsv := hcm1.1
    simp only [schedView, Prod.mk.injEq] at hsv
    subst hs2 hf1
    refine safe_rootOp_fail env e op vs ks _ d t hdE hstd hn
      (by show s1.tasks[s1.cur]? = some t; rw [hsv.1, hsv.2.1]; exact ht) hvs
      (by rw [htys]; exact hadt) _ fun msg => ?_
    obtain ⟨⟨hU, hst⟩, hos⟩ := abort_ok hP hab hfr hs1f hB hb hat.noRegion hfo hc hd hnf hO hinv
      hinv1 hft (some ⟨dest, some n⟩) (.failed msg)
      (chain_noU_of_term hc hb hblk (hnot hn))
    exact ⟨⟨.inr ⟨hU, hab⟩, hst⟩, hos⟩
  | some t =>
    refine safe_mono _ _ (fun _ s' => (FreshInv env tys B ann s' ∧ Still s s') ∧ OthersStep s s')
      _ ?_ fun _ _ h => ⟨⟨.inl h.1.1, h.1.2⟩, h.2⟩
    rcases hbr with ⟨l, vk, od, rfl, hkl, hod, hmm, hcls⟩ | hF
    rotate_left
    · obtain ⟨idx, cl, outer⟩ := t
      obtain ⟨id', c, hmem, hfi, hget, hfind⟩ := findH_some _ e op f.henv idx cl outer hfh
      rw [hs2f] at hfi hget
      simp only [List.findIdx?_cons, isMark, Bool.false_eq_true, ↓reduceIte] at hfi
      obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.mp hfi
      obtain ⟨Q, c', o', g, fs, hid', hd', hws, hQ, -, hh, hsite, hcp, heff, -⟩ :=
        chain_find ws.length ws (Nat.le_refl _) f.body f.henv hc e id' j hmem hj
      exact absurd heff (hF.2.2.1 hid' hd' hh)
    obtain ⟨idx, cl, outer⟩ := t
    obtain ⟨id', c, hmem, hfi, hget, hfind⟩ := findH_some _ e op f.henv idx cl outer hfh
    rw [hs2f] at hfi hget
    simp only [List.findIdx?_cons, isMark, Bool.false_eq_true, ↓reduceIte] at hfi
    obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.mp hfi
    obtain ⟨Q, c', o', g, fs, hid', hd', hws, hQ, hQu, hh, hsite, hcp, heff, hog, hidl, hlto, hWc, hcg⟩ :=
      chain_find ws.length ws (Nat.le_refl _) f.body f.henv hc e id' j hmem hj
    subst hws hQ
    have hget' := hget
    simp only [List.getElem?_cons_succ, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
      List.getElem?_cons_zero, Option.some.injEq, SFrame.handle.injEq, true_and] at hget'
    obtain ⟨rfl, rfl⟩ := hget'.imp Eq.symm id
    obtain ⟨g0, hcg0, hld0, wg, hwg, hwgc⟩ := hcp
    have hcm : cl ∈ c := List.mem_of_find?_eq_some hfind
    have hcm' := mem_siteClauses (hcg0 ▸ hcm)
    have hop : cl.op = op := by simpa using List.find?_some hfind
    obtain ⟨cbb, kl, hBc, hok, hpk, hra⟩ :=
      hcls hid' hd' hh heff (cl.op, cl.body) hcm'.1 hop
    obtain ⟨hlen, hflat, hargv⟩ := valOks_flat (parsOf cbb) ks vs hpk hvs
    have hbinds : cl.binds = siteBinds cbb g0 := by
      rw [hcm'.2]; simp only [bodyBinds, hok.body]
    have hld := hld0 _ hcm'.1 cbb hok.body
    have hm : ((env.tys.effects[e]?.bind (·.ops[op]?)).map (·.multi)).getD false = od.multi := by
      simp [hdE, hod]
    have hdr : s2.frames.drop (Q.length + 1 + 1) = .code g :: fs := by
      rw [hs2f]; simp
    unfold Safe
    rw [run_perform env tys e op vs f.henv s2 _ cl _ g fs cbb kl g0 hfh hm hbinds hok hlen hdr]
    dsimp only
    -- Facts on the states `s1` and `s2`.
    have hd0 := hfr ▸ hd
    have hdf : ∀ w ∈ (Q ++ SFrame.handle id' c o' :: SFrame.code g :: fs),
        Disj (.code f) w := (List.pairwise_cons.mp hd0).1
    have hlt := chain_lt _ f.body hc
    have hs1 : s.heap.size ≤ s1.heap.size := hft.1
    have _hcm1 : Calm s s1 := hft.2.2.2.1
    have hnc1 : contFrames s1 = [] := by rw [_hcm1.conts.frames, hnc]
    have hf1c : f1.cells = f.cells := by rw [← hf1]
    have hlt1 : ∀ a, IsCell s1 a → a < s1.heap.size := by
      rintro a (⟨w, hw, y, hy⟩ | ⟨w, hw, y, hy⟩)
      · rw [hs1f] at hw
        rcases List.mem_cons.mp hw with rfl | hw'
        · exact addr_lt hinv1 ((cellOf_code f y a).mp hy)
        · exact Nat.lt_of_lt_of_le (hlt w hw' y a hy) hs1
      · rcases List.mem_append.mp hw with hw | hw
        · rw [hnc1] at hw; cases hw
        · rw [_hcm1.conts.2.2.1] at hw; exact Nat.lt_of_lt_of_le (hO w hw y a hy).1 hs1
    have h21 : ∀ a, IsCell s2 a → IsCell s1 a := fun a h =>
      isCell_same_top (s := s1) (s' := s2) (f := f) (g := f1) ⟨_, hs1f⟩ ⟨_, hs2f⟩ hf1c
        (by rw [hs2f, hs1f]; rfl) h (contsSame_of_eq (by rw [← hs2]) (by rw [← hs2]; rfl) (by rw [← hs2]))
    -- The frame `g` waits at the `handle`.
    have hWg := hWc cl.body ⟨cl.op, hcm'.1⟩
    obtain ⟨-, -, -, -, -, lg, ng, -, -, -, -, -, -, -, -, hgp, -, -, -, -⟩ := hWg.pos
    -- The entry of the clause frame.
    generalize hSd : performState s2 (Q.length + 1) od.multi = S
    have hSf : S.frames = .code g :: fs := by rw [← hSd, performState, hs2f]; simp
    have hSh : S.heap = s1.heap := by rw [← hSd, ← hs2]; rfl
    have hSk : S.kept = s1.kept := by rw [← hSd, ← hs2]; rfl
    have hSc : S.capture = s1.capture := by rw [← hSd, ← hs2]; rfl
    have hSl : S.lins = s1.lins := by rw [← hSd, ← hs2]; rfl
    have hSS : ∀ a, IsCell S a → IsCell s1 a := fun a h =>
      h21 a (by rw [← hSd] at h; exact isCell_performState h)
    have hkS : s2.conts.size < S.conts.size := by rw [← hSd]; simp [performState]
    -- The cells of the site keep their values, so the clause gets good lent cells.
    have hldS : LendOk tys cbb S g0 := hld.keep fun x a hx => by
      have hw : wg ∈ (Q ++ SFrame.handle id' c o' :: SFrame.code g :: fs) :=
        List.mem_append_right _ (List.mem_cons_of_mem _ hwg)
      have hal := hlt wg hw x a (hwgc x a hx)
      exact keeps_trans (hft.2.1 a hal (fun j hn hj => hdf wg hw j x a (ownCell_code hn hj)
          (hwgc x a hx))
        (fun ⟨a', ha', hm'⟩ => (hinv.own.out a' a ha'.isCell hm').1
          (.inl ⟨wg, by rw [hfr]; exact List.mem_cons_of_mem _ hw, x, hwgc x a hx⟩))).1
        (keeps_of_eq (by rw [hSh]))
    obtain ⟨E1, E2, E3, E4, E5, E6, E7⟩ := clause_entryL env tys S g fs _ _ cl.body cbb kl o' vs
      s2.conts.size g0 hSf hgp hok hlen (fun x hx => .inl (hargv x hx))
      (by rw [hSk, hSh]; exact hinv1.ksz)
      (own_cells hinv1.own hSh hSk hSc (fun a h => .inl (hSS a h)) (by apply linsUp_of_eq; rw [hSl])
        (Nat.le_of_lt (by rw [← hSd, ← hs2]; simp [performState])))
      (loose_flat S vs hflat) (fun a h => hSh ▸ hlt1 a (hSS a h)) hkS
      (by rw [← hSd]; exact kmine_performState _ _ _)
      (fun l' hl' => by
        have hm : kindOf tys cbb l' ∈ (parsOf cbb).map (kindOf tys cbb) := List.mem_map_of_mem hl'
        rw [hpk] at hm
        obtain ⟨kd, -, hkd⟩ := List.mem_map.mp hm
        exact ⟨kd, hkd.symm⟩)
      hldS ⟨wg, hwg, hwgc⟩
    generalize hk : s2.conts.size = k at E1 E2 E3 E4 E5 E6 E7 hkS ⊢
    generalize hR : clauseStateL S g fs cl.body cbb kl o' vs k g0 = R at E1 E2 E3 E4 E5 E6 E7 ⊢
    generalize hG : cFrameL cl.body cbb o' kl (argCells cbb vs S) g0 = G at E1 E4 E7
    have hRf : R.frames = .code G :: .clause k :: .code g :: fs := by rw [← hR, ← hG]; rfl
    have hGb : G.body = cl.body := by rw [← hG]; simp [cFrameL, cFrame]
    have hGh : G.henv = o' := by rw [← hG]; simp [cFrameL, cFrame]
    have hGv : G.views = [] := by
      rw [← hG]; simp [cFrameL, cFrame, envViews_plain hok.isEnv]
    have hRS : R.conts = S.conts ∧ R.nextId = S.nextId ∧ schedView R = schedView S ∧
        R.flow = S.flow := by
      obtain ⟨h, st, kk, cc, e⟩ := argCells_shape cbb vs S
      refine ⟨E6, ?_, ?_, ?_⟩ <;> rw [← hR] <;> simp only [clauseStateL, clauseState, allocState, e] <;> rfl
    have hSn : S.nextId = s1.nextId ∧ schedView S = schedView s1 ∧ S.flow = s1.flow := by
      rw [← hSd, ← hs2]; exact ⟨rfl, rfl, rfl⟩
    have hRc : R.conts = s1.conts.push
        { multi := od.multi, st := .fresh, frames := .code f1 :: (Q ++ [.handle id' c o']), owner := s1.cur } := by
      rw [hRS.1, ← hSd, ← hs2]
      simp [performState, List.take_append, List.take_of_length_le (Nat.le_succ Q.length)]
    have hRcur : R.cur = s1.cur := cur_of_view (hRS.2.2.1.trans hSn.2.1)
    have hkmR1 : KMineUp s1 R := (kmineA_push hRc (fun _ => rfl) fun h => absurd rfl h).up hRcur
    have hkmR : KMineUp s R := KMineUp.trans _hcm1.conts.kmine hkmR1 (Nat.le_of_eq _hcm1.conts.size.symm)
    have hkmAR : KMineAll s R :=
      KMineAll.trans _hcm1.conts.kmineA (kmineA_push hRc (fun _ => rfl) fun h => absurd rfl h) (Nat.le_of_eq _hcm1.conts.size.symm)
        _hcm1.conts.2.2.2
    have hRn : s.nextId ≤ R.nextId := by rw [hRS.2.1, hSn.1]; exact _hcm1.2.2.2
    have hscR1 : ScopesKeep s1 R :=
      (ScopesKeep.of_view hSn.2.1).trans (ScopesKeep.of_view hRS.2.2.1)
    have hscR : ScopesKeep s R := _hcm1.scopesLe.trans hscR1
    have hszR : s.sims.size ≤ R.sims.size := by
      rw [sims_of_view hRS.2.2.1, sims_of_view hSn.2.1]; exact _hcm1.simsLe
    have hrtR : RootOf R = RootOf s := by
      rw [rootOf_of_view hRS.2.2.1, rootOf_of_view hSn.2.1, _hcm1.rootOf]
    have hold : ∀ a, a < s1.heap.size → R.heap[a]? = s1.heap[a]? ∧
        R.kept.getD a false = s1.kept.getD a false ∧
        R.capture.getD a false = s1.capture.getD a false := by
      intro a ha
      have := E3 a (by rw [hSh]; exact ha)
      rw [hSh, hSk, hSc] at this
      exact this
    have hs1R : s1.heap.size ≤ R.heap.size := hSh ▸ E2
    have hO1 : ∀ a, IsCell s a → ¬ ∃ a' : Addr, IsCellS s a' ∧ a ∈ bufsAt s.heap a' :=
      fun a ha ⟨a', ha', hm⟩ => (hinv.own.out a' a ha'.isCell hm).1 ha
    have hO2 : ∀ b, (∃ a' : Addr, IsCellS s a' ∧ b ∈ bufsAt s.heap a') →
        s.capture.getD b false = false := fun b ⟨a', ha', hm⟩ => hinv.own.capB a' b ha'.isCell hm
    -- A cell of a frame below keeps its value or its shape from `s` to `R`.
    have hbelow : ∀ w ∈ (Q ++ SFrame.handle id' c o' :: SFrame.code g :: fs),
        ∀ (l' : LocalId) (a : Addr), w.cellOf l' = some a →
        Keeps s R a ∧ R.kept.getD a false = s.kept.getD a false := by
      intro w hw l' a ha
      have hal := hlt w hw l' a ha
      have hnf' : ∀ j : LocalId, j ∉ f.lent → f.cells[j]? ≠ some (some a) :=
        fun j hn hj => hdf w hw j l' a (ownCell_code hn hj) ha
      obtain ⟨hk1, hk2, -⟩ := hft.2.1 a hal hnf'
        (hO1 a (.inl ⟨w, by rw [hfr]; exact List.mem_cons_of_mem _ hw, l', ha⟩))
      obtain ⟨hk3, hk4, -⟩ := hold a (Nat.lt_of_lt_of_le hal hs1)
      exact ⟨keeps_trans hk1 (keeps_of_eq hk3), hk4.trans hk2⟩
    -- A capture cell keeps its value and its flag.
    have hcapk : ∀ a : Addr, s.capture.getD a false = true →
        Keeps s R a ∧ R.capture.getD a false = true := by
      intro a hca
      obtain ⟨hk1, hc1⟩ := foot_capture hinv.own hfr hO2 hft a hca
      obtain ⟨hk3, -, hk5⟩ := hold a (Nat.lt_of_lt_of_le (lt_of_capture hinv.own hca) hs1)
      exact ⟨keeps_trans hk1 (keeps_of_eq hk3), hk5.trans hc1⟩
    have hksR : R.kept.size ≤ R.heap.size := E1.ksz
    have hcfR : contFrames R = .code f1 :: (Q ++ [.handle id' c o']) := by
      have h1 := hnc1
      unfold contFrames at h1 ⊢
      rw [hRc, hRcur, Array.toList_push, List.flatMap_append, h1]
      simp [freshFrT, freshFr]
    have hRl : R.lins = s1.lins := E5.trans hSl
    have hk1 : k = s1.conts.size := by rw [← hk, ← hs2]
    have hsubW : ∀ w ∈ (Q ++ SFrame.handle id' c o' :: SFrame.code g :: fs),
        w ∈ R.frames ∨ w ∈ contFrames R := by
      intro w hw
      rw [hRf, hcfR]
      simp only [List.mem_append, List.mem_cons] at hw ⊢
      rcases hw with hw | hw | hw | hw
      · exact .inr (.inr (.inl hw))
      · exact .inr (.inr (.inr (.inl hw)))
      · exact .inl (.inr (.inr (.inl hw)))
      · exact .inl (.inr (.inr (.inr hw)))
    have hlkW : ∀ w ∈ (Q ++ SFrame.handle id' c o' :: SFrame.code g :: fs),
        ∀ (l' : LocalId) (a : Addr), w.cellOf l' = some a → LinKeepAt s R a :=
      fun w hw l' a ha => linKeep_below hfr hft.2.2.2.2 hRl (List.mem_append_left _ hw) ha
        (hlt w hw l' a ha) (fun j hn hj => hdf w hw j l' a (ownCell_code hn hj) ha)
        (hO1 a (.inl ⟨w, by rw [hfr]; exact List.mem_cons_of_mem _ hw, l', ha⟩))
    have hctR : s.conts.size ≤ R.conts.size := by
      rw [hRc, Array.size_push, _hcm1.conts.size]; exact Nat.le_succ _
    have hcdR : ∀ j h, ClauseDone s j h → ClauseDone R j h := by
      intro j h0 hj
      obtain ⟨r0, hr0, h1, h2⟩ := hj.keep _hcm1.conts
      have hlt' : j < s1.conts.size := lt_of_getElem? hr0
      refine ⟨r0, ?_, h1, h2⟩
      rw [hRc, Array.getElem?_push]; simp [Nat.ne_of_lt hlt', hr0]
    have hfc := (frag_unique hP cl.body cbb hBc hok.body).1
    have hf1b : f1.body = f.body := by rw [← hf1]
    have hfle : ∀ (l' : LocalId) (a : Addr), f.cells[l']? = some (some a) → a < s1.heap.size :=
      fun l' a ha => addr_lt hinv1 ha
    -- The frame parked at the `perform`.
    have hpk : FrameInv tys bd { R with frames := .code f1 ::
        (Q ++ SFrame.handle id' c o' :: SFrame.code g :: fs) } f1
        (c0.run (stmtsOps bd blk blk.stmts.size))
        ((i0.run (stmtsInit blk blk.stmts.size)).run (blk.term.kind.initOps bd.ret)) := by
      have hown' : OwnInv { R with frames := .code f ::
          (Q ++ SFrame.handle id' c o' :: SFrame.code g :: fs) } := by
        refine own_cells E1.own rfl rfl rfl (fun a ha => .inl ?_) (linsUp_of_eq rfl)
        rcases ha with ⟨w, hw, y, hy⟩ | ⟨w, hw, y, hy⟩
        · rcases List.mem_cons.mp hw with rfl | hw
          · exact .inr ⟨.code f1, park_of_cont (by rw [hcfR]; exact List.mem_cons_self), y, by
              rw [cellOf_code] at hy ⊢; rw [hf1c]; exact hy⟩
          · rcases hsubW w hw with h | h
            · exact .inl ⟨w, h, y, hy⟩
            · exact .inr ⟨w, park_of_cont h, y, hy⟩
        · exact .inr ⟨w, hw, y, hy⟩
      have h1 := inv_keep (s' := { R with frames := .code f ::
          (Q ++ SFrame.handle id' c o' :: SFrame.code g :: fs) }) (hkm := hkmR1)
        (hbs := fun _ a y ha hy => (hold y (hinv1.own.out a y ha hy).2.1).1) hinv1 ⟨_, rfl⟩
        (fun l' a ha => ⟨keeps_of_eq (hold a (hfle l' a ha)).1, (hold a (hfle l' a ha)).2.1⟩) hksR
        (by rw [hs1f])
        (fun w hw l' b hb => keeps_of_eq (hold b (Nat.lt_of_lt_of_le
          (hlt w (by rw [hs1f] at hw; exact hw) l' b hb) hs1)).1)
        hown'
        (fun a hc => ⟨keeps_of_eq (hold a (lt_of_capture hinv1.own hc)).1, by
          show R.capture.getD a false = true
          rw [(hold a (lt_of_capture hinv1.own hc)).2.2]; exact hc⟩)
        (fun _ _ _ => linKeepAt_of_eq hRl)
        (by show s1.conts.size ≤ R.conts.size; rw [hRc]; simp) hscR1
        (hot := fun _ => othersHold_of_heap (fun b hb => schedView_forkHeld (hRS.2.2.1.trans hSn.2.1) b hb)
          (fun y hy => (hold y hy).1))
      have hf1e : f1.copyEnvs = f.copyEnvs := by rw [← hf1]
      have hf1v : f1.views = f.views := by rw [← hf1]
      have hio : (i0.run (stmtsInit blk blk.stmts.size)).run
          (TermKind.initOps bd.ret (TermKind.Perform cap op args ⟨l, #[]⟩ n u)) =
          ((i0.run (stmtsInit blk blk.stmts.size)).run (capOps cap)).run
            (List.flatMap Operand.initOps args.toList) := by
        cases cap <;> simp only [TermKind.initOps, capOps, operandsInit, run_append, List.nil_append] <;> rfl
      rw [hkd, hio]
      exact inv_move h1 ⟨_, rfl⟩ hf1c hf1e hf1v rfl rfl rfl rfl rfl (contsSame_of_eq rfl) hf1h
    have hIn : ∀ w ∈ (Q ++ SFrame.handle id' c o' :: SFrame.code g :: fs),
        w ∈ s.frames ++ contFrames s := fun w hw => by
      rw [hfr]; exact List.mem_append_left _ (List.mem_cons_of_mem _ hw)
    -- The timeout marks: the frames of the new continuation were frames of the stack.
    have hmf : MarkFrom s R := by
      have hRx : R.expired = s.expired :=
        congrArg (fun v => v.2.2.2.2.2.2.2.2) (hRS.2.2.1.trans (hSn.2.1.trans _hcm1.1))
      refine markFrom_sub (fun w hw => ?_) (fun x hx => .inl (by rw [hRx]; exact hx))
      rw [hRf, hcfR] at hw
      simp only [List.cons_append, List.mem_cons, List.mem_append,
        List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | hw | rfl | hw | rfl
      · exact .inl rfl
      · exact .inl rfl
      · exact .inl rfl
      · exact .inr (hIn _ (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw))))
      · exact .inl rfl
      · exact .inr (hIn _ (List.mem_append_left _ hw))
      · exact .inl rfl
    have hOS : OthersStep s R := by
      refine ⟨othersKept_of_foot hfr hO (notBuf_of_own hinv.own) hft
        (fun a h _ => ⟨(hold a h).1, (hold a h).2.1⟩) hRl hinv.own (notTaskBuf_of_own hinv.own hO) (fun b h _ => (hold b h).1),
        fun w hw y a hy => ?_, ⟨hcapk, hctR, hRn,
        hcdR, hscR, hszR, _hcm1.conts.templEq.trans (templEq_push hRc rfl hRcur.symm hRcur), hkmAR⟩, hmf⟩
      rw [hRf, hcfR] at hw
      rcases List.mem_append.mp hw with hw | hw
      · rcases List.mem_cons.mp hw with rfl | hw
        · rcases E4 y a ((cellOf_code G y a).mp hy) with ⟨-, hge⟩ | ⟨-, x, hx⟩
          · rw [hSh] at hge
            exact .inr (Nat.le_trans hs1 hge)
          · exact .inl ⟨wg, hIn wg (List.mem_append_right _ (List.mem_cons_of_mem _ hwg)), x,
              hwgc x a hx⟩
        rcases List.mem_cons.mp hw with rfl | hw
        · simp [SFrame.cellOf] at hy
        · exact .inl ⟨w, hIn w (List.mem_append_right _ (List.mem_cons_of_mem _ hw)), y, hy⟩
      · rcases List.mem_cons.mp hw with rfl | hw
        · exact .inl ⟨.code f, by rw [hfr]; exact List.mem_append_left _ (List.mem_cons_self ..),
            y, (cellOf_code f y a).mpr (hf1c ▸ (cellOf_code f1 y a).mp hy)⟩
        · rcases List.mem_append.mp hw with hw | hw
          · exact .inl ⟨w, hIn w (List.mem_append_left _ hw), y, hy⟩
          · simp only [List.mem_singleton] at hw
            subst hw
            exact .inl ⟨_, hIn _ (List.mem_append_right _ (List.mem_cons_self ..)), y, hy⟩
    have hobR : OthersHoldB s R := othersHoldB_of_view hinv.own hOS.1
      (hRS.2.2.1.trans (hSn.2.1.trans _hcm1.1))
      ((heldFrames_push hRc hRcur.symm hRcur).trans _hcm1.conts.held)
    have hFM : od.multi = false ∨
        FreshMulti env tys ann G.body vk (.code f1 :: (Q ++ [.handle id' c o'])) := by
      rcases hmm with ⟨h0, -⟩ | ⟨h1, -, S, hS, hHd, hRA⟩
      · exact .inl h0
      have hmc : MultiClause env e op cl.body := ⟨hid', hd', hh, heff, hop ▸ hcm'.1⟩
      have hHd' := hHd hid' hd' hh ⟨(cl.op, cl.body), hcm'.1, hop, hmc⟩
      -- The frames of the template are flat (`chain_flat`).
      obtain ⟨hfS, hQS⟩ := chain_flat hS (fun b' h' hmk => by
          obtain ⟨hid2, hd2, hh2, -, ⟨g2, hcg2, -⟩, -, -, -, -, hhd2, -⟩ := hmk
          have hcm2 := mem_siteClauses (hcg2 ▸ hcm)
          rw [← hhd2]
          exact (hHd hid2 hd2 hh2 ⟨(cl.op, cl.body), hcm2.1, hop, hmc⟩).1)
        Q.length Q f.body f.henv (Nat.le_refl _) hQu hc
      obtain ⟨bdS, hbdS, -, -, henvS, -⟩ := hS f.body hfS
      rw [hb] at hbdS; cases hbdS
      have hfv : f.views = [] := views_nil_of_env hvw.vals fun l => (henvS l).1
      refine .inr ⟨⟨e, d, op, od, hdE, hod, h1⟩, ⟨S, hS, fun w hw => ?_⟩,
        by rw [hGb]; exact hRA cl.body hmc, fun f0' Q' i' c'' o'' he w hw => ?_⟩
      · rcases List.mem_cons.mp hw with rfl | hw
        · exact .inl ⟨f1, rfl, hf1b ▸ hfS, by rw [← hf1]; exact hfv, by rw [← hf1]; exact hfo⟩
        rcases List.mem_append.mp hw with hw | hw
        · obtain ⟨cf, rfl, h1, h2, h3⟩ := hQS w hw
          exact .inl ⟨cf, rfl, h1, h2, h3⟩
        · rw [List.mem_singleton] at hw
          subst hw
          refine .inr ⟨id', c, o', rfl, fun cl' hcl' => ?_⟩
          have hm' := mem_siteClauses (hcg0 ▸ hcl')
          rw [hm'.2]
          unfold bodyBinds
          cases hcb : env.prog.bodies[cl'.body]? with
          | none => rfl
          | some cb' => exact siteBinds_noUp (hHd'.2 _ hm'.1 cb' hcb)
      · have e2 := (List.cons.inj he).2
        obtain ⟨e3, -⟩ := List.append_inj' e2 (by simp)
        subst e3
        obtain ⟨cf, rfl, -⟩ := hQS w hw
        exact ⟨cf, rfl⟩
    refine ⟨⟨FreshInvO.toN ⟨G, .clause k :: .code g :: fs, cbb, k,
      (⟨od.multi, .fresh, .code f1 :: (Q ++ [.handle id' c o']), s1.cur⟩ : ContRec), f1, Q, id', c, o', g, fs, vk,
      hRf, rfl, hGb ▸ hBc, hGb ▸ hok.body, ?_, by rw [← hG]; simp [cFrameL, cFrame],
      viewsOk_nil hGv hok.isEnv, (.inr fun l' c hl' => by rw [hGv] at hl'; cases hl'),
      (fun p hp => by
        rw [hGh] at hp; exact Nat.lt_of_lt_of_le (Nat.lt_trans (hlto p hp) hidl) hRn),
      by rw [← hG]; simp [cFrameL, cFrame], ?_, (by
        rcases hra with ⟨P, hp, hpr⟩ | h
        · exact .inl ⟨P, by rw [show G.block = cbb.entry by rw [← hG]; simp [cFrameL, cFrame]]; exact hp,
            by rw [hGb]; exact hpr⟩
        · exact .inr (by rw [hGb]; exact h)), ?_,
      hGh.trans hog, ?_, ?_, rfl, hFM, rfl, hcfR, ?_, ?_, ?_,
      ⟨cl, hcm, hGb.symm⟩, hQu, fun _ => E7,
      fun _ => .inr E7, (fun hq => by
        cases Q with
        | nil => cases hq
        | cons w Q' =>
          simp only [List.head?_cons, Option.some.injEq] at hq
          subst hq
          obtain ⟨r0, hr0⟩ := chain_clause_rec hc
          have hlt0 := lt_of_getElem? hr0
          have e : k = s.conts.size := hk1.trans _hcm1.conts.size
          omega), hRcur.symm⟩,
      ?_⟩, hOS⟩
    · -- The frame of the clause at its entry.
      rw [hGb]
      exact at_entryCI env tys cbb _ _ R G _ _ (hGb ▸ hok.body) (hGb ▸ hok.reg) htys hfc
        (by rw [← hG]; simp [cFrameL, cFrame]) (by rw [← hG]; simp [cFrameL, cFrame]) hok.entry (fun t ht => sub_cEntryC hok ht)
        (fun t ht => sub_cEntryI hok ht) (fun l hk hne => by
          rw [cEntryC, has_upOps cbb _ (size_cEntryC0 cbb kl)]
          cases hu : upOf cbb l with
          | some x =>
            obtain ⟨-, a, ha⟩ := hld.site l x hu
            obtain ⟨kd, -, hkd, -, -⟩ := hld.val l x a hu ha
            rw [tskOf_of_kind hkd] at hk; cases hk
          | none =>
            simp only [Option.isSome_none, Bool.false_or]
            rw [cEntryC0]; exact entryCRun_noTsk (entryLocals_noKont cbb) hfc.tentry
              (tskOf_of_kont hok.kind) l hk hne) E1
    · -- No two frames have a cell in common. The parked frames stay above `g`.
      rw [hcfR]
      have hdA : List.Pairwise Disj (.code f1 ::
          (Q ++ SFrame.handle id' c o' :: SFrame.code g :: fs)) :=
        List.pairwise_cons.mpr ⟨fun w hw l₁ l₂ a h₁ h₂ => hdf w hw l₁ l₂ a
          (ownCell_same hf1c hf1l h₁) h₂, (List.pairwise_cons.mp hd0).2⟩
      have e : (SFrame.code f1 :: (Q ++ [SFrame.handle id' c o'])) ++
          (SFrame.code g :: fs) =
          SFrame.code f1 :: (Q ++ SFrame.handle id' c o' :: SFrame.code g :: fs) := by
        simp
      rw [e]
      have hold' : ∀ w ∈ (SFrame.code f1 ::
          (Q ++ SFrame.handle id' c o' :: SFrame.code g :: fs)),
          ∀ (y : LocalId) (a : Addr), w.cellOf y = some a → a < s1.heap.size := by
        intro w hw y a ha
        rcases List.mem_cons.mp hw with rfl | hw'
        · exact hfle y a (hf1c ▸ (cellOf_code _ y a).mp ha)
        · exact Nat.lt_of_lt_of_le (hlt w hw' y a ha) hs1
      refine List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨?_, hdA⟩⟩
      · intro w hw l₁ l₂ a h₁ h₂
        obtain ⟨hno, hc₁⟩ := ownCell_code_inv h₁
        have hge : s1.heap.size ≤ a := by
          rcases E4 l₁ a hc₁ with ⟨-, hge⟩ | ⟨hm, -⟩
          · rw [hSh] at hge; exact hge
          · exact absurd hm hno
        rcases List.mem_cons.mp hw with rfl | hw
        · simp [SFrame.cellOf] at h₂
        · exact absurd (hold' w hw l₂ a h₂) (Nat.not_lt.mpr hge)
      · intro w _ l₁ l₂ a h₁ _
        simp [SFrame.ownCell] at h₁
    · -- The frame `g` waits for the clause body.
      rw [hGb]
      exact waits_keep (hob := hobR) (hkm := hkmR) g fs cl.body hWg
        (fun w hw l' a ha => hbelow w (List.mem_append_right _ (List.mem_cons_of_mem _ hw)) l' a ha)
        hcapk hksR E1.own
        (fun w hw => hsubW w (List.mem_append_right _ (List.mem_cons_of_mem _ hw)))
        (fun w hw l' a ha => hlkW w (List.mem_append_right _ (List.mem_cons_of_mem _ hw)) l' a ha)
        hctR hscR
    · exact chain_keep (hob := hobR) (hkm := hkmR) fs g.body g.henv hcg
        (fun w hw l' a ha => hbelow w (List.mem_append_right _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw))) l' a ha)
        hcapk hksR E1.own
        (fun w hw => hsubW w (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw))))
        (fun w hw l' a ha => hlkW w (List.mem_append_right _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw))) l' a ha)
        hctR hRn hcdR hscR (fun h => h.of_eq hrtR)
    · rw [hRc, Array.getElem?_push, hk1]; simp
    · intro j r' hj hr' ho
      have hj' : j ≠ s1.conts.size := hk1 ▸ hj
      rw [hRc, Array.getElem?_push] at hr'
      simp only [hj', ↓reduceIte] at hr'
      exact (hnf.keep _hcm1.conts) j r' hr' (by rw [hRcur] at ho; exact ho)
    · have hf1k : f1.block = f.block := by rw [← hf1]
      have hf1s : f1.stmt = f.stmt := by rw [← hf1]
      have hf1v : f1.views = f.views := by rw [← hf1]
      have hf1p : f1.pending = some ⟨⟨l, #[]⟩, some n⟩ := by rw [← hf1]
      have hf1ch : f1.chain = false := by rw [← hf1]; exact hch
      refine .inl ⟨⟨fun bd' hb' => ?_, hf1b ▸ hB, by rw [← hf1]; exact hfo,
        .inl (topKont_term (n := n) htk hb hblk (by rw [hkd]; simp [RegionTerm])
          (by rw [hkd]; simp [TermKind.succs, TermKind.normalSuccs]) hf1b
          (by show pendNext f1 = n; simp [pendNext, hf1p])),
        by rw [← hf1]; exact hP.erefW hB hb hblk hc0 hi0 hcl (by rw [hkd]; rfl) (by rw [hkd]; rfl) (by rw [hkd]; rfl),
        bd, blk, c0, i0, cap,
        op, args, l, n, u,
        hf1b ▸ hb, hf1k ▸ hblk, hf1b ▸ hf1k ▸ hc0, hf1b ▸ hf1k ▸ hi0, hcl, hf1s.trans hst, hkd, hf1p,
        hf1ch, hkl, hpk⟩, fun p hp => Nat.lt_of_lt_of_le (hid p (hf1h ▸ hp)) hRn⟩
      rw [hf1b, hb] at hb'; cases hb'
      exact views_keep (hot := fun _ => hobR) hvw hf1v (fun l' a h => .inl ⟨l', hf1c ▸ h⟩)
        (fun w hw y a hy => (hbelow w hw y a hy).1) hcapk
    · rw [hf1b, hf1h]
      exact chain_keep (hob := hobR) _ f.body f.henv hc hbelow hcapk hksR E1.own hsubW hlkW hctR hRn hcdR hscR
        (fun h => h.of_eq hrtR)
    · refine _hcm1.still.trans ⟨?_, ?_⟩
      · rw [hRS.2.2.1, hSn.2.1]
      · rw [hRS.2.2.2, hSn.2.2]

theorem mem_takeWhile_all {α : Type} {p : α → Bool} {L : List α} {x : α}
    (h : ∀ y ∈ L, p y = true) (hx : x ∈ L) : x ∈ L.takeWhile p := by
  induction L with
  | nil => cases hx
  | cons y ys ih =>
    rw [List.takeWhile_cons_of_pos (h y (List.mem_cons_self ..))]
    rcases List.mem_cons.mp hx with rfl | hx
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (ih (fun z hz => h z (List.mem_cons_of_mem _ hz)) hx)

theorem takeWhile_mark {pre rest : List SFrame} {w : SFrame} (hpre : ∀ x ∈ pre, isUnwind x = false)
    (hw : isUnwind w = false) : w ∈ (pre ++ w :: rest).takeWhile (fun w => !isUnwind w) := by
  induction pre with
  | nil => simp [hw]
  | cons x xs ih =>
    have hx := hpre x (List.mem_cons_self ..)
    rw [List.cons_append, List.takeWhile_cons_of_pos (by simp [hx])]
    exact List.mem_cons_of_mem _ (ih fun y hy => hpre y (List.mem_cons_of_mem _ hy))

/-- `fail m` with the handlers of the frame `gT` on top of the frames `fs`, when a handler of
`fs` takes it (U5e, stage X4): the task runs the entry of the clause, in a state `R` of
`FreshInv` whose continuation holds `gT` as a frame that never runs again (`DropT`). The
other facts are for an interrupt at the entry of the clause (`late_fresh`). -/
theorem failWith_clause {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} (hP : ProgFrag env tys B ann) {s : State} (m : String)
    {gT : Frame} {fs : List SFrame} (hT : DropT env tys B s gT fs)
    (hC : Chain env tys B ann s gT.body gT.henv fs) (hnfr : NoFresh s)
    (hown : OwnInv { s with frames := .code gT :: fs })
    (hdisj : List.Pairwise Disj (.code gT :: fs)) (hks : s.kept.size ≤ s.heap.size)
    (hO : Others s) (hin : ∀ w ∈ SFrame.code gT :: fs, w ∈ s.frames)
    (hH : TmH env tys B) (hty : env.tys = tys) {e : EffectId} (hfe : failEff env = some e)
    {idx : Nat} {cl : Clause} {outer : HEnv}
    (hfs : findH (.code gT :: fs) e (failOp env e) gT.henv = some (idx, cl, outer)) :
    ∃ (R : State) (G g : Frame) (Q : List SFrame) (id' : Nat) (c : List Clause) (o' : HEnv)
      (fs' : List SFrame) (hid' : HandlerId) (hd' : HandlerDecl) (b : BodyId),
      StateT.run (ExceptT.run (failWith env m gT.henv)) { s with frames := .code gT :: fs } =
        (.ok (), R) ∧
      FreshInv env tys B ann R ∧ Still s R ∧ OthersStep s R ∧
      fs = Q ++ .handle id' c o' :: .code g :: fs' ∧
      (∀ w ∈ Q, isUnwind w = false) ∧
      env.prog.handlers[hid']? = some hd' ∧ hd'.effect = e ∧ ClauseOf hd' b ∧
      Waits env tys B ann s g fs' b ∧ Chain env tys B ann s g.body g.henv fs' ∧
      (∀ w ∈ SFrame.code gT :: fs, ∀ (y : LocalId) (a : Addr), w.cellOf y = some a →
        a < s.heap.size) ∧
      R.frames = .code G :: .clause s.conts.size :: .code g :: fs' ∧
      R.conts = s.conts.push
        (⟨false, .fresh, .code gT :: (Q ++ [.handle id' c o']), s.cur⟩ : ContRec) ∧
      (∀ a, a < s.heap.size → R.heap[a]? = s.heap[a]? ∧
        R.kept.getD a false = s.kept.getD a false ∧
        R.capture.getD a false = s.capture.getD a false) ∧
      s.heap.size ≤ R.heap.size ∧
      (∀ (l : LocalId) (a : Addr), G.cells[l]? = some (some a) → s.heap.size ≤ a) ∧
      R.lins = s.lins ∧ R.nextId = s.nextId ∧ OwnInv R ∧ R.kept.size ≤ R.heap.size ∧
      G.lent = [] ∧ FrameU env R G ∧ DropG env R G := by
  -- The handler that takes the `fail`.
  obtain ⟨id', c, hmem, hfi, hget, hfind⟩ := findH_some _ e (failOp env e) gT.henv idx cl outer hfs
  simp only [List.findIdx?_cons, isMark, Bool.false_eq_true, ↓reduceIte] at hfi
  obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.mp hfi
  obtain ⟨Q, c', o', g, fs', hid', hd', hws, hQ, hQu, hh, hsite, hcp, heff, hog, hidl, hlto, hWc, hcg⟩ :=
    chain_find fs.length fs (Nat.le_refl _) gT.body gT.henv hC e id' j hmem hj
  subst hws hQ
  have hget' := hget
  simp only [List.getElem?_cons_succ, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
    List.getElem?_cons_zero, Option.some.injEq, SFrame.handle.injEq, true_and] at hget'
  obtain ⟨rfl, rfl⟩ := hget'.imp Eq.symm id
  obtain ⟨g0, hcg0, -⟩ := hcp
  have hcm : cl ∈ c := List.mem_of_find?_eq_some hfind
  have hcm' := mem_siteClauses (hcg0 ▸ hcm)
  have hop : cl.op = failOp env e := by simpa using List.find?_some hfind
  obtain ⟨d, od, hdE, hod, hmul, hcls⟩ := hH e hfe hid' hd' hh heff
  obtain ⟨cbb, kl, hBc, hok, hpk, hnup, hra⟩ := hcls (cl.op, cl.body) hcm'.1 hop
  have hbinds : cl.binds = siteBinds cbb g0 := by
    rw [hcm'.2]; simp only [bodyBinds, hok.body]
  have hvs : ValOks [VTy.str] [Val.str m] := ⟨trivial, trivial⟩
  obtain ⟨hlen, hflat, hargv⟩ := valOks_flat (parsOf cbb) [VTy.str] [.str m] hpk hvs
  have hm : ((env.tys.effects[e]?.bind (·.ops[failOp env e]?)).map (·.multi)).getD false = false := by
    simp [hdE, hod, hmul]
  -- The state after the end of the unwinding, and the state of the clause.
  let S0 : State := { s with frames := .code gT :: (Q ++ .handle id' c o' :: .code g :: fs') }
  have hdr : S0.frames.drop (Q.length + 1 + 1) = .code g :: fs' := by simp [S0]
  have hrun := run_perform env tys e (failOp env e) [.str m] gT.henv S0 _ cl _ g fs' cbb kl
    g0 hfs hm hbinds hok hlen hdr
  rw [clauseStateL_nil hnup] at hrun
  unfold failOp at hrun
  rw [show S0.conts.size = s.conts.size from rfl] at hrun
  -- The cells of the frames below the unwinding are addresses of the heap.
  have hnc : contFrames s = [] := hnfr.frames
  obtain ⟨-, -, bdT, cT, iT, -, -, hinvT⟩ := id hT
  have hlt : ∀ w ∈ (SFrame.code gT :: (Q ++ SFrame.handle id' c o' ::
      SFrame.code g :: fs')), ∀ (y : LocalId) (a : Addr), w.cellOf y = some a →
      a < s.heap.size := by
    intro w hw y a ha
    rcases List.mem_cons.mp hw with rfl | hw'
    · exact addr_lt hinvT ((cellOf_code _ y a).mp ha)
    · exact chain_lt _ gT.body hC w hw' y a ha
  have hlt0 : ∀ a, IsCell S0 a → a < s.heap.size := by
    rintro a (⟨w, hw, y, hy⟩ | ⟨w, hw, y, hy⟩)
    · exact hlt w hw y a hy
    · exact lt_park hnc hO hw hy
  -- The frame `g` waits at the `handle`.
  have hWg := hWc cl.body ⟨cl.op, hcm'.1⟩
  obtain ⟨-, -, -, -, -, lg, ng, -, -, -, -, -, -, -, -, hgp, -, -, -, -⟩ := hWg.pos
  -- The state after the `perform` and the entry of the clause frame.
  generalize hSd : performState S0 (Q.length + 1) = S at hrun
  have hSf : S.frames = .code g :: fs' := by rw [← hSd]; exact hdr
  have hSh : S.heap = s.heap := by rw [← hSd]; rfl
  have hSk : S.kept = s.kept := by rw [← hSd]; rfl
  have hSc : S.capture = s.capture := by rw [← hSd]; rfl
  have hSl : S.lins = s.lins := by rw [← hSd]; rfl
  have hSv : schedView S = schedView s ∧ S.flow = s.flow ∧ S.nextId = s.nextId := by
    rw [← hSd]; exact ⟨rfl, rfl, rfl⟩
  have hSn : S.conts = s.conts.push
      { multi := false, st := .fresh,
        frames := .code gT :: (Q ++ [.handle id' c o']), owner := s.cur } := by
    rw [← hSd]
    simp [performState, S0, List.take_append, List.take_of_length_le (Nat.le_succ Q.length)]
  have hSS : ∀ a, IsCell S a → IsCell S0 a := fun a h => by
    rw [← hSd] at h; exact isCell_performState h
  have hownS : OwnInv S := own_cells hown (by rw [hSh]) (by rw [hSk]) (by rw [hSc])
    (fun a h => .inl (hSS a h)) (by first | (apply linsUp_of_eq; rw [hSl]; done) | (apply linsUp_of_eq; rw [hSl]; rfl) | (rw [hSl]; exact Nat.le_refl _))
    (Nat.le_of_lt (by rw [hSn]; simp))
  have hkS : s.conts.size < S.conts.size := by rw [hSn]; simp
  obtain ⟨E1, E2, E3, E4, E5, E6, E7⟩ := clause_entry env tys S g fs' _ _ cl.body cbb kl o'
    [.str m] s.conts.size hSf hgp hok hlen (fun x hx => .inl (hargv x hx))
    (by rw [hSk, hSh]; exact hks) hownS (loose_flat S _ hflat)
    (fun a h => hSh ▸ hlt0 a (hSS a h)) hkS
    (fun r hr _ => by rw [hSn] at hr; simp at hr; subst hr; rw [← hSd]; rfl)
  rw [← cEntryC_nil hnup, ← cEntryI_nil hnup] at E1
  generalize hR : clauseState S g fs' cl.body cbb kl o' [.str m] s.conts.size = R
    at hrun E1 E2 E3 E4 E5 E6 E7
  generalize hG : cFrame cl.body cbb o' kl (argCells cbb [.str m] S) = G at E1 E4 E7
  have hRf : R.frames = .code G :: .clause s.conts.size :: .code g :: fs' := by
    rw [← hR, ← hG]; rfl
  have hGb : G.body = cl.body := by rw [← hG]; rfl
  have hGh : G.henv = o' := by rw [← hG]; rfl
  have hGv : G.views = [] := by
    rw [← hG]; exact envViews_plain hok.isEnv _
  have hRS : R.conts = S.conts ∧ R.nextId = S.nextId ∧ schedView R = schedView S ∧
      R.flow = S.flow := by
    obtain ⟨h, st, kk, cc, e⟩ := argCells_shape cbb [.str m] S
    refine ⟨E6, ?_, ?_, ?_⟩ <;> rw [← hR] <;> simp only [clauseState, allocState, e] <;> rfl
  have hRv : schedView R = schedView s := hRS.2.2.1.trans hSv.1
  have hRn : R.nextId = s.nextId := hRS.2.1.trans hSv.2.2
  have hRc' : R.conts = s.conts.push
      { multi := false, st := .fresh,
        frames := .code gT :: (Q ++ [.handle id' c o']), owner := s.cur } := hRS.1.trans hSn
  have hRl : R.lins = s.lins := E5.trans hSl
  have hRx : R.expired = s.expired := congrArg (fun v => v.2.2.2.2.2.2.2.2) hRv
  have hscR : ScopesKeep s R := ScopesKeep.of_view hRv
  have hszR : s.sims.size ≤ R.sims.size := Nat.le_of_eq (by rw [sims_of_view hRv])
  have hrtR : RootOf R = RootOf s := rootOf_of_view hRv
  have hold : ∀ a, a < s.heap.size → R.heap[a]? = s.heap[a]? ∧
      R.kept.getD a false = s.kept.getD a false ∧
      R.capture.getD a false = s.capture.getD a false := by
    intro a ha
    have := E3 a (by rw [hSh]; exact ha)
    rw [hSh, hSk, hSc] at this
    exact this
  have hkeep : ∀ w ∈ (SFrame.code gT :: (Q ++ SFrame.handle id' c o' ::
      SFrame.code g :: fs')), ∀ (l' : LocalId) (a : Addr), w.cellOf l' = some a →
      Keeps s R a ∧ R.kept.getD a false = s.kept.getD a false :=
    fun w hw l' a ha => ⟨keeps_of_eq (hold a (hlt w hw l' a ha)).1, (hold a (hlt w hw l' a ha)).2.1⟩
  have hcapk : ∀ a : Addr, s.capture.getD a false = true →
      Keeps s R a ∧ R.capture.getD a false = true := fun a hca => by
    have hl : a < s.heap.size := lt_of_capture (s := S0) hown hca
    exact ⟨keeps_of_eq (hold a hl).1, by rw [(hold a hl).2.2]; exact hca⟩
  have hcfR : contFrames R = .code gT :: (Q ++ [.handle id' c o']) := by
    have h1 := hnc
    unfold contFrames at h1 ⊢
    rw [hRc', cur_of_view hRv, Array.toList_push, List.flatMap_append, h1]
    simp [freshFrT, freshFr]
  have hRW : ∀ w ∈ R.frames ++ contFrames R, w = .code G ∨ w = .clause s.conts.size ∨
      w ∈ (SFrame.code gT :: (Q ++ SFrame.handle id' c o' ::
        SFrame.code g :: fs')) := by
    intro w hw
    rw [hRf, hcfR] at hw
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false] at hw ⊢
    rcases hw with (h | h | h | h) | (h | h | h)
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inr (.inr (.inr (.inl h)))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr h)))))
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr (.inl h)))
    · exact .inr (.inr (.inr (.inr (.inl h))))
  have hsubW : ∀ w ∈ (SFrame.code gT :: (Q ++ SFrame.handle id' c o' ::
      SFrame.code g :: fs')), w ∈ R.frames ∨ w ∈ contFrames R := by
    intro w hw
    rw [hRf, hcfR]
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false] at hw ⊢
    rcases hw with h | h | h | h | h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr h))
    · exact .inl (.inr (.inr (.inl h)))
    · exact .inl (.inr (.inr (.inr h)))
  have hctR : s.conts.size ≤ R.conts.size := by rw [hRc']; simp
  have hkmR : KMineUp s R := (kmineA_push hRc' (fun _ => rfl) fun h => absurd rfl h).up (cur_of_view hRv)
  have hcdR : ∀ j h, ClauseDone s j h → ClauseDone R j h := by
    rintro j h0 ⟨r0, hr0, h1, h2⟩
    refine ⟨r0, ?_, h1, h2⟩
    rw [hRc', Array.getElem?_push]; simp [Nat.ne_of_lt (lt_of_getElem? hr0), hr0]
  have hfc := (frag_unique hP cl.body cbb hBc hok.body).1
  have hmG : ∀ {w : SFrame}, w ∈ SFrame.code g :: fs' →
      w ∈ (SFrame.code gT :: (Q ++ SFrame.handle id' c o' ::
        SFrame.code g :: fs')) := fun hw =>
    List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ hw))
  have hInS : ∀ w ∈ (SFrame.code gT :: (Q ++ SFrame.handle id' c o' ::
      SFrame.code g :: fs')), w ∈ s.frames ++ contFrames s := fun w hw => 
    List.mem_append_left _ (hin w hw)
  have hobR : OthersHoldB s R := by
    have e := othersHoldB_of_hold (s' := R) hown
      (fun b hb => schedView_forkHeld hRv b (hb.congr rfl rfl (.of_eq rfl))) fun y hy => (hold y hy).1
    exact e
  have hOS : OthersStep s R := by
    refine ⟨fun w hw _ l a ha => ?_, fun w hw y a hy => ?_, ⟨hcapk, hctR, Nat.le_of_eq hRn.symm,
      hcdR, hscR, hszR, templEq_push hRc' rfl (cur_of_view hRv).symm (cur_of_view hRv),
      kmineA_push hRc' (fun _ => rfl) fun h => absurd rfl h⟩, markFrom_sub (fun w hw => ?_) (fun x hx => .inl (by rw [hRx]; exact hx))⟩
    · have hl := (hO w hw l a ha).1
      exact ⟨keeps_of_eq (hold a hl).1, (hold a hl).2.1, linKeepAt_of_eq hRl, fun b hb =>
        keeps_of_eq (hold b (hown.out a b (.inr ⟨w, List.mem_append_right _ hw, l, ha⟩) hb).2.1).1⟩
    · rcases hRW w hw with rfl | rfl | hw'
      · have hge := E4 y a ((cellOf_code G y a).mp hy)
        rw [hSh] at hge
        exact .inr hge
      · simp [SFrame.cellOf] at hy
      · exact .inl ⟨w, hInS w hw', y, hy⟩
    · rcases hRW w hw with rfl | rfl | hw'
      · exact .inl rfl
      · exact .inl rfl
      · exact .inr (hInS w hw')
  have hRP : FreshInv env tys B ann R := by
    refine FreshInvO.toN ⟨G, .clause s.conts.size :: .code g :: fs', cbb, s.conts.size,
      (⟨false, .fresh, .code gT :: (Q ++ [.handle id' c o']), s.cur⟩ : ContRec), gT, Q,
      id', c, o', g, fs', VTy.unit,
      hRf, rfl, hGb ▸ hBc, hGb ▸ hok.body, ?_, by rw [← hG]; rfl,
      viewsOk_nil hGv hok.isEnv, (.inr fun l' c hl' => by rw [hGv] at hl'; cases hl'),
      (fun p hp => by rw [hGh] at hp; rw [hRn]; exact Nat.lt_trans (hlto p hp) hidl),
      by rw [← hG]; rfl, ?_, .inr (hra.anyIa _), ?_, hGh.trans hog, ?_, ?_, rfl, .inl rfl, rfl,
      hcfR, ?_, .inr ⟨?_, hra.anyIa _⟩, ?_,
      ⟨cl, hcm, hGb.symm⟩, hQu, fun _ => E7, fun hm => .inl (hra.1.retT hm), (fun hq => by
        cases Q with
        | nil => cases hq
        | cons w Q' =>
          simp only [List.head?_cons, Option.some.injEq] at hq
          subst hq
          obtain ⟨r0, hr0⟩ := chain_clause_rec hC
          exact Nat.lt_irrefl _ (lt_of_getElem? hr0)), (cur_of_view hRv).symm⟩
    · -- The frame of the clause at its entry.
      rw [hGb]
      exact at_entryCI env tys cbb _ _ R G _ _ (hGb ▸ hok.body) (hGb ▸ hok.reg) hty hfc
        (by rw [← hG]; rfl) (by rw [← hG]; rfl) hok.entry (fun t ht => sub_cEntryC hok ht)
        (fun t ht => sub_cEntryI hok ht) (fun l hk hne => by
          rw [cEntryC_nil hnup, cEntryC0]; exact entryCRun_noTsk (entryLocals_noKont cbb) hfc.tentry
            (tskOf_of_kont hok.kind) l hk hne) E1
    · -- No two frames have a cell in common.
      rw [hcfR]
      have e : (SFrame.code gT :: (Q ++ [SFrame.handle id' c o'])) ++
          (SFrame.code g :: fs') =
          SFrame.code gT :: (Q ++ SFrame.handle id' c o' :: SFrame.code g :: fs') := by
        simp
      rw [e]
      refine List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨?_, hdisj⟩⟩
      · intro w hw l₁ l₂ a h₁ h₂
        have hge := E4 l₁ a ((cellOf_code G l₁ a).mp (ownCell_cellOf h₁))
        rw [hSh] at hge
        rcases List.mem_cons.mp hw with rfl | hw
        · simp [SFrame.cellOf] at h₂
        · exact absurd (hlt w hw l₂ a h₂) (Nat.not_lt.mpr hge)
      · intro w _ l₁ l₂ a h₁ _
        simp [SFrame.ownCell] at h₁
    · -- The frame `g` waits for the clause body.
      rw [hGb]
      exact waits_keep (hob := hobR) (hkm := hkmR) g fs' cl.body hWg (fun w hw l' a ha => hkeep w (hmG hw) l' a ha)
        hcapk E1.ksz E1.own (fun w hw => hsubW w (hmG hw))
        (fun _ _ _ _ _ => linKeepAt_of_eq hRl) hctR hscR
    · exact chain_keep (hob := hobR) (hkm := hkmR) fs' g.body g.henv hcg
        (fun w hw l' a ha => hkeep w (hmG (List.mem_cons_of_mem _ hw)) l' a ha)
        hcapk E1.ksz E1.own (fun w hw => hsubW w (hmG (List.mem_cons_of_mem _ hw)))
        (fun _ _ _ _ _ => linKeepAt_of_eq hRl) hctR (Nat.le_of_eq hRn.symm) hcdR hscR
        (fun h => h.of_eq hrtR)
    · rw [hRc', Array.getElem?_push]; simp
    · intro j r' hj hr' ho
      rw [hRc', Array.getElem?_push] at hr'
      simp only [hj, ↓reduceIte] at hr'
      exact hnfr j r' hr' (by rw [cur_of_view hRv] at ho; exact ho)
    · exact dropT_keep (hob := hobR) (hkm := hkmR) gT _ hT hkeep hcapk E1.ksz E1.own hsubW
        (fun _ _ _ _ _ => linKeepAt_of_eq hRl) hctR hscR
    · exact chain_keep (hob := hobR) (hkm := hkmR) _ gT.body gT.henv hC
        (fun w hw l' a ha => hkeep w (List.mem_cons_of_mem _ hw) l' a ha)
        hcapk E1.ksz E1.own (fun w hw => hsubW w (List.mem_cons_of_mem _ hw))
        (fun _ _ _ _ _ => linKeepAt_of_eq hRl) hctR (Nat.le_of_eq hRn.symm) hcdR hscR
        (fun h => h.of_eq hrtR)
  have hGU : FrameU env R G :=
    frameInv_U E1 (hGb ▸ hok.body) (hra.2.1.1 cl.body cbb hBc hok.body)
      (hP.body _ (hGb ▸ hBc)).choose_spec.2.2 (by rw [← hG]; rfl)
  have hGd : DropG env R G := by
    rw [← hR, ← hG]
    exact dropG_clause env S g fs' cl.body cbb kl o' [.str m] s.conts.size hok.body hra.1.2
      (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; subst hv; simp [NoLinT])
  have hrun' : StateT.run (ExceptT.run (failWith env m gT.henv)) S0 = (.ok (), R) := by
    unfold failWith
    have hfe' := hfe
    simp only [failEff] at hfe'
    simp only [hfe']
    exact hrun
  exact ⟨R, G, g, Q, id', c, o', fs', hid', hd', cl.body, hrun', hRP, ⟨hRv, hRS.2.2.2.trans hSv.2.1⟩, hOS,
    rfl, hQu, hh, heff, ⟨cl.op, hcm'.1⟩, hWg, hcg, hlt, hRf, hRc', hold,
    hSh ▸ E2, fun l a h => hSh ▸ E4 l a h, hRl, hRn, E1.own, E1.ksz, by rw [← hG]; rfl, hGU, hGd⟩

/-- The end of the unwinding after a timeout whose `fail` a handler of the program takes
(U5e): the clause runs with a fresh continuation that holds the frames from the frame
that waits at the call of `with_timeout` to the `handle` mark (`FreshInv`, with the
timeout case of the parked frame). With no handler on the stack, `unwT_end`. -/
theorem unwTH_end (env : Env) (tys : Tys) (B : BodyId → Prop)
    (ann : BodyId → CellAnn × CellAnn) (hP : ProgFrag env tys B ann) (s : State)
    (h : UnwTH env tys B ann s) (he : UnwTEnd s) (t : Weft.Sem.Task)
    (ht : s.tasks[s.cur]? = some t) (hca : t.cancel = true → AllAbort env tys B ∧ t.scope ≠ none)
    (hsc : t.scope = none ∨ ¬ NoScopes env B) (hso : ScopesOk env tys B s) (hO : Others s)
    (hH : TmH env tys B) :
    Safe (step env) s fun _ s' =>
      ((((FreshInv env tys B ann s' ∨ (UnwF env s' ∧ AllAbort env tys B)) ∧ Still s s') ∨
        (UnwTF env tys B ann s' ∧ StillD s s')) ∧ OthersStep s s') := by
  obtain ⟨m, gT, fs, bT, hU, hW, hat, hC, hks, htm, hty⟩ := h
  by_cases hno : ∀ e, failEff env = some e → findH (.code gT :: fs) e (failOp env e) gT.henv = none
  · exact safe_mono _ _ _ _ (unwT_end env tys B s ⟨m, gT.henv, .code gT :: fs, hU, hks, htm, hno,
      by simp, botFits_code hC⟩ he t ht) fun _ _ h => ⟨.inl ⟨.inr h.1.1, h.1.2⟩, h.2⟩
  obtain ⟨e, hfe, hfh⟩ : ∃ e, failEff env = some e ∧
      findH (.code gT :: fs) e (failOp env e) gT.henv ≠ none :=
    Classical.byContradiction fun hc => hno fun e he =>
      Classical.byContradiction fun hn => hc ⟨e, he, hn⟩
  obtain ⟨⟨idx, cl, outer⟩, hfs⟩ := Option.ne_none_iff_exists'.mp hfh
  -- The frames of the end of the unwinding.
  obtain ⟨m', hh', rest', pre, hfr⟩ := he
  obtain ⟨W0, hA, hFU⟩ := hU
  obtain ⟨hW0, hrr, hae, -⟩ := unwAt_end hA hfr (.inl (by simp))
  subst rest'
  obtain ⟨hme, hhe⟩ : m' = m ∧ hh' = gT.henv := by injection hae with h1 h2; exact ⟨h1, h2⟩
  subst hhe
  subst m'
  have hFU' : FramesU env s (.code gT :: fs) := hW0 ▸ hFU
  obtain ⟨R, G, g, Q, id', c, o', fs', hid', hd', b, hrun, hRF, hRst, hOS, rfl, hQu, hh, heff, hcb, hWg,
    hcg, hlt, hRf, hRc', hold, hszH, hGc, hRl, hRn, hRo, hRk, hGl, hGU, hGd⟩ :=
    failWith_clause hP m hW.dropT hC hFU'.nf hFU'.own hFU'.disj hks hO
      (fun w hw => by rw [hfr]; exact List.mem_cons_of_mem _ hw) hH hty hfe hfs
  let S0 : State := { s with frames := .code gT :: (Q ++ .handle id' c o' :: .code g :: fs') }
  have hAC : AllCode (SFrame.code gT :: (Q ++ SFrame.handle id' c o' ::
      SFrame.code g :: fs')) := fun w hw =>
    (List.mem_cons.mp hw).elim (fun h => .inl ⟨gT, h⟩)
      (chain_code_nl hC (fun hl => hW.not_leaf hl) w)
  have hnu : ∀ w ∈ fs', isUnwind w = false := fun w hw => hAC.noU w (List.mem_cons_of_mem _
    (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw))))
  -- A child task has no `Fail` handler on its stack (`InnerOk`), so it has no cancel here.
  have hcn : t.cancel = false := by
    cases ec : t.cancel
    · rfl
    obtain ⟨haa, hs⟩ := hca ec
    have hch : IsChild s := fun x hx => by rw [ht] at hx; cases hx; exact hs
    have hg := chain_inner _ fs' (Nat.le_refl _) _ _ hcg
      hnu (.inr hch)
    rcases haa.2 with h | h
    · exact absurd h (hsc.resolve_left hs)
    · exact absurd (hWg.inner_step hg) (h.1 hid' hd' e b hh hfe heff hcb)
  have hRv : schedView R = schedView s := hRst.1
  have hRc : AllCode R.frames := by
    rw [hRf]
    intro w hw
    simp only [List.mem_cons] at hw
    rcases hw with rfl | rfl | hw'
    · exact .inl ⟨G, rfl⟩
    · exact .inr (.inr (.inl ⟨_, rfl⟩))
    · exact hAC w (List.mem_cons_of_mem _ (List.mem_append_right _
        (List.mem_cons_of_mem _ (List.mem_cons.mpr hw'))))
  have hRt : R.tasks[R.cur]? = some t := by
    have hv := hRv
    simp only [schedView, Prod.mk.injEq] at hv
    rw [hv.1, hv.2.1]; exact ht
  have hRso : ScopesOk env tys B R := ScopesOk.of_view hRv hso
  have hF0 : Q ++ SFrame.handle id' c o' :: SFrame.code g :: fs' =
      (Q ++ [SFrame.handle id' c o']) ++ SFrame.code g :: fs' := by simp
  have hmain : Safe (failWith env m gT.henv >>= fun _ => (get >>= fun st =>
      if (st.flow != Flow.done) = true then (checkInterrupt >>= fun _ => pure ()) else pure () :
      M Unit)) S0 fun _ s' => ((((FreshInv env tys B ann s' ∨ (UnwF env s' ∧ AllAbort env tys B)) ∧
        Still s s') ∨ (UnwTF env tys B ann s' ∧ StillD s s')) ∧ OthersStep s s') := by
    refine safe_bind _ _ S0 _ (fun _ s2 => s2 = R) ?_ ?_
    · unfold Safe; rw [hrun]
    rintro _ s2 hs2
    rw [hs2]
    refine safe_bind _ _ _ _ (fun st s' => s' = R ∧ st = R) ⟨rfl, rfl⟩ ?_
    rintro st s3 ⟨hs3, hst⟩
    rw [hs3]; rw [hst]
    split
    · refine safe_bind _ _ _ _ _ (safe_checkInterruptF R t hRt hcn hRc) ?_
      rintro _ s4 (⟨-, hs4, -⟩ | ⟨-, hI⟩)
      · rw [hs4]; exact ⟨.inl ⟨.inl hRF, hRst⟩, hOS⟩
      · -- No scope of the stack has a failure here: the clause of `Fail` is not of `Inner`.
        have hL := hI.late fun sid sc hm hs => by
          rw [hRf] at hm
          simp only [List.mem_cons, reduceCtorEq, false_or] at hm
          replace hm : SFrame.scope sid ∈ fs' := hm.resolve_right fun ⟨ts, h', hm⟩ =>
            chain_noFork fs' _ _ hcg hnu _ hm sid ts h' rfl
          by_cases hf : sc.failure = none
          · exact hf
          obtain ⟨haa, hns, -⟩ := (hRso sid sc hs).1 hf
          have hg := chain_inner _ fs' (Nat.le_refl _) _ _ hcg
            hnu (.inl ⟨_, hm, .inl ⟨sid, rfl⟩⟩)
          exact absurd (hWg.inner_step hg) ((haa.2.resolve_left hns).1 hid' hd' e b hh hfe heff hcb)
        -- The timeout mark below the clause is in the program with no scope: else the clause
        -- of `Fail` is of `Inner`.
        have hnsc : NoScopes env B := by
          rcases htm.1.2 with h | h
          · exact h
          exfalso
          obtain ⟨id, th, pre', rest', hfrL, -, -, -⟩ := id hL
          have hm : SFrame.timeout id th ∈ R.frames := by
            rw [hfrL]; exact List.mem_append_right _ (List.mem_cons_self ..)
          rw [hRf] at hm
          simp only [List.mem_cons, reduceCtorEq, false_or] at hm
          have hg := chain_inner _ fs' (Nat.le_refl _) _ _ hcg hnu (.inl ⟨_, hm, .inr ⟨id, th, rfl⟩⟩)
          exact h.1 hid' hd' e b hh hfe heff hcb (hWg.inner_step hg)
        obtain ⟨h1, h2, h3⟩ := late_fresh (F0 := Q ++ [SFrame.handle id' c o'])
          (hF0 ▸ hFU') (hF0 ▸ hC)
          (fun w hw => (List.mem_append.mp hw).elim (hQu w) fun h => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at h; subst h; rfl)
          htm hty hnsc (hF0 ▸ hlt) hRf hRc' rfl rfl rfl rfl hold hszH
          hGc hRl hRst.1 hRst.2 hRn hRo hRk hGl hGU hGd hOS hL
        exact ⟨.inr ⟨.inl h1, h2⟩, h3⟩
    · exact ⟨.inl ⟨.inl hRF, hRst⟩, hOS⟩
  unfold Safe
  rw [run_step_pre env s _ _ _ pre _ hfr fun _ => noPend_nil s]
  unfold unwindStep
  simp only [run_bind, run_get, Bool.not_true, Bool.false_eq_true, ↓reduceIte, run_modify]
  unfold Safe at hmain
  simp only [run_bind, run_get] at hmain
  exact hmain

/-- The stack invariant (M5 to M9): `StackInv0` with no fresh continuation, a clause
runs with a fresh continuation (`FreshInv`), the task unwinds to its end (`UnwF`, M9
step D part 3), or the parked frames of a dropped continuation unwind on the frame that
waits at the `handle` (`UnwD`, M9 step D part 4), or the frames up to a `with_timeout`
mark unwind after a timeout (`UnwT`, U5b), or the same with a handler of the `fail`
below them (`UnwTH`, U5e), or a plain callee runs above the clause frame of a fresh
continuation (`FreshCall`, U5g.2). -/
def StackInv (env : Env) (tys : Tys) (B : BodyId → Prop) (ann : BodyId → CellAnn × CellAnn)
    (s : State) : Prop :=
  (StackInv0 env tys B ann s ∧ NoFresh s) ∨ FreshInv env tys B ann s ∨
    (UnwF env s ∧ AllAbort env tys B) ∨ UnwD env tys B ann s ∨ UnwT env tys B s ∨
    UnwTH env tys B ann s ∨ UnwTF env tys B ann s ∨ (ForkTop env tys B ann s ∧ NoFresh s) ∨
    FreshCall env tys B ann s

theorem StackInv.ofT {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State}
    (h : UnwT env tys B s ∨ UnwTH env tys B ann s) : StackInv env tys B ann s :=
  h.elim (fun h => .inr (.inr (.inr (.inr (.inl h))))) fun h => .inr (.inr (.inr (.inr (.inr (.inl h)))))

theorem StackInv.ofV {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State}
    (h : UnwV env tys B ann s) : StackInv env tys B ann s := by
  rcases h with h | h | h
  · exact .ofT (.inl h)
  · exact .ofT (.inr h)
  · exact .inr (.inr (.inl h))

theorem StackInv.ofTF {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State}
    (h : UnwTF env tys B ann s) : StackInv env tys B ann s :=
  .inr (.inr (.inr (.inr (.inr (.inr (.inl h))))))

theorem StackInv.ofFork {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State}
    (h : ForkTop env tys B ann s) (hnf : NoFresh s) : StackInv env tys B ann s :=
  .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨h, hnf⟩)))))))

theorem StackInv.ofCall {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State}
    (h : FreshCall env tys B ann s) : StackInv env tys B ann s :=
  .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr h)))))))

/-- What a step of the current task gives to the other tasks: their cells keep their
values, `Others` holds after the step, and the background facts of their stacks
keep (`BgKeep`). -/
theorem others_ok {s s' : State} (hO : Others s) (h : OthersStep s s') (hs : Steady s s') :
    OthersKept s s' ∧ Others s' ∧ BgKeep s s' ∧ MarkFrom s s' :=
  ⟨h.1, hO.step' h.1 h.2.1 (hs.taskFrames h.2.2.1.templ h.2.2.1.held), h.2.2.1, h.2.2.2⟩

/-- `others_ok` with `BgKeepS` (stage MM). -/
theorem others_okS {s s' : State} (hO : Others s) (h : OthersStep s s') (hs : Steady s s') :
    OthersKept s s' ∧ Others s' ∧ BgKeepS s s' ∧ MarkFrom s s' :=
  let ⟨a, b, c, d⟩ := others_ok hO h hs
  ⟨a, b, c.toS, d⟩

/-- `others_ok` with the facts on the templates (`TemplOut`, stage MM). -/
theorem others_okT {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s s' : State} (hO : Others s)
    (hT : TemplsOk env tys B ann s) (h : OthersStep s s') (hs : Steady s s') :
    OthersKept s s' ∧ Others s' ∧ BgKeepG (TemplOut env tys B ann) s s' ∧ MarkFrom s s' :=
  let ⟨a, b, c, d⟩ := others_ok hO h hs
  ⟨a, b, BgKeep.out hT c a, d⟩

/-- A `Return` to a timeout mark (U5a): the value goes through the mark to the frame
that waits below it, and the timer of the mark goes (`tmDel`). -/
theorem stack_timeout_ret (env : Env) (tys : Tys) (B : BodyId → Prop)
    (ann : BodyId → CellAnn × CellAnn) (hP : ProgFrag env tys B ann) (s : State)
    (h0 : StackInv0 env tys B ann s) (hnc : contFrames s = []) (hO : Others s)
    (ht : AtTimeoutRet env s) :
    Safe (step env) s fun _ s' =>
      ((StackInv0 env tys B ann s' ∧ ∃ id, CalmP (tmDel s id) s') ∧ OthersStep s s') ∧
        FlowPM env tys s s' := by
  obtain ⟨f, id, th, g, rest, bd, blk, hfr, hb, hblk, hst, hkd⟩ := ht
  obtain ⟨f', ws, bd', hfr', hB, hb', hat, -, hc, hd, -, -, hid, -, -⟩ := h0
  rw [hfr] at hfr'; cases hfr'
  rw [hb] at hb'; cases hb'
  obtain ⟨hw, -, hhe, -, hc'⟩ := hc
  refine safe_mono _ s _ _ (stack_return env tys B ann hP s f g rest bd [.timeout id th]
    (.inr (.inr (.inr (.inr (.inl ⟨id, th, rfl⟩))))) hfr hB hb hat ⟨hw, hc'⟩
    (fun p hp => hid p (hhe ▸ hp)) hd blk hblk hst hkd hnc hO) ?_
  rintro _ s' ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
  exact ⟨⟨⟨h1, id, h2⟩, h3⟩, h4⟩

/-- The top frame is at the end of a block that does not end with a root `perform`, a
jump or a `Return` (stage MM): in a clause with a fresh continuation, the block ends
with the `resume`. -/
def FreshResume (env : Env) (s : State) : Prop :=
  (¬ ∀ f ws, s.frames = .code f :: ws → ∀ bd blk, env.prog.bodies[f.body]? = some bd →
      bd.blocks[f.block]? = some blk → f.stmt < blk.stmts.size) ∧
    (¬ ∃ f ws bd blk, s.frames = .code f :: ws ∧ env.prog.bodies[f.body]? = some bd ∧
      bd.blocks[f.block]? = some blk ∧ (RootT env bd blk.term.kind ∨ IsJump blk.term.kind)) ∧
    ∀ f ws, s.frames = .code f :: ws → ∀ bd blk, env.prog.bodies[f.body]? = some bd →
      bd.blocks[f.block]? = some blk → blk.term.kind ≠ .Return

/-- A `perform` of the fresh clause frame to an outer user handler (stage N): the clause
of the outer handler starts, and its continuation is fresh. The old record `k` is nested
in the frames of the new record: its clause frame is parked at the `perform`. -/
theorem stack_fresh_perform (env : Env) (tys : Tys) (B : BodyId → Prop)
    (ann : BodyId → CellAnn × CellAnn) (hP : ProgFrag env tys B ann) (s : State)
    (hs : FreshInv env tys B ann s) (hO : Others s)
    (hpf : ∃ f ws bd blk cap op args dest n u, s.frames = .code f :: ws ∧
      env.prog.bodies[f.body]? = some bd ∧ bd.blocks[f.block]? = some blk ∧
      blk.term.kind = .Perform cap op args dest n u)
    (hk0 : ¬ ∀ f ws, s.frames = .code f :: ws → ∀ bd blk, env.prog.bodies[f.body]? = some bd →
      bd.blocks[f.block]? = some blk → f.stmt < blk.stmts.size)
    (hrt : ¬ ∃ f ws bd blk, s.frames = .code f :: ws ∧ env.prog.bodies[f.body]? = some bd ∧
        bd.blocks[f.block]? = some blk ∧ (RootT env bd blk.term.kind ∨ IsJump blk.term.kind)) :
    Safe (step env) s fun _ s' => (FreshInv env tys B ann s' ∧ Still s s') ∧ OthersStep s s' := by
  obtain ⟨f, ws, bd, k, r, f0, Q, i, c, o, g, fs, vk, N, ids, n0, hfr, hws, hB, hb, hat, hch, hvw,
    hpm, hid, hfo, hd, hra, hwg, hhe, hcg, hk, hrst, hrm, hrf, hcf, hoth, hpk, hcq, hcl0, hQu, hkc,
    hmr, hW, hnk, hki, hnb, hkow, hoids⟩ := hs
  obtain ⟨f', ws', bd', blk, cap, op, args, dest, n, u, hfr', hb', hblk, hkd⟩ := hpf
  rw [hfr] at hfr'
  have e1 := List.cons.inj hfr'
  injection e1.1 with e3
  subst e3; have e2 := e1.2; subst e2
  rw [hb] at hb'; cases hb'
  have htys := hat.tyEq
  obtain ⟨-, -, ⟨blk', c0, i0, hblk', hc0, hi0, hcl, hle, hinv⟩, -⟩ := id hat
  rw [hblk] at hblk'; cases hblk'
  have hst : f.stmt = blk.stmts.size := Nat.le_antisymm hle (Nat.not_lt.mp fun hlt =>
    hk0 fun f' ws' hf' bd' blk' hb' hblk' => by
      rw [hfr] at hf'
      have e4 := List.cons.inj hf'
      injection e4.1 with e5
      subst e5
      rw [hb] at hb'; cases hb'
      rw [hblk] at hblk'; cases hblk'
      exact hlt)
  rw [hst] at hinv
  -- The block ends with a `perform` of `NestFwd`.
  have hnR : ¬ RootT env bd blk.term.kind := fun h => hrt ⟨f, ws, bd, blk, hfr, hb, hblk, .inl h⟩
  obtain ⟨P, hPb, hPre⟩ : ∃ P, P f.block ∧ PreRes env tys bd (ann f.body).2 vk P := by
    rcases hra with h | hab
    · exact h
    · exfalso
      rcases hab.1.not_call hblk hcl (fun _ _ _ _ _ _ e => by rw [hkd] at e; cases e) with h | h
      · rw [hkd] at h; cases h
      · exact hnR h.1
  obtain ⟨hlt, hPn, hnop, hnm, hntm⟩ : f.block < n ∧ P n ∧
      (∀ e, capE env.tys bd cap = some e → NestOp env tys e op) ∧ ¬ HasMulti env ∧
        NoTmFn env := by
    rcases hPre.1 f.block blk hPb hblk with ⟨blk2, _, _, _, _, _, _, hblk2, -, hterm, -⟩ |
        ⟨-, ⟨_, hk', -⟩ | ⟨_, _, _, hk', -⟩ | ⟨hRF, -⟩ | ⟨_, _, _, _, _, _, _, _, hk', -⟩ |
          ⟨cap', op', args', dest', n', u', hk', hlt', hPn', hnop', hnm'⟩ |
          ⟨_, _, _, _, _, _, _, _, _, hk'', -⟩⟩
    · rw [hblk] at hblk2; cases hblk2; rw [hkd] at hterm; cases hterm
    · rw [hkd] at hk'; cases hk'
    · rw [hkd] at hk'; cases hk'
    · exact absurd hRF.1 hnR
    · rw [hkd] at hk'; cases hk'
    · rw [hkd] at hk'; cases hk'
      exact ⟨hlt', hPn', hnop', hnm'⟩
    · rw [hkd] at hk''; cases hk''
  obtain ⟨e, ks, d, hcap, hks, hdE, hbr⟩ :=
    hP.perform f.body bd hB hb f.block blk c0 i0 hblk hc0 hi0 _ op args _ n u hkd
  have hce : capE env.tys bd cap = some e := by rw [htys]; exact capE_of_capAt hcap
  obtain ⟨hstd, ⟨d', od', hd', hod', hmo⟩, hnest⟩ := hnop e hce
  rw [hdE] at hd'; cases hd'
  obtain ⟨l, vk', od, rfl, hkl, hod, -, hcls⟩ : ∃ l vk' od, dest = ⟨l, #[]⟩ ∧
      kindOf tys bd l = some vk' ∧ d.ops[op]? = some od ∧ True ∧
      ∀ (hid : HandlerId) (hd : HandlerDecl), env.prog.handlers[hid]? = some hd →
        hd.effect = e → ∀ p ∈ hd.clauses.toList, p.1 = op →
        ∃ cbb kl, B p.2 ∧ ClauseOk env tys p.2 cbb kl ∧
          (parsOf cbb).map (kindOf tys cbb) = ks.map some ∧
          (ResumeR env tys cbb (ann p.2).2 vk' ∨ RetAbort env tys B (ann p.2).2 cbb) := by
    rcases hbr with ⟨l, vk', od, hdl, hkl, hod, -, hcls⟩ | hF | hRo
    · exact ⟨l, vk', od, hdl, hkl, hod, trivial, hcls⟩
    · rw [hF.1] at hstd; cases hstd
    · rw [hRo.1] at hstd; cases hstd
  rw [hod] at hod'; cases hod'
  -- The run of the terminator up to the arguments: the load of the capability, if any.
  obtain ⟨via, hrun, hinvC⟩ : ∃ via : Option Nat,
      StateT.run (ExceptT.run (execTerm env bd (.Perform cap op args ⟨l, #[]⟩ n u))) s =
        StateT.run (ExceptT.run (args.toList.mapM readOperand >>= fun vs =>
          performRest env e via op vs ⟨l, #[]⟩ n)) s ∧
      FrameInv tys bd s f (c0.run (stmtsOps bd blk blk.stmts.size))
        ((i0.run (stmtsInit blk blk.stmts.size)).run (capOps cap)) := by
    exact perform_cap_run env bd s f ws cap op args ⟨l, #[]⟩ n u e _ _ hfr hinv hvw.vals hcap
  -- The frames below the clause frame and the parked frames.
  have hNlt := NestW.lt n0 hW
  have hLlt : ∀ w ∈ SFrame.code f0 :: (Q ++ .handle i c o :: .code g :: fs), ∀ (y : LocalId)
      (a : Addr), w.cellOf y = some a → a < s.heap.size := by
    intro w hw y a ha
    rcases List.mem_cons.mp hw with rfl | hw
    · obtain ⟨-, -, _, _, _, -, hinv0⟩ := parkedT_inv hpk
      exact addr_lt hinv0 ((cellOf_code _ y a).mp ha)
    · exact hcq.lt w hw y a ha
  have hWL : ∀ w ∈ ws ++ contFrames s,
      w = .clause k ∨ w ∈ N ∨ w ∈ SFrame.code f0 :: (Q ++ .handle i c o :: .code g :: fs) := by
    intro w hw
    rw [hws, hcf, hrf] at hw
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw ⊢
    rcases hw with (h | h | h) | h | (h | h | h)
    · exact .inl h
    · exact .inr (.inr (.inr (.inr (.inr (.inl h)))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr h)))))
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr (.inl h)))
    · exact .inr (.inr (.inr (.inr (.inl h))))
  have hWlt : ∀ w ∈ ws ++ contFrames s, ∀ (y : LocalId) (a : Addr), w.cellOf y = some a →
      a < s.heap.size := by
    intro w hw y a ha
    rcases hWL w hw with rfl | hw' | hw'
    · simp [SFrame.cellOf] at ha
    · exact hNlt w hw' y a ha
    · exact hLlt w hw' y a ha
  have hdis : ∀ w ∈ ws ++ contFrames s, Disj (.code f) w := fun w hw =>
    (List.pairwise_cons.mp hd).1 w ((fresh_rest_mem hws w).mp hw)
  have hlt0 : ∀ a, IsCell s a → a < s.heap.size := by
    rintro a (⟨w, hw, x, hx⟩ | ⟨w, hw, x, hx⟩)
    · rw [hfr] at hw
      rcases List.mem_cons.mp hw with rfl | hw'
      · exact addr_lt hinv ((cellOf_code f x a).mp hx)
      · exact hWlt w (List.mem_append_left _ hw') x a hx
    · rcases List.mem_append.mp hw with hw | hw
      · exact hWlt w (List.mem_append_right _ hw) x a hx
      · exact (hO w hw x a hx).1
  refine (safe_congr _ _ s _ (run_step_code env s f ws bd blk hfr hb hblk)).mpr ?_
  simp only [show ¬ f.stmt < blk.stmts.size by omega, ↓reduceDIte, hkd]
  refine (safe_congr _ _ s _ hrun).mpr ?_
  -- With nested records, the reads of the arguments keep the continuation cell.
  have hKS : Safe (args.toList.mapM readOperand) s fun _ s' => N ≠ [] → KontCell bd s' f k := by
    by_cases hN : N = []
    · exact safe_mono _ _ _ _ (opsKindM_step (O := fun _ => True) _ _ s ks hinvC hks)
        fun _ _ _ h => absurd hN h
    · obtain ⟨⟨kl, t0, a, hkl0, hca, hva⟩, hnbody, hpre, -⟩ := hnb hN
      have hnt := ((hnbody.2.2.2 f.block blk hpre hblk).2 fun ko arg dest n u h => by
        rw [hkd] at h; cases h).2
      rw [hkd] at hnt
      obtain ⟨-, -, -, hargs, -⟩ := hnt
      exact safe_mono _ _ _ _ (opsKindM_keepCell kl a hca _ _ s ks hinvC hks
        fun o ho p hp => hargs o ho p hp kl t0 hkl0)
        fun _ s' he _ => ⟨kl, t0, a, hkl0, hca, by rw [he]; exact hva⟩
  refine safe_bind _ _ s _ _ (safe_and _ _ _ _ (opsKindM_step
    (O := fun b => ∃ a : Addr, IsCellS s a ∧ b ∈ bufsAt s.heap a) args.toList _ s ks hinvC hks) hKS) ?_
  rintro vs s1 ⟨⟨hvs, hinv1, hft⟩, hKS1⟩
  refine safe_performRest env e via op vs ⟨l, #[]⟩ n s1 f hinv1.top _ ?_
  have hs1f : s1.frames = .code f :: ws := by
    obtain ⟨xs, hxs⟩ := hinv1.top
    have htl := hft.2.2.1
    rw [hxs, hfr] at htl
    simp only [List.tail_cons] at htl
    rw [hxs, htl]
  generalize hf1 : ({ f with pending := some ⟨⟨l, #[]⟩, some n⟩ } : Frame) = f1
  have hf1l : f1.lent = f.lent := by rw [← hf1]
  have hw2 : withTop s1 f1 = { s1 with frames := .code f1 :: ws } := by
    unfold withTop; rw [hs1f]
  rw [hw2]
  generalize hs2 : ({ s1 with frames := .code f1 :: ws } : State) = s2
  have hf1h : f1.henv = f.henv := by rw [← hf1]
  have hs2f : s2.frames = .code f1 :: ws := by rw [← hs2]
  cases hfh : findH s2.frames e op f.henv with
  | none =>
    unfold perform findHandler Safe
    simp only [run_bind, run_get, run_pure, hfh]
    exact safe_rootOp env e op vs s2 _ d hdE hstd
  | some tq =>
    obtain ⟨idx, cl, outer⟩ := tq
    obtain ⟨id', c', hmem, hfi, hget, hfind⟩ := findH_some _ e op f.henv idx cl outer hfh
    rw [hs2f, hws] at hfi hget
    simp only [List.findIdx?_cons, isMark, Bool.false_eq_true, ↓reduceIte] at hfi
    obtain ⟨j1, hj1, rfl⟩ := Option.map_eq_some_iff.mp hfi
    obtain ⟨j2, hj2, rfl⟩ := Option.map_eq_some_iff.mp hj1
    obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.mp hj2
    obtain ⟨Qv, c'', o', g', fs', hid', hd', hfs, hQv, hQvu, hh, hsite, hcp, heff, hog, hidl, hlto,
      hWc, hcg'⟩ :=
      chain_find fs.length fs (Nat.le_refl _) g.body g.henv hcg e id' j (hhe ▸ hmem) hj
    subst hfs hQv
    generalize hQf : (SFrame.clause k :: SFrame.code g :: Qv) = Qf
    have hwsQ : ws = Qf ++ .handle id' c'' o' :: .code g' :: fs' := by rw [hws, ← hQf]; rfl
    have hget' := hget
    simp only [List.getElem?_cons_succ, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
      List.getElem?_cons_zero, Option.some.injEq, SFrame.handle.injEq, true_and] at hget'
    obtain ⟨rfl, rfl⟩ := hget'.imp Eq.symm id
    obtain ⟨g0, hcg0, hld0, wg, hwgm, hwgc⟩ := hcp
    have hcm : cl ∈ c' := List.mem_of_find?_eq_some hfind
    have hcm' := mem_siteClauses (hcg0 ▸ hcm)
    have hop : cl.op = op := by simpa using List.find?_some hfind
    obtain ⟨cbb, kl, hBc, hok, hpk', hra'⟩ :=
      hcls hid' hd' hh heff (cl.op, cl.body) hcm'.1 hop
    obtain ⟨hlen, hflat, hargv⟩ := valOks_flat (parsOf cbb) ks vs hpk' hvs
    have hbinds : cl.binds = siteBinds cbb g0 := by
      rw [hcm'.2]; simp only [bodyBinds, hok.body]
    have hld := hld0 _ hcm'.1 cbb hok.body
    have hm : ((env.tys.effects[e]?.bind (·.ops[op]?)).map (·.multi)).getD false = false := by
      simp [hdE, hod, hmo]
    have hdr : s2.frames.drop (Qf.length + 1 + 1) = .code g' :: fs' := by
      rw [hs2f, hwsQ]; simp
    have hlenQ : Qf.length = Qv.length + 1 + 1 := by rw [← hQf]; rfl
    have hfh' : findH s2.frames e op f.henv = some (Qf.length + 1, cl, o') := by
      rw [hfh, hlenQ]
    unfold Safe
    rw [run_perform env tys e op vs f.henv s2 _ cl _ g' fs' cbb kl g0 hfh' hm hbinds hok hlen hdr]
    dsimp only
    -- Facts on the states `s1` and `s2`.
    have hWQ : ∀ w ∈ (Qf ++ SFrame.handle id' c' o' :: SFrame.code g' :: fs'),
        w ∈ ws ++ contFrames s := fun w hw => List.mem_append_left _ (by rw [hwsQ]; exact hw)
    have hdf : ∀ w ∈ (Qf ++ SFrame.handle id' c' o' :: SFrame.code g' :: fs'),
        Disj (.code f) w := fun w hw => hdis w (hWQ w hw)
    have hs1 : s.heap.size ≤ s1.heap.size := hft.1
    have _hcm1 : Calm s s1 := hft.2.2.2.1
    have hcf1 : contFrames s1 = contFrames s := _hcm1.conts.frames
    have hf1c : f1.cells = f.cells := by rw [← hf1]
    have hlt1 : ∀ a, IsCell s1 a → a < s1.heap.size := by
      rintro a (⟨w, hw, y, hy⟩ | ⟨w, hw, y, hy⟩)
      · rw [hs1f] at hw
        rcases List.mem_cons.mp hw with rfl | hw'
        · exact addr_lt hinv1 ((cellOf_code f y a).mp hy)
        · exact Nat.lt_of_lt_of_le (hWlt w (List.mem_append_left _ hw') y a hy) hs1
      · rcases List.mem_append.mp hw with hw | hw
        · rw [hcf1] at hw
          exact Nat.lt_of_lt_of_le (hWlt w (List.mem_append_right _ hw) y a hy) hs1
        · rw [_hcm1.conts.2.2.1] at hw; exact Nat.lt_of_lt_of_le (hO w hw y a hy).1 hs1
    have h21 : ∀ a, IsCell s2 a → IsCell s1 a := fun a h =>
      isCell_same_top (s := s1) (s' := s2) (f := f) (g := f1) ⟨_, hs1f⟩ ⟨_, hs2f⟩ hf1c
        (by rw [hs2f, hs1f]; rfl) h (contsSame_of_eq (by rw [← hs2]) (by rw [← hs2]; rfl) (by rw [← hs2]))
    -- The frame `g'` waits at the `handle`.
    have hWg := hWc cl.body ⟨cl.op, hcm'.1⟩
    obtain ⟨-, -, -, -, -, lg, ng, -, -, -, -, -, -, -, -, hgp, -, -, -, -⟩ := hWg.pos
    -- The entry of the clause frame.
    generalize hSd : performState s2 (Qf.length + 1) false = S
    have hSf : S.frames = .code g' :: fs' := by
      rw [← hSd, performState, hs2f, hwsQ]; simp
    have hSh : S.heap = s1.heap := by rw [← hSd, ← hs2]; rfl
    have hSk : S.kept = s1.kept := by rw [← hSd, ← hs2]; rfl
    have hSc : S.capture = s1.capture := by rw [← hSd, ← hs2]; rfl
    have hSl : S.lins = s1.lins := by rw [← hSd, ← hs2]; rfl
    have hSS : ∀ a, IsCell S a → IsCell s1 a := fun a h =>
      h21 a (by rw [← hSd] at h; exact isCell_performState h)
    have hkS : s2.conts.size < S.conts.size := by rw [← hSd]; simp [performState]
    -- The cells of the site keep their values, so the clause gets good lent cells.
    have hldS : LendOk tys cbb S g0 := hld.keep fun x a hx => by
      have hw : wg ∈ (Qf ++ SFrame.handle id' c' o' :: SFrame.code g' :: fs') :=
        List.mem_append_right _ (List.mem_cons_of_mem _ hwgm)
      have hal := hWlt wg (hWQ wg hw) x a (hwgc x a hx)
      exact keeps_trans (hft.2.1 a hal (fun j hn hj => hdf wg hw j x a (ownCell_code hn hj)
          (hwgc x a hx))
        (fun ⟨a', ha', hm'⟩ => (hinv.own.out a' a ha'.isCell hm').1
          (.inl ⟨wg, by rw [hfr, hwsQ]; exact List.mem_cons_of_mem _ hw, x, hwgc x a hx⟩))).1
        (keeps_of_eq (by rw [hSh]))
    obtain ⟨E1, E2, E3, E4, E5, E6, E7⟩ := clause_entryL env tys S g' fs' _ _ cl.body cbb kl o' vs
      s2.conts.size g0 hSf hgp hok hlen (fun x hx => .inl (hargv x hx))
      (by rw [hSk, hSh]; exact hinv1.ksz)
      (own_cells hinv1.own hSh hSk hSc (fun a h => .inl (hSS a h)) (by apply linsUp_of_eq; rw [hSl])
        (Nat.le_of_lt (by rw [← hSd, ← hs2]; simp [performState])))
      (loose_flat S vs hflat) (fun a h => hSh ▸ hlt1 a (hSS a h)) hkS
      (by rw [← hSd]; exact kmine_performState _ _ _)
      (fun l' hl' => by
        have hm : kindOf tys cbb l' ∈ (parsOf cbb).map (kindOf tys cbb) := List.mem_map_of_mem hl'
        rw [hpk'] at hm
        obtain ⟨kd, -, hkd⟩ := List.mem_map.mp hm
        exact ⟨kd, hkd.symm⟩)
      hldS ⟨wg, hwgm, hwgc⟩
    generalize hk' : s2.conts.size = k' at E1 E2 E3 E4 E5 E6 E7 hkS ⊢
    generalize hR : clauseStateL S g' fs' cl.body cbb kl o' vs k' g0 = R at E1 E2 E3 E4 E5 E6 E7 ⊢
    generalize hG : cFrameL cl.body cbb o' kl (argCells cbb vs S) g0 = G at E1 E4 E7
    have hRf : R.frames = .code G :: .clause k' :: .code g' :: fs' := by rw [← hR, ← hG]; rfl
    have hGb : G.body = cl.body := by rw [← hG]; simp [cFrameL, cFrame]
    have hGh : G.henv = o' := by rw [← hG]; simp [cFrameL, cFrame]
    have hGv : G.views = [] := by
      rw [← hG]; simp [cFrameL, cFrame, envViews_plain hok.isEnv]
    have hRS : R.conts = S.conts ∧ R.nextId = S.nextId ∧ schedView R = schedView S ∧
        R.flow = S.flow := by
      obtain ⟨h, st, kk, cc, e⟩ := argCells_shape cbb vs S
      refine ⟨E6, ?_, ?_, ?_⟩ <;> rw [← hR] <;> simp only [clauseStateL, clauseState, allocState, e] <;> rfl
    have hSn : S.nextId = s1.nextId ∧ schedView S = schedView s1 ∧ S.flow = s1.flow := by
      rw [← hSd, ← hs2]; exact ⟨rfl, rfl, rfl⟩
    have hRc : R.conts = s1.conts.push
        { multi := false, st := .fresh, frames := .code f1 :: (Qf ++ [.handle id' c' o']), owner := s1.cur } := by
      rw [hRS.1, ← hSd, ← hs2, hwsQ]
      simp [performState, List.take_append, List.take_of_length_le (Nat.le_succ Qf.length)]
    have hRcur : R.cur = s1.cur := cur_of_view (hRS.2.2.1.trans hSn.2.1)
    have hkmR1 : KMineUp s1 R := (kmineA_push hRc (fun _ => rfl) fun h => absurd rfl h).up hRcur
    have hkmR : KMineUp s R := KMineUp.trans _hcm1.conts.kmine hkmR1 (Nat.le_of_eq _hcm1.conts.size.symm)
    have hkmAR : KMineAll s R :=
      KMineAll.trans _hcm1.conts.kmineA (kmineA_push hRc (fun _ => rfl) fun h => absurd rfl h) (Nat.le_of_eq _hcm1.conts.size.symm)
        _hcm1.conts.2.2.2
    have hRn : s.nextId ≤ R.nextId := by rw [hRS.2.1, hSn.1]; exact _hcm1.2.2.2
    have hscR1 : ScopesKeep s1 R :=
      (ScopesKeep.of_view hSn.2.1).trans (ScopesKeep.of_view hRS.2.2.1)
    have hscR : ScopesKeep s R := _hcm1.scopesLe.trans hscR1
    have hszR : s.sims.size ≤ R.sims.size := by
      rw [sims_of_view hRS.2.2.1, sims_of_view hSn.2.1]; exact _hcm1.simsLe
    have hrtR : RootOf R = RootOf s := by
      rw [rootOf_of_view hRS.2.2.1, rootOf_of_view hSn.2.1, _hcm1.rootOf]
    have hold : ∀ a, a < s1.heap.size → R.heap[a]? = s1.heap[a]? ∧
        R.kept.getD a false = s1.kept.getD a false ∧
        R.capture.getD a false = s1.capture.getD a false := by
      intro a ha
      have := E3 a (by rw [hSh]; exact ha)
      rw [hSh, hSk, hSc] at this
      exact this
    have hs1R : s1.heap.size ≤ R.heap.size := hSh ▸ E2
    have hO1 : ∀ a, IsCell s a → ¬ ∃ a' : Addr, IsCellS s a' ∧ a ∈ bufsAt s.heap a' :=
      fun a ha ⟨a', ha', hm⟩ => (hinv.own.out a' a ha'.isCell hm).1 ha
    have hO2 : ∀ b, (∃ a' : Addr, IsCellS s a' ∧ b ∈ bufsAt s.heap a') →
        s.capture.getD b false = false := fun b ⟨a', ha', hm⟩ => hinv.own.capB a' b ha'.isCell hm
    have hcell : ∀ w ∈ ws ++ contFrames s, ∀ (y : LocalId) (a : Addr), w.cellOf y = some a →
        IsCell s a := by
      intro w hw y a ha
      rcases List.mem_append.mp hw with hw | hw
      · exact .inl ⟨w, by rw [hfr]; exact List.mem_cons_of_mem _ hw, y, ha⟩
      · exact .inr ⟨w, park_of_cont hw, y, ha⟩
    -- A cell of a frame below or of a parked frame keeps its value or its shape.
    have hbelow : ∀ w ∈ ws ++ contFrames s, ∀ (y : LocalId) (a : Addr), w.cellOf y = some a →
        Keeps s R a ∧ R.kept.getD a false = s.kept.getD a false := by
      intro w hw y a ha
      have hal := hWlt w hw y a ha
      have hnf' : ∀ j : LocalId, j ∉ f.lent → f.cells[j]? ≠ some (some a) :=
        fun j hn hj => hdis w hw j y a (ownCell_code hn hj) ha
      obtain ⟨hk1, hk2, -⟩ := hft.2.1 a hal hnf' (hO1 a (hcell w hw y a ha))
      obtain ⟨hk3, hk4, -⟩ := hold a (Nat.lt_of_lt_of_le hal hs1)
      exact ⟨keeps_trans hk1 (keeps_of_eq hk3), hk4.trans hk2⟩
    -- A capture cell keeps its value and its flag.
    have hcapk : ∀ a : Addr, s.capture.getD a false = true →
        Keeps s R a ∧ R.capture.getD a false = true := by
      intro a hca
      obtain ⟨hk1, hc1⟩ := foot_capture hinv.own hfr hO2 hft a hca
      obtain ⟨hk3, -, hk5⟩ := hold a (Nat.lt_of_lt_of_le (lt_of_capture hinv.own hca) hs1)
      exact ⟨keeps_trans hk1 (keeps_of_eq hk3), hk5.trans hc1⟩
    have hksR : R.kept.size ≤ R.heap.size := E1.ksz
    have hcfR : contFrames R = contFrames s ++ .code f1 :: (Qf ++ [.handle id' c' o']) := by
      rw [← hcf1]
      unfold contFrames
      rw [hRc, hRcur, Array.toList_push, List.flatMap_append]
      simp [freshFrT, freshFr]
    have hRl : R.lins = s1.lins := E5.trans hSl
    have hk1 : k' = s1.conts.size := by rw [← hk', ← hs2]
    have hsubW : ∀ w ∈ ws ++ contFrames s, w ∈ R.frames ∨ w ∈ contFrames R := by
      intro w hw
      rw [hRf, hcfR]
      rcases List.mem_append.mp hw with hw | hw
      · rw [hwsQ] at hw
        simp only [List.mem_append, List.mem_cons] at hw ⊢
        rcases hw with hw | hw | hw | hw
        · exact .inr (.inr (.inr (.inl hw)))
        · exact .inr (.inr (.inr (.inr (.inl hw))))
        · exact .inl (.inr (.inr (.inl hw)))
        · exact .inl (.inr (.inr (.inr hw)))
      · exact .inr (List.mem_append_left _ hw)
    have hlkW : ∀ w ∈ ws ++ contFrames s, ∀ (y : LocalId) (a : Addr), w.cellOf y = some a →
        LinKeepAt s R a :=
      fun w hw y a ha => linKeep_below hfr hft.2.2.2.2 hRl hw ha
        (hWlt w hw y a ha) (fun j hn hj => hdis w hw j y a (ownCell_code hn hj) ha)
        (hO1 a (hcell w hw y a ha))
    have hctR : s.conts.size ≤ R.conts.size := by
      rw [hRc, Array.size_push, _hcm1.conts.size]; exact Nat.le_succ _
    have hgrow : ContsGrow s R := by
      refine ⟨hctR, fun j r0 hr0 => ?_, hRcur.trans _hcm1.conts.2.2.2⟩
      obtain ⟨r1, hr1, hs1'⟩ := _hcm1.conts.2.1 j r0 hr0
      have hlt' : j < s1.conts.size := lt_of_getElem? hr1
      refine ⟨r1, ?_, hs1'⟩
      rw [hRc, Array.getElem?_push]; simp [Nat.ne_of_lt hlt', hr1]
    have hkmAR : KMineAll s R :=
      KMineAll.trans _hcm1.conts.kmineA (kmineA_push hRc (fun _ => rfl) fun h => absurd rfl h) (Nat.le_of_eq _hcm1.conts.size.symm)
        _hcm1.conts.2.2.2
    have hkmR : KMineUp s R := hkmAR.up hgrow.2.2
    have hcdR : ∀ j h, ClauseDone s j h → ClauseDone R j h := fun j h hj => hj.keepG hgrow
    have hfc := (frag_unique hP cl.body cbb hBc hok.body).1
    have hf1b : f1.body = f.body := by rw [← hf1]
    have hfle : ∀ (l' : LocalId) (a : Addr), f.cells[l']? = some (some a) → a < s1.heap.size :=
      fun l' a ha => addr_lt hinv1 ha
    -- The frame parked at the `perform`.
    have hpkF : FrameInv tys bd { R with frames := .code f1 :: ws } f1
        (c0.run (stmtsOps bd blk blk.stmts.size))
        ((i0.run (stmtsInit blk blk.stmts.size)).run (blk.term.kind.initOps bd.ret)) := by
      have hown' : OwnInv { R with frames := .code f :: ws } := by
        refine own_cells E1.own rfl rfl rfl (fun a ha => .inl ?_) (linsUp_of_eq rfl)
        rcases ha with ⟨w, hw, y, hy⟩ | ⟨w, hw, y, hy⟩
        · rcases List.mem_cons.mp hw with rfl | hw
          · exact .inr ⟨.code f1, park_of_cont (by rw [hcfR]; simp), y, by
              rw [cellOf_code] at hy ⊢; rw [hf1c]; exact hy⟩
          · rcases hsubW w (List.mem_append_left _ hw) with h | h
            · exact .inl ⟨w, h, y, hy⟩
            · exact .inr ⟨w, park_of_cont h, y, hy⟩
        · exact .inr ⟨w, hw, y, hy⟩
      have h1 := inv_keep (s' := { R with frames := .code f :: ws }) (hkm := (kmineA_push hRc (fun _ => rfl) fun h => absurd rfl h).up hRcur)
        (hbs := fun _ a y ha hy => (hold y (hinv1.own.out a y ha hy).2.1).1) hinv1 ⟨_, rfl⟩
        (fun l' a ha => ⟨keeps_of_eq (hold a (hfle l' a ha)).1, (hold a (hfle l' a ha)).2.1⟩) hksR
        (by rw [hs1f])
        (fun w hw l' b hb => keeps_of_eq (hold b (Nat.lt_of_lt_of_le
          (hWlt w (List.mem_append_left _ (by rw [hs1f] at hw; exact hw)) l' b hb) hs1)).1)
        hown'
        (fun a hc => ⟨keeps_of_eq (hold a (lt_of_capture hinv1.own hc)).1, by
          show R.capture.getD a false = true
          rw [(hold a (lt_of_capture hinv1.own hc)).2.2]; exact hc⟩)
        (fun _ _ _ => linKeepAt_of_eq hRl)
        (by show s1.conts.size ≤ R.conts.size; rw [hRc]; simp) hscR1
        (hot := fun _ => othersHold_of_heap (fun b hb => schedView_forkHeld (hRS.2.2.1.trans hSn.2.1) b hb)
          (fun y hy => (hold y hy).1))
      have hf1e : f1.copyEnvs = f.copyEnvs := by rw [← hf1]
      have hf1v : f1.views = f.views := by rw [← hf1]
      have hio : (i0.run (stmtsInit blk blk.stmts.size)).run
          (TermKind.initOps bd.ret (TermKind.Perform cap op args ⟨l, #[]⟩ n u)) =
          ((i0.run (stmtsInit blk blk.stmts.size)).run (capOps cap)).run
            (List.flatMap Operand.initOps args.toList) := by
        cases cap <;> simp only [TermKind.initOps, capOps, operandsInit, run_append, List.nil_append] <;> rfl
      rw [hkd, hio]
      exact inv_move h1 ⟨_, rfl⟩ hf1c hf1e hf1v rfl rfl rfl rfl rfl (contsSame_of_eq rfl) hf1h
    have hIn : ∀ w ∈ ws ++ contFrames s, w ∈ s.frames ++ contFrames s := fun w hw => by
      rw [hfr]
      rcases List.mem_append.mp hw with hw | hw
      · exact List.mem_append_left _ (List.mem_cons_of_mem _ hw)
      · exact List.mem_append_right _ hw
    have hfIn : SFrame.code f ∈ s.frames ++ contFrames s := by
      rw [hfr]; exact List.mem_append_left _ List.mem_cons_self
    -- The timeout marks: the frames of the new continuation were frames of the stack.
    have hmf : MarkFrom s R := by
      have hRx : R.expired = s.expired :=
        congrArg (fun v => v.2.2.2.2.2.2.2.2) (hRS.2.2.1.trans (hSn.2.1.trans _hcm1.1))
      refine markFrom_sub (fun w hw => ?_) (fun x hx => .inl (by rw [hRx]; exact hx))
      rcases List.mem_append.mp hw with hw | hw
      · rw [hRf] at hw
        rcases List.mem_cons.mp hw with rfl | hw
        · exact .inl rfl
        rcases List.mem_cons.mp hw with rfl | hw
        · exact .inl rfl
        exact .inr (hIn w (List.mem_append_left _ (by
          rw [hwsQ]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hw))))
      · rw [hcfR] at hw
        rcases List.mem_append.mp hw with hw | hw
        · exact .inr (hIn w (List.mem_append_right _ hw))
        rcases List.mem_cons.mp hw with rfl | hw
        · exact .inl rfl
        rcases List.mem_append.mp hw with hw | hw
        · exact .inr (hIn w (List.mem_append_left _ (by rw [hwsQ]; exact List.mem_append_left _ hw)))
        · simp only [List.mem_singleton] at hw
          subst hw
          exact .inl rfl
    have hOS : OthersStep s R := by
      refine ⟨othersKept_of_foot hfr hO (notBuf_of_own hinv.own) hft
        (fun a h _ => ⟨(hold a h).1, (hold a h).2.1⟩) hRl hinv.own (notTaskBuf_of_own hinv.own hO) (fun b h _ => (hold b h).1),
        fun w hw y a hy => ?_, ⟨hcapk, hctR, hRn,
        hcdR, hscR, hszR, _hcm1.conts.templEq.trans (templEq_push hRc rfl hRcur.symm hRcur), hkmAR⟩, hmf⟩
      rcases List.mem_append.mp hw with hw | hw
      · rw [hRf] at hw
        rcases List.mem_cons.mp hw with rfl | hw
        · rcases E4 y a ((cellOf_code G y a).mp hy) with ⟨-, hge⟩ | ⟨-, x, hx⟩
          · rw [hSh] at hge
            exact .inr (Nat.le_trans hs1 hge)
          · exact .inl ⟨wg, hIn wg (List.mem_append_left _ (by
              rw [hwsQ]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hwgm))), x,
              hwgc x a hx⟩
        rcases List.mem_cons.mp hw with rfl | hw
        · simp [SFrame.cellOf] at hy
        · exact .inl ⟨w, hIn w (List.mem_append_left _ (by
            rw [hwsQ]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hw))), y, hy⟩
      · rw [hcfR] at hw
        rcases List.mem_append.mp hw with hw | hw
        · exact .inl ⟨w, hIn w (List.mem_append_right _ hw), y, hy⟩
        rcases List.mem_cons.mp hw with rfl | hw
        · exact .inl ⟨.code f, hfIn, y, (cellOf_code f y a).mpr (hf1c ▸ (cellOf_code f1 y a).mp hy)⟩
        · rcases List.mem_append.mp hw with hw | hw
          · exact .inl ⟨w, hIn w (List.mem_append_left _ (by
              rw [hwsQ]; exact List.mem_append_left _ hw)), y, hy⟩
          · simp only [List.mem_singleton] at hw
            subst hw
            simp [SFrame.cellOf] at hy
    -- The old record `k` and the facts of its frames.
    have hnRA : ¬ RetAbort env tys B (ann f.body).2 bd := fun hab => by
      rcases hab.1.not_call hblk hcl (fun _ _ _ _ _ _ e => by rw [hkd] at e; cases e) with h | h
      · rw [hkd] at h; cases h
      · exact hnR h.1
    obtain ⟨hpk0, hpkI⟩ := hpk.resolve_right fun h => hnRA h.2
    have hmr0 : r.multi = false := hrm.resolve_right fun h => hnm h.1
    obtain ⟨rR, hkR, hsR⟩ := hgrow.2.1 k r hk
    have hstR : rR.st = .fresh := by
      rcases hsR.2.2 with e | ⟨hne, -⟩
      · rw [e, hrst]
      · exact absurd hrst hne
    have hfk : FreshK R k := ⟨rR, hkR, hstR, hsR.2.2.2.trans (hkow.trans hgrow.2.2.symm)⟩
    have hklt : k < s.conts.size := lt_of_getElem? hk
    have hkk : k ≠ k' := by rw [hk1, _hcm1.conts.size]; omega
    have hmem0 : ∀ w ∈ SFrame.code f0 :: (Q ++ SFrame.handle i c o :: SFrame.code g :: (Qv ++ SFrame.handle id' c' o' :: SFrame.code g' :: fs')),
        w ∈ ws ++ contFrames s := by
      intro w hw
      rcases List.mem_cons.mp hw with rfl | hw
      · exact List.mem_append_right _ (by rw [hcf, hrf]; simp)
      rcases List.mem_append.mp hw with hw | hw
      · exact List.mem_append_right _ (by rw [hcf, hrf]; simp [hw])
      rcases List.mem_cons.mp hw with rfl | hw
      · exact List.mem_append_right _ (by rw [hcf, hrf]; simp)
      · exact List.mem_append_left _ (by rw [hws]; exact List.mem_cons_of_mem _ hw)
    have hmemN : ∀ w ∈ N ++ r.frames ++ SFrame.code g :: (Qv ++ SFrame.handle id' c' o' :: SFrame.code g' :: fs'), w ∈ ws ++ contFrames s := by
      intro w hw
      rcases List.mem_append.mp hw with hw | hw
      · exact List.mem_append_right _ (by rw [hcf]; exact hw)
      · exact List.mem_append_left _ (by rw [hws]; exact List.mem_cons_of_mem _ hw)
    have hmemG : ∀ w ∈ SFrame.code g :: (Qv ++ SFrame.handle id' c' o' :: SFrame.code g' :: fs'), w ∈ ws ++ contFrames s := fun w hw =>
      List.mem_append_left _ (by rw [hws]; exact List.mem_cons_of_mem _ hw)
    have hmemF : ∀ w ∈ (Qv ++ SFrame.handle id' c' o' :: SFrame.code g' :: fs'), w ∈ ws ++ contFrames s := fun w hw =>
      hmemG w (List.mem_cons_of_mem _ hw)
    have hgfs : SFrame.code g :: (Qv ++ SFrame.handle id' c' o' :: SFrame.code g' :: fs') =
        (SFrame.code g :: (Qv ++ [SFrame.handle id' c' o'])) ++ (SFrame.code g' :: fs') := by simp
    have hobR : OthersHoldB s R := othersHoldB_of_view hinv.own hOS.1
      (hRS.2.2.1.trans (hSn.2.1.trans _hcm1.1))
      ((heldFrames_push hRc hRcur.symm hRcur).trans _hcm1.conts.held)
    have hpkR := parked_keep (hob := hobR) (hkm := hkmR) f0 _ vk hpk0 (fun w hw => hbelow w (hmem0 w hw)) hcapk hksR E1.own
      (fun w hw => hsubW w (hmem0 w hw)) (fun w hw => hlkW w (hmem0 w hw)) hctR hscR
      (fun _ _ _ h => h.keepG hgrow)
    have hcqR := hcq.keep (hob := hobR) (hkm := hkmR) (fun w hw => hbelow w (hmem0 w (List.mem_cons_of_mem _ hw))) hcapk hksR
      E1.own (fun w hw => hsubW w (hmem0 w (List.mem_cons_of_mem _ hw)))
      (fun w hw => hlkW w (hmem0 w (List.mem_cons_of_mem _ hw))) hctR hRn hcdR hscR
      (hcq.rootFits_re (.inl hrtR)) hszR fun _ _ _ h => h.keepG hgrow
    have hWR := NestW.keep (hob := hobR) n0 hW (fun w hw => hbelow w (hmemN w hw)) hcapk hksR E1.own
      (fun w hw => hsubW w (hmemN w hw)) (fun w hw => hlkW w (hmemN w hw)) hgrow hRn hscR
      (.inl hrtR) hszR
    have hwgR := waits_keep (hob := hobR) (hkm := hkmR) g _ f.body hwg (fun w hw => hbelow w (hmemG w hw)) hcapk hksR E1.own
      (fun w hw => hsubW w (hmemG w hw)) (fun w hw => hlkW w (hmemG w hw)) hctR hscR
    have hcgR := chain_keep (hob := hobR) (hkm := hkmR) _ g.body g.henv hcg (fun w hw => hbelow w (hmemF w hw)) hcapk hksR
      E1.own (fun w hw => hsubW w (hmemF w hw)) (fun w hw => hlkW w (hmemF w hw)) hctR hRn hcdR
      hscR (fun h => h.of_eq hrtR) hszR
    have hf1k : f1.block = f.block := by rw [← hf1]
    have hf1s : f1.stmt = f.stmt := by rw [← hf1]
    have hf1v : f1.views = f.views := by rw [← hf1]
    have hf1p : f1.pending = some ⟨⟨l, #[]⟩, some n⟩ := by rw [← hf1]
    have hf1ch : f1.chain = false := by rw [← hf1]; exact hch
    have hpn : pendNext f1 = n := by simp [pendNext, hf1p]
    have hKR : N ≠ [] → KontCell bd R f1 k := fun hN => by
      obtain ⟨kl, t0, a, hkl0, hca, hva⟩ := hKS1 hN
      refine ⟨kl, t0, a, hkl0, by rw [hf1c]; exact hca, ?_⟩
      rw [(hold a (lt_of_getElem? hva)).1]; exact hva
    have hdf1 : ∀ w, Disj (.code f) w → Disj (.code f1) w := fun w h l₁ l₂ a h₁ h₂ =>
      h l₁ l₂ a (ownCell_same hf1c hf1l h₁) h₂
    have hd1 : List.Pairwise Disj (.code f1 :: .clause k :: (contFrames s ++ .code g :: (Qv ++ SFrame.handle id' c' o' :: SFrame.code g' :: fs'))) :=
      List.pairwise_cons.mpr ⟨fun w hw => hdf1 w ((List.pairwise_cons.mp hd).1 w hw),
        (List.pairwise_cons.mp hd).2⟩
    have hQ1 : Qf ++ [SFrame.handle id' c' o'] =
        SFrame.clause k :: SFrame.code g :: (Qv ++ [SFrame.handle id' c' o']) := by rw [← hQf]; rfl
    obtain ⟨cbb2, hb2, hNB⟩ := hnest hid' hd' hh heff (cl.op, cl.body) hcm'.1 hop
    rw [hok.body] at hb2; cases hb2
    have hmemW : ∀ w ∈ SFrame.code g' :: fs', w ∈ ws ++ contFrames s := fun w hw =>
      List.mem_append_left _ (by rw [hwsQ]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hw))
    have hmemW' : ∀ w ∈ fs', w ∈ ws ++ contFrames s := fun w hw =>
      hmemW w (List.mem_cons_of_mem _ hw)
    have hGe : G.block = cbb.entry := by rw [← hG]; simp [cFrameL, cFrame]
    refine ⟨⟨⟨G, .clause k' :: .code g' :: fs', cbb, k',
      (⟨false, .fresh, .code f1 :: (Qf ++ [.handle id' c' o']), s1.cur⟩ : ContRec), f1, Qf, id', c', o', g',
      fs', vk', contFrames s, k :: ids, n0 + 1,
      hRf, rfl, hGb ▸ hBc, hGb ▸ hok.body, ?_, by rw [← hG]; simp [cFrameL, cFrame],
      viewsOk_nil hGv hok.isEnv, (.inr fun l' c hl' => by rw [hGv] at hl'; cases hl'),
      (fun p hp => by
        rw [hGh] at hp; exact Nat.lt_of_lt_of_le (Nat.lt_trans (hlto p hp) hidl) hRn),
      by rw [← hG]; simp [cFrameL, cFrame], ?_, (by
        rcases hra' with ⟨P', hp, hpr⟩ | h
        · exact .inl ⟨P', by rw [hGe]; exact hp, by rw [hGb]; exact hpr⟩
        · exact .inr (by rw [hGb]; exact h)), ?_,
      hGh.trans hog, ?_, ?_, rfl, .inl rfl, rfl, hcfR, ?_, ?_, ?_,
      ⟨cl, hcm, hGb.symm⟩, ?_, fun _ => E7, fun _ => .inr E7, ?_, ?_, ?_,
      fun _ => ⟨E7, hNB, by rw [hGe]; exact hNB.2.2.1, hnm, hntm⟩, hRcur.symm,
      ((OwnedIds.cons hk hkow hoids).keep _hcm1.conts).push hRc hRcur.symm hRcur⟩, ?_⟩, hOS⟩
    · -- The frame of the clause at its entry.
      rw [hGb]
      exact at_entryCI env tys cbb _ _ R G _ _ (hGb ▸ hok.body) (hGb ▸ hok.reg) htys hfc
        (by rw [← hG]; simp [cFrameL, cFrame]) (by rw [← hG]; simp [cFrameL, cFrame]) hok.entry
        (fun t ht => sub_cEntryC hok ht) (fun t ht => sub_cEntryI hok ht) (fun l hk hne => by
          rw [cEntryC, has_upOps cbb _ (size_cEntryC0 cbb kl)]
          cases hu : upOf cbb l with
          | some x =>
            obtain ⟨-, a, ha⟩ := hld.site l x hu
            obtain ⟨kd, -, hkd, -, -⟩ := hld.val l x a hu ha
            rw [tskOf_of_kind hkd] at hk; cases hk
          | none =>
            simp only [Option.isSome_none, Bool.false_or]
            rw [cEntryC0]; exact entryCRun_noTsk (entryLocals_noKont cbb) hfc.tentry
              (tskOf_of_kont hok.kind) l hk hne) E1
    · -- No two frames have a cell in common.
      rw [hcfR]
      have hT : List.Pairwise Disj (contFrames s ++ .code f1 :: .clause k ::
          (.code g :: (Qv ++ SFrame.handle id' c' o' :: SFrame.code g' :: fs'))) := by
        refine pairwise_disj_move hd hdf1 (fun x hx l₁ l₂ a h₁ h₂ => ?_)
          (fun x _ l₁ l₂ a _ h₂ => by simp [SFrame.cellOf] at h₂)
        have h₂' : f.cells[l₂]? = some (some a) := hf1c ▸ (cellOf_code f1 l₂ a).mp h₂
        by_cases hl : l₂ ∈ f.lent
        · obtain ⟨-, a', ha', w, hw, l', hl'⟩ := hinv.lent l₂ hl
          rw [h₂'] at ha'; cases ha'
          rw [hfr, hws] at hw
          simp only [List.tail_cons] at hw
          rcases List.mem_cons.mp hw with rfl | hw
          · simp [SFrame.cellOf] at hl'
          · exact (List.pairwise_append.mp (List.pairwise_cons.mp
              (List.pairwise_cons.mp hd).2).2).2.2 x hx w hw l₁ l' a h₁ hl'
        · exact (List.pairwise_cons.mp hd).1 x (List.mem_cons_of_mem _
            (List.mem_append_left _ hx)) l₂ l₁ a (ownCell_code hl h₂') (ownCell_cellOf h₁)
      have e : (contFrames s ++ SFrame.code f1 :: (Qf ++ [SFrame.handle id' c' o'])) ++
          (SFrame.code g' :: fs') = contFrames s ++ .code f1 :: .clause k :: (.code g :: (Qv ++ SFrame.handle id' c' o' :: SFrame.code g' :: fs')) := by
        rw [hQ1]; simp
      rw [e]
      have hold' : ∀ w ∈ contFrames s ++ .code f1 :: .clause k :: (.code g :: (Qv ++ SFrame.handle id' c' o' :: SFrame.code g' :: fs')),
          ∀ (y : LocalId) (a : Addr), w.cellOf y = some a → a < s1.heap.size := by
        intro w hw y a ha
        rcases List.mem_append.mp hw with hw | hw
        · exact Nat.lt_of_lt_of_le (hWlt w (List.mem_append_right _ hw) y a ha) hs1
        rcases List.mem_cons.mp hw with rfl | hw
        · exact hfle y a (hf1c ▸ (cellOf_code _ y a).mp ha)
        · exact Nat.lt_of_lt_of_le (hWlt w (List.mem_append_left _ (by rw [hws]; exact hw)) y a ha)
            hs1
      refine List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨?_, hT⟩⟩
      · intro w hw l₁ l₂ a h₁ h₂
        obtain ⟨hno, hc₁⟩ := ownCell_code_inv h₁
        have hge : s1.heap.size ≤ a := by
          rcases E4 l₁ a hc₁ with ⟨-, hge⟩ | ⟨hm, -⟩
          · rw [hSh] at hge; exact hge
          · exact absurd hm hno
        rcases List.mem_cons.mp hw with rfl | hw
        · simp [SFrame.cellOf] at h₂
        · exact absurd (hold' w hw l₂ a h₂) (Nat.not_lt.mpr hge)
      · intro w _ l₁ l₂ a h₁ _
        simp [SFrame.ownCell] at h₁
    · -- The frame `g'` waits for the clause body.
      rw [hGb]
      exact waits_keep (hob := hobR) (hkm := hkmR) g' fs' cl.body hWg (fun w hw => hbelow w (hmemW w hw)) hcapk hksR E1.own
        (fun w hw => hsubW w (hmemW w hw)) (fun w hw => hlkW w (hmemW w hw)) hctR hscR
    · exact chain_keep (hob := hobR) (hkm := hkmR) fs' g'.body g'.henv hcg' (fun w hw => hbelow w (hmemW' w hw)) hcapk hksR
        E1.own (fun w hw => hsubW w (hmemW' w hw)) (fun w hw => hlkW w (hmemW' w hw))
        hctR hRn hcdR hscR (fun h => h.of_eq hrtR) hszR
    · rw [hRc, Array.getElem?_push, hk1]; simp
    · -- The other records.
      intro j r'' hj hji hr'' ho
      have hj' : j ≠ s1.conts.size := hk1 ▸ hj
      rw [hRc, Array.getElem?_push] at hr''
      simp only [hj', ↓reduceIte] at hr''
      exact _hcm1.conts.settled_back hr'' (by rw [hRcur] at ho; exact ho) fun r0 hr0 ho0 =>
        hoth j r0 (fun h => hji (h ▸ List.mem_cons_self ..))
          (fun h => hji (List.mem_cons_of_mem _ h)) hr0 ho0
    · -- The frame `f1` is parked at the `perform`.
      refine .inl ⟨⟨fun bd' hb' => ?_, hf1b ▸ hB, by rw [← hf1]; exact hfo,
        .inr ⟨k, .code g :: (Qv ++ SFrame.handle id' c' o' :: SFrame.code g' :: fs'), by rw [← hQf]; rfl, hfk⟩,
        by rw [← hf1]; exact hP.erefW hB hb hblk hc0 hi0 hcl (by rw [hkd]; rfl) (by rw [hkd]; rfl) (by rw [hkd]; rfl),
        bd, blk, c0, i0, cap, op, args, l, n, u,
        hf1b ▸ hb, hf1k ▸ hblk, hf1b ▸ hf1k ▸ hc0, hf1b ▸ hf1k ▸ hi0, hcl, hf1s.trans hst, hkd, hf1p,
        hf1ch, hkl, by rw [← hwsQ]; exact hpkF⟩, fun p hp => Nat.lt_of_lt_of_le (hid p (hf1h ▸ hp)) hRn⟩
      rw [hf1b, hb] at hb'; cases hb'
      rw [← hwsQ]
      exact views_keep (hot := fun _ => hobR) hvw hf1v (fun l' a h => .inl ⟨l', hf1c ▸ h⟩)
        (fun w hw y a hy => (hbelow w (List.mem_append_left _ hw) y a hy).1) hcapk
    · -- The frames below `f1`: the clause frame `f` waits at the mark of `k`.
      have hcb : ClauseBody env f.body := by
        obtain ⟨cl0, hcl0m, hcl0b⟩ := hcl0
        exact hcl0b ▸ chainF_clauseBody hcq hQu cl0 hcl0m
      refine .inr ⟨k, g, (Qv ++ SFrame.handle id' c' o' :: SFrame.code g' :: fs'), by rw [← hQf]; simp, by rw [hf1b]; exact hwgR, hfk,
        hf1h.trans hhe, hcgR, by rw [hf1b]; exact hcb⟩
    · intro w hw
      rw [← hQf] at hw
      rcases List.mem_cons.mp hw with rfl | hw
      · rfl
      rcases List.mem_cons.mp hw with rfl | hw
      · rfl
      · exact hQvu w hw
    · -- The record `k` is nested in the frames of `k'`.
      refine .inr ⟨f1, k, .code g :: (Qv ++ [.handle id' c' o']), rR, f0, Q, i, c, o, N, ids, vk,
        bd, by show _ = _; rw [hQ1], hkR, hstR, hsR.2.1.trans hmr0, hsR.1.trans hrf,
        by rw [hsR.1]; exact hcf, rfl, hki, ?_, by rw [hf1b]; exact hb,
        ⟨P, by rw [hpn]; exact hPn, by rw [hf1b]; exact hPre⟩, ?_, ?_, ?_, ?_,
        by rw [hf1b]; exact hcl0, hQu, hnk,
        fun hN => ⟨hKR hN, (hnb hN).2.1, hf1k ▸ (hnb hN).2.2.1⟩, by rw [hpn, hf1k]; exact hlt,
        fun x hx => ?_⟩
      · rw [hsR.1, ← hgfs]; exact hWR
      · have e : N ++ r.frames ++ (SFrame.code g :: (Qv ++ [SFrame.handle id' c' o'])) ++
            (SFrame.code g' :: fs') = contFrames s ++ .code g :: (Qv ++ SFrame.handle id' c' o' :: SFrame.code g' :: fs') := by rw [hcf]; simp
        rw [hsR.1, e]; exact hd1
      · rw [← hgfs]; exact hpkR
      · intro p hp; exact Nat.lt_of_lt_of_le (hpkI p hp) hRn
      · rw [← hgfs]; exact hcqR
      · -- The mark at the head of `Q` is a nested record or a record that is not fresh.
        rcases hcq with hch | ⟨x', g2, fs2, e, -, hfx, -⟩
        · cases Q with
          | nil => cases hx
          | cons w Q' =>
            simp only [List.head?_cons, Option.some.injEq] at hx
            subst hx
            obtain ⟨r0, hr0, hst0⟩ := chain_clause_nf hch
            obtain ⟨r1, hr1, -, -, hs1⟩ := hgrow.2.1 x r0 hr0
            refine .inr ⟨r1, hr1, ?_⟩
            rcases hs1 with e | ⟨-, e⟩
            · rw [e]; exact hst0
            · rw [e]; intro h; cases h
        · have hx' := head_of_handle e
          rw [hx] at hx'
          simp only [Option.some.injEq, SFrame.clause.injEq] at hx'
          subst hx'
          by_cases hxi : x ∈ ids
          · exact .inl hxi
          · exfalso
            obtain ⟨r0, hr0, hst0, ho0⟩ := hfx
            exact (hoth x r0 (fun e' => hnk (by rw [hx, e'])) hxi hr0 (.inr ho0)).1 hst0
    · rw [← hQf]
      simp only [List.head?_cons, ne_eq, Option.some.injEq, SFrame.clause.injEq]
      exact hkk
    · intro j hj
      rw [hk1, _hcm1.conts.size]
      rcases List.mem_cons.mp hj with rfl | hj
      · exact hklt
      · exact Nat.lt_trans (hki j hj) hklt
    · refine _hcm1.still.trans ⟨?_, ?_⟩
      · rw [hRS.2.2.1, hSn.2.1]
      · rw [hRS.2.2.2, hSn.2.2]

/-- The main theorem of stage M5: a step of a stack of frames of the fragment has no
UB and keeps the stack invariant, but at the end of the task: the `Return` of the last
frame, or the end of an unwinding of the task. The step keeps the cells of the other
tasks (M10 part 2). -/
theorem stack_step_eq (env : Env) (tys : Tys) (B : BodyId → Prop)
    (ann : BodyId → CellAnn × CellAnn) (hP : ProgFrag env tys B ann) (s : State)
    (hs : StackInv env tys B ann s) (hl : ¬ LastReturn env s) (he : ¬ UnwEnd s)
    (t : Weft.Sem.Task) (ht : s.tasks[s.cur]? = some t) (hsw : t.simWorker = 0)
    (hca : t.cancel = true → AllAbort env tys B)
    (hso : ScopesOk env tys B s)
    (hns : StackInv0 env tys B ann s → NoFresh s → ¬ AtSleep env tys ann s)
    (hO : Others s) (hTo : TemplsOk env tys B ann s) (hTS : TemplSepO s)
    (hm1 : FreshInv env tys B ann s → FreshResume env s → ∀ (k : Nat) (r : ContRec),
      s.conts[k]? = some r → r.st = .fresh → r.owner = s.cur → r.multi = false)
    (hnw : StackInv0 env tys B ann s → NoFresh s → ¬ AtWaitB env s)
    (hnsp : StackInv0 env tys B ann s → NoFresh s → ¬ AtTask env s)
    (hntc : StackInv0 env tys B ann s → NoFresh s → ¬ AtTimeoutC env tys B ann s)
    (hnsm : StackInv0 env tys B ann s → NoFresh s → ¬ AtSimC env tys B ann s)
    (hfsl : FreshInv env tys B ann s → AtSleepT env s → ∀ f ws, s.frames = .code f :: ws →
      ∀ bd blk, env.prog.bodies[f.body]? = some bd → bd.blocks[f.block]? = some blk →
        f.stmt < blk.stmts.size)
    (hcs : t.cancel = true → AllAbort env tys B ∧ t.scope ≠ none)
    (hsc : t.scope = none ∨ ¬ NoScopes env B) (hkw : NoWait s)
    (hnfk : ¬ (ForkTop env tys B ann s ∧ NoFresh s)) :
    Safe (step env) s fun _ s' =>
      (StackInv env tys B ann s' ∧ Steady s s') ∧
        (OthersKept s s' ∧ Others s' ∧ BgKeepS s s' ∧ MarkFrom s s') ∧
        (s'.flow = s.flow ∨ (StackInv0 env tys B ann s' ∧ NoFresh s' ∧ PreMoveS env tys s') ∨
          (t.cancel = true ∧ UnwF env s' ∧ AllAbort env tys B) ∨
            UnwT env tys B s' ∨ UnwTH env tys B ann s') := by
  rcases hs with ⟨h0, hnf⟩ | hf | ⟨⟨r, hu, hks, her⟩, haa⟩ | hD | hT | hTH | hTF | hFK | hFC
  rotate_right
  · -- A plain callee above the clause frame of a fresh continuation (U5g.2).
    by_cases hk0 : ∀ f ws, s.frames = .code f :: ws → ∀ bd blk, env.prog.bodies[f.body]? = some bd →
        bd.blocks[f.block]? = some blk → f.stmt < blk.stmts.size
    · exact safe_mono _ s _ _ (stack_freshCall_stmt env tys B ann hP s hFC hO hk0)
        fun _ _ h => ⟨⟨.ofCall h.1.1, h.1.2.steady⟩, others_okS hO h.2 h.1.2.steady,
          .inl h.1.2.2.1⟩
    rcases freshCall_term hFC hk0 with hRt | hRt
    · exact safe_mono _ s _ _ (fresh_call_return env tys B ann hP s hFC hO hRt)
        fun _ _ h => ⟨⟨.inr (.inl h.1.1), h.1.2.1.steady⟩, others_okS hO h.2 h.1.2.1.steady,
          .inl h.1.2.2⟩
    · exact safe_mono _ s _ _ (stack_freshCall_jump env tys B ann hP s hFC hO hRt)
        fun _ _ h => ⟨⟨.ofCall h.1.1.1, h.1.1.2.steady⟩, others_okS hO h.1.2 h.1.1.2.steady,
          .inl h.2⟩
  rotate_right
  · exact absurd hFK hnfk
  · by_cases htr : AtTimeoutRet env s
    · -- A `Return` through a timeout mark removes its timer (U5d).
      refine safe_mono _ s _ _ (stack_timeout_ret env tys B ann hP s h0 hnf.frames hO htr) ?_
      rintro _ s' ⟨⟨⟨h0', x, hcm⟩, hOS⟩, hpf⟩
      have hst := hcm.del_steady
      have hnf' : NoFresh s' := NoFresh.keep (s := tmDel s x) hnf hcm.conts
      exact ⟨⟨.inl ⟨h0', hnf'⟩, hst⟩, others_okS hO hOS hst, hpf.imp id fun h => .inl ⟨h0', hnf', h⟩⟩
    by_cases hro : RootAt env tys ann s
    · refine safe_mono _ s _ _ (root_step env tys B ann hP s h0 hnf hro t ht hO) ?_
      rintro _ s' ⟨⟨⟨h0', hcm⟩, hOS⟩, hpf⟩
      have hnf' := hnf.keep hcm.conts
      exact ⟨⟨.inl ⟨h0', hnf'⟩, hcm.steady⟩, others_okS hO hOS hcm.steady,
        hpf.imp id fun h => .inl ⟨h0', hnf', h⟩⟩
    by_cases hap : AtPerform env s
    · exact safe_mono _ s _ _ (stack_perform env tys B ann hP s h0 hnf hap hro t ht hO)
        fun _ _ h => ⟨⟨.inr (h.1.1.imp id .inl), h.1.2.steady⟩,
          others_okS hO h.2 h.1.2.steady, .inl h.1.2.2⟩
    by_cases hsct : AtScopeT env s
    · obtain ⟨f, ws, bd, blk, sc, dest, n, u, hfr, hb, hblk, hst, hkd⟩ := hsct
      obtain ⟨f', ws', bd', hfr', hB, hb', hat, hch, hc, hd, hvw, -, hid, hfo, htk⟩ := h0
      rw [hfr] at hfr'; cases hfr'
      rw [hb] at hb'; cases hb'
      exact safe_mono _ s _ _ (stack_scope env tys B ann hP s f ws bd hfr hB hb hat hch hc hd hvw
        blk hblk hst sc dest n u hkd hnf.frames hO hid hfo htk) fun _ _ h =>
          ⟨⟨.inl ⟨h.1.1, hnf.keep h.1.2.1⟩, h.1.2.2.1⟩, others_okS hO h.2 h.1.2.2.1, .inl h.1.2.2.2⟩
    by_cases hor : AtOnAbRet env s
    · -- The `Return` of an `on abort` function: the unwinding goes on (U5f.3).
      refine safe_mono _ s _ _ (stack_onab_ret env tys B ann hP s h0 hnf hO hor) ?_
      rintro _ s' ⟨⟨hk, hst⟩, hOS⟩
      refine ⟨⟨?_, hst.steady⟩, others_okS hO hOS hst.steady, .inl hst.2⟩
      rcases hk with h | h | h | h
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr (.inl h)))
      · exact .ofT (.inl h)
      · exact .ofT (.inr h)
    by_cases hcr : AtClauseRet env s
    · -- A `Return` through a clause mark drops the record and its template (stage MM).
      refine safe_mono _ s _ _ (stack_clause_retT env tys B ann hP s h0 hnf hO (hTo.toD hTS) hcr) ?_
      rintro _ s' ⟨⟨h0', hst, hcD⟩, hOS, hpf⟩
      have hnf' := hnf.keepD hcD
      exact ⟨⟨.inl ⟨h0', hnf'⟩, hst⟩, ⟨hOS.1, hO.stepS hOS.1 hOS.2.1 hcD.task, hOS.2.2⟩,
        hpf.imp id fun h => .inl ⟨h0', hnf', h⟩⟩
    by_cases hrr : AtReResume env s
    · -- A new `resume` of a template copies it again (stage MM, step 4).
      refine safe_mono _ s _ _ (stack_reresume env tys B ann hP s h0 hnf hO hTo hrr) ?_
      rintro _ s' ⟨s4, h, rfl | hL⟩
      · exact ⟨⟨.inl h.1.1.1, h.1.1.2⟩, others_okS hO h.1.2 h.1.1.2,
          .inr (.inl ⟨h.1.1.1.1, h.1.1.1.2, h.2⟩)⟩
      · -- An expired timeout fires after the resume (U5b.2a).
        have hO4 := others_okS hO h.1.2 h.1.1.2
        have hML := hO4.2.2.2.trans (markFrom_late hL) hO4.2.2.1.2.2.1
          (Nat.le_of_eq hL.nextId.symm)
        obtain ⟨⟨hT, hst⟩, hOS'⟩ := late_inv0 hP h.1.1.1.1 h.1.1.1.2 hO4.2.1 (hso.of_steady h.1.1.2) hL.int
        obtain ⟨_, _, _, _, -, -, -, rfl⟩ := hL
        exact ⟨⟨.ofT hT, h.1.1.2.trans hst.steady⟩,
          ⟨hO4.1, hO4.2.1.step' hOS'.1 hOS'.2.1 rfl, hO4.2.2.1, hML⟩, .inr (.inr (.inr hT))⟩
    by_cases has : AtAssert env s
    · -- An `assert` (stage A): a step of the frame, or the task aborts.
      refine safe_mono _ s _ _ (stack_assert env tys B ann hP s h0 hnf has hO) ?_
      rintro _ s' (⟨⟨⟨h0', hcm⟩, hOS⟩, hpf⟩ | h)
      · have hnf' := hnf.keep hcm.conts
        exact ⟨⟨.inl ⟨h0', hnf'⟩, hcm.steady⟩, others_okS hO hOS hcm.steady,
          hpf.imp id fun h => .inl ⟨h0', hnf', h⟩⟩
      · exact ⟨⟨.inr (.inr (.inl h.1.1)), h.1.2.steady⟩, others_okS hO h.2 h.1.2.steady,
          .inl h.1.2.2⟩
    refine safe_mono _ s _ _ (stack_step0 env tys B ann hP s h0 hnf hl hap (hns h0 hnf) hsct hO hTo (hnw h0 hnf)
      (hnsp h0 hnf) (hntc h0 hnf) htr hor (hnsm h0 hnf) hcr hrr has ⟨t, ht, hsw⟩) ?_
    rintro _ s' ⟨⟨⟨h0', hcm⟩, hOS⟩, hpf⟩
    have hnf' := hnf.keep hcm.conts
    exact ⟨⟨.inl ⟨h0', hnf'⟩, hcm.steady⟩, others_okS hO hOS hcm.steady,
      hpf.imp id fun h => .inl ⟨h0', hnf', h⟩⟩
  · by_cases hk0 : ∀ f ws, s.frames = .code f :: ws → ∀ bd blk, env.prog.bodies[f.body]? = some bd →
        bd.blocks[f.block]? = some blk → f.stmt < blk.stmts.size
    · exact safe_mono _ s _ _ (stack_fresh_stmt env tys B ann hP s hf hO hk0)
        fun _ _ h => ⟨⟨.inr (.inl h.1.1), h.1.2.steady⟩, others_okS hO h.2 h.1.2.steady,
          .inl h.1.2.2.1⟩
    -- At the end of a block the clause frame is at a root `perform` (U5g), at the `resume`
    -- or at a `Return`.
    by_cases hrt : ∃ f ws bd blk, s.frames = .code f :: ws ∧ env.prog.bodies[f.body]? = some bd ∧
        bd.blocks[f.block]? = some blk ∧ (RootT env bd blk.term.kind ∨ IsJump blk.term.kind)
    · exact safe_mono _ s _ _ (stack_fresh_fwd env tys B ann hP s hf hO hk0 hrt t ht)
        fun _ _ h => ⟨⟨.inr (.inl h.1.1), h.1.2.steady⟩, others_okS hO h.2 h.1.2.steady,
          .inl h.1.2.2.1⟩
    -- A call of a plain body before the `resume` (U5g.2).
    by_cases hcu : ∃ f ws bd blk, s.frames = .code f :: ws ∧ env.prog.bodies[f.body]? = some bd ∧
        bd.blocks[f.block]? = some blk ∧ UserCallT env blk.term.kind
    · exact safe_mono _ s _ _ (fresh_call_entry env tys B ann hP s hf hO (fresh_callFacts hf hk0 hcu))
        fun _ _ h => ⟨⟨.ofCall h.1.1, h.1.2.steady⟩, others_okS hO h.2 h.1.2.steady,
          .inl h.1.2.2.1⟩
    by_cases hR : ∀ f ws, s.frames = .code f :: ws → ∀ bd blk, env.prog.bodies[f.body]? = some bd →
        bd.blocks[f.block]? = some blk → blk.term.kind ≠ .Return
    · by_cases hpf : ∃ f ws bd blk cap op args dest n u, s.frames = .code f :: ws ∧
          env.prog.bodies[f.body]? = some bd ∧ bd.blocks[f.block]? = some blk ∧
          blk.term.kind = .Perform cap op args dest n u
      · exact safe_mono _ s _ _ (stack_fresh_perform env tys B ann hP s hf hO hpf hk0 hrt)
          fun _ _ h => ⟨⟨.inr (.inl h.1.1), h.1.2.steady⟩, others_okS hO h.2 h.1.2.steady,
            .inl h.1.2.2⟩
      by_cases hnn : Nested s
      · -- The `resume` of the top record with nested records (stage N4).
        exact safe_mono _ s _ _ (stack_resume_nest env tys B ann hP s hf hnn hO hk0 hR
          (fun f ws hfr bd blk hb hblk h => hrt ⟨f, ws, bd, blk, hfr, hb, hblk, .inl h⟩)
          (fun f ws hfr bd blk hb hblk h => hrt ⟨f, ws, bd, blk, hfr, hb, hblk, .inr h⟩)
          (fun f ws hfr bd blk hb hblk h => hk0 (hfsl hf ⟨f, ws, bd, blk, hfr, hb, hblk, h⟩))
          (fun f ws hfr bd blk hb hblk h => hcu ⟨f, ws, bd, blk, hfr, hb, hblk, h⟩)
          fun f ws hfr bd blk hb hblk cap op args dest n u h =>
            hpf ⟨f, ws, bd, blk, cap, op, args, dest, n, u, hfr, hb, hblk, h⟩)
          fun _ _ h => ⟨⟨.inr (.inl h.1.1), h.1.2.steady⟩, others_okS hO h.2 h.1.2.steady,
            .inl h.1.2.2⟩
      refine safe_mono _ s _ _ (stack_resume env tys B ann hP s hf hnn hO hTo (hm1 hf ⟨hk0, hrt, hR⟩) hk0 hR
        (fun f ws hfr bd blk hb hblk h => hrt ⟨f, ws, bd, blk, hfr, hb, hblk, .inl h⟩)
        (fun f ws hfr bd blk hb hblk h => hrt ⟨f, ws, bd, blk, hfr, hb, hblk, .inr h⟩)
        (fun f ws hfr bd blk hb hblk h => hk0 (hfsl hf ⟨f, ws, bd, blk, hfr, hb, hblk, h⟩))
        (fun f ws hfr bd blk hb hblk h => hcu ⟨f, ws, bd, blk, hfr, hb, hblk, h⟩)
        fun f ws hfr bd blk hb hblk cap op args dest n u h =>
          hpf ⟨f, ws, bd, blk, cap, op, args, dest, n, u, hfr, hb, hblk, h⟩) ?_
      rintro _ s' ⟨s4, h, rfl | hL⟩
      · exact ⟨⟨.inl h.1.1.1, h.1.1.2⟩, others_okS hO h.1.2 h.1.1.2,
          .inr (.inl ⟨h.1.1.1.1, h.1.1.1.2, h.2⟩)⟩
      · -- An expired timeout fires after the resume (U5b.2a).
        have hO4 := others_okS hO h.1.2 h.1.1.2
        have hML := hO4.2.2.2.trans (markFrom_late hL) hO4.2.2.1.2.2.1
          (Nat.le_of_eq hL.nextId.symm)
        obtain ⟨⟨hT, hst⟩, hOS'⟩ := late_inv0 hP h.1.1.1.1 h.1.1.1.2 hO4.2.1 (hso.of_steady h.1.1.2) hL.int
        obtain ⟨_, _, _, _, -, -, -, rfl⟩ := hL
        exact ⟨⟨.ofT hT, h.1.1.2.trans hst.steady⟩,
          ⟨hO4.1, hO4.2.1.step' hOS'.1 hOS'.2.1 rfl, hO4.2.2.1, hML⟩, .inr (.inr (.inr hT))⟩
    · exact safe_mono _ s _ _ (stack_clause_ret env tys B ann hP s hf hO hk0 hR)
        fun _ _ h => ⟨⟨.inr (.inr (.inr (.inl h.1.1))), h.1.2.steady⟩, others_okS hO h.2 h.1.2.steady,
          .inl h.1.2.2⟩
  · by_cases hab : UnwAb s
    · -- An `on abort` function runs (U5f.4c).
      exact safe_mono _ s _ _ (unw_onab env tys B ann hP s _ [] hu hab hkw hP.tyEq
        (.inl (.inl ⟨r, rfl, rfl, haa, her⟩)) (fun _ => .inr (by simp [lastBody])) hks) fun _ _ h =>
        ⟨⟨.inl h.1.1, h.1.2.steady⟩, others_okS hO h.2 h.1.2.steady, .inl h.1.2.2⟩
    exact safe_mono _ s _ _ (unw_step env _ [] s hu (fun pre e => he ⟨_, pre, e⟩) hab hkw ⟨t, ht, hsw⟩
      (hTo.toD hTS))
      fun _ _ h => ⟨⟨.inr (.inr (.inl ⟨⟨r, h.1, by rw [h.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1]; exact hks, her⟩,
        haa⟩)), h.2.1.steady⟩, ⟨h.2.2.2.others, unwInvR_others h.1, h.2.2.2.bg h.2.1, h.2.2.1⟩,
        .inl h.2.1.flow⟩
  · by_cases hab : UnwAb s
    · obtain ⟨v, g, fs, b, bd, l, n, k, hU, hW, hC, hid, hks, hbd, hp, hkl, hvk, hty, haa⟩ := id hD
      exact safe_mono _ s _ _ (unw_onab env tys B ann hP s _ _ hU hab hkw hP.tyEq
        (.inr ⟨g, fs, rfl, ⟨b, .inl hW, hty, .inl ⟨haa, hW, v, bd, l, n, k, rfl, hid, hbd, hp, hkl, hvk⟩⟩, hC⟩)
        (botFits_code hC) hks) fun _ _ h =>
        ⟨⟨.inl h.1.1, h.1.2.steady⟩, others_okS hO h.2 h.1.2.steady, .inl h.1.2.2⟩
    by_cases hE : UnwDEnd s
    · refine safe_mono _ s _ _ (unwD_end env tys B ann hP s hD hE t ht hca hso) ?_
      rintro _ _ (h | h | h)
      rotate_right
      · -- An expired timeout fires after the end of the unwinding (U5b.2a).
        exact ⟨⟨.ofT h.1.1, h.1.2⟩, ⟨h.2.1, h.2.2.1, h.2.2.2.1.toS, h.2.2.2.2⟩,
          .inr (.inr (.inr h.1.1))⟩
      · exact ⟨⟨.inl h.1.1, h.1.2⟩, ⟨h.2.1, h.2.2.1, h.2.2.2.1.toS, h.2.2.2.2.1⟩,
          .inr (.inl ⟨h.1.1.1, h.1.1.2, h.2.2.2.2.2⟩)⟩
      · -- A cancelled task aborts at the end of the unwinding (U4a).
        exact ⟨⟨.inr (.inr (.inl h.2.1.1)), h.2.1.2⟩, ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2.1.toS, h.2.2.2.2.2⟩,
          .inr (.inr (.inl ⟨h.1, h.2.1.1⟩))⟩
    · refine safe_mono _ s _ _ (unwD_step env tys B ann s hD hE hab hkw ⟨t, ht, hsw⟩ (hTo.toD hTS)) fun _ _ h => ?_
      obtain ⟨_, _, _, _, _, _, _, _, hU, -⟩ := h.1.1
      exact ⟨⟨.inr (.inr (.inr (.inl h.1.1))), h.1.2.steady⟩,
        ⟨h.2.1, unwInvR_others hU, h.2.2.1, h.2.2.2⟩, .inl h.1.2.flow⟩
  · -- The unwinding after a timeout (U5b, U5c).
    by_cases hab : UnwAb s
    · obtain ⟨m, h, rest, hU, hks, htm, hfh, hne, hbf⟩ := id hT
      exact safe_mono _ s _ _ (unw_onab env tys B ann hP s _ _ hU hab hkw hP.tyEq
        (.inl (.inr ⟨m, h, rfl, htm, hfh, hne⟩)) hbf hks) fun _ _ h =>
        ⟨⟨.inl h.1.1, h.1.2.steady⟩, others_okS hO h.2 h.1.2.steady, .inl h.1.2.2⟩
    by_cases hE : UnwTEnd s
    · exact safe_mono _ s _ _ (unwT_end env tys B s hT hE t ht) fun _ _ h =>
        ⟨⟨.inr (.inr (.inl h.1.1)), h.1.2.steady⟩, others_okS hO h.2 h.1.2.steady, .inl h.1.2.2⟩
    · refine safe_mono _ s _ _ (unwT_step env tys B s hT hE hab hkw ⟨t, ht, hsw⟩ (hTo.toD hTS)) fun _ _ h => ?_
      obtain ⟨_, _, _, hU, -⟩ := h.1.1
      exact ⟨⟨.inr (.inr (.inr (.inr (.inl h.1.1)))), h.1.2.steady⟩,
        ⟨h.2.1, unwInvR_others hU, h.2.2.1, h.2.2.2⟩, .inl h.1.2.flow⟩
  · -- The unwinding after a timeout whose `fail` a handler takes (U5e).
    by_cases hab : UnwAb s
    · obtain ⟨m, g, fs, b, hU, hW, hat, hC, hks, htm, hty⟩ := id hTH
      exact safe_mono _ s _ _ (unw_onab env tys B ann hP s _ _ hU hab hkw hP.tyEq
        (.inr ⟨g, fs, rfl, ⟨b, hW, hty, .inr ⟨⟨m, rfl⟩, hat, htm⟩⟩, hC⟩) (botFits_code hC) hks) fun _ _ h =>
        ⟨⟨.inl h.1.1, h.1.2.steady⟩, others_okS hO h.2 h.1.2.steady, .inl h.1.2.2⟩
    by_cases hE : UnwTEnd s
    · obtain ⟨-, -, -, -, -, -, -, -, -, htm, -⟩ := id hTH
      refine safe_mono _ s _ _ (unwTH_end env tys B ann hP s hTH hE t ht hcs hsc hso hO htm.tmH) ?_
      rintro _ _ ⟨h | h, hOS⟩
      · exact ⟨⟨h.1.elim (fun h => .inr (.inl h)) (fun h => .inr (.inr (.inl h))),
          h.2.steady⟩, others_okS hO hOS h.2.steady, .inl h.2.2⟩
      · -- An outer timeout fires at the entry of the clause (U5f.6c).
        exact ⟨⟨.ofTF h.1, h.2.steady⟩, others_okS hO hOS h.2.steady, .inl h.2.flow⟩
    · refine safe_mono _ s _ _ (unwTH_step env tys B ann s hTH hE hab hkw ⟨t, ht, hsw⟩ (hTo.toD hTS)) fun _ _ h => ?_
      obtain ⟨_, _, _, _, hU, -⟩ := h.1.1
      exact ⟨⟨.ofT (.inr h.1.1), h.1.2.steady⟩,
        ⟨h.2.1, unwInvR_others hU, h.2.2.1, h.2.2.2⟩, .inl h.1.2.flow⟩
  · -- The unwinding after a timeout that fired at the entry of a clause (U5f.6c).
    rcases hTF with hTF | hTP
    · obtain ⟨X, W1, rest, h0, pre, k, r, hfr, hnd, hk, hst, hkow, hnk, hnw, hncR, hncW, hX, hv⟩ := id hTF
      rcases hX with ⟨rfl, rfl⟩ | ⟨G, rfl, hG | hG⟩
      · refine safe_mono _ s _ _ (unwTF_stepK env tys B ann s W1 rest h0 k r hfr hnd hk hst hkow hv)
          fun _ _ h => ?_
        obtain ⟨_, _, hU⟩ := unwV_inv h.1.1
        exact ⟨⟨.ofV h.1.1, h.1.2.steady⟩, ⟨h.2.1, unwInvR_others hU, h.2.2.1.toS, h.2.2.2⟩,
          .inl h.1.2.flow⟩
      · refine safe_mono _ s _ _ (unwTF_stepG env tys B ann s W1 rest h0 pre k r G hfr hnd hk hst hkow hnk
          hnw hncR (unwTF0_noPendF hk (vOf_framesU hnd hv) (hTo.toD hTS) hnk hnw hncR hncW) hG hv
          ⟨t, ht, hsw⟩ (hTo.toD hTS)) fun _ _ h => ?_
        exact ⟨⟨.ofTF (.inl h.1.1), h.1.2.steady⟩, ⟨h.2.1, unwTF0_others h.1.1, h.2.2.1.toS, h.2.2.2⟩,
          .inl h.1.2.flow⟩
      · -- The clause frame goes to its pad (U5g.7 part 3).
        refine safe_mono _ s _ _ (unwTF_stepP env tys B ann s W1 rest h0 pre k r G hfr hnd hk hst hkow
          (unwTF0_noPendF hk (vOf_framesU hnd hv) (hTo.toD hTS) hnk hnw hncR hncW) hG hv
          ⟨t, ht, hsw⟩ (hTo.toD hTS)) fun _ _ h => ?_
        exact ⟨⟨.ofTF (.inr h.1.1), h.1.2.steady⟩, ⟨h.2.1, unwTP_others h.1.1, h.2.2.1.toS, h.2.2.2⟩,
          .inl h.1.2.flow⟩
    · -- `UnwindKont` at the pad drops the continuation (U5g.7 part 3).
      refine safe_mono _ s _ _ (unwTP_step env tys B ann s hTP) fun _ _ h => ?_
      obtain ⟨_, _, hU⟩ := unwV_inv h.1.1
      exact ⟨⟨.ofV h.1.1, h.1.2.steady⟩, ⟨h.2.1, unwInvR_others hU, h.2.2.1.toS, h.2.2.2⟩,
        .inl h.1.2.flow⟩

/-- The main theorem of stage M5 with the facts on the templates (`TemplOut`, stage MM):
`stack_step_eq` with `BgKeep.out`. -/
theorem stack_step (env : Env) (tys : Tys) (B : BodyId → Prop)
    (ann : BodyId → CellAnn × CellAnn) (hP : ProgFrag env tys B ann) (s : State)
    (hs : StackInv env tys B ann s) (hl : ¬ LastReturn env s) (he : ¬ UnwEnd s)
    (t : Weft.Sem.Task) (ht : s.tasks[s.cur]? = some t) (hsw : t.simWorker = 0)
    (hca : t.cancel = true → AllAbort env tys B)
    (hso : ScopesOk env tys B s)
    (hns : StackInv0 env tys B ann s → NoFresh s → ¬ AtSleep env tys ann s)
    (hO : Others s) (hTo : TemplsOk env tys B ann s) (hTS : TemplSepO s)
    (hnw : StackInv0 env tys B ann s → NoFresh s → ¬ AtWaitB env s)
    (hnsp : StackInv0 env tys B ann s → NoFresh s → ¬ AtTask env s)
    (hntc : StackInv0 env tys B ann s → NoFresh s → ¬ AtTimeoutC env tys B ann s)
    (hnsm : StackInv0 env tys B ann s → NoFresh s → ¬ AtSimC env tys B ann s)
    (hfsl : FreshInv env tys B ann s → AtSleepT env s → ∀ f ws, s.frames = .code f :: ws →
      ∀ bd blk, env.prog.bodies[f.body]? = some bd → bd.blocks[f.block]? = some blk →
        f.stmt < blk.stmts.size)
    (hcs : t.cancel = true → AllAbort env tys B ∧ t.scope ≠ none)
    (hsc : t.scope = none ∨ ¬ NoScopes env B) (hkw : NoWait s)
    (hnfk : ¬ (ForkTop env tys B ann s ∧ NoFresh s)) :
    Safe (step env) s fun _ s' =>
      (StackInv env tys B ann s' ∧ Steady s s') ∧
        (OthersKept s s' ∧ Others s' ∧ BgKeepG (TemplOut env tys B ann) s s' ∧ MarkFrom s s') ∧
        (s'.flow = s.flow ∨ (StackInv0 env tys B ann s' ∧ NoFresh s' ∧ PreMoveS env tys s') ∨
          (t.cancel = true ∧ UnwF env s' ∧ AllAbort env tys B) ∨
            UnwT env tys B s' ∨ UnwTH env tys B ann s') := by
  by_cases hmr : FreshInv env tys B ann s ∧ FreshResume env s ∧
      ∃ (k : Nat) (r : ContRec), s.conts[k]? = some r ∧ r.st = .fresh ∧ r.multi = true ∧
        r.owner = s.cur
  · -- The first `resume` of a fresh `multi` continuation keeps its template (stage MM).
    obtain ⟨hf, ⟨hk0, hrt, hR⟩, hmk⟩ := hmr
    refine safe_mono _ s _ _ (stack_resume_multi env tys B ann hP s hf hO hTo hmk hk0 hR
      (fun f ws hfr bd blk hb hblk h => hrt ⟨f, ws, bd, blk, hfr, hb, hblk, .inl h⟩)
      (fun f ws hfr bd blk hb hblk h => hrt ⟨f, ws, bd, blk, hfr, hb, hblk, .inr h⟩)
      fun f ws hfr bd blk hb hblk h => hk0 (hfsl hf ⟨f, ws, bd, blk, hfr, hb, hblk, h⟩)) ?_
    rintro _ s' ⟨s4, h, rfl | hL⟩
    · exact ⟨⟨.inl h.1.1.1, h.1.1.2⟩, h.1.2, .inr (.inl ⟨h.1.1.1.1, h.1.1.1.2, h.2⟩)⟩
    · -- An expired timeout fires after the resume (U5b.2a).
      have hO4 := h.1.2
      have hML := hO4.2.2.2.trans (markFrom_late hL) hO4.2.2.1.2.2.1
        (Nat.le_of_eq hL.nextId.symm)
      obtain ⟨⟨hT, hst⟩, hOS'⟩ := late_inv0 hP h.1.1.1.1 h.1.1.1.2 hO4.2.1 (hso.of_steady h.1.1.2) hL.int
      obtain ⟨_, _, _, _, -, -, -, rfl⟩ := hL
      obtain ⟨b1, b2, b3, b4, b5, b6, ⟨b7, b8⟩, b9⟩ := hO4.2.2.1
      exact ⟨⟨.ofT hT, h.1.1.2.trans hst.steady⟩,
        ⟨hO4.1, hO4.2.1.step' hOS'.1 hOS'.2.1 rfl,
          ⟨b1, b2, b3, b4, b5, b6, ⟨b7.congr rfl rfl rfl rfl, b8⟩, b9⟩, hML⟩, .inr (.inr (.inr hT))⟩
  refine safe_mono _ s _ _ (stack_step_eq env tys B ann hP s hs hl he t ht hsw hca hso hns hO hTo hTS
    (fun hf hfr k r hk hst hko => ?_) hnw hnsp hntc hnsm hfsl hcs hsc hkw hnfk)
    fun _ _ ⟨h1, ⟨hok, ho, hbg, hmf⟩, h3⟩ => ⟨h1, ⟨hok, ho, BgKeepS.out hTo hbg hok, hmf⟩, h3⟩
  cases e : r.multi
  · rfl
  · exact absurd ⟨hf, hfr, k, r, hk, hst, e, hko⟩ hmr

end Weft.Safety
