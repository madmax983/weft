/-
The `perform` step (Track M, stage M9 step B.2).

A `perform` of a `once` operation through a capability local finds the mark of a
handler on the stack. The frames from the mark up become a fresh continuation, and the
frame of the clause body goes on top of a clause mark (`stack_perform`). The stack then
has the invariant `FreshInv`. `stack_step` is the main theorem of the stack: each step
keeps `StackInv`.
-/
import Weft.Safety.Root

namespace Weft.Safety

open Weft.Sem Weft.IR

/-- The first mark with id `id` in a chain whose handlers hold `(e, id)`: it is the mark
of a handler of effect `e` (`MarkOk`), above a frame `g` that waits for each clause body
of the handler. -/
theorem chain_find {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} (n : Nat) :
    ∀ (ws : List SFrame), ws.length ≤ n → ∀ (b : BodyId) (H : HEnv),
      Chain env tys B ann s b H ws → ∀ (e : EffectId) (id j : Nat),
      (e, id) ∈ H → ws.findIdx? (isMark id) = some j →
      ∃ Q c o g fs hid hd, ws = Q ++ .handle id c o :: .code g :: fs ∧ Q.length = j ∧
        env.prog.handlers[hid]? = some hd ∧ HandleSite env B ann hid ∧ c = plainClauses hd ∧
        hd.effect = e ∧ o = g.henv ∧ id < s.nextId ∧ (∀ p ∈ o, p.2 < id) ∧
        (∀ b', ClauseOf hd b' → Waits env tys B ann s g fs b') ∧
        Chain env tys B ann s g.body g.henv fs := by
  induction n with
  | zero =>
    intro ws hl b H _ e id j _ hj
    rw [List.length_eq_zero_iff.mp (Nat.le_zero.mp hl)] at hj; simp at hj
  | succ n ih =>
    intro ws hl b H hc e id j hm hj
    rcases chain_cases hc with rfl | ⟨g, fs, hw, hc', ⟨rfl, hHe⟩ | ⟨i, c, o, rfl, hmk⟩ | ⟨k, rfl, -, hHe⟩ |
      ⟨sid, rfl, -, hHe⟩⟩
    · simp at hj
    · simp only [List.findIdx?_cons, isMark, Bool.false_eq_true, ↓reduceIte] at hj
      obtain ⟨j', hj', rfl⟩ := Option.map_eq_some_iff.mp hj
      obtain ⟨Q, c, o, g', fs', hid, hd, e1, e2, rest⟩ :=
        ih fs (by simp at hl; omega) g.body g.henv hc' e id j' (hHe ▸ hm) hj'
      exact ⟨.code g :: Q, c, o, g', fs', hid, hd, by rw [e1]; rfl, by simp [e2], rest⟩
    · obtain ⟨hid, hd, hh, hsite, hcp, hHo, hog, hi, hlt, -, hW⟩ := hmk
      have hWc : ∀ b', ClauseOf hd b' → Waits env tys B ann s g fs b' := fun b' h => hW b' (.inr h)
      by_cases hii : i = id
      · subst hii
        simp only [List.findIdx?_cons, isMark, beq_self_eq_true, ↓reduceIte,
          Option.some.injEq] at hj
        subst hj
        have he : hd.effect = e := by
          rw [hHo] at hm
          rcases List.mem_cons.mp hm with h | h
          · exact (Prod.mk.inj h).1.symm
          · exact absurd (hlt _ h) (Nat.lt_irrefl _)
        exact ⟨[], c, o, g, fs, hid, hd, rfl, rfl, hh, hsite, hcp, he, hog, hi, hlt, hWc, hc'⟩
      · have hne : (i == id) = false := by simpa using hii
        simp only [List.findIdx?_cons, isMark, hne, Bool.false_eq_true, ↓reduceIte] at hj
        obtain ⟨j1, hj1, rfl⟩ := Option.map_eq_some_iff.mp hj
        obtain ⟨j', hj', rfl⟩ := Option.map_eq_some_iff.mp hj1
        have hm' : (e, id) ∈ g.henv := by
          rw [hHo] at hm
          rcases List.mem_cons.mp hm with h | h
          · exact absurd (Prod.mk.inj h).2.symm hii
          · exact hog ▸ h
        obtain ⟨Q, c', o', g', fs', hid', hd', e1, e2, rest⟩ :=
          ih fs (by simp at hl; omega) g.body g.henv hc' e id j' hm' hj'
        exact ⟨.handle i c o :: .code g :: Q, c', o', g', fs', hid', hd', by rw [e1]; rfl,
          by simp [e2], rest⟩
    · simp only [List.findIdx?_cons, isMark, Bool.false_eq_true, ↓reduceIte] at hj
      obtain ⟨j1, hj1, rfl⟩ := Option.map_eq_some_iff.mp hj
      obtain ⟨j', hj', rfl⟩ := Option.map_eq_some_iff.mp hj1
      obtain ⟨Q, c, o, g', fs', hid, hd, e1, e2, rest⟩ :=
        ih fs (by simp at hl; omega) g.body g.henv hc' e id j' (hHe ▸ hm) hj'
      exact ⟨.clause k :: .code g :: Q, c, o, g', fs', hid, hd, by rw [e1]; rfl, by simp [e2], rest⟩
    · simp only [List.findIdx?_cons, isMark, Bool.false_eq_true, ↓reduceIte] at hj
      obtain ⟨j1, hj1, rfl⟩ := Option.map_eq_some_iff.mp hj
      obtain ⟨j', hj', rfl⟩ := Option.map_eq_some_iff.mp hj1
      obtain ⟨Q, c, o, g', fs', hid, hd, e1, e2, rest⟩ :=
        ih fs (by simp at hl; omega) g.body g.henv hc' e id j' (hHe ▸ hm) hj'
      exact ⟨.scope sid :: .code g :: Q, c, o, g', fs', hid, hd, by rw [e1]; rfl, by simp [e2], rest⟩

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

theorem contFrames_push (t : State) (r : ContRec) (fs : List SFrame) :
    contFrames { t with conts := t.conts.push r, frames := fs } = contFrames t ++ r.frames := by
  unfold contFrames
  simp [Array.toList_push, List.flatMap_append]

/-- A cell after `performState` is a cell before it. -/
theorem isCell_performState {t : State} {idx : Nat} {a : Addr}
    (h : IsCell (performState t idx) a) : IsCell t a := by
  rcases h with ⟨w, hw, l, hl⟩ | ⟨w, hw, l, hl⟩
  · exact .inl ⟨w, List.mem_of_mem_drop hw, l, hl⟩
  · rcases List.mem_append.mp hw with hw | hw
    · unfold performState at hw
      rw [contFrames_push] at hw
      rcases List.mem_append.mp hw with hw | hw
      · exact .inr ⟨w, park_of_cont hw, l, hl⟩
      · exact .inl ⟨w, List.mem_of_mem_take hw, l, hl⟩
    · exact .inr ⟨w, List.mem_append_right _ hw, l, hl⟩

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

/-- The top frame is at a `perform` that the root handler takes (`RootOk`, M9). -/
def RootAt (env : Env) (tys : Tys) (ann : BodyId → CellAnn × CellAnn) (s : State) : Prop :=
  ∃ f ws bd blk cap op args dest n u i0 e d, s.frames = .code f :: ws ∧
    env.prog.bodies[f.body]? = some bd ∧ bd.blocks[f.block]? = some blk ∧
    f.stmt = blk.stmts.size ∧ blk.term.kind = .Perform cap op args dest n u ∧
    (ann f.body).2[f.block]? = some (some i0) ∧
    CapAt tys bd (i0.run (stmtsInit blk blk.stmts.size)) cap e ∧
    env.tys.effects[e]? = some d ∧ RootOk env tys bd e d op dest

/-- No handler of the chain below the top frame takes an effect that no handler of the
program takes. -/
theorem findH_noHandler {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} {b : BodyId} {H : HEnv} {ws : List SFrame}
    (hc : Chain env tys B ann s b H ws) (e : EffectId) (op : OpIdx) (g : Frame)
    (hn : ∀ (hid : HandlerId) (hd : HandlerDecl), env.prog.handlers[hid]? = some hd → hd.effect ≠ e) :
    findH (.code g :: ws) e op H = none := by
  cases hfh : findH (.code g :: ws) e op H with
  | none => rfl
  | some t =>
    obtain ⟨idx, cl, outer⟩ := t
    obtain ⟨id', c, hmem, hfi, -, -⟩ := findH_some _ e op H idx cl outer hfh
    simp only [List.findIdx?_cons, isMark, Bool.false_eq_true, ↓reduceIte] at hfi
    obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.mp hfi
    obtain ⟨Q, c', o', g, fs, hid', hd', hws, hQ, hh, hsite, hcp, heff, -⟩ :=
      chain_find ws.length ws (Nat.le_refl _) b H hc e id' j hmem hj
    exact absurd heff (hn hid' hd' hh)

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
  obtain ⟨f, ws, bd, hfr, hB, hb, hat, hch, hc, hd, hvw, hpm, hid, hfo⟩ := h0
  obtain ⟨f', ws', bd', blk, cap, op, args, dest, n, u, i0', e, d, hfr', hb', hblk, hst, hkd,
    hi0', hcapR, hdR, hRo⟩ := hR
  rw [hfr] at hfr'
  have e1 := List.cons.inj hfr'
  injection e1.1 with e3
  subst e3; have e2 := e1.2; subst e2
  rw [hb] at hb'; cases hb'
  have hfrag := (frag_unique hP f.body bd hB hb).1
  refine stack_frame env tys B ann s f ws bd hfr hB hb hat hch hc hd hvw
    (entry_lite hP hB hb hblk (by omega) fun _ fn ty args' dest' caps n' u' d' cb hk' _ _ => by
      rw [hkd] at hk'; cases hk') hid hfo hO hfrag.entry ?_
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
  obtain ⟨hstd, hnoh, l, k, rfl, hkl, hrk⟩ := hRo
  -- The run of the terminator up to the arguments: the load of the capability, if any.
  obtain ⟨via, hrun, hinvC⟩ : ∃ via : Option Nat,
      StateT.run (ExceptT.run (execTerm env bd (.Perform cap op args ⟨l, #[]⟩ n u))) s =
        StateT.run (ExceptT.run (args.toList.mapM readOperand >>= fun vs =>
          performRest env e via op vs ⟨l, #[]⟩ n)) s ∧
      FrameInv tys bd s f (c0.run (stmtsOps bd blk blk.stmts.size))
        ((i0.run (stmtsInit blk blk.stmts.size)).run (capOps cap)) := by
    rcases hcap with rfl | ⟨x, rfl, hkx, hix⟩
    · exact ⟨none, run_perform_row env bd s e op args _ n u, hinv⟩
    obtain ⟨a, v, k0, ha, hv, hk0, hvk⟩ := hinv.init x hix (refKindOf_of_kind hkx)
      (vecOf_of_kind hkx) (vrefOf_of_kind hkx) (ownOf_of_kind hkx) (fnOf_of_kind hkx)
      (kontOf_of_kind hkx) (scpOf_of_kind hkx) (tskOf_of_kind hkx)
    rw [hkx] at hk0; cases hk0
    obtain ⟨id, rfl⟩ : ∃ id, v = .cap e id := by
      cases v <;> simp [ValOk] at hvk
      rename_i e' id
      exact ⟨id, by rw [hvk]⟩
    exact ⟨some id, run_perform_term env bd s f ws x op args ⟨l, #[]⟩ n u a e id hfr
      (plain_of_inv hinv ha) hv, hinv⟩
  refine (safe_congr _ _ s _ (run_step_code env s f ws bd blk hfr hb hblk)).mpr ?_
  simp only [show ¬ f.stmt < blk.stmts.size by omega, ↓reduceDIte, hkd]
  refine (safe_congr _ _ s _ hrun).mpr ?_
  refine safe_bind _ _ s _ _ (opsKindM_step
    (O := fun b => ∃ a : Addr, IsCell s a ∧ b ∈ bufsAt s.heap a) args.toList _ s ks hinvC hks) ?_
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
  have hfh := findH_noHandler hc e op { f with pending := some ⟨⟨l, #[]⟩, some n⟩ } hnoh
  have hcm1 : Calm s s1 := hft.2.2.2.1
  have hsv := hcm1.1
  simp only [schedView, Prod.mk.injEq] at hsv
  unfold perform findHandler Safe
  simp only [run_bind, run_get, run_pure, hW, hfh]
  refine safe_rootOp_root env e op vs _ d t hdR hstd
    (by unfold withTop; rw [hs1f]; show s1.tasks[s1.cur]? = some t; rw [hsv.1, hsv.2.1]; exact ht)
    k hrk _ fun v hv => ?_
  refine safe_mono _ _ _ _ (perform_tail (O := fun b => ∃ a : Addr, IsCell s a ∧ b ∈ bufsAt s.heap a)
    env tys bd _ _ s1 f ws hfrag hb hr htys blk c0 i0 hblk hc0 hi0 hcl cap op args l n u hkd
    hs1f hch hinv1 k hkl v hv) ?_
  rintro _ s' ⟨⟨g, hg, hgc, hgb, hgch, hgm⟩, hf4⟩
  exact ⟨⟨g, hg, fun l' a h => Or.inl ⟨l', by rw [← hgc]; exact h⟩, hgb, hgch, hgm⟩,
    footP_trans hft hf4⟩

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
  obtain ⟨f, ws, bd, hfr, hB, hb, hat, hch, hc, hd, hvw, hpm, hid, hfo⟩ := h0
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
  -- A `perform` that the root handler takes is not a step of this theorem.
  replace hbr := hbr.imp_right fun h => h.resolve_right fun hRo =>
    hnr ⟨f, ws, bd, blk, cap, op, args, dest, n, u, i0, e, d, hfr, hb, hblk, hst, hkd, hi0, hcap,
      hdE, hRo⟩
  -- The run of the terminator up to the arguments: the load of the capability, if any.
  obtain ⟨via, hrun, hinvC⟩ : ∃ via : Option Nat,
      StateT.run (ExceptT.run (execTerm env bd (.Perform cap op args dest n u))) s =
        StateT.run (ExceptT.run (args.toList.mapM readOperand >>= fun vs =>
          performRest env e via op vs dest n)) s ∧
      FrameInv tys bd s f (c0.run (stmtsOps bd blk blk.stmts.size))
        ((i0.run (stmtsInit blk blk.stmts.size)).run (capOps cap)) := by
    rcases hcap with rfl | ⟨x, rfl, hkx, hix⟩
    · exact ⟨none, run_perform_row env bd s e op args _ n u, hinv⟩
    obtain ⟨a, v, k0, ha, hv, hk0, hvk⟩ := hinv.init x hix (refKindOf_of_kind hkx)
      (vecOf_of_kind hkx) (vrefOf_of_kind hkx) (ownOf_of_kind hkx) (fnOf_of_kind hkx)
      (kontOf_of_kind hkx) (scpOf_of_kind hkx) (tskOf_of_kind hkx)
    rw [hkx] at hk0; cases hk0
    obtain ⟨id, rfl⟩ : ∃ id, v = .cap e id := by
      cases v <;> simp [ValOk] at hvk
      rename_i e' id
      exact ⟨id, by rw [hvk]⟩
    exact ⟨some id, run_perform_term env bd s f ws x op args dest n u a e id hfr
      (plain_of_inv hinv ha) hv, hinv⟩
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
    (O := fun b => ∃ a : Addr, IsCell s a ∧ b ∈ bufsAt s.heap a) args.toList _ s ks hinvC hks) ?_
  rintro vs s1 ⟨hvs, hinv1, hft⟩
  refine safe_performRest env e via op vs dest n s1 f hinv1.top _ ?_
  have hs1f : s1.frames = .code f :: ws := by
    obtain ⟨xs, hxs⟩ := hinv1.top
    have htl := hft.2.2.1
    rw [hxs, hfr] at htl
    simp only [List.tail_cons] at htl
    rw [hxs, htl]
  generalize hf1 : ({ f with pending := some ⟨dest, some n⟩ } : Frame) = f1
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
    rcases hbr with ⟨l, vk, od, rfl, hkl, hod, hmul, hstd, hcls⟩ | hF
    · exact safe_rootOp env e op vs s2 _ d hdE hstd
    -- A `perform` of `Fail`: the task aborts, and its frames are the frames of an
    -- unwinding.
    obtain ⟨hstd, hn, -, hadt, hab⟩ := hF
    have hcm1 : Calm s s1 := hft.2.2.2.1
    have hsv := hcm1.1
    simp only [schedView, Prod.mk.injEq] at hsv
    subst hs2
    refine safe_rootOp_fail env e op vs ks _ d t hdE hstd hn
      (by show s1.tasks[s1.cur]? = some t; rw [hsv.1, hsv.2.1]; exact ht) hvs
      (by rw [htys]; exact hadt) _ fun msg => ⟨⟨.inr ⟨⟨.failed msg, ⟨_, .inl ⟨false, rfl, ?_⟩⟩,
          hinv1.ksz⟩, hab⟩,
        hcm1.still.trans ⟨rfl, rfl⟩⟩, othersKept_of_foot hfr hO
          (notBuf_of_own hinv.own) hft (fun _ _ _ => ⟨rfl, rfl⟩) rfl, fun w hw y a hy => ?_,
        (bgKeep_of_footP hinv.own hfr (fun b (hb : ∃ a : Addr, IsCell s a ∧ b ∈ bufsAt s.heap a) => let ⟨a, ha, hm⟩ := hb; hinv.own.capB a b ha hm) hft.p :
          BgKeep s s1)⟩
    rotate_left
    · have hc1 : contFrames s1 = [] := by rw [hcm1.conts.frames, hnc]
      rcases List.mem_append.mp hw with hw | hw
      · simp only [List.mem_singleton] at hw; subst hw; simp [SFrame.cellOf] at hy
      · have hw' : w ∈ contFrames s1 := hw
        rw [hc1] at hw'; cases hw'
    have hfU := frameInv_U hinv1 hb (hab _ _ hB hb) hat.noRegion hfo
    have hgU : FrameU env s1 f1 := by
      rw [← hf1]; exact ⟨hfU.body, hfU.noRegion, hfU.owned, hfU.cells, hfU.distinct⟩
    rw [List.append_nil]
    refine framesU_congr (fail_framesU hP hab hfr hs1f hc hd hnf hO hinv1 hft
      (fun w hw l a ha ⟨a', ha', hm⟩ => (hinv.own.out a' a ha' hm).1
        (.inl ⟨w, by rw [hfr]; exact List.mem_cons_of_mem _ hw, l, ha⟩))
      (fun w hw l a ha => chain_lt _ f.body hc w hw l a ha) (by rw [← hf1]) hgU)
      rfl rfl rfl rfl rfl
  | some t =>
    refine safe_mono _ _ (fun _ s' => (FreshInv env tys B ann s' ∧ Still s s') ∧ OthersStep s s')
      _ ?_ fun _ _ h => ⟨⟨.inl h.1.1, h.1.2⟩, h.2⟩
    rcases hbr with ⟨l, vk, od, rfl, hkl, hod, hmul, hstd, hcls⟩ | hF
    rotate_left
    · obtain ⟨idx, cl, outer⟩ := t
      obtain ⟨id', c, hmem, hfi, hget, hfind⟩ := findH_some _ e op f.henv idx cl outer hfh
      rw [hs2f] at hfi hget
      simp only [List.findIdx?_cons, isMark, Bool.false_eq_true, ↓reduceIte] at hfi
      obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.mp hfi
      obtain ⟨Q, c', o', g, fs, hid', hd', hws, hQ, hh, hsite, hcp, heff, -⟩ :=
        chain_find ws.length ws (Nat.le_refl _) f.body f.henv hc e id' j hmem hj
      exact absurd heff (hF.2.2.1 hid' hd' hh)
    obtain ⟨idx, cl, outer⟩ := t
    obtain ⟨id', c, hmem, hfi, hget, hfind⟩ := findH_some _ e op f.henv idx cl outer hfh
    rw [hs2f] at hfi hget
    simp only [List.findIdx?_cons, isMark, Bool.false_eq_true, ↓reduceIte] at hfi
    obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.mp hfi
    obtain ⟨Q, c', o', g, fs, hid', hd', hws, hQ, hh, hsite, hcp, heff, hog, hidl, hlto, hWc, hcg⟩ :=
      chain_find ws.length ws (Nat.le_refl _) f.body f.henv hc e id' j hmem hj
    subst hws hQ
    have hget' := hget
    simp only [List.getElem?_cons_succ, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
      List.getElem?_cons_zero, Option.some.injEq, SFrame.handle.injEq, true_and] at hget'
    obtain ⟨rfl, rfl⟩ := hget'
    subst hcp
    have hcm : cl ∈ plainClauses hd' := List.mem_of_find?_eq_some hfind
    have hop : cl.op = op := by simpa using List.find?_some hfind
    have hbinds : cl.binds = [] := by
      unfold plainClauses at hcm
      rw [foldl_snoc_map (fun x : OpIdx × BodyId => ({ op := x.1, body := x.2, binds := [] } : Clause))]
        at hcm
      simp only [List.nil_append, List.mem_map] at hcm
      obtain ⟨_, _, rfl⟩ := hcm
      rfl
    obtain ⟨cbb, kl, hBc, hok, hpk, hra⟩ :=
      hcls hid' hd' hh heff (cl.op, cl.body) (mem_plainClauses hcm) hop
    obtain ⟨hlen, hflat, hargv⟩ := valOks_flat (parsOf cbb) ks vs hpk hvs
    have hm : ((env.tys.effects[e]?.bind (·.ops[op]?)).map (·.multi)).getD false = false := by
      simp [hdE, hod, hmul]
    have hdr : s2.frames.drop (Q.length + 1 + 1) = .code g :: fs := by
      rw [hs2f]; simp
    unfold Safe
    rw [run_perform env tys e op vs f.henv s2 _ cl _ g fs cbb kl hfh hm hbinds hok hlen hdr]
    dsimp only
    -- Facts on the states `s1` and `s2`.
    have hd0 := hfr ▸ hd
    have hdf : ∀ w ∈ (Q ++ SFrame.handle id' (plainClauses hd') o' :: SFrame.code g :: fs),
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
        · rw [_hcm1.conts.2.2] at hw; exact Nat.lt_of_lt_of_le (hO w hw y a hy).1 hs1
    have h21 : ∀ a, IsCell s2 a → IsCell s1 a := fun a h =>
      isCell_same_top (s := s1) (s' := s2) (f := f) (g := f1) ⟨_, hs1f⟩ ⟨_, hs2f⟩ hf1c
        (by rw [hs2f, hs1f]; rfl) h (contsSame_of_eq (by rw [← hs2]) (by rw [← hs2]; rfl))
    -- The frame `g` waits at the `handle`.
    have hWg := hWc cl.body ⟨cl.op, mem_plainClauses hcm⟩
    obtain ⟨-, -, -, -, -, lg, ng, -, -, -, -, -, -, -, -, hgp, -, -, -, -⟩ := hWg.pos
    -- The entry of the clause frame.
    generalize hSd : performState s2 (Q.length + 1) = S
    have hSf : S.frames = .code g :: fs := by rw [← hSd, performState, hs2f]; simp
    have hSh : S.heap = s1.heap := by rw [← hSd, ← hs2]; rfl
    have hSk : S.kept = s1.kept := by rw [← hSd, ← hs2]; rfl
    have hSc : S.capture = s1.capture := by rw [← hSd, ← hs2]; rfl
    have hSl : S.lins = s1.lins := by rw [← hSd, ← hs2]; rfl
    have hSS : ∀ a, IsCell S a → IsCell s1 a := fun a h =>
      h21 a (by rw [← hSd] at h; exact isCell_performState h)
    have hkS : s2.conts.size < S.conts.size := by rw [← hSd]; simp [performState]
    obtain ⟨E1, E2, E3, E4, E5, E6⟩ := clause_entry env tys S g fs _ _ cl.body cbb kl o' vs
      s2.conts.size hSf hgp hok hlen (fun x hx => .inl (hargv x hx))
      (by rw [hSk, hSh]; exact hinv1.ksz)
      (own_cells hinv1.own hSh hSk hSc (fun a h => .inl (hSS a h)) (by rw [hSl]; exact Nat.le_refl _))
      (loose_flat S vs hflat) (fun a h => hSh ▸ hlt1 a (hSS a h)) hkS
    generalize hk : s2.conts.size = k at E1 E2 E3 E4 E5 E6 hkS ⊢
    generalize hR : clauseState S g fs cl.body cbb kl o' vs k = R at E1 E2 E3 E4 E5 E6 ⊢
    generalize hG : cFrame cl.body cbb o' kl (argCells cbb vs S) = G at E1 E4
    have hRf : R.frames = .code G :: .clause k :: .code g :: fs := by rw [← hR, ← hG]; rfl
    have hGb : G.body = cl.body := by rw [← hG]; rfl
    have hGh : G.henv = o' := by rw [← hG]; rfl
    have hGv : G.views = [] := by
      rw [← hG]; exact envViews_plain (isEnvL_plain hok.plain) _
    have hRS : R.conts = S.conts ∧ R.nextId = S.nextId ∧ schedView R = schedView S ∧
        R.flow = S.flow := by
      obtain ⟨h, st, kk, cc, e⟩ := argCells_shape cbb vs S
      refine ⟨E6, ?_, ?_, ?_⟩ <;> rw [← hR] <;> simp only [clauseState, allocState, e] <;> rfl
    have hSn : S.nextId = s1.nextId ∧ schedView S = schedView s1 ∧ S.flow = s1.flow := by
      rw [← hSd, ← hs2]; exact ⟨rfl, rfl, rfl⟩
    have hRc : R.conts = s1.conts.push
        { multi := false, st := .fresh, frames := .code f1 :: (Q ++ [.handle id' (plainClauses hd') o']) } := by
      rw [hRS.1, ← hSd, ← hs2]
      simp [performState, List.take_append, List.take_of_length_le (Nat.le_succ Q.length)]
    have hRn : s.nextId ≤ R.nextId := by rw [hRS.2.1, hSn.1]; exact _hcm1.2.2.2
    have hscR1 : ScopesKeep s1 R :=
      ScopesKeep.of_eq (by rw [scopes_of_view hRS.2.2.1, scopes_of_view hSn.2.1])
        (by rw [cur_of_view hRS.2.2.1, cur_of_view hSn.2.1])
    have hscR : ScopesKeep s R := _hcm1.scopesLe.trans hscR1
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
    have hO1 : ∀ a, IsCell s a → ¬ ∃ a' : Addr, IsCell s a' ∧ a ∈ bufsAt s.heap a' :=
      fun a ha ⟨a', ha', hm⟩ => (hinv.own.out a' a ha' hm).1 ha
    have hO2 : ∀ b, (∃ a' : Addr, IsCell s a' ∧ b ∈ bufsAt s.heap a') →
        s.capture.getD b false = false := fun b ⟨a', ha', hm⟩ => hinv.own.capB a' b ha' hm
    -- A cell of a frame below keeps its value or its shape from `s` to `R`.
    have hbelow : ∀ w ∈ (Q ++ SFrame.handle id' (plainClauses hd') o' :: SFrame.code g :: fs),
        ∀ (l' : LocalId) (a : Addr), w.cellOf l' = some a →
        Keeps s R a ∧ R.kept.getD a false = s.kept.getD a false := by
      intro w hw l' a ha
      have hal := hlt w hw l' a ha
      have hnf' : ∀ j : LocalId, f.cells[j]? ≠ some (some a) :=
        fun j hj => hdf w hw j l' a ((cellOf_code f j a).mpr hj) ha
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
    have hcfR : contFrames R = .code f1 :: (Q ++ [.handle id' (plainClauses hd') o']) := by
      have h1 := hnc1
      unfold contFrames at h1 ⊢
      rw [hRc]
      simp only [Array.toList_push, List.flatMap_append, h1, List.nil_append]
      simp
    have hRl : R.lins = s1.lins := E5.trans hSl
    have hk1 : k = s1.conts.size := by rw [← hk, ← hs2]
    have hsubW : ∀ w ∈ (Q ++ SFrame.handle id' (plainClauses hd') o' :: SFrame.code g :: fs),
        w ∈ R.frames ∨ w ∈ contFrames R := by
      intro w hw
      rw [hRf, hcfR]
      simp only [List.mem_append, List.mem_cons] at hw ⊢
      rcases hw with hw | hw | hw | hw
      · exact .inr (.inr (.inl hw))
      · exact .inr (.inr (.inr (.inl hw)))
      · exact .inl (.inr (.inr (.inl hw)))
      · exact .inl (.inr (.inr (.inr hw)))
    have hlkW : ∀ w ∈ (Q ++ SFrame.handle id' (plainClauses hd') o' :: SFrame.code g :: fs),
        ∀ (l' : LocalId) (a : Addr), w.cellOf l' = some a → LinKeepAt s R a :=
      fun w hw l' a ha => linKeep_below hfr hft.2.2.2.2 hRl (List.mem_append_left _ hw) ha
        (hlt w hw l' a ha) (fun j hj => hdf w hw j l' a ((cellOf_code f j a).mpr hj) ha)
        (hO1 a (.inl ⟨w, by rw [hfr]; exact List.mem_cons_of_mem _ hw, l', ha⟩))
    have hctR : s.conts.size ≤ R.conts.size := by
      rw [hRc, Array.size_push, _hcm1.conts.size]; exact Nat.le_succ _
    have hcdR : ∀ j, ClauseDone s j → ClauseDone R j := by
      intro j hj
      obtain ⟨r0, hr0, h1, h2, h3⟩ := hj.keep _hcm1.conts
      have hlt' : j < s1.conts.size := lt_of_getElem? hr0
      refine ⟨r0, ?_, h1, h2, h3⟩
      rw [hRc, Array.getElem?_push]; simp [Nat.ne_of_lt hlt', hr0]
    have hfc := (frag_unique hP cl.body cbb hBc hok.body).1
    have hf1b : f1.body = f.body := by rw [← hf1]
    have hfle : ∀ (l' : LocalId) (a : Addr), f.cells[l']? = some (some a) → a < s1.heap.size :=
      fun l' a ha => addr_lt hinv1 ha
    -- The frame parked at the `perform`.
    have hpk : FrameInv tys bd { R with frames := .code f1 ::
        (Q ++ SFrame.handle id' (plainClauses hd') o' :: SFrame.code g :: fs) } f1
        (c0.run (stmtsOps bd blk blk.stmts.size))
        ((i0.run (stmtsInit blk blk.stmts.size)).run (blk.term.kind.initOps bd.ret)) := by
      have hown' : OwnInv { R with frames := .code f ::
          (Q ++ SFrame.handle id' (plainClauses hd') o' :: SFrame.code g :: fs) } := by
        refine own_cells E1.own rfl rfl rfl (fun a ha => .inl ?_) (Nat.le_refl _)
        rcases ha with ⟨w, hw, y, hy⟩ | ⟨w, hw, y, hy⟩
        · rcases List.mem_cons.mp hw with rfl | hw
          · exact .inr ⟨.code f1, park_of_cont (by rw [hcfR]; exact List.mem_cons_self), y, by
              rw [cellOf_code] at hy ⊢; rw [hf1c]; exact hy⟩
          · rcases hsubW w hw with h | h
            · exact .inl ⟨w, h, y, hy⟩
            · exact .inr ⟨w, park_of_cont h, y, hy⟩
        · exact .inr ⟨w, hw, y, hy⟩
      have h1 := inv_keep (s' := { R with frames := .code f ::
          (Q ++ SFrame.handle id' (plainClauses hd') o' :: SFrame.code g :: fs) }) hinv1 ⟨_, rfl⟩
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
      have hf1e : f1.copyEnvs = f.copyEnvs := by rw [← hf1]
      have hf1v : f1.views = f.views := by rw [← hf1]
      have hio : (i0.run (stmtsInit blk blk.stmts.size)).run
          (TermKind.initOps bd.ret (TermKind.Perform cap op args ⟨l, #[]⟩ n u)) =
          ((i0.run (stmtsInit blk blk.stmts.size)).run (capOps cap)).run
            (List.flatMap Operand.initOps args.toList) := by
        cases cap <;> simp only [TermKind.initOps, capOps, operandsInit, run_append, List.nil_append] <;> rfl
      rw [hkd, hio]
      exact inv_move h1 ⟨_, rfl⟩ hf1c hf1e hf1v rfl rfl rfl rfl rfl (contsSame_of_eq rfl) hf1h
    have hOS : OthersStep s R := by
      refine ⟨othersKept_of_foot hfr hO (notBuf_of_own hinv.own) hft
        (fun a h _ => ⟨(hold a h).1, (hold a h).2.1⟩) hRl, fun w hw y a hy => ?_, hcapk, hctR, hRn,
        hcdR, hscR⟩
      have hIn : ∀ w ∈ (Q ++ SFrame.handle id' (plainClauses hd') o' :: SFrame.code g :: fs),
          w ∈ s.frames ++ contFrames s := fun w hw => by
        rw [hfr]; exact List.mem_append_left _ (List.mem_cons_of_mem _ hw)
      rw [hRf, hcfR] at hw
      rcases List.mem_append.mp hw with hw | hw
      · rcases List.mem_cons.mp hw with rfl | hw
        · have hge := E4 y a ((cellOf_code G y a).mp hy)
          rw [hSh] at hge
          exact .inr (Nat.le_trans hs1 hge)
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
    refine ⟨⟨⟨G, .clause k :: .code g :: fs, cbb, k,
      (⟨false, .fresh, .code f1 :: (Q ++ [.handle id' (plainClauses hd') o'])⟩ : ContRec), f1, Q, id', plainClauses hd', o', g, fs, vk,
      hRf, rfl, hGb ▸ hBc, hGb ▸ hok.body, ?_, by rw [← hG]; rfl,
      viewsOk_nil hGv (isEnvL_plain hok.plain), (.inr fun l' c hl' => by rw [hGv] at hl'; cases hl'),
      (fun p hp => by
        rw [hGh] at hp; exact Nat.lt_of_lt_of_le (Nat.lt_trans (hlto p hp) hidl) hRn),
      by rw [← hG]; rfl, ?_, by rw [← hG]; rfl, hGb ▸ hra, ?_, hGh.trans hog, ?_, ?_, rfl, rfl, rfl, hcfR, ?_, ?_, ?_,
      fun p hp => Nat.lt_of_lt_of_le (hid p (hf1h ▸ hp)) hRn, cl, hcm, hGb.symm⟩, ?_⟩, hOS⟩
    · -- The frame of the clause at its entry.
      rw [hGb]
      exact at_entryCI env tys cbb _ _ R G _ _ (hGb ▸ hok.body) (hGb ▸ hok.reg) htys hfc
        (by rw [← hG]; rfl) (by rw [← hG]; rfl) hok.entry (fun t ht => sub_cEntryC hok ht)
        (fun t ht => sub_cEntryI hok ht) (fun l hk => by
          rw [cEntryC]; exact entryCRun_noTsk (entryLocals_noKont cbb) hfc.tentry
            (tskOf_of_kont hok.kind) l hk) E1
    · -- No two frames have a cell in common.
      rw [hRf, hcfR]
      have hdA : List.Pairwise Disj (.code f1 ::
          (Q ++ SFrame.handle id' (plainClauses hd') o' :: SFrame.code g :: fs)) :=
        List.pairwise_cons.mpr ⟨fun w hw l₁ l₂ a h₁ h₂ => hdf w hw l₁ l₂ a
          ((cellOf_code f l₁ a).mpr (hf1c ▸ (cellOf_code f1 l₁ a).mp h₁)) h₂,
          (List.pairwise_cons.mp hd0).2⟩
      have hperm : (SFrame.code f1 ::
          (Q ++ SFrame.handle id' (plainClauses hd') o' :: SFrame.code g :: fs)).Perm
          (SFrame.code g :: fs ++ SFrame.code f1 :: (Q ++ [SFrame.handle id' (plainClauses hd') o'])) := by
        have e : (SFrame.code f1 ::
            (Q ++ SFrame.handle id' (plainClauses hd') o' :: SFrame.code g :: fs)) =
            (SFrame.code f1 :: (Q ++ [SFrame.handle id' (plainClauses hd') o'])) ++
              (SFrame.code g :: fs) := by simp
        rw [e]; exact List.perm_append_comm
      have hdB := hdA.perm hperm (fun h l₁ l₂ a h₁ h₂ => h l₂ l₁ a h₂ h₁)
      have hold' : ∀ w ∈ (SFrame.code g :: fs ++
          SFrame.code f1 :: (Q ++ [SFrame.handle id' (plainClauses hd') o'])),
          ∀ (y : LocalId) (a : Addr), w.cellOf y = some a → a < s1.heap.size := by
        intro w hw y a ha
        have hw' := hperm.symm.subset hw
        rcases List.mem_cons.mp hw' with rfl | hw'
        · exact hfle y a (hf1c ▸ (cellOf_code _ y a).mp ha)
        · exact Nat.lt_of_lt_of_le (hlt w hw' y a ha) hs1
      refine List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨?_, hdB⟩⟩
      · intro w hw l₁ l₂ a h₁ h₂
        have hge := E4 l₁ a ((cellOf_code G l₁ a).mp h₁)
        rw [hSh] at hge
        rcases List.mem_cons.mp hw with rfl | hw
        · simp [SFrame.cellOf] at h₂
        · exact absurd (hold' w hw l₂ a h₂) (Nat.not_lt.mpr hge)
      · intro w _ l₁ l₂ a h₁ _
        simp [SFrame.cellOf] at h₁
    · -- The frame `g` waits for the clause body.
      rw [hGb]
      exact waits_keep g fs cl.body hWg
        (fun w hw l' a ha => hbelow w (List.mem_append_right _ (List.mem_cons_of_mem _ hw)) l' a ha)
        hcapk hksR E1.own
        (fun w hw => hsubW w (List.mem_append_right _ (List.mem_cons_of_mem _ hw)))
        (fun w hw l' a ha => hlkW w (List.mem_append_right _ (List.mem_cons_of_mem _ hw)) l' a ha)
        hctR hscR
    · exact chain_keep fs g.body g.henv hcg
        (fun w hw l' a ha => hbelow w (List.mem_append_right _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw))) l' a ha)
        hcapk hksR E1.own
        (fun w hw => hsubW w (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw))))
        (fun w hw l' a ha => hlkW w (List.mem_append_right _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw))) l' a ha)
        hctR hRn hcdR hscR (fun h => h.of_eq hrtR)
    · rw [hRc, Array.getElem?_push, hk1]; simp
    · intro j r' hj hr'
      have hj' : j ≠ s1.conts.size := hk1 ▸ hj
      rw [hRc, Array.getElem?_push] at hr'
      simp only [hj', ↓reduceIte] at hr'
      exact (hnf.keep _hcm1.conts) j r' hr'
    · have hf1k : f1.block = f.block := by rw [← hf1]
      have hf1s : f1.stmt = f.stmt := by rw [← hf1]
      have hf1v : f1.views = f.views := by rw [← hf1]
      have hf1p : f1.pending = some ⟨⟨l, #[]⟩, some n⟩ := by rw [← hf1]
      have hf1ch : f1.chain = false := by rw [← hf1]; exact hch
      refine ⟨fun bd' hb' => ?_, hf1b ▸ hB, by rw [← hf1]; exact hfo, bd, blk, c0, i0, cap, op,
        args, l, n, u,
        hf1b ▸ hb, hf1k ▸ hblk, hf1b ▸ hf1k ▸ hc0, hf1b ▸ hf1k ▸ hi0, hcl, hf1s.trans hst, hkd, hf1p,
        hf1ch, hkl, hpk⟩
      rw [hf1b, hb] at hb'; cases hb'
      exact views_keep hvw hf1v (fun l' a h => .inl ⟨l', hf1c ▸ h⟩)
        (fun w hw y a hy => (hbelow w hw y a hy).1) hcapk
    · rw [hf1b, hf1h]
      exact chain_keep _ f.body f.henv hc hbelow hcapk hksR E1.own hsubW hlkW hctR hRn hcdR hscR
        (fun h => h.of_eq hrtR)
    · refine _hcm1.still.trans ⟨?_, ?_⟩
      · rw [hRS.2.2.1, hSn.2.1]
      · rw [hRS.2.2.2, hSn.2.2]

/-- The stack invariant (M5 to M9): `StackInv0` with no fresh continuation, a clause
runs with a fresh continuation (`FreshInv`), the task unwinds to its end (`UnwF`, M9
step D part 3), or the parked frames of a dropped continuation unwind on the frame that
waits at the `handle` (`UnwD`, M9 step D part 4). -/
def StackInv (env : Env) (tys : Tys) (B : BodyId → Prop) (ann : BodyId → CellAnn × CellAnn)
    (s : State) : Prop :=
  (StackInv0 env tys B ann s ∧ NoFresh s) ∨ FreshInv env tys B ann s ∨
    (UnwF env s ∧ AllAbort env tys B) ∨ UnwD env tys B ann s

/-- What a step of the current task gives to the other tasks: their cells keep their
values, `Others` holds after the step, and the background facts of their stacks
keep (`BgKeep`). -/
theorem others_ok {s s' : State} (hO : Others s) (h : OthersStep s s') (hs : Steady s s') :
    OthersKept s s' ∧ Others s' ∧ BgKeep s s' :=
  ⟨h.1, hO.step' h.1 h.2.1 hs.taskFrames, h.2.2⟩

/-- The main theorem of stage M5: a step of a stack of frames of the fragment has no
UB and keeps the stack invariant, but at the end of the task: the `Return` of the last
frame, or the end of an unwinding of the task. The step keeps the cells of the other
tasks (M10 part 2). -/
theorem stack_step (env : Env) (tys : Tys) (B : BodyId → Prop)
    (ann : BodyId → CellAnn × CellAnn) (hP : ProgFrag env tys B ann) (s : State)
    (hs : StackInv env tys B ann s) (hl : ¬ LastReturn env s) (he : ¬ UnwEnd s)
    (t : Weft.Sem.Task) (ht : s.tasks[s.cur]? = some t) (hcn : t.cancel = false)
    (hex : s.expired = []) (hso : ScopesOk s)
    (hns : StackInv0 env tys B ann s → NoFresh s → ¬ AtSleep env tys ann s)
    (hO : Others s) (hnw : StackInv0 env tys B ann s → NoFresh s → ¬ AtWaitB env s)
    (hnsp : StackInv0 env tys B ann s → NoFresh s → ¬ AtSpawn env s) :
    Safe (step env) s fun _ s' =>
      (StackInv env tys B ann s' ∧ Steady s s') ∧ (OthersKept s s' ∧ Others s' ∧ BgKeep s s') ∧
        (s'.flow = s.flow ∨ (StackInv0 env tys B ann s' ∧ NoFresh s' ∧ PreMoveS env tys s')) := by
  rcases hs with ⟨h0, hnf⟩ | hf | ⟨⟨r, hu, hks⟩, haa⟩ | hD
  · by_cases hro : RootAt env tys ann s
    · refine safe_mono _ s _ _ (root_step env tys B ann hP s h0 hnf hro t ht hO) ?_
      rintro _ s' ⟨⟨⟨h0', hcm⟩, hOS⟩, hpf⟩
      have hnf' := hnf.keep hcm.conts
      exact ⟨⟨.inl ⟨h0', hnf'⟩, hcm.steady⟩, others_ok hO hOS hcm.steady,
        hpf.imp id fun h => ⟨h0', hnf', h⟩⟩
    by_cases hap : AtPerform env s
    · exact safe_mono _ s _ _ (stack_perform env tys B ann hP s h0 hnf hap hro t ht hO)
        fun _ _ h => ⟨⟨.inr (h.1.1.imp id .inl), h.1.2.steady⟩,
          others_ok hO h.2 h.1.2.steady, .inl h.1.2.2⟩
    by_cases hsct : AtScopeT env s
    · obtain ⟨f, ws, bd, blk, sc, dest, n, u, hfr, hb, hblk, hst, hkd⟩ := hsct
      obtain ⟨f', ws', bd', hfr', hB, hb', hat, hch, hc, hd, hvw, -, hid, hfo⟩ := h0
      rw [hfr] at hfr'; cases hfr'
      rw [hb] at hb'; cases hb'
      exact safe_mono _ s _ _ (stack_scope env tys B ann hP s f ws bd hfr hB hb hat hch hc hd hvw
        blk hblk hst sc dest n u hkd hnf.frames hO hid hfo) fun _ _ h =>
          ⟨⟨.inl ⟨h.1.1, hnf.keep h.1.2.1⟩, h.1.2.2.1⟩, others_ok hO h.2 h.1.2.2.1, .inl h.1.2.2.2⟩
    refine safe_mono _ s _ _ (stack_step0 env tys B ann hP s h0 hnf hl hap (hns h0 hnf) hsct hO hso (hnw h0 hnf)
      (hnsp h0 hnf)) ?_
    rintro _ s' ⟨⟨⟨h0', hcm⟩, hOS⟩, hpf⟩
    have hnf' := hnf.keep hcm.conts
    exact ⟨⟨.inl ⟨h0', hnf'⟩, hcm.steady⟩, others_ok hO hOS hcm.steady,
      hpf.imp id fun h => ⟨h0', hnf', h⟩⟩
  · by_cases hk0 : ∀ f ws, s.frames = .code f :: ws → ∀ bd blk, env.prog.bodies[f.body]? = some bd →
        bd.blocks[f.block]? = some blk → f.stmt < blk.stmts.size
    · exact safe_mono _ s _ _ (stack_fresh_stmt env tys B ann hP s hf hO hk0)
        fun _ _ h => ⟨⟨.inr (.inl h.1.1), h.1.2.steady⟩, others_ok hO h.2 h.1.2.steady,
          .inl h.1.2.2.1⟩
    -- At the end of its entry block the clause frame is at the `resume` or at a `Return`.
    by_cases hR : ∀ f ws, s.frames = .code f :: ws → ∀ bd blk, env.prog.bodies[f.body]? = some bd →
        bd.blocks[f.block]? = some blk → blk.term.kind ≠ .Return
    · exact safe_mono _ s _ _ (stack_resume env tys B ann hP s hf hO hk0 hR)
        fun _ _ h => ⟨⟨.inl h.1.1.1, h.1.1.2⟩, others_ok hO h.1.2 h.1.1.2,
          .inr ⟨h.1.1.1.1, h.1.1.1.2, h.2⟩⟩
    · exact safe_mono _ s _ _ (stack_clause_ret env tys B ann hP s hf hO hk0 hR)
        fun _ _ h => ⟨⟨.inr (.inr (.inr h.1.1)), h.1.2.steady⟩, others_ok hO h.2 h.1.2.steady,
          .inl h.1.2.2⟩
  · exact safe_mono _ s _ _ (unw_step env _ [] s hu fun pre e => he ⟨_, pre, e⟩)
      fun _ _ h => ⟨⟨.inr (.inr (.inl ⟨⟨r, h.1, by rw [h.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1]; exact hks⟩, haa⟩)),
        h.2.1.steady⟩, ⟨h.2.2.others, unwInvR_others h.1, h.2.2.bg h.2.1⟩,
        .inl h.2.1.2⟩
  · by_cases hE : UnwDEnd s
    · exact safe_mono _ s _ _ (unwD_end env tys B ann hP s hD hE t ht hcn hex hso)
        fun _ _ h => ⟨⟨.inl h.1.1, h.1.2⟩, ⟨h.2.1, h.2.2.1, h.2.2.2.1⟩,
          .inr ⟨h.1.1.1, h.1.1.2, h.2.2.2.2⟩⟩
    · refine safe_mono _ s _ _ (unwD_step env tys B ann s hD hE) fun _ _ h => ?_
      obtain ⟨_, _, _, _, _, _, _, _, hU, -⟩ := h.1.1
      exact ⟨⟨.inr (.inr (.inr h.1.1)), h.1.2.steady⟩, ⟨h.2.1, unwInvR_others hU, h.2.2⟩, .inl h.1.2.2⟩

end Weft.Safety
