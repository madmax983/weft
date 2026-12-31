/-
A call of `sleep` in a program with one task (Track M, stage M10 part 1).

`sleep(d)` waits for its destination, then performs `Clock.sleep` (the root handler
takes it: no handler of the program takes `Clock`) or calls `sleepFor`. The task blocks
with one timer (`sleptState`), and the top frame waits for a unit (`SleepInv`). When the
timer wakes the task, the unit goes to the frame, which goes on at its next block
(`sleep_wake`).
-/
import Weft.Safety.Perform

namespace Weft.Safety

open Weft.Sem Weft.IR


/-- The rest of a call of `sleep` after `await`: a `perform` of `Clock.sleep` if the
program declares `Clock`, else `sleepFor`. -/
def sleepRest (env : Env) (dv : Val) (henv : HEnv) : M Unit := do
  let clock? := (List.range env.tys.effects.size).find? fun e =>
    (env.tys.effects[e]?.map (·.identity)) == some "Clock"
  match clock? with
  | some e =>
    let op := ((env.tys.effects[e]?.bind fun d => d.ops.toList.findIdx? (·.name == "sleep"))).getD 0
    perform env e op [dv] henv
  | none => sleepFor (← durArg dv)

/-- The run of a call of `sleep`. -/
theorem run_callFn_sleep (env : Env) (fn : FnId) (d : FnDecl) (dv : Val)
    (dest : Place) (next : Option BlockId) (s : State) (f : Frame) (ht : TopIs s f)
    (hd : env.prog.fns[fn]? = some d) (hdb : d.body = none) (hi : d.intrinsic = none)
    (hn : d.name = "sleep") :
    StateT.run (ExceptT.run (callFn env fn [dv] dest next)) s =
      StateT.run (ExceptT.run (sleepRest env dv f.henv))
        (withTop s { f with pending := some ⟨dest, next⟩ }) := by
  unfold callFn
  simp only [run_bind, hd, hdb, run_top s f ht, hi, hn]
  unfold await
  simp only [run_bind, run_top s f ht]
  rw [run_setTop s f _ ht]
  rfl



/-- Key `k` comes before key `key` in the timer list. -/
def keyLt (key k : Nat × Nat) : Bool := k.1 < key.1 || (k.1 == key.1 && k.2 < key.2)

/-- The timer list after `addTimer` puts the timer `tm` with the key `key` in it: after
the timers with a smaller key (M10 part 2). -/
def insTimer (ts : List ((Nat × Nat) × Timer)) (key : Nat × Nat) (tm : Timer) :
    List ((Nat × Nat) × Timer) :=
  ts.filter (fun x => keyLt key x.1) ++ [(key, tm)] ++ ts.filter (fun x => !keyLt key x.1)

@[simp] theorem insTimer_nil (key : Nat × Nat) (tm : Timer) : insTimer [] key tm = [(key, tm)] :=
  rfl

/-- The timers of the list and the new one are the timers after `insTimer`. -/
theorem mem_insTimer {ts : List ((Nat × Nat) × Timer)} {key : Nat × Nat} {tm : Timer}
    {x : (Nat × Nat) × Timer} : x ∈ insTimer ts key tm ↔ x = (key, tm) ∨ x ∈ ts := by
  unfold insTimer
  simp only [List.mem_append, List.mem_filter, List.mem_singleton]
  constructor
  · rintro ((⟨h, -⟩ | h) | ⟨h, -⟩)
    · exact .inr h
    · exact .inl h
    · exact .inr h
  · rintro (h | h)
    · exact .inl (.inr h)
    · cases hb : keyLt key x.1
      · exact .inr ⟨h, rfl⟩
      · exact .inl (.inl ⟨h, rfl⟩)

/-- The state after `sleepFor ms` blocks task `cur` with a timer (M10 part 1). -/
def sleptState (W : State) (seq : Nat) (ms : Nat) : State :=
  { W with timerSeq := W.timerSeq + 1,
           timers := insTimer W.timers (W.now + ms, W.timerSeq + 1) (.wake W.cur seq .unit),
           tasks := W.tasks.modify W.cur fun x =>
             { x with st := .blocked, wait := some .sleep, suspended := true },
           flow := .block }

/-- `sleepFor` in a cancelled task aborts the task (U4a). -/
theorem run_sleepFor_cancel (s : State) (t : Weft.Sem.Task) (ht : s.tasks[s.cur]? = some t)
    (hcn : t.cancel = true) (hc : AllCode s.frames) (ms : Nat) :
    StateT.run (ExceptT.run (sleepFor ms)) s = (.ok (), abortedState s .cancelled) := by
  unfold sleepFor
  simp only [run_bind, run_checkInterrupt_cancel s t ht hcn hc, ↓reduceIte, run_pure]



/-- The frames of a stack whose top frame is on an unwinding (U5f.6): `checkInterrupt`
defers. -/
def OnUnw (fs : List SFrame) : Prop :=
  ∃ g W ab af p k r, fs = .code g :: .unwind W ab af p k :: r

/-- `sleepFor` has no UB: it blocks the task with one timer, or it aborts a cancelled task,
or an expired timeout fires (U5b). -/
theorem safe_sleepFor (s : State) (t : Weft.Sem.Task) (ht : s.tasks[s.cur]? = some t)
    (hc' : AllCode s.frames ∨ OnUnw s.frames) (ms : Nat) :
    Safe (sleepFor ms) s fun _ s' => s' = sleptState s t.waitSeq ms ∨
      ((t.cancel = true ∧ s' = abortedState s .cancelled) ∨ (t.cancel = false ∧ IntFire s s')) ∧
        AllCode s.frames := by
  rcases hc' with hc | ⟨g, W, ab, af, p, k, r, hfr⟩
  rotate_left
  · unfold sleepFor taskOf addTimer block setTask
    simp only [Safe, run_bind, run_checkInterrupt_codeU s g W ab af p k r t hfr ht, run_get, ht,
      run_pure, run_modify, Bool.false_eq_true, ↓reduceIte]
    exact .inl rfl
  cases hcn : t.cancel
  · unfold sleepFor
    refine safe_bind _ _ s _ _ (safe_checkInterruptF s t ht hcn hc) ?_
    rintro r s1 (⟨rfl, rfl, -⟩ | ⟨rfl, hL⟩)
    · unfold taskOf addTimer block setTask
      simp only [Safe, run_bind, run_get, ht, run_pure, run_modify, Bool.false_eq_true, ↓reduceIte]
      exact .inl rfl
    · simp only [Safe, ↓reduceIte, run_pure]
      exact .inr ⟨.inr ⟨trivial, hL⟩, hc⟩
  · unfold Safe; rw [run_sleepFor_cancel s t ht hcn hc ms]; exact .inr ⟨.inl ⟨rfl, rfl⟩, hc⟩

/-- A `Duration` or an integer. -/
def DurV (v : Val) : Prop := (∃ x, v = .dur x) ∨ ∃ x, v = .int x

/-- `durArg` of a `Duration` or an integer reads no state. -/
theorem run_durArg (v : Val) (hv : DurV v) (s : State) :
    ∃ ms, StateT.run (ExceptT.run (durArg v)) s = (.ok ms, s) := by
  rcases hv with ⟨x, rfl⟩ | ⟨x, rfl⟩ <;>
  · unfold durArg derefVal
    rw [deepFuel_succ]
    unfold derefVal.go
    simp only [run_bind, run_pure]
    exact ⟨_, rfl⟩

/-- The rest of a call of `sleep` has no UB: it faults, or it blocks the task. -/
theorem safe_sleepRest (env : Env) (dv : Val) (henv : HEnv) (W : State) (t : Weft.Sem.Task)
    (ht : W.tasks[W.cur]? = some t)
    (hc : AllCode W.frames ∨ OnUnw W.frames) (hdv : DurV dv)
    (hse : SleepEnv env)
    (hnh : ∀ e op, (∀ (hid : HandlerId) (hd : HandlerDecl), env.prog.handlers[hid]? = some hd →
      hd.effect ≠ e) → findH W.frames e op henv = none) :
    Safe (sleepRest env dv henv) W fun _ s' =>
      (∃ ms, s' = sleptState W t.waitSeq ms) ∨
        ((t.cancel = true ∧ s' = abortedState W .cancelled) ∨
          (t.cancel = false ∧ IntFire W s')) ∧ AllCode W.frames := by
  obtain ⟨ms, hms⟩ := run_durArg dv hdv W
  unfold sleepRest
  cases hf : (List.range env.tys.effects.size).find? (fun e =>
      (env.tys.effects[e]?.map (·.identity)) == some "Clock") with
  | none =>
    unfold Safe
    simp only [run_bind, hms]
    show Safe (sleepFor ms) W _
    exact safe_mono _ _ _ _ (safe_sleepFor W t ht hc ms) fun _ _ h =>
      h.imp (fun h => ⟨ms, h⟩) id
  | some e =>
    obtain ⟨d, j, hd, hstd, hn, hj, hnoh⟩ := hse e hf
    have hop : ((env.tys.effects[e]?.bind fun d => d.ops.toList.findIdx? (·.name == "sleep"))).getD 0 = j := by
      simp [hd, hj]
    rw [List.findIdx?_eq_some_iff_getElem] at hj
    obtain ⟨hjl, hjp, -⟩ := hj
    have hon : (d.ops[j]?.map (·.name)) = some "sleep" := by
      rw [Array.getElem?_eq_getElem (by simpa using hjl)]
      simp only [Option.map_some, Option.some.injEq]
      simpa using hjp
    have e1 : StateT.run (ExceptT.run (taskOf W.cur)) W = (.ok t, W) := by
      unfold taskOf; simp only [run_bind, run_get, ht]; rfl
    obtain ⟨sm, e2⟩ : ∃ sm, StateT.run (ExceptT.run (simOf W.cur)) W = (.ok sm, W) := by
      unfold simOf framesOf
      simp only [run_bind, run_get, beq_self_eq_true, ↓reduceIte, run_pure]
      cases simIn W.frames <;> exact ⟨_, rfl⟩
    simp only [hop]
    unfold perform findHandler rootOp
    unfold Safe
    simp only [run_bind, run_get, run_pure, hnh e j hnoh, hd, hstd, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte, e1, e2, hn, hon, Option.getD_some]
    by_cases hcz : (env.noRuntime && sm.isNone && !("Clock" == "Fail" && t.scope.isSome)) = true
    · simp only [hcz, ↓reduceIte, run_bind]; exact trivial
    simp only [Bool.not_eq_true] at hcz
    simp only [hcz, Bool.false_eq_true, ↓reduceIte, run_bind, hms]
    show Safe (sleepFor ms) W _
    exact safe_mono _ _ _ _ (safe_sleepFor W t ht hc ms) fun _ _ h =>
      h.imp (fun h => ⟨ms, h⟩) id




/-- The end of a call whose frame waits at a native call: the value goes to the
destination, and the frame goes on at the next block. Only the cell of the destination
changes. -/
theorem call_wait_tail {O : Addr → Prop} (env : Env) (tys : Tys) (bd : Body) (ca ia : CellAnn)
    (W : State) (g : Frame) (fs : List SFrame) (hfrag : Frag tys bd ca ia)
    (hb : env.prog.bodies[g.body]? = some bd) (hr : NoRegion env g.body) (htys : env.tys = tys)
    (blk : Block) (c0 i0 : Cells) (hblk : bd.blocks[g.block]? = some blk)
    (hc0 : ca[g.block]? = some (some c0)) (hi0 : ia[g.block]? = some (some i0))
    (hcl : blk.cleanup = false) (fn : FnId) (ty : Array TyId) (args : Array Operand)
    (l : LocalId) (caps : CapArgs) (n : BlockId) (u : Option BlockId)
    (hk : blk.term.kind = .Call (.Fn fn ty) args ⟨l, #[]⟩ caps (some n) u)
    (hfr : W.frames = .code g :: fs) (hch : g.chain = false)
    (hp : g.pending = some ⟨⟨l, #[]⟩, some n⟩)
    (hinv : FrameInv tys bd W g (c0.run (stmtsOps bd blk blk.stmts.size))
      ((i0.run (stmtsInit blk blk.stmts.size)).run (operandsInit args)))
    (k : VTy) (hkl : kindOf tys bd l = some k) (v : Val) (hv : ValOk k v) :
    Safe (deliver env v) W fun _ s' =>
      (∃ g', At env tys bd ca ia s' g' ∧ g'.cells = g.cells ∧ g'.body = g.body ∧
        g'.chain = g.chain ∧ Moved bd g g' ∧ g'.block = n ∧ g'.stmt = 0) ∧ FootP g O W s' ∧
      (g.block < n → s'.flow = W.flow) ∧
      ∀ x : Addr, g.cells[l]? ≠ some (some x) → s'.heap[x]? = W.heap[x]? := by
  have hlt : g.block < bd.blocks.size := lt_of_getElem? hblk
  have hbe : bd.blocks[g.block] = blk := by
    rw [Array.getElem?_eq_getElem hlt] at hblk; exact Option.some.inj hblk
  have hug : UsesOnly blk.term.kind.useOps := by
    rw [hk]
    exact usesOnly_append (usesOnly_append (fun _ h => by cases h) (usesOnly_flatMap _))
      (usesOnly_place _)
  -- The cell of the destination.
  obtain ⟨-, hops, -, -⟩ := (hbe ▸ hfrag.cells.2.2 g.block hlt) c0 hc0
  rw [blockOpsE, opsOk_append, run_envOps, ← stmtsOps_all] at hops
  have hcl' : (c0.run (stmtsOps bd blk blk.stmts.size)).has l = true := by
    simp only [Bool.and_eq_true] at hops
    refine opsOk_uses bd _ _ (fun op ho => hug op (List.mem_filter.mp ho).1) hops.2 l
      (mem_envOps ?_ (hfrag.dests _ _ hblk _ _ _ _ _ _ hk))
    rw [hk]; simp [TermKind.useOps, Place.useOps]
  obtain ⟨b, hbc⟩ := hinv.cell l hcl'
  have hsz : l < ((i0.run (stmtsInit blk blk.stmts.size)).run (operandsInit args)).size := by
    rw [← hinv.fsz]; exact lt_of_getElem? hbc
  obtain ⟨-, old, ho, hcv⟩ := hinv.live l b hbc
  have hold : Flat old := hcv.flat (vecOf_of_kind hkl) (ownOf_of_kind hkl) (fnOf_of_kind hkl) (tskOf_of_kind hkl)
  have hBW : bufsAt W.heap b = [] := by
    simp only [bufsAt, ho, flat_tree _ hold, Option.getD_some]
  have hdrop : dropBufs W.heap W b = W := by simp [dropBufs, dropAt_nil hBW]
  have hst := store_inv hinv l b hbc k hkl v hv hsz
  have hd2 := deliver_dropN env W g fs v l b old n hfr hch hp
    (plain_of_inv hinv hbc) ho hinv.own hr hold.notTask
  rw [hdrop] at hd2
  refine safe_mono _ _ _ _ hd2 ?_
  rintro _ s' ⟨htop, hheap, hkept, hcapt, htl, hli, hcm, hfl⟩
  have h3 := inv_move (s' := s')
    (g := { g with pending := none, chain := false, block := n, stmt := 0 })
    hst htop rfl rfl rfl hheap (by rw [hkept]; rfl) (by rw [hcapt]; rfl)
    (by rw [htl]; show fs = W.frames.tail; rw [hfr]; rfl) (by rw [hli]; rfl)
  obtain ⟨-, -, -, hsucc⟩ := (hbe ▸ hfrag.cells.2.2 g.block hlt) c0 hc0
  obtain ⟨t, ht, hsub⟩ := hsucc n (by rw [hk]; simp [TermKind.succs, TermKind.normalSuccs])
  obtain ⟨-, -, hisucc⟩ := (hbe ▸ hfrag.init.2.2 g.block hlt) i0 hi0
  obtain ⟨t', ht', -, hsub'⟩ := hisucc n (by rw [hk]; simp [TermKind.succs, TermKind.normalSuccs])
  have hnl : n < bd.blocks.size := hfrag.cells.1 ▸ lt_of_getElem? ht
  have hncl : bd.blocks[n].cleanup = false := by
    obtain ⟨b', hb', hc'⟩ := (hfrag.blocks g.block blk c0 i0 hblk hc0 hi0 hcl).2.2.1 n
      (by rw [hk]; simp [TermKind.normalSuccs])
    rw [Array.getElem?_eq_getElem hnl] at hb'; cases hb'; exact hc'
  rw [Body.blockOps, run_append, run_usesOnly _ _ hug, ← stmtsOps_all] at hsub
  rw [Body.initBlockOps, run_append, ← stmtsInit_all, hk] at hsub'
  simp only [TermKind.initOps, List.nil_append, TermKind.edgeOps, ↓reduceIte,
    Place.writeOps, Array.isEmpty_empty] at hsub'
  have htc := hfrag.tedges g.block blk c0 hblk hc0 n
    (by rw [hk]; simp [TermKind.succs, TermKind.normalSuccs]) t ht
  rw [Body.blockOps, run_append, run_usesOnly _ _ hug, ← stmtsOps_all] at htc
  have h4 := inv_sub h3 hsub hsub' (hfrag.closed n t' ht') htc
  refine ⟨⟨{ g with pending := none, chain := false, block := n, stmt := 0 },
    ⟨hb, hr, ⟨bd.blocks[n], t, t', Array.getElem?_eq_getElem hnl, ht, ht', hncl, Nat.zero_le _,
      by simp only [stmtsOps, stmtsInit, List.take_zero, List.flatMap_nil]; exact h4⟩, htys,
      noGuard_start rfl⟩,
    rfl, rfl, by simp [hch],
    ⟨rfl, rfl, rfl, Or.inr ⟨blk, hblk, by rw [hk]; simp [TermKind.succs, TermKind.normalSuccs], rfl⟩, rfl⟩,
    rfl, rfl⟩, ?_, hfl, fun x hx => ?_⟩
  rotate_left
  · have hxb : x ≠ b := fun e' => hx (e' ▸ hbc)
    rw [hheap, storeCell_heap]
    simp only [Ne.symm hxb, false_and, ↓reduceIte]
  -- The footprint: only the cell of `l` changes.
  have hSz : s'.heap.size = W.heap.size := by
    rw [hheap]; simp only [storeCell, Array.size_set!]
  refine ⟨by rw [hSz]; exact Nat.le_refl _, fun x hx hnf _ => ⟨keeps_of_eq ?_, ?_⟩,
    by rw [htl, hfr]; rfl, hcm, linFoot_of_eq hli⟩
  · have hxb : x ≠ b := fun e' =>
      hnf l (hinv.notLent (hfrag.udests _ _ hblk _ (by rw [hk]; rfl))) (e' ▸ hbc)
    rw [hheap, storeCell_heap]
    simp only [Ne.symm hxb, false_and, ↓reduceIte]
  · exact ⟨by rw [hkept], by rw [hcapt]⟩


/-- The stack of a task that sleeps (M10 part 1): the top frame waits for a unit at a
call of `sleep`, and the frames below it are as in `StackInv0`. -/
def SleepInv0 (env : Env) (tys : Tys) (B : BodyId → Prop) (ann : BodyId → CellAnn × CellAnn)
    (s : State) : Prop :=
  ∃ (f : Frame) (ws : List SFrame) (bd : Body) (blk : Block) (c0 i0 : Cells) (fn : FnId)
    (ty : Array TyId) (args : Array Operand) (l : LocalId) (caps : CapArgs) (n : BlockId)
    (u : Option BlockId),
    s.frames = .code f :: ws ∧ B f.body ∧ env.prog.bodies[f.body]? = some bd ∧
    NoRegion env f.body ∧ env.tys = tys ∧ bd.blocks[f.block]? = some blk ∧
    (ann f.body).1[f.block]? = some (some c0) ∧ (ann f.body).2[f.block]? = some (some i0) ∧
    blk.cleanup = false ∧ blk.term.kind = .Call (.Fn fn ty) args ⟨l, #[]⟩ caps (some n) u ∧
    f.pending = some ⟨⟨l, #[]⟩, some n⟩ ∧ f.chain = false ∧ kindOf tys bd l = some .unit ∧
    FrameInv tys bd s f (c0.run (stmtsOps bd blk blk.stmts.size))
      ((i0.run (stmtsInit blk blk.stmts.size)).run (operandsInit args)) ∧
    Chain env tys B ann s f.body f.henv ws ∧ List.Pairwise Disj s.frames ∧
    ViewsOk tys bd s f ws ∧
    (f.block ≠ bd.entry ∨ ∀ (j : Nat) (e : VTy), envFieldB tys bd j ≠ some (.vec e)) ∧
    (∀ p ∈ f.henv, p.2 < s.nextId) ∧ f.owned = [] ∧
    (KontRule env.tys bd → (∃ k rest, ws = .clause k :: rest) → f.block ∉ resumeRegion bd) ∧
    KontTop env f ws ∧
    /- No element reference has a value at the call (stage EL, `BlockFrag`). -/
    erefFree tys bd (i0.run (stmtsInit blk blk.stmts.size)) = true

/-- A timeout that fires on the stack of a task that sleeps (at the start of its quantum,
U5b.2c) starts the unwinding after the timeout. -/
theorem late_sleep {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} (hP : ProgFrag env tys B ann)
    {s : State} (h : SleepInv0 env tys B ann s) (hnf : NoFresh s) (hO : Others s) (hso : ScopesOk env tys B s) {S' : State}
    (hL : IntFire s S') :
    ((UnwT env tys B S' ∨ UnwTH env tys B ann S') ∧ StillD s S') ∧ OthersStep s S' := by
  obtain ⟨f, ws, bd, _, _, _, _, _, _, _, _, _, _, hfr, hB, hb, hr, hty, -, -, -, -, -, -, -, -,
    hinv, hc, hd, -, -, -, hfo, -⟩ := h
  exact late_here hP hfr hB hb hr hfo hc hd hnf hO hinv hty hso hL

/-- A cancel aborts a task that sleeps, at the start of its quantum (stage X). -/
theorem abort_sleep {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} (hP : ProgFrag env tys B ann) (haa : AllAbort env tys B)
    {s : State} (h : SleepInv0 env tys B ann s) (hnf : NoFresh s) (hO : Others s) (r : TaskRes)
    (hac : ∀ w ∈ s.frames, isUnwind w = false) (her : EndR r := by end_r) :
    ((UnwF env (abortedState s r) ∧ AllAbort env tys B) ∧ Still s (abortedState s r)) ∧
      OthersStep s (abortedState s r) := by
  obtain ⟨f, ws, bd, _, _, _, _, _, _, _, _, _, _, hfr, hB, hb, hr, -, -, -, -, -, -, -, -, -,
    hinv, hc, hd, -, -, -, hfo, -⟩ := h
  exact abort_here hP haa hfr hB hb hr hfo hc hd hnf hO hinv r
    (fun w hw => hac w (by rw [hfr]; exact List.mem_cons_of_mem _ hw))

/-- The stack while the task sleeps, with no fresh continuation. -/
def SleepInv (env : Env) (tys : Tys) (B : BodyId → Prop) (ann : BodyId → CellAnn × CellAnn)
    (s : State) : Prop :=
  SleepInv0 env tys B ann s ∧ NoFresh s

/-- A step at a call of `sleep` (M10 part 1) has no UB: it faults (no run time), or the
task blocks with one timer and the top frame waits for a unit. -/
theorem sleep_step (env : Env) (tys : Tys) (B : BodyId → Prop)
    (ann : BodyId → CellAnn × CellAnn) (hP : ProgFrag env tys B ann) (s : State)
    (h0 : StackInv0 env tys B ann s) (hnf : NoFresh s) (hsl : AtSleep env tys ann s)
    (t : Weft.Sem.Task) (ht : s.tasks[s.cur]? = some t) (hca : t.cancel = true → AllAbort env tys B)
    (hso : ScopesOk env tys B s) (hO : Others s) :
    Safe (step env) s fun _ s' => (∃ W ms, SleepInv env tys B ann W ∧
      s' = sleptState W t.waitSeq ms ∧ schedView W = schedView s ∧ OthersStep s W) ∨
      (((UnwF env s' ∧ AllAbort env tys B) ∧ Still s s') ∧ OthersStep s s') ∨
      (((UnwT env tys B s' ∨ UnwTH env tys B ann s') ∧ StillD s s') ∧ OthersStep s s') := by
  have hnc := hnf.frames
  obtain ⟨f, ws, bd, hfr, hB, hb, hat, hch, hc, hd, hvw, hpm, hid, hfo, htk⟩ := h0
  obtain ⟨f', ws', bd', blk, fn, ty, args, dest, caps, n, u, i0', hfr', hb', hblk, hst, hkd,
    hi0', hsc⟩ := hsl
  rw [hfr] at hfr'
  have e1 := List.cons.inj hfr'
  injection e1.1 with e3
  subst e3; have e2 := e1.2; subst e2
  rw [hb] at hb'; cases hb'
  have hfrag := (frag_unique hP f.body bd hB hb).1
  have htys := hat.tyEq
  obtain ⟨hb2, hr, ⟨blk', c0, i0, hblk', hc0, hi0, hcl, -, hinv⟩, -⟩ := id hat
  rw [hblk] at hblk'; cases hblk'
  rw [hi0] at hi0'
  have hii : i0 = i0' := by injection hi0' with h; injection h
  subst hii
  rw [hst] at hinv
  obtain ⟨d, nn, k, rfl, hproj, hd', hdb, hi, hnm, hsz, hks, hk, hkl, hse⟩ := hsc
  obtain ⟨l, pj⟩ := dest
  simp only at hproj
  subst hproj
  have hpm' : f.block ≠ bd.entry ∨ ∀ (j : Nat) (e : VTy), envFieldB tys bd j ≠ some (.vec e) :=
    entry_lite hP hB hb hblk (by omega) fun _ fn' ty' args' dest' caps' n' u' d' cb hk' hd'' hdb' => by
      rw [hkd] at hk'; cases hk'; rw [hd'] at hd''; cases hd''; rw [hdb] at hdb'; cases hdb'
  refine (safe_congr _ _ s _ (run_step_code env s f ws bd blk hfr hb hblk)).mpr ?_
  simp only [show ¬ f.stmt < blk.stmts.size by omega, ↓reduceDIte, hkd]
  show Safe (args.toList.mapM readOperand >>= fun vs =>
    callFn env fn vs ⟨l, #[]⟩ (some nn)) s _
  refine safe_bind _ _ s _ _ (opsKindM_step
    (O := fun b => ∃ a : Addr, IsCellS s a ∧ b ∈ bufsAt s.heap a) args.toList _ s _ hinv hks) ?_
  rintro vs s1 ⟨hvs, hinv1, hft⟩
  obtain ⟨dv, rfl⟩ : ∃ dv, vs = [dv] := by
    cases vs with
    | nil => exact absurd hvs (by simp [ValOks])
    | cons a tl => cases tl with
      | nil => exact ⟨a, rfl⟩
      | cons => exact absurd hvs (by simp [ValOks])
  have hdv : DurV dv := by
    have hv1 : ValOk k dv := hvs.1
    rcases hk with rfl | rfl <;> cases dv <;> simp [ValOk] at hv1
    · exact .inl ⟨_, rfl⟩
    · exact .inr ⟨_, rfl⟩
  have hs1f : s1.frames = .code f :: ws := by
    obtain ⟨xs, hxs⟩ := hinv1.top
    have htl := hft.2.2.1
    rw [hxs, hfr] at htl
    simp only [List.tail_cons] at htl
    rw [hxs, htl]
  unfold Safe
  rw [run_callFn_sleep env fn d dv ⟨l, #[]⟩ (some nn) s1 f ⟨ws, hs1f⟩ hd' hdb hi hnm]
  generalize hg1 : ({ f with pending := some ⟨⟨l, #[]⟩, some nn⟩ } : Frame) = g1
  have hg1l : g1.lent = f.lent := by rw [← hg1]
  generalize hW : withTop s1 g1 = W
  have hWf : W.frames = .code g1 :: ws := by rw [← hW]; unfold withTop; rw [hs1f]
  have hftW : Foot f (fun b => ∃ a : Addr, IsCellS s a ∧ b ∈ bufsAt s.heap a) s W := by
    rw [← hW]; exact foot_withTop f g1 s s1 hft
  have hcmW : Calm s W := hftW.2.2.2.1
  have hsvW := hcmW.1
  have hsv := hsvW
  simp only [schedView, Prod.mk.injEq] at hsv
  have hfhW : g1.henv = f.henv := by rw [← hg1]
  have hsafe := safe_sleepRest env dv f.henv W t (by rw [hsv.1, hsv.2.1]; exact ht)
    (by
      rw [hWf]
      rcases chain_code ws f.body f.henv hc with hac | ⟨W0, ab0, af0, p0, k0, r0, rfl, -⟩
      · refine .inl fun w hw => ?_
        rcases List.mem_cons.mp hw with rfl | hw
        · exact .inl ⟨g1, rfl⟩
        · exact hac w hw
      · exact .inr ⟨g1, W0, ab0, af0, p0, k0, r0, rfl⟩)
    hdv hse
    (fun e op hnoh => by rw [hWf]; exact findH_noHandler hc e op g1 hnoh)
  unfold Safe at hsafe
  revert hsafe
  generalize StateT.run (ExceptT.run (sleepRest env dv f.henv)) W = r
  rcases r with ⟨e | ⟨⟩, s'⟩
  · cases e <;> simp
  have hWe : W = { s1 with frames := .code { f with pending := some ⟨⟨l, #[]⟩, some nn⟩ } :: ws } := by
    rw [← hW, ← hg1]; unfold withTop; rw [hs1f]
  rintro (⟨ms, hms⟩ | ⟨⟨hcn, hms⟩ | ⟨-, hL⟩, hac⟩)
  rotate_left
  · -- A cancelled task aborts (U4a).
    have hnu : ∀ w ∈ ws, isUnwind w = false := fun w hw =>
      hac.noU w (by rw [hWf]; exact List.mem_cons_of_mem _ hw)
    subst hms hWe
    obtain ⟨⟨hU, hst⟩, hos⟩ := abort_ok hP (hca hcn) hfr hs1f hB hb hr hfo hc hd hnf hO hinv hinv1
      hft (some ⟨⟨l, #[]⟩, some nn⟩) .cancelled hnu
    exact .inr (.inl ⟨⟨⟨hU, hca hcn⟩, hst⟩, hos⟩)
  · -- An expired timeout fires (U5b).
    subst hWe
    exact .inr (.inr (late_ok hP hfr hs1f hB hb hr hfo hc hd hnf hO hinv hinv1 hft _ hat.tyEq hso hL))
  refine .inl ⟨W, ms, ?_, hms, hsvW, othersKept_of_foot hfr hO (notBuf_of_own hinv.own) hftW
    (fun _ _ _ => ⟨rfl, rfl⟩) rfl hinv.own (notTaskBuf_of_own hinv.own hO) (fun _ _ _ => rfl),
    cellsFrom_top (g := g1) hfr hWf (fun l' a h => .inl ⟨l', by rw [← hg1] at h; exact h,
      fun h => by rw [← hg1]; exact h⟩)
      hcmW.conts.frames,
    bgKeep_of_footP hinv.own hfr (fun b ⟨a, ha, hm⟩ => hinv.own.capB a b ha.isCell hm) hftW.p,
    markFrom_top hfr hWf hcmW.conts.frames hcmW.expired⟩
  subst hg1
  have hinvW : FrameInv tys bd W { f with pending := some ⟨⟨l, #[]⟩, some nn⟩ }
      (c0.run (stmtsOps bd blk blk.stmts.size))
      ((i0.run (stmtsInit blk blk.stmts.size)).run (operandsInit args)) := by
    rw [← hW]
    exact inv_move hinv1 ⟨ws, by rw [hW]; exact hWf⟩ rfl rfl rfl (heap_withTop _ _) (kept_withTop _ _)
      (capture_withTop _ _) (by rw [hW, hWf, hs1f]; rfl) (lins_withTop _ _)
  obtain ⟨hcW, hdW, hvwW⟩ := frame_keep (g := { f with pending := some ⟨⟨l, #[]⟩, some nn⟩ })
    (hob := othersHoldB_of_view hinv.own (othersKept_of_foot hfr hO (notBuf_of_own hinv.own) hftW
      (fun _ _ _ => ⟨rfl, rfl⟩) rfl hinv.own (notTaskBuf_of_own hinv.own hO) (fun _ _ _ => rfl)) hcmW.1)
    hfr hWf hinv.own hinvW.own hinvW.ksz hc hd hvw (fun l' a h => .inl ⟨l', h, id⟩)
    ⟨rfl, rfl⟩ hftW
  exact ⟨⟨_, ws, bd, blk, c0, i0, fn, ty, args, l, caps, nn, u, hWf, hB, hb, hr, htys, hblk, hc0,
    hi0, hcl, hkd, rfl, hch, hkl, hinvW, hcW, hdW, hvwW, hpm',
    fun p hp => Nat.lt_of_lt_of_le (hid p hp) hcmW.2.2.2, hfo,
    notRegion_of_term htk hb hblk (by rw [hkd]; simp [RegionTerm]), htk.1.body rfl,
    hP.erefAt hB hb hblk hc0 hi0 hcl (by rw [hkd]; rfl) (by rw [hkd]; rfl) (by
      rw [hkd]; exact itemTerm_fn fun t px hargs => .inr (opsKindM_noSref1 (hargs ▸ hks)))⟩,
    hnf.keep hcmW.conts⟩

/-- The wake of a task that sleeps (M10 part 1): the unit goes to the destination of the
top frame, which goes on at its next block. The stack is `StackInv0` again. -/
theorem sleep_wake (env : Env) (tys : Tys) (B : BodyId → Prop)
    (ann : BodyId → CellAnn × CellAnn) (hP : ProgFrag env tys B ann) (s : State)
    (h : SleepInv env tys B ann s) (hO : Others s) :
    Safe (deliver env .unit) s fun _ s' =>
      (((StackInv0 env tys B ann s' ∧ NoFresh s') ∧ CalmP s s') ∧ OthersStep s s') ∧
        PreMoveS env tys s' := by
  obtain ⟨⟨f, ws, bd, blk, c0, i0, fn, ty, args, l, caps, n, u, hfr, hB, hb, hr, htys, hblk, hc0,
    hi0, hcl, hkd, hp, hch, hkl, hinv, hc, hd, hvw, hpm, hid, hfo, hout, hkt⟩, hnf⟩ := h
  have hfrag := (frag_unique hP f.body bd hB hb).1
  refine safe_mono _ _ _ _ (call_wait_tail (O := fun b => ∃ a : Addr, IsCellS s a ∧ b ∈ bufsAt s.heap a)
    env tys bd _ _ s f ws hfrag hb hr htys blk c0 i0 hblk hc0 hi0 hcl fn ty args l caps n u hkd hfr
    hch hp hinv .unit hkl .unit trivial) ?_
  rintro _ s' ⟨⟨g, hat', hgc, hgb, hgch, hgv, -, hg0⟩, hft, -⟩
  have _hcm : CalmP s s' := hft.2.2.2.1
  obtain ⟨xs, hxs⟩ := hat'.pos.choose_spec.choose_spec.choose_spec.2.2.2.2.2.top
  have htl := hft.2.2.1
  rw [hxs, hfr] at htl
  simp only [List.tail_cons] at htl
  subst htl
  have hpmS : g.block ≠ bd.entry ∨ ∀ (j : Nat) (e : VTy), envFieldB tys bd j ≠ some (.vec e) := by
    rcases hgv.2.2.2.1 with ⟨h', -⟩ | ⟨blk', hblk', hs, -⟩
    · rcases hpm with h | h
      · exact .inl (by rw [h']; exact h)
      · exact .inr h
    · exact .inl fun he => hfrag.entry _ _ hblk' (he ▸ hs)
  refine ⟨⟨⟨⟨?_, hnf.keep _hcm.conts⟩, _hcm⟩, othersKept_of_footP hfr hO (notBuf_of_own hinv.own) hft
    (fun _ _ _ => ⟨rfl, rfl⟩) rfl hinv.own (notTaskBuf_of_own hinv.own hO) (fun _ _ _ => rfl),
    cellsFrom_top hfr hxs (fun l' a h' => .inl ⟨l', by rw [← hgc]; exact h', fun h => hgv.2.2.2.2 ▸ h⟩) _hcm.conts.frames,
    bgKeep_of_footP hinv.own hfr (fun b ⟨a, ha, hm⟩ => hinv.own.capB a b ha.isCell hm) hft,
    markFrom_top hfr hxs _hcm.conts.frames _hcm.expired⟩,
    preMoveS_top hxs (hgb ▸ hb) hpmS (noGuard_zero hg0)⟩
  obtain ⟨hc', hd', hvw'⟩ := frame_keepP (hob := othersHoldB_of_view hinv.own
      (othersKept_of_footP hfr hO (notBuf_of_own hinv.own) hft (fun _ _ _ => ⟨rfl, rfl⟩) rfl hinv.own
        (notTaskBuf_of_own hinv.own hO) (fun _ _ _ => rfl)) _hcm.1) hfr hxs hinv.own
    hat'.pos.choose_spec.choose_spec.choose_spec.2.2.2.2.2.own
    hat'.pos.choose_spec.choose_spec.choose_spec.2.2.2.2.2.ksz hc hd hvw
    (fun l' a h' => .inl ⟨l', by rw [← hgc]; exact h', fun h => hgv.2.2.2.2 ▸ h⟩)
    ⟨hgv.1, hgv.2.2.1⟩ hft
  refine ⟨g, xs, bd, hxs, hgb ▸ hB, hgb ▸ hb, hgb ▸ hat', hgch ▸ hch, hgb ▸ hc', hd', hvw', ?_,
    fun p hp => Nat.lt_of_lt_of_le (hid p (hgv.2.2.1 ▸ hp)) _hcm.nextId, hgv.2.1.trans hfo,
    topKont_moved hkt.1 hb hgb hgv hout⟩
  exact hpmS.imp id entryLoose_noVec

/-- `SleepInv` does not depend on the parts of the state that the scheduler changes. -/
theorem sleepInv_congr {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s s' : State} (h : SleepInv env tys B ann s)
    (hh : s'.heap = s.heap) (hk : s'.kept = s.kept) (hcp : s'.capture = s.capture)
    (hf : s'.frames = s.frames) (hli : s'.lins = s.lins) (hct : ContsSame s s')
    (hn : s.nextId ≤ s'.nextId) (hsc : ScopesKeep s s')
    (hro : RootOf s' = RootOf s ∨ RootOf s' = lastBody s.frames := by exact .inl (by root_eq))
    (hsz : s.sims.size ≤ s'.sims.size := by sims_le)
    (hfh : ∀ b, ForkHeld s b → ForkHeld s' b := by fork_held) :
    SleepInv env tys B ann s' := by
  obtain ⟨⟨f, ws, bd, blk, c0, i0, fn, ty, args, l, caps, n, u, hfr, hB, hb, hr, htys, hblk, hc0,
    hi0, hcl, hkd, hp, hch, hkl, hinv, hc, hd, hvw, hpm, hid, hfo⟩, hnf⟩ := h
  refine ⟨⟨f, ws, bd, blk, c0, i0, fn, ty, args, l, caps, n, u, hf.trans hfr, hB, hb, hr, htys,
    hblk, hc0, hi0, hcl, hkd, hp, hch, hkl,
    inv_move hinv ⟨ws, hf.trans hfr⟩ rfl rfl rfl hh hk hcp (by rw [hf]) hli (hsc := hsc)
      (hfh := fun he => absurd he (erefFree_none (erefFree_mono hfo.2.2.2 fun x hx => has_of_initOps args.toList _ x hx))), ?_, hf ▸ hd,
    views_keep (hot := fun _ => othersHoldB_of_eq hfh hh) hvw rfl (fun l a h => .inl ⟨l, h⟩) (fun _ _ _ _ _ => keeps_of_eq (by rw [hh]))
      fun _ hc => ⟨keeps_of_eq (by rw [hh]), by rw [hcp]; exact hc⟩, hpm,
    fun p hp => Nat.lt_of_lt_of_le (hid p hp) hn, hfo⟩, hnf.keep hct⟩
  exact chain_keep (hob := othersHoldB_of_eq hfh hh) ws f.body f.henv hc (fun _ _ _ _ _ => ⟨keeps_of_eq (by rw [hh]), by rw [hk]⟩)
    (fun _ hc => ⟨keeps_of_eq (by rw [hh]), by rw [hcp]; exact hc⟩)
    (by rw [hh, hk]; exact hinv.ksz) (own_eq hinv.own hh hk hcp hf (by apply linsUp_of_eq; rw [hli]))
    (fun w hw => .inl (by rw [hf, hfr]; exact List.mem_cons_of_mem _ hw)) (hsco := hsc)
    (hrf := rootFits_re hc (hfr ▸ hro))


end Weft.Safety
