/-
Track M, stage FK: the run invariant after the start of the tasks of a `fork`.

The parent of a `fork` starts one task for each branch. Before each start, the run of
`spawnTask` adds a heap cell (the cell of the result of the first frame of the new task).
`runBase_alloc` shows that this cell keeps `RunBase`, and `runBase_spawn` (RunN.lean) shows
that the start keeps it.
-/
import Weft.Safety.RunN
import Weft.Safety.Fork

namespace Weft.Safety

open Weft.Sem Weft.IR

/-- A new heap cell with the value `moved` keeps `RunBase`, when no frame of the running
task is an unwinding. -/
theorem runBase_alloc {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {Q : State} (h : RunBase env tys B ann Q)
    (hnu : ∀ w ∈ Q.frames, isUnwind w = false) (hown : OwnInv Q)
    (hks : Q.kept.size ≤ Q.heap.size) :
    RunBase env tys B ann (allocState Q .moved) := by
  have hfl : flatU Q.frames = Q.frames := flatU_of_noUnwind hnu
  have hget : ∀ b, b < Q.heap.size → (allocState Q .moved).heap[b]? = Q.heap[b]? :=
    fun b hb => by simp [allocState, Array.getElem?_push_lt hb]
  have hcellT : ∀ w ∈ taskFrames Q, ∀ (l : LocalId) (a : Addr), w.cellOf l = some a → IsCell Q a :=
    fun w hw l a ha => .inr ⟨w, List.mem_append_right _ hw, l, ha⟩
  have hOQ : Others (allocState Q .moved) := fun w hw l a ha => by
    obtain ⟨h1, h2⟩ := h.oth w hw l a ha
    exact ⟨by show a < (Q.heap.push (some .moved)).size; rw [Array.size_push]; exact Nat.lt_succ_of_lt h1, h2⟩
  have hOF : OthersF (allocState Q .moved) := fun w hw l a ha => by
    obtain ⟨h1, h2⟩ := h.oth w hw l a ha
    refine ⟨by show a < (Q.heap.push (some .moved)).size; rw [Array.size_push]; exact Nat.lt_succ_of_lt h1, fun w' hw' l' => ?_⟩
    have e : flatU (allocState Q .moved).frames = Q.frames := hfl
    exact h2 w' (by rw [e] at hw'; exact hw') l'
  refine runBase_after_vstep h ⟨HdlAb.refl Q, rfl, rfl, .inl rfl, fun hT => ⟨hT.wake, hT.cover, hT.fresh⟩, ScopesUp.refl _, .inl rfl,
    fun _ hz => hz⟩ (fun w hw _ l a ha => ?_) hOQ hOF ⟨fun a hca => ?_, Nat.le_refl _, Nat.le_refl _,
    fun _ _ hj => hj, ScopesKeep.refl Q, Nat.le_refl _, templEq_of_conts rfl, KMineAll.of_eq rfl⟩
    (markFrom_of (fun _ _ hm => .inl hm) (fun _ hx => .inl hx))
    (OwnInvF.of_own' (own_alloc hown flat_moved) (by
      show UnwFlat Q.frames
      intro W ab af p k hw
      exact absurd (hnu _ hw) (by simp [isUnwind])))
    (by simp [allocState]; omega) (parKeepAll_of_same rfl hget rfl (.of_eq rfl))
  · obtain ⟨h1, -⟩ := h.oth w hw l a ha
    refine ⟨keeps_of_eq (hget a h1), getD_push_false Q.kept a, linKeepAt_of_eq rfl, fun b hb => ?_⟩
    exact keeps_of_eq (hget b (hown.out a b (hcellT w hw l a ha) hb).2.1)
  · have hlt : a < Q.heap.size := by
      rw [← hown.csz]
      rcases Nat.lt_or_ge a Q.capture.size with hn | hn
      · exact hn
      · rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none hn] at hca; cases hca
    refine ⟨keeps_of_eq (hget a hlt), ?_⟩
    show (Q.capture.push false).getD a false = true
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_push_lt (by rw [hown.csz]; exact hlt)]
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by rw [hown.csz]; exact hlt)] at hca
    exact hca

/-- The change of the handle of a new task to `consumed` is the start of a task with the
handle `consumed` (`enqueue` does not read the handle). -/
theorem consumeT_spawn {env : Env} (P : State) (fr : Frame) (sid : Nat) (pt : Weft.Sem.Task)
    (so : Option Nat) (ds : List Nat) (hc : P.cur < P.tasks.size) :
    consumeT (spawnState env P fr sid pt so ds) P.tasks.size =
      spawnState env P fr sid pt so ds .consumed := by
  have k1 := spawn_key (env := env) (hd := .live) P fr sid pt so hc
  have k2 := spawn_key (env := env) (hd := .consumed) P fr sid pt so hc
  have ew : enqW (spawnPre env P fr sid pt so) P.tasks.size (spawnRec env fr sid pt so) =
      enqW (spawnPre env P fr sid pt so .consumed) P.tasks.size (spawnRec env fr sid pt so .consumed) := by
    unfold enqW; rw [k1, k2]; rfl
  have hq : (spawnState env P fr sid pt so ds).queues = (spawnState env P fr sid pt so ds .consumed).queues := by
    show enqQs (spawnPre env P fr sid pt so) P.tasks.size (spawnRec env fr sid pt so) =
      enqQs (spawnPre env P fr sid pt so .consumed) P.tasks.size (spawnRec env fr sid pt so .consumed)
    unfold enqQs; rw [k1, k2, ew]; rfl
  have hs : (spawnState env P fr sid pt so ds).sims = (spawnState env P fr sid pt so ds .consumed).sims := by
    show enqSims (spawnPre env P fr sid pt so) P.tasks.size (spawnRec env fr sid pt so) =
      enqSims (spawnPre env P fr sid pt so .consumed) P.tasks.size (spawnRec env fr sid pt so .consumed)
    unfold enqSims; rw [k1, k2, ew]; rfl
  have hr : { spawnRecW env P fr sid pt so with handle := .consumed } = spawnRecW env P fr sid pt so .consumed := by
    unfold spawnRecW enqRec; rw [k1, k2, ew]
    cases so <;> rfl
  have ht : (spawnState env P fr sid pt so ds).tasks.modify P.tasks.size
      (fun x => { x with handle := .consumed }) = (spawnState env P fr sid pt so ds .consumed).tasks := by
    apply Array.ext_getElem?
    intro j
    rw [Array.getElem?_modify, spawnState_tasks, spawnState_tasks]
    by_cases e : j = P.tasks.size
    · subst e; simp [hr]
    · simp [e, Ne.symm e]
  have e : spawnState env P fr sid pt so ds .consumed =
      { (spawnState env P fr sid pt so ds) with
        tasks := (spawnState env P fr sid pt so ds LinSt.consumed).tasks,
        queues := (spawnState env P fr sid pt so ds LinSt.consumed).queues,
        sims := (spawnState env P fr sid pt so ds LinSt.consumed).sims } := rfl
  rw [e, ← hq, ← hs, ← ht]
  rfl

/-- A good branch closure of a `fork` in state `Q` (stage FK): the facts that `spawn_childG`
asks for the start of its task. -/
def ForkBr (env : Env) (tys : Tys) (B : BodyId → Prop) (Q : State) (v : Val) : Prop :=
  ∃ (c : ClosureId) (cs : List Addr) (h : HEnv) (d : ClosureDecl) (cb : Body),
    v = .closure c cs [] h ∧ env.prog.closures[c]? = some d ∧
    env.prog.bodies[d.body]? = some cb ∧ B d.body ∧ EntryOk env d.body cb ∧ parsOf cb = [] ∧
    cs.toArray.size = envSizeB tys cb ∧
    (∀ (j : Nat) (hj : j < cs.toArray.size), Q.capture.getD cs.toArray[j] false = true ∧
      ∃ e, envFieldB tys cb j = some (.val (.cap e)) ∧ ∃ v, Q.heap[cs.toArray[j]]? = some (some v) ∧
        ValOk (.cap e) v) ∧
    (∀ p ∈ h, p.2 < Q.nextId) ∧ RetAll env tys B cb ∧ Inner env tys B d.body

theorem ForkBr.clo {env : Env} {tys : Tys} {B : BodyId → Prop} {Q : State} {v : Val}
    (h : ForkBr env tys B Q v) : ForkClo env v := by
  obtain ⟨c, cs, h, d, cb, rfl, hd, hcb, -, he, hl, -⟩ := h
  exact ⟨c, cs, h, d, cb, rfl, hd, hcb, he, by rw [hl]; rfl⟩

/-- A good branch closure stays good when the old cells keep their values and capture
flags, and the ids do not go down. -/
theorem ForkBr.keep {env : Env} {tys : Tys} {B : BodyId → Prop} {Q Q' : State} {v : Val}
    (h : ForkBr env tys B Q v) (hh : ∀ a, Q.capture.getD a false = true → Q'.heap[a]? = Q.heap[a]?)
    (hc : ∀ a, Q.capture.getD a false = true → Q'.capture.getD a false = true)
    (hn : Q.nextId ≤ Q'.nextId) : ForkBr env tys B Q' v := by
  obtain ⟨c, cs, h, d, cb, rfl, hd, hcb, hB, he, hl, hsz, hcap, hid, hra, hin⟩ := h
  refine ⟨c, cs, h, d, cb, rfl, hd, hcb, hB, he, hl, hsz, fun j hj => ?_,
    fun p hp => Nat.lt_of_lt_of_le (hid p hp) hn, hra, hin⟩
  obtain ⟨h1, e, he', w, hw, hwk⟩ := hcap j hj
  exact ⟨hc _ h1, e, he', w, by rw [hh _ h1]; exact hw, hwk⟩

/-- Each cell of the first frame of a new task is the new cell at the end of the heap. -/
theorem spawnFrame_cells (b : BodyId) (cb : Body) (h : HEnv) (Q : State) (caps : Array Addr)
    (l : LocalId) (a : Addr) (ha : (spawnFrame b cb h Q caps).cells[l]? = some (some a)) :
    a = Q.heap.size := by
  simp [spawnFrame, entryFrame, argCells_nil, Array.getElem?_setIfInBounds,
    Array.getElem?_replicate] at ha
  split at ha
  · split at ha
    · cases ha; rfl
    · cases ha
  · split at ha <;> cases ha

/-- The start of one branch task of a `fork` (stage FK). -/
theorem forkOne_eq {env : Env} (sid : Nat) (pt : Weft.Sem.Task)
    (so : Option Nat) (Q : State) (c : ClosureId) (cs : List Addr) (h : HEnv) (d : ClosureDecl)
    (cb : Body) (hd : env.prog.closures[c]? = some d) (hcb : env.prog.bodies[d.body]? = some cb)
    (hc : Q.cur < Q.tasks.size) :
    forkOne env sid pt so Q (.closure c cs [] h) =
      spawnState env (allocState Q .moved) (spawnFrame d.body cb h Q cs.toArray) sid pt so [] .consumed := by
  simp only [forkOne, hd, hcb]
  exact consumeT_spawn (allocState Q .moved) _ sid pt so [] hc

/-- The starts of the branch tasks of a `fork` keep `RunBase` (stage FK), with the
ownership invariant and the cells below the heap size. -/
theorem runBase_forkSpawns {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} (hP : ProgFrag env tys B ann) (htys : env.tys = tys)
    (sid : Nat) (pt : Weft.Sem.Task) (so : Option Nat) (hna : ¬ NoScopes env B)
    (hns : ¬ NoSpawnE env) (hpw : pt.simWorker = 0) :
    ∀ (vs : List Val) (Q : State), RunBase env tys B ann Q →
      (∀ w ∈ Q.frames, isUnwind w = false) → OwnInv Q → Q.kept.size ≤ Q.heap.size →
      (∀ a, IsCell Q a → a < Q.heap.size) →
      (∃ sc : ScopeRec, Q.scopes[sid]? = some sc ∧ sc.owner = Q.cur) →
      SimTo Q.sims.size so → (∀ v ∈ vs, ForkBr env tys B Q v) →
      RunBase env tys B ann (forkSpawns env sid pt so Q vs) ∧
        OwnInv (forkSpawns env sid pt so Q vs) ∧
        (forkSpawns env sid pt so Q vs).kept.size ≤ (forkSpawns env sid pt so Q vs).heap.size ∧
        (∀ a, IsCell (forkSpawns env sid pt so Q vs) a → a < (forkSpawns env sid pt so Q vs).heap.size)
  | [], Q, hR, _, hown, hks, hlt, _, _, _ => ⟨hR, hown, hks, hlt⟩
  | v :: vs, Q, hR, hnu, hown, hks, hlt, ⟨sc, hsc, how⟩, hso, hvs => by
    obtain ⟨c, cs, h, d, cb, rfl, hd, hcb, hB, he, hl, hsz, hcap, hid, hra, hin⟩ :=
      hvs _ (List.mem_cons_self ..)
    have hcq : Q.cur < Q.tasks.size := hR.cur
    let A := allocState Q .moved
    let G := spawnFrame d.body cb h Q cs.toArray
    have hA := runBase_alloc hR hnu hown hks
    have hAh : A.heap.size = Q.heap.size + 1 := by simp [A, allocState]
    have hAk : A.kept.size = Q.kept.size + 1 := by simp [A, allocState]
    have hch := spawn_childG env tys B ann hP (hd := .consumed) Q A d.body cb h sid pt so []
      (fun w hw l a ha => .inl ⟨w, by
        have e : flatU A.frames = Q.frames := flatU_of_noUnwind hnu
        rw [e] at hw; exact hw, l, ha⟩)
      hown hks rfl rfl rfl rfl rfl rfl rfl hcq hB he hl cs.toArray hsz hcap htys hid ⟨hra, hin⟩
    have hR' := runBase_spawn (G := G) (H := Q.heap.size) hA
      (by rw [hAh, hAk]; omega)
      (by show UnwFlat Q.frames
          intro W ab af p k hw
          exact absurd (hnu _ hw) (by simp [isUnwind]))
      hsc how hch.1 hch.2.1 hch.2.2
      (fun l a ha => by
        rw [spawnFrame_cells d.body cb h Q cs.toArray l a ha]
        exact ⟨Nat.le_refl _, Nat.lt_of_lt_of_eq (Nat.lt_succ_self _) hAh.symm⟩)
      (fun a ha => hlt a ha) hna hpw hso hns
    rw [show forkSpawns env sid pt so Q (.closure c cs [] h :: vs) =
      forkSpawns env sid pt so (forkOne env sid pt so Q (.closure c cs [] h)) vs from rfl,
      forkOne_eq sid pt so Q c cs h d cb hd hcb hcq]
    obtain ⟨eh, ek, ecp, efr, ect, eli, eid, ecur, etm, esm, eex, efl, eqs, esc⟩ :=
      spawnState_eqs (env := env) (hd := .consumed) A G sid pt so []
    generalize hS : spawnState env A G sid pt so [] .consumed = S at *
    have hhS : ∀ a, a < Q.heap.size → S.heap[a]? = Q.heap[a]? := fun a ha => by
      rw [eh]; show (Q.heap.push (some .moved))[a]? = _
      exact (Array.getElem?_push_lt ha).trans (Array.getElem?_eq_getElem ha).symm
    refine runBase_forkSpawns hP htys sid pt so hna hns hpw vs S hR' (by rw [efr]; exact hnu) hch.2.2
      (by rw [ek, eh, hAh, hAk]; omega) ?_
      ⟨addChild Q.tasks.size sc, by rw [esc, Array.getElem?_modify, ite_eq_left rfl, show A.scopes[sid]? = some sc from hsc]; rfl, by
        rw [ecur]; exact how⟩ (by rw [esm]; exact hso)
      (fun w hw => (hvs w (List.mem_cons_of_mem _ hw)).keep (fun a ha => hhS a (lt_of_capture hown ha))
        (fun a hca => by
          rw [ecp]; show (Q.capture.push false).getD a false = true
          rw [Array.getD_eq_getD_getElem?] at hca ⊢
          rcases Nat.lt_or_ge a Q.capture.size with hn | hn
          · rw [Array.getElem?_push_lt hn]; rw [Array.getElem?_eq_getElem hn] at hca; exact hca
          · rw [Array.getElem?_eq_none hn] at hca; cases hca)
        (by rw [eid]; exact Nat.le_refl _))
    rintro a (⟨w, hw, l, hl⟩ | ⟨w, hw, l, hl⟩)
    · rw [efr] at hw
      rw [eh, hAh]
      exact Nat.lt_succ_of_lt (hlt a (.inl ⟨w, hw, l, hl⟩))
    · rcases List.mem_append.mp hw with hw | hw
      · rw [eh, hAh]
        refine Nat.lt_succ_of_lt (hlt a (.inr ⟨w, List.mem_append_left _ ?_, l, hl⟩))
        unfold contFrames at hw ⊢; rw [ect, ecur] at hw; exact hw
      · exact (hR'.oth w hw l a hl).1

end Weft.Safety

namespace Weft.Safety

open Weft.Sem Weft.IR

/-- What the starts of the branch tasks of a `fork` keep and change (stage FK): `k` new heap
cells and `k` new tasks; the old cells, records and scopes stay. -/
structure FkGrow (Q Q' : State) (k : Nat) : Prop where
  frames : Q'.frames = Q.frames
  cur : Q'.cur = Q.cur
  conts : Q'.conts = Q.conts
  lins : Q'.lins = Q.lins
  nextId : Q'.nextId = Q.nextId
  flow : Q'.flow = Q.flow
  expired : Q'.expired = Q.expired
  timers : Q'.timers = Q.timers
  hsz : Q'.heap.size = Q.heap.size + k
  ksz : Q'.kept.size = Q.kept.size + k
  heap : ∀ a, a < Q.heap.size → Q'.heap[a]? = Q.heap[a]?
  kept : ∀ a, Q'.kept.getD a false = Q.kept.getD a false
  capture : ∀ a, Q'.capture.getD a false = Q.capture.getD a false
  tsz : Q'.tasks.size = Q.tasks.size + k
  tasks : ∀ t, t < Q.tasks.size → Q'.tasks[t]? = Q.tasks[t]?
  ssz : Q'.scopes.size = Q.scopes.size
  scopes : ∀ (x : Nat) (sc : Weft.Sem.ScopeRec), Q.scopes[x]? = some sc →
    ∃ sc' : Weft.Sem.ScopeRec, Q'.scopes[x]? = some sc' ∧
    sc'.owner = sc.owner ∧ sc'.henv = sc.henv ∧ sc'.propagated = sc.propagated ∧ sc'.fan = sc.fan ∧
    ∀ c ∈ sc.children, c ∈ sc'.children
  sims : Q'.sims.size = Q.sims.size

theorem FkGrow.refl (Q : State) : FkGrow Q Q 0 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, fun _ => rfl, fun _ => rfl, rfl,
    fun _ _ => rfl, rfl, fun _ sc h => ⟨sc, h, rfl, rfl, rfl, rfl, fun _ h => h⟩, rfl⟩

theorem FkGrow.trans {Q1 Q2 Q3 : State} {k1 k2 : Nat} (h1 : FkGrow Q1 Q2 k1) (h2 : FkGrow Q2 Q3 k2) :
    FkGrow Q1 Q3 (k1 + k2) := by
  refine ⟨h2.frames.trans h1.frames, h2.cur.trans h1.cur, h2.conts.trans h1.conts,
    h2.lins.trans h1.lins, h2.nextId.trans h1.nextId, h2.flow.trans h1.flow,
    h2.expired.trans h1.expired, h2.timers.trans h1.timers, by rw [h2.hsz, h1.hsz]; omega,
    by rw [h2.ksz, h1.ksz]; omega, fun a ha => ?_, fun a => (h2.kept a).trans (h1.kept a),
    fun a => (h2.capture a).trans (h1.capture a), by rw [h2.tsz, h1.tsz]; omega, fun t ht => ?_,
    h2.ssz.trans h1.ssz, fun x sc hx => ?_, h2.sims.trans h1.sims⟩
  · rw [h2.heap a (by rw [h1.hsz]; omega), h1.heap a ha]
  · rw [h2.tasks t (by rw [h1.tsz]; omega), h1.tasks t ht]
  · obtain ⟨sc1, e1, o1, h1', p1, f1, c1⟩ := h1.scopes x sc hx
    obtain ⟨sc2, e2, o2, h2', p2, f2, c2⟩ := h2.scopes x sc1 e1
    exact ⟨sc2, e2, o2.trans o1, h2'.trans h1', p2.trans p1, f2.trans f1, fun c hc => c2 c (c1 c hc)⟩

/-- The start of one branch task. -/
theorem fkGrow_one {env : Env} (sid : Nat) (pt : Weft.Sem.Task) (so : Option Nat) (Q : State)
    (v : Val) (hv : ForkClo env v) (hc : Q.cur < Q.tasks.size) :
    FkGrow Q (forkOne env sid pt so Q v) 1 := by
  obtain ⟨c, cs, h, d, cb, rfl, hd, hcb, -, -⟩ := hv
  rw [forkOne_eq sid pt so Q c cs h d cb hd hcb hc]
  obtain ⟨eh, ek, ecp, efr, ect, eli, eid, ecur, etm, esm, eex, efl, eqs, esc⟩ :=
    spawnState_eqs (env := env) (hd := .consumed) (allocState Q .moved)
      (spawnFrame d.body cb h Q cs.toArray) sid pt so []
  refine ⟨efr, ecur, ect, eli, eid, efl, eex, etm, by rw [eh]; simp [allocState],
    by rw [ek]; simp [allocState], fun a ha => ?_, fun a => ?_, fun a => ?_,
    by rw [spawnState_size]; rfl, fun t ht => ?_, by rw [esc]; simp [allocState], fun x sc hx => ?_, esm⟩
  · rw [eh]; show (Q.heap.push (some .moved))[a]? = _
    exact (Array.getElem?_push_lt ha).trans (Array.getElem?_eq_getElem ha).symm
  · rw [ek]; exact getD_push_false Q.kept a
  · rw [ecp]; exact getD_push_false Q.capture a
  · rw [spawnState_tasks, ite_eq_right (show t ≠ (allocState Q .moved).tasks.size from Nat.ne_of_lt ht)]; rfl
  · rw [esc, Array.getElem?_modify]
    by_cases e : sid = x
    · subst e; refine ⟨addChild (allocState Q .moved).tasks.size sc, ?_, rfl, rfl, rfl, rfl,
        fun c hc => List.mem_append_left _ hc⟩
      rw [ite_eq_left rfl, show (allocState Q .moved).scopes[sid]? = some sc from hx]; rfl
    · exact ⟨sc, by rw [ite_eq_right e]; exact hx, rfl, rfl, rfl, rfl, fun _ h => h⟩

/-- The starts of all the branch tasks. -/
theorem fkGrow_spawns {env : Env} (sid : Nat) (pt : Weft.Sem.Task) (so : Option Nat) :
    ∀ (vs : List Val) (Q : State), (∀ v ∈ vs, ForkClo env v) → Q.cur < Q.tasks.size →
      FkGrow Q (forkSpawns env sid pt so Q vs) vs.length
  | [], Q, _, _ => FkGrow.refl Q
  | v :: vs, Q, hvs, hc => by
    have h1 := fkGrow_one sid pt so Q v (hvs v (List.mem_cons_self ..)) hc
    have h2 := fkGrow_spawns sid pt so vs (forkOne env sid pt so Q v)
      (fun w hw => hvs w (List.mem_cons_of_mem _ hw)) (by rw [h1.cur, h1.tsz]; omega)
    have e := h1.trans h2
    rw [show 1 + vs.length = (v :: vs).length by simp; omega] at e
    exact e


/-- The tasks that the starts of the branch tasks make are children of the scope of the
`fork` (stage FK). -/
theorem forkSpawns_kids {env : Env} (sid : Nat) (pt : Weft.Sem.Task) (so : Option Nat) :
    ∀ (vs : List Val) (Q : State), (∀ v ∈ vs, ForkClo env v) → Q.cur < Q.tasks.size →
      (∃ sc : ScopeRec, Q.scopes[sid]? = some sc) →
      ∀ sc', (forkSpawns env sid pt so Q vs).scopes[sid]? = some sc' →
      ∀ j, j < vs.length → Q.tasks.size + j ∈ sc'.children
  | [], _, _, _, _, _, _, j, hj => absurd hj (Nat.not_lt_zero _)
  | v :: vs, Q, hvs, hc, ⟨sc, hsc⟩, sc', hsc', j, hj => by
    have h1 := fkGrow_one sid pt so Q v (hvs v (List.mem_cons_self ..)) hc
    have hr : ∀ w ∈ vs, ForkClo env w := fun w hw => hvs w (List.mem_cons_of_mem _ hw)
    have hc1 : (forkOne env sid pt so Q v).cur < (forkOne env sid pt so Q v).tasks.size := by
      rw [h1.cur, h1.tsz]; omega
    have e : forkSpawns env sid pt so Q (v :: vs) =
        forkSpawns env sid pt so (forkOne env sid pt so Q v) vs := rfl
    rw [e] at hsc'
    cases j with
    | zero =>
      have h2 := fkGrow_spawns sid pt so vs _ hr hc1
      obtain ⟨c, cs, h, d, cb, rfl, hd, hcb, -, -⟩ := hvs v (List.mem_cons_self ..)
      have hone : (forkOne env sid pt so Q (.closure c cs [] h)).scopes[sid]? =
          some (addChild Q.tasks.size sc) := by
        rw [forkOne_eq sid pt so Q c cs h d cb hd hcb hc]
        obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, esc⟩ := spawnState_eqs (env := env)
          (hd := .consumed) (allocState Q .moved) (spawnFrame d.body cb h Q cs.toArray) sid pt so []
        rw [esc, Array.getElem?_modify, ite_eq_left rfl,
          show (allocState Q .moved).scopes[sid]? = some sc from hsc]
        rfl
      obtain ⟨sc2, e2, -, -, -, -, c2⟩ := h2.scopes sid _ hone
      rw [hsc'] at e2; cases e2
      rw [Nat.add_zero]
      exact c2 _ (List.mem_append_right _ (List.mem_singleton_self _))
    | succ j =>
      obtain ⟨sc1, e1, -⟩ := h1.scopes sid sc hsc
      have := forkSpawns_kids sid pt so vs _ hr hc1 ⟨sc1, e1⟩ sc' hsc' j
        (by simp only [List.length_cons] at hj; omega)
      rw [h1.tsz] at this
      rw [show Q.tasks.size + (j + 1) = Q.tasks.size + 1 + j by omega]
      exact this

/-- The result shape of the body of a branch closure (stage FK). -/
def brShape (env : Env) : Val → Option VTy
  | .closure c _ _ _ => (env.prog.closures[c]?).bind fun d =>
      (env.prog.bodies[d.body]?).bind (retShape env.tys)
  | _ => none

/-- The record of the task of branch `j` after the starts: the scope of the `fork` and the
result shape of the body of the branch closure. -/
theorem forkSpawns_new {env : Env} (sid : Nat) (pt : Weft.Sem.Task) (so : Option Nat) :
    ∀ (vs : List Val) (Q : State), (∀ v ∈ vs, ForkClo env v) → Q.cur < Q.tasks.size →
      ∀ (j : Nat) (hj : j < vs.length), ∃ x : Weft.Sem.Task,
        (forkSpawns env sid pt so Q vs).tasks[Q.tasks.size + j]? = some x ∧
        x.scope = some sid ∧ x.shape = brShape env vs[j]
  | [], _, _, _, j, hj => absurd hj (Nat.not_lt_zero j)
  | v :: vs, Q, hvs, hc, j, hj => by
    have hv := hvs v (List.mem_cons_self ..)
    have h1 := fkGrow_one sid pt so Q v hv hc
    have hvs' : ∀ w ∈ vs, ForkClo env w := fun w hw => hvs w (List.mem_cons_of_mem _ hw)
    have hc' : (forkOne env sid pt so Q v).cur < (forkOne env sid pt so Q v).tasks.size := by
      rw [h1.cur, h1.tsz]; omega
    show ∃ x, (forkSpawns env sid pt so (forkOne env sid pt so Q v) vs).tasks[Q.tasks.size + j]? = some x ∧ _
    cases j with
    | zero =>
      have h2 := fkGrow_spawns sid pt so vs (forkOne env sid pt so Q v) hvs' hc'
      rw [Nat.add_zero, h2.tasks _ (by rw [h1.tsz]; omega)]
      obtain ⟨c, cs, h, d, cb, rfl, hd, hcb, -, -⟩ := hv
      rw [forkOne_eq sid pt so Q c cs h d cb hd hcb hc, spawnState_tasks,
        ite_eq_left (show Q.tasks.size = (allocState Q .moved).tasks.size from rfl)]
      refine ⟨_, rfl, by simp [spawnRecW, spawnRec], ?_⟩
      simp [spawnRecW, spawnRec, brShape, hd, spawnFrame, entryFrame]
    | succ j =>
      have e : Q.tasks.size + (j + 1) = (forkOne env sid pt so Q v).tasks.size + j := by
        rw [h1.tsz]; omega
      rw [e]
      exact forkSpawns_new sid pt so vs _ hvs' hc' j (by simp at hj; omega)


/-- The starts of the branch tasks do not read or write the frames of the running task. -/
theorem forkSpawns_fr {env : Env} (sid : Nat) (pt : Weft.Sem.Task) (so : Option Nat) :
    ∀ (vs : List Val) (Q : State) (fs : List SFrame), (∀ v ∈ vs, ForkClo env v) →
      Q.cur < Q.tasks.size →
      forkSpawns env sid pt so { Q with frames := fs } vs = { forkSpawns env sid pt so Q vs with frames := fs }
  | [], _, _, _, _ => rfl
  | v :: vs, Q, fs, hvs, hc => by
    have hv := hvs v (List.mem_cons_self ..)
    have hvs' : ∀ w ∈ vs, ForkClo env w := fun w hw => hvs w (List.mem_cons_of_mem _ hw)
    have h1 := fkGrow_one sid pt so Q v hv hc
    obtain ⟨c, cs, h, d, cb, rfl, hd, hcb, -, -⟩ := hv
    show forkSpawns env sid pt so (forkOne env sid pt so { Q with frames := fs } _) vs =
      { forkSpawns env sid pt so (forkOne env sid pt so Q _) vs with frames := fs }
    have e : forkOne env sid pt so { Q with frames := fs } (.closure c cs [] h) =
        { forkOne env sid pt so Q (.closure c cs [] h) with frames := fs } := by
      rw [forkOne_eq sid pt so Q c cs h d cb hd hcb hc,
        forkOne_eq sid pt so { Q with frames := fs } c cs h d cb hd hcb hc]
      have e1 := spawnState_fr (env := env) (hd := .consumed) (allocState Q .moved)
        (spawnFrame d.body cb h Q cs.toArray) sid pt so [] fs Q.flow hc
      have e2 : spawnFrame d.body cb h { Q with frames := fs } cs.toArray =
          spawnFrame d.body cb h Q cs.toArray := spawnFrame_size _ _ _ _ rfl
      rw [e2]
      exact e1
    rw [e]
    exact forkSpawns_fr sid pt so vs _ fs hvs' (by rw [h1.cur, h1.tsz]; omega)


/-- The moves of the branch locals of a `fork` (stage FK): `kill_inv` for each local of `xs`
(the locals and their cells), in order. The cells get `.moved` (`storeMoved`) and the locals
leave the init state. -/
theorem kills_inv {tys : Tys} {bd : Body} {f : Frame} {c : Cells} {O : Addr → Prop} :
    ∀ (xs : List (LocalId × Addr)) (s : State) (i : Cells), FrameInv tys bd s f c i →
      (∀ e ∈ xs, i.has e.1 = true ∧ f.cells[e.1]? = some (some e.2) ∧
        freeOf (targets tys bd) i e.1 = true ∧ ((∀ e', ¬ LocalFits tys bd e.1 e') ∨ keptL bd e.1 = false) ∧
        upvarL bd e.1 = false) → (xs.map (·.1)).Nodup →
      FrameInv tys bd (storeMoved s (xs.map (·.2))) f c (i.run (xs.map fun e => .kill e.1)) ∧
        Foot f O s (storeMoved s (xs.map (·.2)))
  | [], s, i, hinv, _, _ => ⟨hinv, foot_refl f s⟩
  | e :: xs, s, i, hinv, hx, hnd => by
    obtain ⟨hi, ha, hfree, hkk, hu⟩ := hx e (List.mem_cons_self ..)
    obtain ⟨hinv1, hft1⟩ := kill_inv (O := O) hinv e.1 hi e.2 ha hfree hkk hu
    have hnd' := List.nodup_cons.mp hnd
    have hisz : e.1 < i.size := by
      rcases Nat.lt_or_ge e.1 i.size with h | h
      · exact h
      · rw [Cells.has] at hi; simp [Array.getD, Nat.not_lt.mpr h] at hi
    have hhas : ∀ y, (i.run [.kill e.1]).has y = true → i.has y = true := fun y hy => has_kill_of hy
    obtain ⟨hinv2, hft2⟩ := kills_inv xs (storeCell s e.2 .moved) (i.run [.kill e.1]) hinv1
      (fun e' he' => by
        obtain ⟨hi', ha', hfree', hkk', hu'⟩ := hx e' (List.mem_cons_of_mem _ he')
        have hne : e.1 ≠ e'.1 := fun h => by
          have hm : e'.1 ∈ xs.map (·.1) := List.mem_map_of_mem (f := fun x => x.1) he'
          rw [← h] at hm; exact hnd'.1 hm
        refine ⟨?_, ha', freeOf_mono hfree' hhas, hkk', hu'⟩
        rw [has_kill i e.1 e'.1 hisz]; simp only [hne, ↓reduceIte]; exact hi') hnd'.2
    refine ⟨?_, foot_trans hft1 hft2⟩
    have e1 : i.run ((e :: xs).map fun e => CellOp.kill e.1) =
        (i.run [.kill e.1]).run (xs.map fun e => CellOp.kill e.1) := by
      rw [List.map_cons, show CellOp.kill e.1 :: xs.map (fun e => CellOp.kill e.1) =
        [CellOp.kill e.1] ++ xs.map (fun e => CellOp.kill e.1) from rfl, run_append]
    rw [e1]; exact hinv2

end Weft.Safety
