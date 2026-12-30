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
    fun _ _ hj => hj, ScopesKeep.refl Q, Nat.le_refl _, templEq_of_conts rfl⟩
    (markFrom_of (fun _ _ hm => .inl hm) (fun _ hx => .inl hx))
    (OwnInvF.of_own' (own_alloc hown flat_moved) (by
      show UnwFlat Q.frames
      intro W ab af p k hw
      exact absurd (hnu _ hw) (by simp [isUnwind])))
    (by simp [allocState]; omega)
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
    (h : ForkBr env tys B Q v) (hh : ∀ a, a < Q.heap.size → Q'.heap[a]? = Q.heap[a]?)
    (hc : ∀ a, Q.capture.getD a false = true → Q'.capture.getD a false = true)
    (hn : Q.nextId ≤ Q'.nextId) : ForkBr env tys B Q' v := by
  obtain ⟨c, cs, h, d, cb, rfl, hd, hcb, hB, he, hl, hsz, hcap, hid, hra, hin⟩ := h
  refine ⟨c, cs, h, d, cb, rfl, hd, hcb, hB, he, hl, hsz, fun j hj => ?_,
    fun p hp => Nat.lt_of_lt_of_le (hid p hp) hn, hra, hin⟩
  obtain ⟨h1, e, he', w, hw, hwk⟩ := hcap j hj
  exact ⟨hc _ h1, e, he', w, by rw [hh _ (lt_of_getElem? hw)]; exact hw, hwk⟩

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
      ⟨addChild Q.tasks.size sc, by rw [esc, Array.getElem?_modify, if_pos rfl, show A.scopes[sid]? = some sc from hsc]; rfl, by
        rw [ecur]; exact how⟩ (by rw [esm]; exact hso)
      (fun w hw => (hvs w (List.mem_cons_of_mem _ hw)).keep hhS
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
        unfold contFrames at hw ⊢; rw [ect] at hw; exact hw
      · exact (hR'.oth w hw l a hl).1

end Weft.Safety
