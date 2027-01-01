/-
A timeout that fires at the entry of a `fail` clause (Track M, M10 stage U5f.6c).

An `on abort` function can `sleep`. Then the deadline of an outer `with_timeout` can
pass while an inner unwinding runs. The inner unwinding ends with `fail("timeout")`, and
a handler of the program takes it: its clause starts with a fresh continuation `k`. Then
`checkInterrupt` fires the outer timeout. The new unwinding holds the clause frame `G`,
the clause mark of `k`, and the frames below it to the outer mark (`UnwTF`).

The proof uses a virtual state (`inlK`): the frames of `k` are in the unwinding in place
of its clause mark, and `k` has no frames. The virtual state has the invariant `UnwT` or
`UnwTH`. The machine drops `G`, then the clause mark: it adds the frames of `k` to the
unwinding. Each step of the machine is a step of the virtual state, and after the drop
of the clause mark the real state is the virtual state.
-/
import Weft.Safety.OnAbRet

namespace Weft.Safety

open Weft.Sem Weft.IR

/-- The state `s` with the frames `fr`, and continuation `k` (record `r`) dropped with no
frames (U5f.6c). -/
def inlK (s : State) (k : Nat) (r : ContRec) (fr : List SFrame) : State :=
  { s with conts := s.conts.set! k { r with st := .dropped, frames := [] }, frames := fr }

/-- A frame in which `childrenIn` finds no task: a code frame, a mark, or the clause mark
of a continuation with no frames. -/
def NoKids (s : State) (w : SFrame) : Prop :=
  (∃ f, w = .code f) ∨ (∃ i c o, w = .handle i c o) ∨
    (∃ j r, w = .clause j ∧ s.conts[j]? = some r ∧
      ∀ x ∈ r.frames, (∃ f, x = .code f) ∨ ∃ i c o, x = .handle i c o) ∨
    (∃ id h, w = .timeout id h) ∨ ∃ si o, w = .sim si o

/-- `childrenIn` of frames of `NoKids` finds no task. -/
theorem run_childrenIn_nk (n : Nat) (fs : List SFrame) (s : State)
    (hfs : ∀ w ∈ fs, NoKids s w) :
    StateT.run (ExceptT.run (childrenIn.go (n + 1 + 1) fs)) s = (.ok [], s) := by
  unfold childrenIn.go
  simp only [run_bind]
  rw [run_forIn_rest_acc _ _ _ (fun _ t => t)
    (fun ys t => t = s ∧ ∀ w ∈ ys, NoKids s w) ?_ ?_ s ⟨rfl, hfs⟩]
  · have : ∀ (xs : List SFrame) (t : State), xs.foldl (fun s _ => s) t = t := by
      intro xs; induction xs with
      | nil => intro t; rfl
      | cons _ _ ih => intro t; exact ih t
    rw [this]; rfl
  · intro a ys t ⟨rfl, h⟩
    rcases h a (List.mem_cons_self ..) with ⟨f, rfl⟩ | ⟨i, c, o, rfl⟩ | ⟨k, r, rfl, hk, hr⟩ |
      ⟨id, h', rfl⟩ | ⟨si, o, rfl⟩
    rotate_right
    · rfl
    · rfl
    · rfl
    · simp only [run_bind, run_get, hk, Option.map_some, Option.getD_some]
      rw [run_childrenIn_ch _ r.frames _ hr]
      rfl
    · rfl
  · intro a ys t ⟨ht, h⟩
    exact ⟨ht, fun w hw => h w (List.mem_cons_of_mem _ hw)⟩

/-- `childrenIn` of frames of `NoKids` and the clause mark of continuation `k`, whose
frames are of `NoKids`, finds no task. -/
theorem run_childrenIn_k (n : Nat) (fs : List SFrame) (s : State) (k : Nat) (r : ContRec)
    (hk : s.conts[k]? = some r) (hr : ∀ w ∈ r.frames, NoKids s w)
    (hfs : ∀ w ∈ fs, NoKids s w ∨ w = .clause k) :
    StateT.run (ExceptT.run (childrenIn.go (n + 1 + 1 + 1) fs)) s = (.ok [], s) := by
  unfold childrenIn.go
  simp only [run_bind]
  rw [run_forIn_rest_acc _ _ _ (fun _ t => t)
    (fun ys t => t = s ∧ ∀ w ∈ ys, NoKids s w ∨ w = .clause k) ?_ ?_ s ⟨rfl, hfs⟩]
  · have : ∀ (xs : List SFrame) (t : State), xs.foldl (fun s _ => s) t = t := by
      intro xs; induction xs with
      | nil => intro t; rfl
      | cons _ _ ih => intro t; exact ih t
    rw [this]; rfl
  · intro a ys t ⟨rfl, h⟩
    rcases h a (List.mem_cons_self ..) with
      (⟨f, rfl⟩ | ⟨i, c, o, rfl⟩ | ⟨j, r', rfl, hj, hr'⟩ | ⟨id, h', rfl⟩ | ⟨si, o, rfl⟩) | rfl
    · rfl
    · rfl
    · simp only [run_bind, run_get, hj, Option.map_some, Option.getD_some]
      rw [run_childrenIn_ch _ r'.frames _ hr']
      rfl
    · rfl
    · rfl
    · simp only [run_bind, run_get, hk, Option.map_some, Option.getD_some]
      rw [run_childrenIn_nk n r.frames _ hr]
      rfl
  · intro a ys t ⟨ht, h⟩
    exact ⟨ht, fun w hw => h w (List.mem_cons_of_mem _ hw)⟩

/-- The drop of the clause mark of a fresh continuation `k` on an unwinding: the frames of
`k` go into the unwinding, and `k` is dropped with no frames (`inlK`). -/
theorem run_unwindStep_clauseK (env : Env) (s : State) (k : Nat) (r : ContRec)
    (W1 : List SFrame) (after : After) (rest : List SFrame)
    (hfr : s.frames = .unwind (.clause k :: W1) [] after true [] :: rest)
    (hk : s.conts[k]? = some r) (hst : r.st = .fresh) :
    StateT.run (ExceptT.run (step env)) s =
      (.ok (), inlK s k r (.unwind (r.frames ++ W1) [] after true [] :: rest)) := by
  have hlt : k < s.conts.size := lt_of_getElem? hk
  unfold step
  simp only [run_bind, run_get, hfr]
  unfold unwindStep
  simp only [run_bind, run_get, hfr, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  simp only [run_modify]
  unfold unwindFrame takeFrames dropNow addToUnwind
  have h2 : (s.conts.set! k { r with frames := [] })[k]? = some { r with frames := [] } := by
    simp [Array.set!_eq_setIfInBounds, hlt]
  have hb : ({ r with frames := [] } : ContRec).st == .fresh := by simp only [hst]; rfl
  simp only [run_bind, run_get, hk, run_modify, h2, hb, ↓reduceIte, run_pure, List.append_nil]
  simp only [Array.set!_eq_setIfInBounds, Array.setIfInBounds_setIfInBounds, inlK]

/-- A frame of the continuations is a frame of one fresh record. -/
theorem mem_contFrames {s : State} {w : SFrame} :
    w ∈ contFrames s ↔ ∃ (j : Nat) (r : ContRec), s.conts[j]? = some r ∧ r.st = .fresh ∧
      w ∈ r.frames ∧ r.owner = s.cur := by
  unfold contFrames
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨r, hr, hw⟩
    obtain ⟨j, hj, e⟩ := List.getElem_of_mem hr
    unfold freshFrT freshFr at hw
    split at hw
    · rename_i ho
      split at hw
      · rename_i hst
        refine ⟨j, r, ?_, hst, hw, ho⟩
        rw [Array.getElem?_eq_some_iff]
        exact ⟨by simpa using hj, by simpa using e⟩
      · cases hw
    · cases hw
  · rintro ⟨j, r, hj, hst, hw, ho⟩
    exact ⟨r, Array.mem_toList_iff.mpr (Array.mem_of_getElem? hj), by
      unfold freshFrT freshFr; rw [ite_eq_left ho, hst]; exact hw⟩

/-- The records of `inlK`: record `k` is dropped with no frames, the others do not
change. -/
theorem inlK_conts {s : State} {k : Nat} {r : ContRec} {fr : List SFrame} (j : Nat) :
    (inlK s k r fr).conts[j]? =
      if j = k then (s.conts[j]?).map fun _ => { r with st := .dropped, frames := [] }
      else s.conts[j]? := by
  simp only [inlK, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
  by_cases e : j = k
  · subst e
    by_cases hl : j < s.conts.size
    · simp [hl]
    · simp [hl]
  · simp [e, Ne.symm e]

theorem inlK_size {s : State} {k : Nat} {r : ContRec} {fr : List SFrame} :
    (inlK s k r fr).conts.size = s.conts.size := by
  simp [inlK]

/-- `inlK` keeps `KMine` of each task: record `k` becomes dropped. -/
theorem kmineA0_inlK {s : State} {k : Nat} {r : ContRec} {fr : List SFrame} :
    KMineAll0 s (inlK s k r fr) := by
  intro t j hm0 _ r' hr' he
  rw [inlK_conts] at hr'
  split at hr'
  · cases e : s.conts[j]? with
    | none => rw [e] at hr'; cases hr'
    | some x => rw [e] at hr'; cases hr'; cases he
  · exact hm0 (Array.getElem?_eq_some_iff.mp hr').1 r' hr' he

/-- `inlK` of a record of the running task keeps the records of the other tasks. -/
theorem kmineA_inlK {s : State} {k : Nat} {r : ContRec} {fr : List SFrame}
    (hk : s.conts[k]? = some r := by assumption) (ho : r.owner = s.cur := by assumption) :
    KMineAll s (inlK s k r fr) := by
  refine ⟨kmineA0_inlK, fun j r0 hr0 _ hne => ?_, fun hN j r0 hr0 hst => ?_⟩
  · have hjk : j ≠ k := fun e => by
      subst e; rw [hk] at hr0; cases hr0; exact hne ho
    rw [inlK_conts]
    simp only [hjk, ↓reduceIte]
    exact hr0
  · rw [inlK_conts] at hr0
    split at hr0
    · cases e : s.conts[j]? with
      | none => rw [e] at hr0; cases hr0
      | some x => rw [e] at hr0; cases hr0; exact settled_dropped rfl rfl
    · exact hN j r0 hr0 hst

theorem kmineUp_inlK {s : State} {k : Nat} {r : ContRec} {fr : List SFrame} :
    KMineUp s (inlK s k r fr) :=
  kmineA0_inlK.up rfl

/-- The frames of the continuations of `s` are the frames of record `k` and the frames of
the continuations of `inlK`. -/
theorem contFrames_inlK {s : State} {k : Nat} {r : ContRec} {fr : List SFrame}
    (hk : s.conts[k]? = some r) (hst : r.st = .fresh := by assumption)
    (ho : r.owner = s.cur := by assumption) {w : SFrame} :
    w ∈ contFrames s ↔ w ∈ r.frames ∨ w ∈ contFrames (inlK s k r fr) := by
  constructor
  · intro hw
    obtain ⟨j, r', hj, hs', hm, ho'⟩ := mem_contFrames.mp hw
    by_cases e : j = k
    · subst e; rw [hk] at hj; cases hj; exact .inl hm
    · exact .inr (mem_contFrames.mpr ⟨j, r', by rw [inlK_conts]; simp only [e, ↓reduceIte]; exact hj,
        hs', hm, ho'⟩)
  · rintro (hm | hw)
    · exact mem_contFrames.mpr ⟨k, r, hk, hst, hm, ho⟩
    · obtain ⟨j, r', hj, hs', hm, ho'⟩ := mem_contFrames.mp hw
      rw [inlK_conts] at hj
      by_cases e : j = k
      · subst e
        simp only [↓reduceIte, hk, Option.map_some, Option.some.injEq] at hj
        subst hj; cases hm
      · simp only [e, ↓reduceIte] at hj
        exact mem_contFrames.mpr ⟨j, r', hj, hs', hm, ho'⟩

/-- `inlK` of a fresh record keeps the templates and the frames of the other tasks. -/
theorem templFrames_inlK {s : State} {k : Nat} {r : ContRec} {fr : List SFrame}
    (hk : s.conts[k]? = some r) (hst : r.st = .fresh) : templFrames (inlK s k r fr) = templFrames s :=
  templFrames_eq_of_map (map_templFr_set _ _ _ fun x hx => by
    rw [hk] at hx; cases hx; unfold templFr; rw [hst]; rfl)

/-- `inlK` of a fresh record of the running task keeps the frames of the other tasks. -/
theorem otherTF_inlK {s : State} {k : Nat} {r : ContRec} {fr : List SFrame}
    (hk : s.conts[k]? = some r) (_hst : r.st = .fresh) (ho : r.owner = s.cur) :
    otherTaskFrames (inlK s k r fr) = otherTaskFrames s := by
  have e := otherTF_conts_set (r' := { r with st := .dropped, frames := [] }) hk
    (by unfold freshFrO; simp [ho])
  unfold otherTaskFrames stackFrames heldFrames at e ⊢
  exact e

theorem templEq_inlK {s : State} {k : Nat} {r : ContRec} {fr : List SFrame}
    (hk : s.conts[k]? = some r) (hst : r.st = .fresh) (ho : r.owner = s.cur := by assumption) :
    TemplEq s (inlK s k r fr) :=
  templEq_of_map (map_templR_set _ _ _ fun x hx => by
    rw [hk] at hx; cases hx; unfold templR; rw [hst]) (by
    have e := otherTF_inlK (fr := fr) hk hst ho
    unfold otherTaskFrames at e
    have e2 : stackFrames (inlK s k r fr) = stackFrames s := rfl
    rw [e2] at e
    exact List.append_cancel_left e)

/-- `inlK` of a fresh record keeps `TemplDrop`. -/
theorem TemplDrop.inlK {env : Env} {s : State} (h : TemplDrop env s) {k : Nat} {r : ContRec}
    {fr : List SFrame} (hk : s.conts[k]? = some r) (hst : r.st = .fresh)
    (ho : r.owner = s.cur := by assumption) :
    TemplDrop env (inlK s k r fr) := by
  have e := templFrames_inlK (fr := fr) hk hst
  have e2 := otherTF_inlK (fr := fr) hk hst ho
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, by rw [e]; exact h2, fun w hw w' hw' => h3 w (e ▸ hw) w' (e2 ▸ hw')⟩
  rw [(templEq_inlK (fr := fr) hk hst).1]; exact h1.congr rfl

theorem taskFrames_inlK {s : State} {k : Nat} {r : ContRec} {fr : List SFrame}
    (hk : s.conts[k]? = some r) (hst : r.st = .fresh) (ho : r.owner = s.cur := by assumption) :
    taskFrames (inlK s k r fr) = taskFrames s := by
  unfold taskFrames
  rw [otherTF_inlK hk hst ho, templFrames_inlK hk hst]

theorem tmIn_app {x : Nat} {as bs : List SFrame} :
    TmIn x (as ++ bs) ↔ TmIn x as ∨ TmIn x bs := by
  unfold TmIn flatU
  simp only [List.flatMap_append, List.mem_append]
  constructor
  · rintro ⟨th, h | h⟩
    · exact .inl ⟨th, h⟩
    · exact .inr ⟨th, h⟩
  · rintro (⟨th, h⟩ | ⟨th, h⟩)
    · exact ⟨th, .inl h⟩
    · exact ⟨th, .inr h⟩

theorem tmIn_unwind {x : Nat} {A : List SFrame} {ab : List Val} {af : After} {p : Bool}
    {kids : List Nat} {L : List SFrame} :
    TmIn x (.unwind A ab af p kids :: L) ↔ (∃ th, SFrame.timeout x th ∈ A) ∨ TmIn x L := by
  unfold TmIn flatU
  simp only [List.flatMap_cons, flatW, List.mem_append, List.mem_singleton, reduceCtorEq,
    or_false]
  constructor
  · rintro ⟨th, h | h⟩
    · exact .inl ⟨th, h⟩
    · exact .inr ⟨th, h⟩
  · rintro (⟨th, h⟩ | ⟨th, h⟩)
    · exact ⟨th, .inl h⟩
    · exact ⟨th, .inr h⟩

theorem tmIn_sub {x : Nat} {as bs : List SFrame} (h : ∀ w ∈ as, w ∈ bs) (ht : TmIn x as) :
    TmIn x bs := by
  obtain ⟨th, hm⟩ := ht
  refine ⟨th, ?_⟩
  rcases mem_flatU.mp hm with hm | ⟨fs, ds, a, p, xs, hu, hm⟩
  · exact mem_flatU.mpr (.inl (h _ hm))
  · exact mem_flatU.mpr (.inr ⟨fs, ds, a, p, xs, h _ hu, hm⟩)

theorem tmIn_noU {x : Nat} {A : List SFrame} (h : ∀ w ∈ A, isUnwind w = false) :
    TmIn x A ↔ ∃ th, SFrame.timeout x th ∈ A := by
  constructor
  · rintro ⟨th, hm⟩
    rcases mem_flatU.mp hm with hm | ⟨fs, ds, a, p, xs, hu, -⟩
    · exact ⟨th, hm⟩
    · exact absurd (h _ hu) (by simp [isUnwind])
  · rintro ⟨th, hm⟩
    exact ⟨th, mem_flatU.mpr (.inl hm)⟩

/-- The timeout marks of `inlK` are the timeout marks of the state: the frames of `k`,
which have no unwinding, are in the unwinding of `inlK` and in the continuations of the
state. -/
theorem tmIn_inlK {t : State} {X W1 rest : List SFrame} {ab : List Val} {af : After} {p p' : Bool}
    {kids : List Nat} {k : Nat} {r : ContRec}
    (hfr : t.frames = .unwind (X ++ .clause k :: W1) ab af p kids :: rest)
    (hk : t.conts[k]? = some r) (hst : r.st = .fresh) (hnu : ∀ w ∈ r.frames, isUnwind w = false)
    (x : Nat) (hkow : r.owner = t.cur := by assumption) :
    TmIn x ((inlK t k r (.unwind (X ++ r.frames ++ W1) ab af p' kids :: rest)).frames ++
      contFrames (inlK t k r (.unwind (X ++ r.frames ++ W1) ab af p' kids :: rest))) ↔
      TmIn x (t.frames ++ contFrames t) := by
  have hc : TmIn x (contFrames t) ↔ (∃ th, SFrame.timeout x th ∈ r.frames) ∨
      TmIn x (contFrames (inlK t k r (.unwind (X ++ r.frames ++ W1) ab af p' kids :: rest))) := by
    rw [← tmIn_noU hnu, ← tmIn_app]
    constructor
    · exact tmIn_sub fun w hw => List.mem_append.mpr ((contFrames_inlK hk).mp hw)
    · exact tmIn_sub fun w hw => (contFrames_inlK hk).mpr (List.mem_append.mp hw)
  rw [hfr, tmIn_app, tmIn_app, hc]
  show TmIn x (.unwind (X ++ r.frames ++ W1) ab af p' kids :: rest) ∨ _ ↔ _
  rw [tmIn_unwind, tmIn_unwind]
  simp only [List.mem_append, List.mem_cons, reduceCtorEq, false_or]
  constructor
  · rintro ((⟨th, (h | h) | h⟩ | h) | h)
    · exact .inl (.inl ⟨th, .inl h⟩)
    · exact .inr (.inl ⟨th, h⟩)
    · exact .inl (.inl ⟨th, .inr h⟩)
    · exact .inl (.inr h)
    · exact .inr (.inr h)
  · rintro ((⟨th, h | h⟩ | h) | (⟨th, h⟩ | h))
    · exact .inl (.inl ⟨th, .inl (.inl h)⟩)
    · exact .inl (.inl ⟨th, .inr h⟩)
    · exact .inl (.inr h)
    · exact .inl (.inl ⟨th, .inl (.inr h)⟩)
    · exact .inr h

/-- The virtual state of `UnwTF`: the frames of continuation `k` are in the unwinding in
place of its clause mark. -/
def vOf (s : State) (X W1 rest : List SFrame) (h : After) (pre : Bool) (k : Nat) (r : ContRec) :
    State :=
  inlK s k r (.unwind (X ++ r.frames ++ W1) [] h pre [] :: rest)

/-- Frame `G` leaves an unwinding with no pad, and its own cells have no linear value
(U5f.6c). -/
def DropG (env : Env) (s : State) (G : Frame) : Prop :=
  ∃ bd, env.prog.bodies[G.body]? = some bd ∧ NoPad bd G ∧ G.owned = [] ∧
    ∀ a ∈ ownList s bd G, ∃ v, s.heap[a]? = some (some v) ∧ NoLinT flatDepth v

/-- The lent cells of the frame `G` are cells of the frames `Y` (P6 part 2). -/
def LentBelow (G : Frame) (Y : List SFrame) : Prop :=
  ∀ l ∈ G.lent, ∃ a, G.cells[l]? = some (some a) ∧ ∃ w ∈ Y, ∃ l', w.cellOf l' = some a

/-- Frame `G` waits at a terminator with a pad, and the pad starts with `UnwindKont` of a
local whose cell holds the fresh continuation `k` (U5g.7 part 3). The record `r` of `k`
has frames. The lent cells of `G` are cells of the frames `Y` below the clause mark. -/
def PadG (env : Env) (s : State) (G : Frame) (k : Nat) (r : ContRec) (Y : List SFrame) : Prop :=
  ∃ (bd : Body) (blk : Block) (p : BlockId) (pblk : Block) (st : Stmt) (kl : LocalId) (a : Addr),
    env.prog.bodies[G.body]? = some bd ∧ G.chain = false ∧ bd.blocks[G.block]? = some blk ∧
    blk.stmts.size ≤ G.stmt ∧ blk.term.kind.unwindSucc = some p ∧ bd.blocks[p]? = some pblk ∧
    pblk.stmts[0]? = some st ∧ st.kind = .UnwindKont kl ∧ G.cells[kl]? = some (some a) ∧
    s.heap[a]? = some (some (.kont k)) ∧ r.frames ≠ [] ∧ LentBelow G Y

/-- The `UnwInvR` part of `UnwT` or `UnwTH`. -/
theorem unwTX_inv {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State}
    (h : UnwT env tys B s ∨ UnwTH env tys B ann s) :
    ∃ after rest0, UnwInvR env after rest0 s := by
  rcases h with ⟨m, hh, rest, hU, -⟩ | ⟨m, g, fs, -, hU, -⟩
  · exact ⟨_, _, hU⟩
  · exact ⟨_, _, hU⟩

/-- The invariant of the virtual state of an unwinding through a fresh clause: `UnwT`,
`UnwTH`, or an unwinding to the end of the task (`UnwF`) when each body can abort (U5g.3
part A4). -/
def UnwV (env : Env) (tys : Tys) (B : BodyId → Prop) (ann : BodyId → CellAnn × CellAnn)
    (s : State) : Prop :=
  UnwT env tys B s ∨ UnwTH env tys B ann s ∨ (UnwF env s ∧ AllAbort env tys B)

theorem UnwV.ofTX {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State}
    (h : UnwT env tys B s ∨ UnwTH env tys B ann s) : UnwV env tys B ann s :=
  h.elim .inl fun h => .inr (.inl h)

/-- The `UnwInvR` part of `UnwV`. -/
theorem unwV_inv {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} (h : UnwV env tys B ann s) :
    ∃ after rest0, UnwInvR env after rest0 s := by
  rcases h with h | h | ⟨⟨r, hU, -⟩, -⟩
  · exact unwTX_inv (ann := ann) (.inl h)
  · exact unwTX_inv (.inr h)
  · exact ⟨_, _, hU⟩

/-- A step of the unwinding of `UnwF` that is not at its end and not at an `on abort`
function: no UB, and `UnwF` holds after it (U5g.3 part A4). -/
theorem unwFA_step (env : Env) (tys : Tys) (B : BodyId → Prop) (s : State)
    (h : UnwF env s ∧ AllAbort env tys B) (he : ¬ UnwEnd s)
    (hab : ¬ UnwAb s) (hnw : NoWait s)
    (htk : ∃ t, s.tasks[s.cur]? = some t ∧ t.simWorker = 0) (hTd : TemplDrop env s) :
    Safe (step env) s fun _ s' =>
      ((UnwF env s' ∧ AllAbort env tys B) ∧ StillD s s') ∧ OthersKept s s' ∧ BgKeepS s s' ∧
        MarkFrom s s' := by
  obtain ⟨⟨r, hU, hks, her⟩, haa⟩ := h
  refine safe_mono _ s _ _ (unw_step env (.finish r) [] s hU
    (fun pre e => he ⟨_, pre, e⟩) hab hnw htk hTd) ?_
  rintro _ s' ⟨hU', hS, hMF, hRK⟩
  obtain ⟨-, -, hkept, -, -, -, -, hsz, -⟩ := id hRK
  exact ⟨⟨⟨⟨r, hU', by rw [hkept, hsz]; exact hks, her⟩, haa⟩, hS⟩, hRK.others, hRK.bg hS, hMF⟩

/-- An unwinding after a timeout that holds the clause mark of a fresh continuation `k`
(U5f.6c): above the mark is nothing, or the frame `G` of the clause at its entry. The
virtual state (`vOf`) has the invariant `UnwT` or `UnwTH`. -/
def UnwTF0G (Q : State → List SFrame → List SFrame → Nat → ContRec → Bool → Prop) (env : Env) (tys : Tys)
    (B : BodyId → Prop) (ann : BodyId → CellAnn × CellAnn) (s : State) : Prop :=
  ∃ (X W1 rest : List SFrame) (h : After) (pre : Bool) (k : Nat) (r : ContRec),
    s.frames = .unwind (X ++ .clause k :: W1) [] h pre [] :: rest ∧ (∀ v, h ≠ .deliver v) ∧
    s.conts[k]? = some r ∧ r.st = .fresh ∧ r.owner = s.cur ∧
    SFrame.clause k ∉ r.frames ∧ SFrame.clause k ∉ W1 ∧
    Q s X W1 k r pre ∧
    ((X = [] ∧ pre = true) ∨ ∃ G, X = [.code G] ∧ (DropG env s G ∨ PadG env s G k r (W1 ++ rest))) ∧
    UnwV env tys B ann (vOf s X W1 rest h true k r)

/-- The fact of `UnwTF0` about the children of the scopes of the unwinding: before its
first step, no frame of the record `r` of `k` or below the clause mark is the mark of a
scope, or there is no child to wait for. -/
def KidsQ (s : State) (X W1 : List SFrame) (k : Nat) (r : ContRec) (pre : Bool) : Prop :=
  pre = false → (∀ w ∈ r.frames ++ W1, NoScopeW w) ∨ NoPend s (X ++ .clause k :: W1)

@[inherit_doc UnwTF0G]
def UnwTF0 (env : Env) (tys : Tys) (B : BodyId → Prop) (ann : BodyId → CellAnn × CellAnn)
    (s : State) : Prop :=
  UnwTF0G KidsQ env tys B ann s

/-- A weaker fact about the children gives `UnwTF0G` again. -/
theorem UnwTF0G.mono {Q Q' : State → List SFrame → List SFrame → Nat → ContRec → Bool → Prop} {env : Env}
    {tys : Tys} {B : BodyId → Prop} {ann : BodyId → CellAnn × CellAnn} {s : State}
    (h : UnwTF0G Q env tys B ann s)
    (hq : ∀ X W1 k r pre h rest, s.frames = .unwind (X ++ .clause k :: W1) [] h pre [] :: rest →
      s.conts[k]? = some r → Q s X W1 k r pre → Q' s X W1 k r pre) : UnwTF0G Q' env tys B ann s := by
  obtain ⟨X, W1, rest, h0, pre, k, r, hfr, hnd, hk, hst, ho, hnk, hnw, hq0, hX, hv⟩ := h
  exact ⟨X, W1, rest, h0, pre, k, r, hfr, hnd, hk, hst, ho, hnk, hnw, hq _ _ _ _ _ _ _ hfr hk hq0, hX, hv⟩

/-- The frames of the unwinding on top of a state of `UnwInvR` whose unwinding is not at
the end of a clause, with the frames below it, have `FramesU`. -/
theorem unwInvR_topF {env : Env} {after af : After} {rest0 rest A : List SFrame} {s : State}
    {p : Bool} (h : UnwInvR env after rest0 s)
    (hfr : s.frames = .unwind A [] af p [] :: rest) (haf : ∀ v, af ≠ .deliver v) :
    FramesU env s (A ++ rest) := by
  obtain ⟨W, hA, hU⟩ := h
  rcases hA with ⟨fs, ab, af1, pre, Y, R, hf, hY, -, -, rfl⟩ | ⟨g, fs, af1, Y, R, hf, -⟩
  · rw [hfr] at hf
    simp only [List.cons.injEq, SFrame.unwind.injEq] at hf
    obtain ⟨⟨rfl, -, rfl, -, -⟩, rfl⟩ := hf
    cases hY with
    | base => exact hU
    | inner _ _ => exact absurd rfl (haf _)
  · rw [hfr] at hf; cases hf

/-- The frames of the virtual state of `UnwTF` have `FramesU`. -/
theorem vOf_framesU {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} {X W1 rest : List SFrame} {h : After}
    {pre : Bool} {k : Nat} {r : ContRec} (hnd : ∀ v, h ≠ .deliver v)
    (hv : UnwV env tys B ann (vOf s X W1 rest h pre k r)) :
    FramesU env (vOf s X W1 rest h pre k r) ((X ++ r.frames ++ W1) ++ rest) := by
  obtain ⟨after, rest0, hU⟩ := unwV_inv hv
  exact unwInvR_topF hU rfl hnd

/-- The other records of `inlK` are the records of the state. -/
theorem inlK_ne {s : State} {k : Nat} {r : ContRec} {fr : List SFrame} {j : Nat} (e : j ≠ k) :
    (inlK s k r fr).conts[j]? = s.conts[j]? := by
  rw [inlK_conts]; simp only [e, ↓reduceIte]

/-- A clause that is done in `s` is done in `inlK`, when `k` is fresh in `s`. -/
theorem clauseDone_inlK {s : State} {k : Nat} {r : ContRec} {fr : List SFrame}
    (hk : s.conts[k]? = some r) (hst : r.st = .fresh) {j : Nat} {h0 : List SFrame → Prop}
    (h : ClauseDone s j h0) : ClauseDone (inlK s k r fr) j h0 := by
  obtain ⟨r', hr', h1, h2⟩ := h
  by_cases e : j = k
  · subst e; rw [hk] at hr'; cases hr'; exact absurd hst h1
  · exact ⟨r', by rw [inlK_ne e]; exact hr', h1, h2⟩

/-- A clause that is done in `inlK` is done in `s`, for each record but `k`. -/
theorem clauseDone_of_inlK {s : State} {k : Nat} {r : ContRec} {fr : List SFrame} {j : Nat}
    {h0 : List SFrame → Prop} (e : j ≠ k) (h : ClauseDone (inlK s k r fr) j h0) : ClauseDone s j h0 := by
  obtain ⟨r', hr', h1, h2⟩ := h
  exact ⟨r', by rw [← inlK_ne (fr := fr) (r := r) e]; exact hr', h1, h2⟩

/-- The drop of the clause mark of `UnwTF` (no frame `G` above it): the state after the
step is the virtual state, with `UnwT` or `UnwTH` (U5f.6c). -/
theorem unwTF_stepK (env : Env) (tys : Tys) (B : BodyId → Prop)
    (ann : BodyId → CellAnn × CellAnn) (s : State) (W1 rest : List SFrame) (h : After) (k : Nat)
    (r : ContRec)
    (hfr : s.frames = .unwind (.clause k :: W1) [] h true [] :: rest) (hnd : ∀ v, h ≠ .deliver v)
    (hk : s.conts[k]? = some r) (hst : r.st = .fresh) (hkow : r.owner = s.cur)
    (hv : UnwV env tys B ann (vOf s [] W1 rest h true k r)) :
    Safe (step env) s fun _ s' =>
      (UnwV env tys B ann s' ∧ StillD s s') ∧ OthersKept s s' ∧
        BgKeep s s' ∧ MarkFrom s s' := by
  unfold Safe
  rw [run_unwindStep_clauseK env s k r W1 _ rest hfr hk hst]
  have hnu : ∀ w ∈ r.frames, isUnwind w = false := fun w hw =>
    (vOf_framesU hnd hv).noU w (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ hw)))
  refine ⟨⟨hv, Still.d ⟨rfl, rfl⟩⟩, fun w hw _ l a ha => ⟨keeps_of_eq rfl, rfl, linKeepAt_of_eq rfl, fun _ _ => keeps_of_eq rfl⟩,
    ⟨fun a ha => ⟨keeps_of_eq rfl, ha⟩, Nat.le_of_eq inlK_size.symm, Nat.le_refl _,
      fun j _ hj => clauseDone_inlK hk hst hj, ScopesKeep.of_view rfl, Nat.le_refl _,
      templEq_inlK hk hst, kmineA_inlK⟩, fun x => ⟨fun hx => ?_,
      fun _ hx hn => absurd hx hn⟩⟩
  have hfr' : s.frames = .unwind ([] ++ .clause k :: W1) [] h true [] :: rest :=
    hfr
  exact .inl ((tmIn_inlK hfr' hk hst hnu x).mp hx)

theorem foldl_dropState_cf (h : Array (Option Val)) (xs : List Addr) (t : State)
    (c : Array ContRec) (fr : List SFrame) :
    xs.foldl (dropState h) { t with conts := c, frames := fr } =
      { xs.foldl (dropState h) t with conts := c, frames := fr } := by
  induction xs generalizing t with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.foldl_cons]
    have hf : ∀ (ys : List Addr) (u : State), ys.foldl freeState { u with conts := c, frames := fr } =
        { ys.foldl freeState u with conts := c, frames := fr } := by
      intro ys
      induction ys with
      | nil => intro u; rfl
      | cons b ys ih2 => intro u; exact ih2 (freeState u b)
    have e : dropState h { t with conts := c, frames := fr } a =
        { dropState h t a with conts := c, frames := fr } := by
      unfold dropState; rw [hf]; rfl
    rw [e]; exact ih _

/-- The drop of a frame in `inlK` is the drop of the frame in the state. -/
theorem abortPop_inlK (s : State) (bd : Body) (G : Frame) (k : Nat) (r : ContRec)
    (F Y Y' : List SFrame) :
    abortPop (inlK s k r F) bd G Y = inlK (abortPop s bd G Y') k r Y := by
  unfold abortPop inlK endState
  rw [foldl_dropState_cf]
  rfl

/-- A frame of the unwinding of the virtual state that is not the clause mark of `k` is a
frame of `NoKids` in the state. -/
theorem noKids_of_v {env : Env} {s : State} {k : Nat} {r : ContRec} {fr W : List SFrame}
    (hU : FramesU env (inlK s k r fr) W) (hTd : TemplDrop env s) {w : SFrame} (hw : w ∈ W)
    (hne : w ≠ .clause k) (hns : NoScopeW w) : NoKids s w := by
  rcases hU.each w hw with ⟨f, rfl, -⟩ | ⟨i, c, o, rfl⟩ | ⟨j, r', rfl, hj, hjk⟩ | ⟨id, th, rfl⟩ |
    ⟨si, rfl, -⟩ | ⟨sid, _, rfl, -⟩ | ⟨sid, ts, h, _, rfl, -⟩
  · exact .inl ⟨f, rfl⟩
  · exact .inr (.inl ⟨i, c, o, rfl⟩)
  · have e : j ≠ k := fun e => hne (by rw [e])
    have hj' : s.conts[j]? = some r' := by rw [← inlK_ne (fr := fr) (r := r) e]; exact hj
    exact .inr (.inr (.inl ⟨j, r', rfl, hj', (hTd.rec_of hj' (hU.nf j r' hj (hjk.rel hj)).1).1.ch⟩))
  · exact .inr (.inr (.inr (.inl ⟨id, th, rfl⟩)))
  · exact .inr (.inr (.inr (.inr ⟨si, 0, rfl⟩)))
  · exact absurd rfl (hns.1 sid)
  · exact absurd rfl (hns.2 sid ts h)

/-- The unwinding of `UnwTF` with the frame `G` of the clause has no child to wait for. -/
theorem childrenIn_fresh {env : Env} {s : State} {k : Nat} {r : ContRec} {fr W1 rest : List SFrame}
    {G : Frame} (hk : s.conts[k]? = some r)
    (hU : FramesU env (inlK s k r fr) (([.code G] ++ r.frames ++ W1) ++ rest))
    (hTd : TemplDrop env s)
    (hnk : SFrame.clause k ∉ r.frames) (hnw : SFrame.clause k ∉ W1)
    (hnc : ∀ w ∈ r.frames ++ W1, NoScopeW w) :
    StateT.run (ExceptT.run (childrenIn (.code G :: .clause k :: W1))) s = (.ok [], s) := by
  unfold childrenIn
  rw [show deepFuel = 99997 + 1 + 1 + 1 from rfl]
  refine run_childrenIn_k _ _ s k r hk (fun w hw => noKids_of_v hU hTd (by simp [hw])
    (fun e => hnk (e ▸ hw)) (hnc w (List.mem_append_left _ hw))) ?_
  intro w hw
  rcases List.mem_cons.mp hw with rfl | hw
  · exact .inl (.inl ⟨G, rfl⟩)
  rcases List.mem_cons.mp hw with rfl | hw
  · exact .inr rfl
  exact .inl (noKids_of_v hU hTd (by simp [hw]) (fun e => hnw (e ▸ hw)) (hnc w (List.mem_append_right _ hw)))

/-- A frame in which `childrenIn` finds only children of scopes of the running task: a frame
of `NoKids`, or the mark of a scope or of a `fork` of the running task (P6). -/
def KidsIn (s : State) (w : SFrame) : Prop :=
  NoKids s w ∨ (∃ sid sc, w = .scope sid ∧ s.scopes[sid]? = some sc ∧ sc.owner = s.cur) ∨
    ∃ sid ts h sc, w = .fork sid ts h ∧ s.scopes[sid]? = some sc ∧ sc.owner = s.cur

/-- A loop that does not change the state and whose accumulator keeps a property. -/
theorem run_forIn_kids {α} (xs : List α) (F : α → List Nat → M (ForInStep (List Nat)))
    (s : State) (I : List Nat → Prop)
    (hF : ∀ a ∈ xs, ∀ b, I b → ∃ b', StateT.run (ExceptT.run (F a b)) s = (.ok (.yield b'), s) ∧ I b') :
    ∀ acc, I acc → ∃ out, StateT.run (ExceptT.run (forIn xs acc F)) s = (.ok out, s) ∧ I out := by
  induction xs with
  | nil => intro acc h; exact ⟨acc, rfl, h⟩
  | cons a xs ih =>
    intro acc h
    obtain ⟨b', e, hb'⟩ := hF a (List.mem_cons_self ..) acc h
    obtain ⟨out, e2, h2⟩ := ih (fun a' ha' => hF a' (List.mem_cons_of_mem _ ha')) b' hb'
    refine ⟨out, ?_, h2⟩
    rw [List.forIn_cons]
    simp only [run_bind, e]
    exact e2

/-- `run_forIn_kids` for a loop whose result is the value of the block. -/
theorem run_forIn_kidsP {α} (xs : List α) (F : α → List Nat → M (ForInStep (List Nat)))
    (s : State) (I : List Nat → Prop)
    (hF : ∀ a ∈ xs, ∀ b, I b → ∃ b', StateT.run (ExceptT.run (F a b)) s = (.ok (.yield b'), s) ∧ I b')
    (acc : List Nat) (hI : I acc) :
    ∃ out, StateT.run (ExceptT.run (forIn xs acc F >>= fun r => pure r)) s = (.ok out, s) ∧ I out := by
  obtain ⟨out, h1, h2⟩ := run_forIn_kids xs F s I hF acc hI
  exact ⟨out, by simp only [run_bind, h1, run_pure], h2⟩

/-- `childrenIn` of frames of `KidsIn` finds children of scopes of the running task. -/
theorem run_childrenIn_kidsIn (n : Nat) (fs : List SFrame) (s : State)
    (hfs : ∀ w ∈ fs, KidsIn s w) :
    ∃ out, StateT.run (ExceptT.run (childrenIn.go (n + 1 + 1) fs)) s = (.ok out, s) ∧
      ∀ c ∈ out, ScopeKid s c := by
  unfold childrenIn.go
  refine run_forIn_kidsP fs _ s (fun b => ∀ c ∈ b, ScopeKid s c) (fun a ha b hb => ?_) []
    (fun _ h => by cases h)
  rcases hfs a ha with (⟨f, rfl⟩ | ⟨i, c, o, rfl⟩ | ⟨j, r, rfl, hj, hr⟩ | ⟨id, h, rfl⟩ |
    ⟨si, o, rfl⟩) | ⟨sid, sc, rfl, hsc, how⟩ | ⟨sid, ts, h, sc, rfl, hsc, how⟩
  · exact ⟨b, rfl, hb⟩
  · exact ⟨b, rfl, hb⟩
  · refine ⟨b, ?_, hb⟩
    simp only [run_bind, run_get, hj, Option.map_some, Option.getD_some]
    rw [run_childrenIn_ch _ r.frames _ hr]
    simp only [List.append_nil, run_pure]
  · exact ⟨b, rfl, hb⟩
  · exact ⟨b, rfl, hb⟩
  · refine ⟨b ++ sc.children, ?_, fun c hc =>
      (List.mem_append.mp hc).elim (hb c) fun hc => ⟨sid, sc, hsc, how, hc⟩⟩
    simp only [run_bind, run_get, hsc, Option.map_some, Option.getD_some, run_pure]
  · refine ⟨b ++ sc.children, ?_, fun c hc =>
      (List.mem_append.mp hc).elim (hb c) fun hc => ⟨sid, sc, hsc, how, hc⟩⟩
    simp only [run_bind, run_get, hsc, Option.map_some, Option.getD_some, run_pure]

/-- `childrenIn` of frames of `KidsIn` and the clause mark of a record `k` whose frames are
of `KidsIn` finds children of scopes of the running task. -/
theorem run_childrenIn_kidsK (n : Nat) (fs : List SFrame) (s : State) (k : Nat) (r : ContRec)
    (hk : s.conts[k]? = some r) (hr : ∀ w ∈ r.frames, KidsIn s w)
    (hfs : ∀ w ∈ fs, KidsIn s w ∨ w = .clause k) :
    ∃ out, StateT.run (ExceptT.run (childrenIn.go (n + 1 + 1 + 1) fs)) s = (.ok out, s) ∧
      ∀ c ∈ out, ScopeKid s c := by
  unfold childrenIn.go
  refine run_forIn_kidsP fs _ s (fun b => ∀ c ∈ b, ScopeKid s c) (fun a ha b hb => ?_) []
    (fun _ h => by cases h)
  rcases hfs a ha with ((⟨f, rfl⟩ | ⟨i, c, o, rfl⟩ | ⟨j, r', rfl, hj, hr'⟩ | ⟨id, h, rfl⟩ |
    ⟨si, o, rfl⟩) | ⟨sid, sc, rfl, hsc, how⟩ | ⟨sid, ts, h, sc, rfl, hsc, how⟩) | rfl
  · exact ⟨b, rfl, hb⟩
  · exact ⟨b, rfl, hb⟩
  · refine ⟨b, ?_, hb⟩
    simp only [run_bind, run_get, hj, Option.map_some, Option.getD_some]
    rw [run_childrenIn_ch _ r'.frames _ hr']
    simp only [List.append_nil, run_pure]
  · exact ⟨b, rfl, hb⟩
  · exact ⟨b, rfl, hb⟩
  · refine ⟨b ++ sc.children, ?_, fun c hc =>
      (List.mem_append.mp hc).elim (hb c) fun hc => ⟨sid, sc, hsc, how, hc⟩⟩
    simp only [run_bind, run_get, hsc, Option.map_some, Option.getD_some, run_pure]
  · refine ⟨b ++ sc.children, ?_, fun c hc =>
      (List.mem_append.mp hc).elim (hb c) fun hc => ⟨sid, sc, hsc, how, hc⟩⟩
    simp only [run_bind, run_get, hsc, Option.map_some, Option.getD_some, run_pure]
  · obtain ⟨o2, e2, h3⟩ := run_childrenIn_kidsIn n r.frames s hr
    refine ⟨b ++ o2, ?_, fun c hc => (List.mem_append.mp hc).elim (hb c) (h3 c)⟩
    simp only [run_bind, run_get, hk, Option.map_some, Option.getD_some, e2, run_pure]

/-- A frame of the virtual state of `UnwTF` is of `KidsIn` in the real state, but the
clause mark of `k`. -/
theorem kidsIn_of_v {env : Env} {s : State} {k : Nat} {r : ContRec} {fr W : List SFrame}
    (hU : FramesU env (inlK s k r fr) W) (hTd : TemplDrop env s) {w : SFrame} (hw : w ∈ W)
    (hne : w ≠ .clause k) : KidsIn s w := by
  rcases hU.each w hw with ⟨f, rfl, -⟩ | ⟨i, c, o, rfl⟩ | ⟨j, r', rfl, hj, hjk⟩ | ⟨id, th, rfl⟩ |
    ⟨si, rfl, -⟩ | ⟨sid, sc, rfl, hsc, how⟩ | ⟨sid, ts, h, sc, rfl, hsc, how⟩
  · exact .inl (.inl ⟨f, rfl⟩)
  · exact .inl (.inr (.inl ⟨i, c, o, rfl⟩))
  · have e : j ≠ k := fun e => hne (by rw [e])
    have hj' : s.conts[j]? = some r' := by rw [← inlK_ne (fr := fr) (r := r) e]; exact hj
    exact .inl (.inr (.inr (.inl ⟨j, r', rfl, hj', (hTd.rec_of hj' (hU.nf j r' hj (hjk.rel hj)).1).1.ch⟩)))
  · exact .inl (.inr (.inr (.inr (.inl ⟨id, th, rfl⟩))))
  · exact .inl (.inr (.inr (.inr (.inr ⟨si, 0, rfl⟩))))
  · exact .inr (.inl ⟨sid, sc, rfl, hsc, how⟩)
  · exact .inr (.inr ⟨sid, ts, h, sc, rfl, hsc, how⟩)

/-- The unwinding of `UnwTF0G` finds only children of scopes of the running task (P6). -/
theorem unwTF0G_kids {Q : State → List SFrame → List SFrame → Nat → ContRec → Bool → Prop} {env : Env}
    {tys : Tys} {B : BodyId → Prop} {ann : BodyId → CellAnn × CellAnn} {s : State}
    (h : UnwTF0G Q env tys B ann s) (hTd : TemplDrop env s) {A Y : List SFrame} {ab : List Val}
    {af : After} {p : Bool} (hfr : s.frames = .unwind A ab af p [] :: Y) :
    ∃ out, StateT.run (ExceptT.run (childrenIn A)) s = (.ok out, s) ∧ ∀ c ∈ out, ScopeKid s c := by
  obtain ⟨X, W1, rest, h0, pre, k, r, hf, hnd, hk, -, -, hnk, hnw, -, hX, hv⟩ := h
  rw [hf] at hfr
  simp only [List.cons.injEq, SFrame.unwind.injEq] at hfr
  obtain ⟨⟨rfl, -, -, -, -⟩, -⟩ := hfr
  have hU := vOf_framesU hnd hv
  unfold childrenIn
  rw [show deepFuel = 99997 + 1 + 1 + 1 from rfl]
  refine run_childrenIn_kidsK _ _ s k r hk (fun w hw => kidsIn_of_v hU hTd (by simp [hw])
    (fun e => hnk (e ▸ hw))) fun w hw => ?_
  rcases List.mem_append.mp hw with hw | hw
  · rcases hX with ⟨rfl, -⟩ | ⟨G, rfl, -⟩
    · cases hw
    · rw [List.mem_singleton.mp hw]; exact .inl (.inl (.inl ⟨G, rfl⟩))
  rcases List.mem_cons.mp hw with rfl | hw
  · exact .inr rfl
  exact .inl (kidsIn_of_v hU hTd (by simp [hw]) fun e => hnw (e ▸ hw))

/-- The first step of the unwinding of `UnwTF0` with the frame `G`: there is no child to
wait for when no frame below the clause mark is the mark of a scope. -/
theorem unwTF0_noPend {env : Env} {s : State} {k : Nat} {r : ContRec} {fr W1 rest : List SFrame}
    {G : Frame} {pre : Bool} (hk : s.conts[k]? = some r)
    (hU : FramesU env (inlK s k r fr) (([.code G] ++ r.frames ++ W1) ++ rest))
    (hTd : TemplDrop env s) (hnk : SFrame.clause k ∉ r.frames) (hnw : SFrame.clause k ∉ W1)
    (hnc : pre = false → ∀ w ∈ r.frames ++ W1, NoScopeW w) :
    pre = false → NoPend s (.code G :: .clause k :: W1) := fun e =>
  noPend_of_nil (childrenIn_fresh hk hU hTd hnk hnw (hnc e))

/-- The first step of the unwinding of `UnwTF0` with the frame `G` has no child to wait
for: from the field of `UnwTF0`. -/
theorem unwTF0_noPendF {env : Env} {s : State} {k : Nat} {r : ContRec} {fr W1 rest : List SFrame}
    {G : Frame} {pre : Bool} (hk : s.conts[k]? = some r)
    (hU : FramesU env (inlK s k r fr) (([.code G] ++ r.frames ++ W1) ++ rest))
    (hTd : TemplDrop env s) (hnk : SFrame.clause k ∉ r.frames) (hnw : SFrame.clause k ∉ W1)
    (hncW : KidsQ s [.code G] W1 k r pre) :
    pre = false → NoPend s (.code G :: .clause k :: W1) := fun e =>
  (hncW e).elim (fun h => unwTF0_noPend (pre := false) hk hU hTd hnk hnw (fun _ => h) rfl) id

/-- The drop of the frame `G` of `UnwTF`: the state after the step has `UnwTF` with no
frame above the clause mark. The step is a step of the virtual state (`unwT_step`,
`unwTH_step`) (U5f.6c). -/
theorem unwTF_stepG (env : Env) (tys : Tys) (B : BodyId → Prop)
    (ann : BodyId → CellAnn × CellAnn) (s : State) (W1 rest : List SFrame) (h : After)
    (pre : Bool) (k : Nat) (r : ContRec) (G : Frame)
    (hfr : s.frames = .unwind (.code G :: .clause k :: W1) [] h pre [] :: rest)
    (hnd : ∀ v, h ≠ .deliver v)
    (hk : s.conts[k]? = some r) (hst : r.st = .fresh) (hkow : r.owner = s.cur)
    (hnk : SFrame.clause k ∉ r.frames)
    (hnw : SFrame.clause k ∉ W1)
    (hnpR : pre = false → NoPend s (.code G :: .clause k :: W1))
    (hG : DropG env s G)
    (hv : UnwV env tys B ann (vOf s [.code G] W1 rest h true k r))
    (htk : ∃ t, s.tasks[s.cur]? = some t ∧ t.simWorker = 0) (hTd : TemplDrop env s) :
    Safe (step env) s fun _ s' =>
      (UnwTF0 env tys B ann s' ∧ StillD s s') ∧ OthersKept s s' ∧ BgKeep s s' ∧ MarkFrom s s' := by
  obtain ⟨bd, hb, hpad, hfo, hnl⟩ := hG
  have hU := vOf_framesU hnd hv
  have hGU : FrameU env (vOf s [.code G] W1 rest h true k r) G := by
    rcases hU.each (.code G) (List.mem_cons_self ..) with ⟨f, hf, hfu⟩ | hm
    · cases hf; exact hfu
    · exact absurd hm MarkU.not_code
  have hfd : (ownList s bd G).flatMap (foundAt s) = [] := by
    rw [List.flatMap_eq_nil_iff]
    intro a ha
    obtain ⟨v, hv', hn⟩ := hnl a ha
    exact foundAt_noLin hv' hn
  have hnoLin : ∀ a ∈ ownList s bd G, ∀ v, s.heap[a]? = some (some v) →
      CellU env s v := by
    intro a ha v hv'
    obtain ⟨v', hv'', hn⟩ := hnl a ha
    rw [hv'] at hv''; cases hv''; exact .inl hn
  -- The real step.
  let s2 : State := { s with frames := .unwind (.clause k :: W1) [] h true [] :: rest }
  let S1 : State := abortPop s2 bd G (.unwind (.clause k :: W1) [] h true [] :: rest)
  have hreal : StateT.run (ExceptT.run (step env)) s = (.ok (), S1) := by
    rw [run_unwindStep_frame env s (.code G) (.clause k :: W1) _ pre rest hfr hnpR]
    rw [run_unwindFrame_free env bd s2 G (.clause k :: W1) [] _ true [] rest [] rfl hb hpad hfo
      ?_ (ownList_nodup hGU.distinct) hnoLin]
    · show (Except.ok (), abortPop s2 bd G (.unwind (.clause k :: W1)
        ([] ++ (popOut s2 bd G).1) _ true [] :: rest)) = _
      rw [popOut_nil (s := s2) hfd]
      rfl
    · refine own_cells hU.own rfl rfl rfl (fun a ha => .inl ?_) (linsUp_of_eq rfl)
        (Nat.le_of_eq (by simp [vOf, inlK, s2]))
      rcases ha with ⟨w, hw, l, hl⟩ | ⟨w, hw, l, hl⟩
      · rw [List.mem_singleton.mp hw] at hl
        exact .inl ⟨.code G, List.mem_cons_self .., l, hl⟩
      · rcases List.mem_append.mp hw with hw | hw
        · rcases (contFrames_inlK (fr := .unwind ([.code G] ++ r.frames ++ W1) []
              h true [] :: rest) hk).mp hw with hw | hw
          · exact .inl ⟨w, by simp [hw], l, hl⟩
          · exact .inr ⟨w, List.mem_append_left _ hw, l, hl⟩
        · exact .inr ⟨w, List.mem_append_right _ (by
            show w ∈ taskFrames (vOf s [.code G] W1 rest h true k r)
            rw [vOf, taskFrames_inlK hk hst]; exact hw), l, hl⟩
  -- The step of the virtual state.
  have hfr0 : (vOf s [.code G] W1 rest h true k r).frames =
      .unwind (.code G :: (r.frames ++ W1)) [] h true [] :: rest := rfl
  have hvirt : StateT.run (ExceptT.run (step env)) (vOf s [.code G] W1 rest h true k r) =
      (.ok (), inlK S1 k r (.unwind (r.frames ++ W1) [] h true [] :: rest)) := by
    rw [run_unwindStep_frame env _ (.code G) (r.frames ++ W1) _ true rest hfr0 fun e => by cases e]
    rw [run_unwindFrame_free env bd { vOf s [.code G] W1 rest h true k r with
      frames := .unwind (r.frames ++ W1) [] h true [] :: rest } G (r.frames ++ W1) []
      _ true [] rest ((r.frames ++ W1) ++ rest) rfl hb hpad hfo hU.own (ownList_nodup hGU.distinct) hnoLin]
    show (Except.ok (), abortPop (inlK s2 k r (.unwind (r.frames ++ W1) [] h true [] :: rest))
      bd G (.unwind (r.frames ++ W1) ([] ++ (popOut s2 bd G).1) _ true [] :: rest)) = _
    rw [popOut_nil (s := s2) hfd, abortPop_inlK s2 bd G k r _ _ (.unwind (.clause k :: W1) [] h true [] :: rest)]
    rfl
  have hkw : NoWait (vOf s [.code G] W1 rest h true k r) := by
    intro fs ab af p Y e
    rw [hfr0] at e; cases e; exact ⟨(fun e => by cases e), (fun _ w more e => by cases e; exact noScopeW_code _), (fun _ _ e => by cases e)⟩
  have hne : ¬ UnwTEnd (vOf s [.code G] W1 rest h true k r) := by
    rintro ⟨_, _, _, e⟩; rw [hfr0] at e; simp at e
  have hab : ¬ UnwAb (vOf s [.code G] W1 rest h true k r) := by
    rintro ⟨_, _, _, _, _, _, _, e⟩; rw [hfr0] at e; simp at e
  have hpost : UnwV env tys B ann (inlK S1 k r (.unwind (r.frames ++ W1) [] h true [] :: rest)) ∧
      StillD (vOf s [.code G] W1 rest h true k r)
        (inlK S1 k r (.unwind (r.frames ++ W1) [] h true [] :: rest)) ∧
      MarkFrom (vOf s [.code G] W1 rest h true k r)
        (inlK S1 k r (.unwind (r.frames ++ W1) [] h true [] :: rest)) ∧
      OthersKept (vOf s [.code G] W1 rest h true k r)
        (inlK S1 k r (.unwind (r.frames ++ W1) [] h true [] :: rest)) ∧
      BgKeepS (vOf s [.code G] W1 rest h true k r)
        (inlK S1 k r (.unwind (r.frames ++ W1) [] h true [] :: rest)) := by
    rcases hv with hT | hH | hF
    · have hs := unwT_step env tys B _ hT hne hab hkw htk (hTd.inlK hk hst)
      unfold Safe at hs; rw [hvirt] at hs
      exact ⟨.inl hs.1.1, hs.1.2, hs.2.2.2, hs.2.1, hs.2.2.1⟩
    · have hs := unwTH_step env tys B ann _ hH hne hab hkw htk (hTd.inlK hk hst)
      unfold Safe at hs; rw [hvirt] at hs
      exact ⟨.inr (.inl hs.1.1), hs.1.2, hs.2.2.2, hs.2.1, hs.2.2.1⟩
    · have hs := unwFA_step env tys B _ hF (fun ⟨_, _, e⟩ => by rw [hfr0] at e; simp at e)
        hab hkw htk (hTd.inlK hk hst)
      unfold Safe at hs; rw [hvirt] at hs
      exact ⟨.inr (.inr hs.1.1), hs.1.2, hs.2.2.2, hs.2.1, hs.2.2.1⟩
  have hnu : ∀ w ∈ r.frames, isUnwind w = false := fun w hw =>
    hU.noU w (by simp [hw])
  have hfrS : S1.frames = .unwind ([] ++ .clause k :: W1) [] h true [] :: rest := rfl
  have hfrs : s.frames = .unwind ([.code G] ++ .clause k :: W1) [] h pre [] :: rest :=
    hfr
  have hmf : MarkFrom s S1 := by
    intro x
    refine ⟨fun hx => ?_, fun hl he hn => ?_⟩
    · rcases (hpost.2.2.1 x).1 ((tmIn_inlK hfrS hk hst hnu x).mpr hx) with hm | hm
      · exact .inl ((tmIn_inlK hfrs hk hst hnu x).mp hm)
      · exact .inr hm
    · exact (tmIn_inlK hfrs hk hst hnu x).mp ((hpost.2.2.1 x).2 hl he hn)
  unfold Safe
  rw [hreal]
  exact ⟨⟨⟨[], W1, rest, h, true, k, r, hfrS, hnd, hk, hst, hkow, hnk, hnw, (fun e => by cases e),
    .inl ⟨rfl, rfl⟩, hpost.1⟩,
    hpost.2.1⟩, fun w hw hw' => hpost.2.2.2.1 w (by rw [vOf, taskFrames_inlK hk hst]; exact hw)
      (by rw [taskFrames_inlK (show S1.conts[k]? = some r from hk) hst]; exact hw'),
    ⟨hpost.2.2.2.2.1, Nat.le_refl _, Nat.le_refl _, fun j _ hj => hj,
      hpost.2.1.scopesLe, Nat.le_refl _, templEq_of_conts rfl, KMineAll.of_eq rfl⟩, hmf⟩

/-- The frames of the continuations after a push of `rec` on continuations with no frames
are the frames of `rec`. -/
theorem mem_contFrames_push {s R : State} {rec : ContRec} (hnc : contFrames s = [])
    (hRc : R.conts = s.conts.push rec) (ho : rec.owner = R.cur) (hcur : R.cur = s.cur)
    (hst : rec.st = .fresh := by assumption) {w : SFrame} :
    w ∈ contFrames R ↔ w ∈ rec.frames := by
  rw [mem_contFrames]
  constructor
  · rintro ⟨j, r', hj, hs', hw, ho'⟩
    rw [hRc, Array.getElem?_push] at hj
    split at hj
    · cases hj; exact hw
    · exfalso
      have hw' : w ∈ contFrames s := mem_contFrames.mpr ⟨j, r', hj, hs', hw, ho'.trans hcur⟩
      rw [hnc] at hw'; cases hw'
  · intro hw
    exact ⟨s.conts.size, rec, by rw [hRc]; simp, hst, hw, ho⟩

/-- A push of a fresh record keeps the templates. -/
theorem templFrames_push {s R : State} {rec : ContRec} (hRc : R.conts = s.conts.push rec)
    (hst : rec.st = .fresh) : templFrames R = templFrames s := by
  unfold templFrames
  rw [hRc, Array.toList_push, List.flatMap_append]
  simp [templFr, hst]

/-- A push of a fresh record of the running task keeps the held frames (U5g.3). -/
theorem heldFrames_push {s R : State} {rec : ContRec} (hRc : R.conts = s.conts.push rec)
    (ho : rec.owner = R.cur) (hcur : R.cur = s.cur) : heldFrames R = heldFrames s := by
  unfold heldFrames
  rw [hRc, Array.toList_push, List.flatMap_append, hcur]
  simp [freshFrO, ← hcur, ho]

theorem templEq_push {s R : State} {rec : ContRec} (hRc : R.conts = s.conts.push rec)
    (hst : rec.st = .fresh) (ho : rec.owner = R.cur) (hcur : R.cur = s.cur) : TemplEq s R :=
  ⟨by unfold templRs; rw [hRc, Array.toList_push, List.flatMap_append]; simp [templR, hst],
    .push hRc (by unfold templR; rw [hst]), heldFrames_push hRc ho hcur⟩

/-- The records of a push: the old records do not change. -/
theorem push_old {s R : State} {rec : ContRec} (hRc : R.conts = s.conts.push rec) {j : Nat}
    (hj : j < s.conts.size) : R.conts[j]? = s.conts[j]? := by
  rw [hRc, Array.getElem?_push]; simp [Nat.ne_of_lt hj]

/-- A timeout that fires at the entry of a `fail` clause, in the state `R` after the end
of an unwinding of `UnwTH` (U5f.6c): the frame `G` of the clause, the clause mark of the
fresh continuation `rec` (the frames `gT` and `F0` above the handler), the frame `g` of the
handler and the frames `fs'` below it. The outer mark is in `fs'`. After the fire, the
stack has `UnwTF`. -/
theorem late_fresh {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s R S' : State} {G gT g : Frame} {F0 fs' : List SFrame}
    {rec : ContRec}
    (hFU : FramesU env s (.code gT :: (F0 ++ .code g :: fs')))
    (hC : Chain env tys B ann s gT.body gT.henv (F0 ++ .code g :: fs'))
    (hnu0 : ∀ w ∈ F0, isUnwind w = false) (htm : TmOk env tys B) (hty : env.tys = tys)
    (hns : NoScopes env B)
    (hlt : ∀ w ∈ (SFrame.code gT :: (F0 ++ .code g :: fs')), ∀ (l : LocalId) (a : Addr),
      w.cellOf l = some a → a < s.heap.size)
    (hRf : R.frames = .code G :: .clause s.conts.size :: .code g :: fs')
    (hRc : R.conts = s.conts.push rec) (hrf : rec.frames = .code gT :: F0)
    (hrs : rec.st = .fresh) (_hrm : rec.multi = false) (hro : rec.owner = s.cur)
    (hold : ∀ a, a < s.heap.size → R.heap[a]? = s.heap[a]? ∧
      R.kept.getD a false = s.kept.getD a false ∧ R.capture.getD a false = s.capture.getD a false)
    (hsz : s.heap.size ≤ R.heap.size)
    (hGc : ∀ (l : LocalId) (a : Addr), G.cells[l]? = some (some a) → s.heap.size ≤ a)
    (hRl : R.lins = s.lins) (hRv : schedView R = schedView s) (hRfl : R.flow = s.flow)
    (hRn : R.nextId = s.nextId) (hown : OwnInv R) (hks : R.kept.size ≤ R.heap.size)
    (hGl : G.lent = []) (hGU : FrameU env R G) (hGd : DropG env R G) (hOS : OthersStep s R)
    (hL : LateFire R S') :
    UnwTF0 env tys B ann S' ∧ StillD s S' ∧ OthersStep s S' := by
  have hnc : contFrames s = [] := hFU.nc
  have hRcur : R.cur = s.cur := cur_of_view hRv
  have hro' : rec.owner = R.cur := hro.trans hRcur.symm
  have hLn := hL.nextId
  have hmL := markFrom_late hL
  have hL0 := hL
  obtain ⟨id, h, pre, rest, hfr', hpre, -, hS'⟩ := hL
  have hsplit : ∃ P, pre = .code G :: .clause s.conts.size :: .code g :: P ∧
      fs' = P ++ .timeout id h :: rest := by
    rw [hRf] at hfr'
    rcases pre with _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, P⟩⟩⟩
    · simp at hfr'
    · simp at hfr'
    · simp at hfr'
    · simp only [List.cons_append, List.cons.injEq] at hfr'
      obtain ⟨rfl, rfl, rfl, e⟩ := hfr'
      exact ⟨P, rfl, e⟩
  obtain ⟨P, rfl, rfl⟩ := hsplit
  -- The parts of `S'`.
  have hSf : S'.frames = .unwind ([.code G] ++ .clause s.conts.size :: (.code g :: (P ++ [.timeout id h])))
      [] (.fail "timeout" h) false [] :: rest := by rw [hS']; simp
  have hSc : S'.conts = R.conts := by rw [hS']
  have hSh : S'.heap = R.heap := by rw [hS']
  have hSk : S'.kept = R.kept := by rw [hS']
  have hScp : S'.capture = R.capture := by rw [hS']
  have hSl : S'.lins = R.lins := by rw [hS']
  have hSt : taskFrames S' = taskFrames s := by
    rw [hS', ← taskFrames_of_view hRv (templFrames_push hRc hrs) (heldFrames_push hRc hro' hRcur)]
    rfl
  have hk' : S'.conts[s.conts.size]? = some rec := by rw [hSc, hRc]; simp
  have hSo : rec.owner = S'.cur := by rw [hS']; exact hro'
  have hVt : taskFrames (vOf S' [.code G] (.code g :: (P ++ [.timeout id h])) rest (.fail "timeout" h) false
      s.conts.size rec) = taskFrames S' := taskFrames_inlK hk' hrs
  let V0 := vOf S' [.code G] (.code g :: (P ++ [.timeout id h])) rest (.fail "timeout" h) true s.conts.size rec
  let fsL := F0 ++ .code g :: (P ++ .timeout id h :: rest)
  have hSu : S'.cur = s.cur := hSo.symm.trans hro
  have hV0u : V0.cur = s.cur := hSu
  have hkmR : KMineUp R S' := KMineUp.of_eq hSc (hSu.trans hRcur.symm)
  have hkmS : KMineUp s S' := (kmineA_push (R := S') (by rw [hSc, hRc]) (fun _ => hro) fun h => absurd hrs h).up hSu
  have hcS : s.conts.size ≤ S'.conts.size := by rw [hSc, hRc]; simp
  have hkmRV : KMineUp R V0 := KMineUp.trans hkmR kmineUp_inlK (Nat.le_of_eq (by rw [hSc]))
  have hkmSV : KMineUp s V0 := KMineUp.trans hkmS kmineUp_inlK hcS
  have hcRV : R.conts.size ≤ V0.conts.size := by
    show R.conts.size ≤ (inlK _ _ _ _).conts.size; rw [inlK_size, hSc]; exact Nat.le_refl _
  have hcSV : s.conts.size ≤ V0.conts.size := by
    show s.conts.size ≤ (inlK _ _ _ _).conts.size; rw [inlK_size]; exact hcS
  have hW : ([.code G] ++ rec.frames ++ (.code g :: (P ++ [.timeout id h]))) ++ rest =
      .code G :: .code gT :: fsL := by rw [hrf]; simp [fsL]
  have hV0c : ∀ j, j ≠ s.conts.size → V0.conts[j]? = s.conts[j]? := by
    intro j e
    simp only [V0, vOf]
    rw [inlK_ne e, hSc]
    by_cases hj : j < s.conts.size
    · exact push_old hRc hj
    · rw [hRc, Array.getElem?_push]
      simp only [e, ↓reduceIte]
  have hcV : ∀ w, w ∈ contFrames V0 → w ∈ rec.frames := by
    intro w hw
    simp only [V0, vOf] at hw
    have hw' : w ∈ contFrames S' := (contFrames_inlK hk').mpr (.inr hw)
    have hw'' : w ∈ contFrames R := by
      rw [← contFrames_of_conts hSc (by rw [hS'])]; exact hw'
    exact (mem_contFrames_push hnc hRc hro' hRcur).mp hw''
  have hinR : ∀ w ∈ (SFrame.code gT :: fsL), w ∈ R.frames ∨ w ∈ contFrames R := by
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact .inr ((mem_contFrames_push hnc hRc hro' hRcur).mpr (by rw [hrf]; exact List.mem_cons_self ..))
    rcases List.mem_append.mp hw with hw | hw
    · exact .inr ((mem_contFrames_push hnc hRc hro' hRcur).mpr (by rw [hrf]; exact List.mem_cons_of_mem _ hw))
    · exact .inl (by rw [hRf]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw))
  have hGne : ∀ w ∈ (SFrame.code gT :: fsL), ∀ (l l' : LocalId) (a : Addr),
      G.cells[l]? = some (some a) → w.cellOf l' = some a → False := fun w hw l l' a h1 h2 =>
    absurd (hlt w hw l' a h2) (Nat.not_lt.mpr (hGc l a h1))
  have hnS : ∀ w ∈ (SFrame.code gT :: fsL), NoScopeW w := by
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact noScopeW_code _
    · exact chain_noScope hns _ _ _ hC
        (fun w hw => hFU.noU w (List.mem_cons_of_mem _ hw)) w hw
  have hnsc : ∀ w ∈ rec.frames ++ (.code g :: (P ++ [.timeout id h])), NoScopeW w := by
    intro w hw
    rw [hrf] at hw
    rcases List.mem_append.mp hw with hw | hw
    · exact hnS w (by rcases List.mem_cons.mp hw with rfl | hw <;> simp [fsL, *])
    · exact hnS w (by
        simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | hw | rfl <;> simp [fsL, *])
  have hFV : FramesU env V0 (.code G :: .code gT :: fsL) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine own_cells hown hSh hSk hScp (fun a ha => .inl ?_) (linsUp_of_eq hSl)
        (Nat.le_of_eq (by simp [V0, vOf, inlK, hSc]))
      rcases ha with ⟨w, hw, l, hl⟩ | ⟨w, hw, l, hl⟩
      · rcases List.mem_cons.mp hw with rfl | hw
        · exact .inl ⟨.code G, by rw [hRf]; exact List.mem_cons_self .., l, hl⟩
        · rcases hinR w hw with h1 | h1
          · exact .inl ⟨w, h1, l, hl⟩
          · exact .inr ⟨w, List.mem_append_left _ h1, l, hl⟩
      · rcases List.mem_append.mp hw with hw | hw
        · exact .inr ⟨w, List.mem_append_left _ ((mem_contFrames_push hnc hRc hro' hRcur).mpr (hcV w hw)), l, hl⟩
        · have hw' : w ∈ taskFrames R := by
            rw [taskFrames_of_view hRv (templFrames_push hRc hrs) (heldFrames_push hRc hro' hRcur),
              ← hSt, ← hVt]; exact hw
          exact .inr ⟨w, List.mem_append_right _ hw', l, hl⟩
    · refine List.pairwise_cons.mpr ⟨fun w hw l₁ l₂ a h₁ h₂ => ?_, hFU.disj⟩
      exact hGne w hw l₁ l₂ a ((cellOf_code G l₁ a).mp (ownCell_cellOf h₁)) h₂
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | hw
      · exact .inl ⟨G, rfl, frameU_keep hGU (fun l a _ => keeps_of_eq (by
          show S'.heap[a]? = R.heap[a]?; rw [hSh])) (fun _ _ _ => linKeepAt_of_eq hSl)
          (fun t ht => by show ResT S' t; rw [hS']; exact ht) hkmRV hcRV⟩
      rcases hFU.each w hw with ⟨f, rfl, hf⟩ | hm
      · refine .inl ⟨f, rfl, frameU_keep hf (fun l a ha => keeps_of_eq ?_)
          (fun _ _ _ => linKeepAt_of_eq (hSl.trans hRl))
          (fun t ht => by
            have hR := ht.keep (s' := R) (by
              have hv := hRv; simp only [schedView, Prod.mk.injEq] at hv
              exact .of_eq hv.2.2.2.2.2.1 hv.2.1 (.of_eq hv.1))
            show ResT S' t; rw [hS']; exact hR) hkmSV hcSV⟩
        show S'.heap[a]? = s.heap[a]?
        rw [hSh]
        exact (hold a (hlt _ hw l a ((cellOf_code f l a).mpr ha))).1
      · refine .inr ?_
        rcases hm with hm | ⟨j, r', rfl, hj, hjk⟩ | hm | ⟨si, rfl, hsi⟩ |
          ⟨sid, sc, rfl, hsc, how⟩ | ⟨sid, ts, h0, sc, rfl, hsc, how⟩
        · exact .inl hm
        · have e : j ≠ s.conts.size := Nat.ne_of_lt (lt_of_getElem? hj)
          exact .inr (.inl ⟨j, r', rfl, by rw [hV0c j e]; exact hj, fun x hx hst =>
            (hjk x (by rw [← hV0c j e]; exact hx) hst).trans hV0u.symm⟩)
        · exact .inr (.inr (.inl hm))
        · exact .inr (.inr (.inr (.inl ⟨si, rfl, by
            show si < S'.sims.size
            rw [hS']; show si < R.sims.size
            rw [sims_of_view hRv]; exact hsi⟩)))
        · exact absurd rfl ((hnS _ hw).1 sid)
        · exact absurd rfl ((hnS _ hw).2 sid ts h0)
    · intro j r' hj ho
      by_cases e : j = s.conts.size
      · subst e
        simp only [V0, vOf, inlK_conts, ↓reduceIte, hk', Option.map_some, Option.some.injEq] at hj
        subst hj
        exact settled_dropped rfl rfl
      · rw [hV0c j e] at hj
        exact hFU.nf j r' hj (by rw [hV0u] at ho; exact ho)
    · intro w hw l a ha
      have hw' : w ∈ taskFrames s := by rw [← hSt, ← hVt]; exact hw
      obtain ⟨hla, hno⟩ := hFU.ot w hw' l a ha
      refine ⟨by show a < S'.heap.size; rw [hSh]; exact Nat.lt_of_lt_of_le hla hsz,
        fun w' hw2 l' hl' => ?_⟩
      rcases List.mem_append.mp hw2 with hw2 | hw2
      · rcases List.mem_cons.mp hw2 with rfl | hw2
        · exact absurd hla (Nat.not_lt.mpr (hGc l' a ((cellOf_code G l' a).mp hl')))
        · exact hno w' (List.mem_append_left _ hw2) l' hl'
      · have hm := hcV w' hw2
        rw [hrf] at hm
        refine hno w' (List.mem_append_left _ ?_) l' hl'
        rcases List.mem_cons.mp hm with rfl | hm
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (List.mem_append_left _ hm)
    · refine ⟨⟨fun g' e l hl => ?_, fun _ _ _ _ _ e => by cases e⟩, hFU.lentIn⟩
      cases e
      rw [hGl] at hl; cases hl
  have hU : UnwInvR env (.fail "timeout" h) rest V0 :=
    unwInvR_one (fs := [.code G] ++ rec.frames ++ (.code g :: (P ++ [.timeout id h]))) (ab := [])
      (pre := true) rfl abVs_nil (.inr rfl) (by rw [hW]; exact hFV)
  have hks' : V0.kept.size ≤ V0.heap.size := by
    show S'.kept.size ≤ S'.heap.size; rw [hSk, hSh]; exact hks
  have hStill : StillD s S' := by
    have hv := hRv
    simp only [schedView, Prod.mk.injEq] at hv
    refine Still.dels (ids := []) (xs := [id]) ⟨?_, by rw [hS']; exact hRfl⟩
    rw [hS']
    simp only [schedView, tmDels, tmKeep_nil, filter_all_true, Prod.mk.injEq]
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hv
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, by rw [h9, filter_bne_eq]⟩
  have hnotk : ∀ w ∈ (SFrame.code gT :: fsL), w ≠ .clause s.conts.size := by
    intro w hw e
    subst e
    rcases hFU.each _ hw with ⟨f, e, -⟩ | hm
    · cases e
    · rcases hm with ⟨_, _, _, e⟩ | ⟨j, r', e, hj, -⟩ | ⟨_, _, e⟩ | ⟨_, e, _⟩ |
        ⟨_, _, e, _⟩ | ⟨_, _, _, _, e, _⟩
      · cases e
      · cases e; exact Nat.lt_irrefl _ (lt_of_getElem? hj)
      · cases e
      · cases e
      · cases e
      · cases e
  have hpre' : ∀ x ∈ F0 ++ .code g :: P, isUnwind x = false := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hnu0 x hx
    · exact hpre x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))
  obtain ⟨g2, fs2, hrest, hhg, -, hcf, ⟨b', hwg⟩, hat⟩ :=
    chain_markT (pre := F0 ++ .code g :: P) (id := id) (h := h) (rest := rest) hC (by simp) hpre'
  have hV : UnwT env tys B V0 ∨ UnwTH env tys B ann V0 := by
    by_cases hno : ∀ e, failEff env = some e → findH rest e (failOp env e) h = none
    · exact .inl ⟨_, h, rest, hU, hks', htm, hno, by rw [hrest]; simp,
        by rw [hrest]; exact botFits_code hcf⟩
    have hU2 : UnwInvR env (.fail "timeout" g2.henv) (.code g2 :: fs2) V0 := hhg ▸ hrest ▸ hU
    have hown' := unwInvR_own hU2
    have hrIn : ∀ w ∈ (SFrame.code g2 :: fs2), w ∈ (SFrame.code gT :: fsL) := by
      intro w hw
      rw [← hrest] at hw
      exact List.mem_cons_of_mem _ (by simp [fsL, hw])
    have hh : ∀ w ∈ (SFrame.code g2 :: fs2), ∀ (l : LocalId) (a : Addr), w.cellOf l = some a →
        Keeps s V0 a ∧ V0.kept.getD a false = s.kept.getD a false := by
      intro w hw l a ha
      have hl := hlt w (hrIn w hw) l a ha
      exact ⟨keeps_of_eq (by show S'.heap[a]? = _; rw [hSh]; exact (hold a hl).1),
        by show S'.kept.getD a false = _; rw [hSk]; exact (hold a hl).2.1⟩
    have hkc : ∀ a : Addr, s.capture.getD a false = true →
        Keeps s V0 a ∧ V0.capture.getD a false = true := by
      intro a hca
      have hl : a < s.heap.size := lt_of_capture (s := virt s (.code gT :: fsL)) hFU.own hca
      exact ⟨keeps_of_eq (by show S'.heap[a]? = _; rw [hSh]; exact (hold a hl).1),
        by show S'.capture.getD a false = true; rw [hScp, (hold a hl).2.2]; exact hca⟩
    have hsub : ∀ w ∈ (SFrame.code g2 :: fs2), w ∈ V0.frames ∨ w ∈ contFrames V0 :=
      fun w hw => .inl (unwInvR_rest hU2 w hw)
    have hct : s.conts.size ≤ V0.conts.size := by
      show s.conts.size ≤ (inlK S' s.conts.size rec _).conts.size
      rw [inlK_size, hSc, hRc]; simp
    have hsc : ScopesKeep s V0 := hStill.scopesLe
    have hobV : OthersHoldB s V0 := by
      have e := othersHoldB_of_hold (s' := V0) hFU.own
        (fun b hb => (hStill.forkHeld b hb).congr rfl rfl (.of_eq rfl))
        fun y hy => by show S'.heap[y]? = _; rw [hSh]; exact (hold y hy).1
      exact e
    have hrt : RootOf V0 = RootOf s := by
      show RootOf S' = _; rw [hS']; exact rootOf_of_view (s' := R) hRv
    have hcs : ∀ j h, ClauseDone s j h → ClauseDone V0 j h := by
      rintro j h0 ⟨r', hr', h1, h2⟩
      exact ⟨r', by rw [hV0c j (Nat.ne_of_lt (lt_of_getElem? hr'))]; exact hr', h1, h2⟩
    have hnid : s.nextId ≤ V0.nextId := by
      show s.nextId ≤ S'.nextId; rw [hLn, hRn]; exact Nat.le_refl _
    exact .inr ⟨_, g2, fs2, b', hU2,
      .inl (waits_keep (hob := hobV) (hkm := hkmSV) g2 fs2 b' hwg hh hkc hks' hown' hsub
        (fun _ _ _ _ _ => linKeepAt_of_eq (hSl.trans hRl)) hct hsc), .inl hat,
      chain_keep (hob := hobV) (hkm := hkmSV) fs2 g2.body g2.henv hcf (fun w hw => hh w (List.mem_cons_of_mem _ hw)) hkc hks'
        hown' (fun w hw => hsub w (List.mem_cons_of_mem _ hw))
        (fun _ _ _ _ _ => linKeepAt_of_eq (hSl.trans hRl)) hct hnid hcs hsc
        (fun h => h.of_eq hrt), hks', htm, hty⟩
  have hnk : SFrame.clause s.conts.size ∉ rec.frames := by
    intro hm
    rw [hrf] at hm
    rcases List.mem_cons.mp hm with e | hm
    · cases e
    · exact hnotk _ (List.mem_cons_of_mem _ (List.mem_append_left _ hm)) rfl
  have hnw : SFrame.clause s.conts.size ∉ (SFrame.code g :: (P ++ [.timeout id h])) := by
    intro hm
    rcases List.mem_cons.mp hm with e | hm
    · cases e
    rcases List.mem_append.mp hm with hm | hm
    · exact hnotk _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _
        (List.mem_append_left _ hm)))) rfl
    · simp at hm
  refine ⟨⟨[.code G], .code g :: (P ++ [.timeout id h]), rest, .fail "timeout" h, false, s.conts.size, rec, hSf,
    (fun _ e => by cases e), hk',
    hrs, hSo, hnk, hnw, (fun _ => .inl fun w hw => hnsc w hw),
    .inr ⟨G, rfl, .inl (by rw [hS']; exact hGd)⟩, .ofTX hV⟩, hStill, ?_, ?_, ?_, ?_⟩
  · rw [hS']; exact hOS.1
  · rw [hS']
    intro w hw l a ha
    rcases List.mem_append.mp hw with hw | hw
    · rcases List.mem_cons.mp hw with rfl | hw
      · obtain ⟨w', hw', l', hl'⟩ := cellOf_unwind_mem ha
        refine hOS.2.1 w' (List.mem_append_left _ ?_) l' a hl'
        rw [hRf]
        simp only [List.cons_append, List.mem_cons, List.mem_append] at hw' ⊢
        rcases hw' with h1 | h1 | h1 | h1 | h1 | h1 <;> first | simp [h1] | simp at h1
      · exact hOS.2.1 w (List.mem_append_left _ (by rw [hRf]; simp [hw])) l a ha
    · exact hOS.2.1 w (List.mem_append_right _ hw) l a ha
  · rw [hS']; exact hOS.2.2.1
  · exact MarkFrom.trans hOS.2.2.2 hmL (Nat.le_of_eq hRn.symm) (Nat.le_of_eq hLn.symm)

/-- Each cell of `argCells` holds one of the arguments. -/
theorem argCells_vals (cb : Body) (args : List Val) (S : State) (l : LocalId) (a : Addr)
    (h : (argCells cb args S).1[l]? = some (some a)) :
    ∃ v ∈ args, (argCells cb args S).2.heap[a]? = some (some v) := by
  have key : ∀ (xs : List (LocalId × Val)) (p : Array (Option Addr) × State),
      (∀ x ∈ xs, x.2 ∈ args) →
      (∀ (l : LocalId) (a : Addr), p.1[l]? = some (some a) →
        ∃ v ∈ args, p.2.heap[a]? = some (some v)) →
      ∀ (l : LocalId) (a : Addr), (xs.foldl (fun p x => argStep x p) p).1[l]? = some (some a) →
        ∃ v ∈ args, (xs.foldl (fun p x => argStep x p) p).2.heap[a]? = some (some v) := by
    intro xs
    induction xs with
    | nil => intro p _ hp; exact hp
    | cons x xs ih =>
      intro p hx hp
      simp only [List.foldl_cons]
      refine ih _ (fun y hy => hx y (List.mem_cons_of_mem _ hy)) ?_
      intro l a hl
      unfold argStep at hl ⊢
      split
      · rename_i hlt
        simp only [hlt, ↓reduceIte] at hl
        simp only [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds] at hl
        simp only [allocState]
        split at hl
        · rename_i e
          cases hl
          exact ⟨x.2, hx x (List.mem_cons_self ..), by simp⟩
        · obtain ⟨v, hv, hva⟩ := hp l a hl
          have hlt' : a < p.2.heap.size := lt_of_getElem? hva
          exact ⟨v, hv, by rw [Array.getElem?_push]; simp [Nat.ne_of_lt hlt', hva]⟩
      · rename_i hlt
        simp only [hlt, ↓reduceIte] at hl
        exact hp l a hl
  refine key _ _ (fun x hx => (List.of_mem_zip hx).2) ?_ l a h
  intro l a hl
  simp [Array.getElem?_replicate] at hl

/-- The frame of a clause at its entry leaves an unwinding with no pad (its entry block
ends with `Return`), and its cells hold the arguments, the result cell (`moved`) and the
continuation: no linear value (U5f.6c). -/
theorem dropG_clause (env : Env) (S : State) (g : Frame) (fs : List SFrame) (b : BodyId)
    (cb : Body) (kl : LocalId) (henv : HEnv) (args : List Val) (k : Nat)
    (hb : env.prog.bodies[b]? = some cb)
    (hent : ∀ blk, cb.blocks[cb.entry]? = some blk → blk.stmts.size = 0 →
      blk.term.kind.unwindSucc = none)
    (hargs : ∀ v ∈ args, NoLinT flatDepth v) :
    DropG env (clauseState S g fs b cb kl henv args k) (cFrame b cb henv kl (argCells cb args S)) := by
  refine ⟨cb, hb, .inr fun blk hblk _ => ?_, rfl, fun a ha => ?_⟩
  · exact hent blk hblk (by rename_i h; simpa [cFrame] using h)
  obtain ⟨j, hj⟩ := mem_ownList ha
  have hR : (clauseState S g fs b cb kl henv args k).heap =
      (((argCells cb args S).2.heap.push (some .moved)).push (some (.kont k))) := rfl
  rw [hR]
  simp only [cFrame, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds] at hj
  split at hj
  · have e : a = (argCells cb args S).2.heap.size + 1 := by
      split at hj <;> simp_all
    subst e
    exact ⟨.kont k, by rw [Array.getElem?_push]; simp, by simp [NoLinT]⟩
  split at hj
  · have e : a = (argCells cb args S).2.heap.size := by
      split at hj <;> simp_all
    subst e
    exact ⟨.moved, by rw [Array.getElem?_push, Array.getElem?_push]; simp, by simp [NoLinT]⟩
  obtain ⟨v, hv, hva⟩ := argCells_vals cb args S j a hj
  have hlt : a < (argCells cb args S).2.heap.size := lt_of_getElem? hva
  refine ⟨v, ?_, hargs v hv⟩
  rw [Array.getElem?_push, Array.getElem?_push]
  simp [Nat.ne_of_lt hlt, Nat.ne_of_lt (Nat.lt_succ_of_lt hlt), hva]

/-! ## The cells of a state of `UnwTF` are the cells of its virtual state -/

/-- The cells of a list of frames. -/
def ClW (ws : List SFrame) (a : Addr) : Prop := ∃ w ∈ ws, ∃ l : LocalId, w.cellOf l = some a

theorem clW_app {as bs : List SFrame} {a : Addr} : ClW (as ++ bs) a ↔ ClW as a ∨ ClW bs a := by
  constructor
  · rintro ⟨w, hw, l, hl⟩
    rcases List.mem_append.mp hw with h | h
    · exact .inl ⟨w, h, l, hl⟩
    · exact .inr ⟨w, h, l, hl⟩
  · rintro (⟨w, hw, l, hl⟩ | ⟨w, hw, l, hl⟩)
    · exact ⟨w, List.mem_append_left _ hw, l, hl⟩
    · exact ⟨w, List.mem_append_right _ hw, l, hl⟩

theorem clW_cons {w : SFrame} {ws : List SFrame} {a : Addr} :
    ClW (w :: ws) a ↔ ClW [w] a ∨ ClW ws a := clW_app (as := [w])

theorem clW_clause {k : Nat} {a : Addr} : ClW [SFrame.clause k] a ↔ False := by
  simp [ClW, SFrame.cellOf]

theorem clW_unwind {A : List SFrame} {ab : List Val} {af : After} {p : Bool} {ks : List Nat}
    {a : Addr} (hac : AllCode A) : ClW [SFrame.unwind A ab af p ks] a ↔ ClW A a := by
  constructor
  · rintro ⟨w, hw, l, hl⟩
    rw [List.mem_singleton] at hw
    subst hw
    exact cellOf_unwind_mem hl
  · rintro ⟨w, hw, l, hl⟩
    rcases hac w hw with ⟨g, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ |
      ⟨_, _, _, rfl⟩
    · obtain ⟨l', h'⟩ := cellOf_unwind_of_mem (ab := ab) (af := af) (p := p) (k := ks) hw hl
      exact ⟨_, List.mem_singleton_self _, l', h'⟩
    all_goals simp [SFrame.cellOf] at hl

theorem clW_contFrames {s : State} {k : Nat} {r : ContRec} {fr : List SFrame}
    (hk : s.conts[k]? = some r) (hst : r.st = .fresh := by assumption)
    (ho : r.owner = s.cur := by assumption) {a : Addr} :
    ClW (contFrames s) a ↔ ClW r.frames a ∨ ClW (contFrames (inlK s k r fr)) a := by
  constructor
  · rintro ⟨w, hw, l, hl⟩
    rcases (contFrames_inlK hk).mp hw with h | h
    · exact .inl ⟨w, h, l, hl⟩
    · exact .inr ⟨w, h, l, hl⟩
  · rintro (⟨w, hw, l, hl⟩ | ⟨w, hw, l, hl⟩)
    · exact ⟨w, (contFrames_inlK (fr := fr) hk).mpr (.inl hw), l, hl⟩
    · exact ⟨w, (contFrames_inlK hk).mpr (.inr hw), l, hl⟩

theorem allCode_app {as bs : List SFrame} : AllCode (as ++ bs) ↔ AllCode as ∧ AllCode bs := by
  constructor
  · intro h
    exact ⟨fun w hw => h w (List.mem_append_left _ hw), fun w hw => h w (List.mem_append_right _ hw)⟩
  · rintro ⟨h1, h2⟩ w hw
    rcases List.mem_append.mp hw with h | h
    · exact h1 w h
    · exact h2 w h

theorem clW_flat_unwind {A rest : List SFrame} {ab : List Val} {af : After} {p : Bool}
    {ks : List Nat} {a : Addr} (hac : AllCode A) (hr : AllCode rest) :
    ClW (flatU (SFrame.unwind A ab af p ks :: rest)) a ↔ ClW A a ∨ ClW rest a := by
  have e : flatU (SFrame.unwind A ab af p ks :: rest) =
      A ++ [SFrame.unwind A ab af p ks] ++ rest := by
    simp only [flatU, List.flatMap_cons, flatW]
    rw [show List.flatMap flatW rest = flatU rest from rfl, flatU_of_noUnwind hr.noU]
  rw [e, clW_app, clW_app, clW_unwind hac]
  constructor
  · rintro ((h | h) | h)
    · exact .inl h
    · exact .inl h
    · exact .inr h
  · rintro (h | h)
    · exact .inl (.inl h)
    · exact .inr h

theorem clW_unwind_cons {A rest : List SFrame} {ab : List Val} {af : After} {p : Bool}
    {ks : List Nat} {a : Addr} (hac : AllCode A) :
    ClW (SFrame.unwind A ab af p ks :: rest) a ↔ ClW A a ∨ ClW rest a := by
  rw [clW_cons, clW_unwind hac]

theorem clW_clause_cons {k : Nat} {W : List SFrame} {a : Addr} :
    ClW (SFrame.clause k :: W) a ↔ ClW W a := by
  rw [clW_cons, clW_clause, false_or]

/-- The cells of the frames and continuations of a state of `UnwTF` are the cells of its
virtual state. The same holds with the frames of the unwindings. -/
theorem clW_vOf {s : State} {X W1 rest : List SFrame} {ab : List Val} {af : After} {p p' : Bool}
    {ks : List Nat} {k : Nat} {r : ContRec}
    (hfr : s.frames = .unwind (X ++ .clause k :: W1) ab af p ks :: rest)
    (hk : s.conts[k]? = some r) (hst : r.st = .fresh) (hac : AllCode (X ++ r.frames ++ W1))
    (hr : AllCode rest)
    (a : Addr) (hkow : r.owner = s.cur := by assumption) :
    (ClW (s.frames ++ contFrames s) a ↔
      ClW ((inlK s k r (.unwind (X ++ r.frames ++ W1) ab af p' ks :: rest)).frames ++
        contFrames (inlK s k r (.unwind (X ++ r.frames ++ W1) ab af p' ks :: rest))) a) ∧
    (ClW (flatU s.frames ++ contFrames s) a ↔
      ClW (flatU (inlK s k r (.unwind (X ++ r.frames ++ W1) ab af p' ks :: rest)).frames ++
        contFrames (inlK s k r (.unwind (X ++ r.frames ++ W1) ab af p' ks :: rest))) a) := by
  obtain ⟨⟨hX, hR⟩, hW⟩ := allCode_app.mp hac |>.imp_left allCode_app.mp
  have hcl : AllCode [SFrame.clause k] := fun w hw => by
    rw [List.mem_singleton] at hw; exact .inr (.inr (.inl ⟨k, hw⟩))
  have hS : AllCode (X ++ SFrame.clause k :: W1) :=
    allCode_app.mpr ⟨hX, (allCode_app (as := [_]) (bs := W1)).mpr ⟨hcl, hW⟩⟩
  have hc := clW_contFrames (a := a)
    (fr := .unwind (X ++ r.frames ++ W1) ab af p' ks :: rest) hk
  have hVf : (inlK s k r (.unwind (X ++ r.frames ++ W1) ab af p' ks :: rest)).frames =
      .unwind (X ++ r.frames ++ W1) ab af p' ks :: rest := rfl
  refine ⟨?_, ?_⟩
  · rw [clW_app, clW_app, hfr, hVf, clW_unwind_cons hS, clW_unwind_cons hac, hc]
    simp only [clW_app, clW_clause_cons, or_assoc, or_comm, or_left_comm]
  · rw [clW_app, clW_app, hfr, hVf, clW_flat_unwind hS hr, clW_flat_unwind hac hr, hc]
    simp only [clW_app, clW_clause_cons, or_assoc, or_comm, or_left_comm]

/-! ## The facts of a state of `UnwTF` that the scheduler uses -/

theorem isCell_clW {s : State} {a : Addr} :
    IsCell s a ↔ ClW (s.frames ++ contFrames s) a ∨ ClW (taskFrames s) a := by
  show ClW s.frames a ∨ ClW (contFrames s ++ taskFrames s) a ↔ _
  rw [clW_app, clW_app, or_assoc]

theorem others_of_clW {s t : State} (h : Others t) (ht : taskFrames s = taskFrames t)
    (hh : s.heap.size = t.heap.size)
    (hc : ∀ a, ClW (s.frames ++ contFrames s) a → ClW (t.frames ++ contFrames t) a) :
    Others s := by
  intro w hw l a ha
  obtain ⟨h1, h2⟩ := h w (ht ▸ hw) l a ha
  refine ⟨hh ▸ h1, fun w' hw' l' hl' => ?_⟩
  obtain ⟨w'', hw'', l'', hl''⟩ := hc a ⟨w', hw', l', hl'⟩
  exact h2 w'' hw'' l'' hl''

/-- The parts of `UnwTF` that the scheduler uses: the virtual state has `UnwInvR`, and the
frames of the unwinding and below it are code frames and marks. -/
theorem unwTF0_parts {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} (h : UnwTF0 env tys B ann s) :
    ∃ (X W1 rest : List SFrame) (hh : After) (pre : Bool) (k : Nat) (r : ContRec),
      s.frames = .unwind (X ++ .clause k :: W1) [] hh pre [] :: rest ∧
      s.conts[k]? = some r ∧ r.st = .fresh ∧ r.owner = s.cur ∧ AllCode (X ++ r.frames ++ W1) ∧
      AllCode rest ∧ (∀ w ∈ X ++ r.frames ++ W1 ++ rest, ∀ si o, w = .sim si o → si < s.sims.size) ∧
      (∃ after rest0, UnwInvR env after rest0 (vOf s X W1 rest hh true k r)) ∧
      s.kept.size ≤ s.heap.size := by
  obtain ⟨X, W1, rest, hh, pre, k, r, hfr, hnd, hk, hst, hkow, -, -, -, -, hv⟩ := h
  have hac := (vOf_framesU hnd hv).code
  have hns := (vOf_framesU hnd hv).simLt
  obtain ⟨h1, h2⟩ := allCode_app.mp hac
  have hks : s.kept.size ≤ s.heap.size := by
    rcases hv with ⟨_, _, _, _, hks, -⟩ | ⟨_, _, _, _, _, _, _, _, hks, -⟩ | ⟨⟨_, _, hks, -⟩, -⟩ <;>
      exact hks
  exact ⟨X, W1, rest, hh, pre, k, r, hfr, hk, hst, hkow, h1, h2, hns, unwV_inv hv, hks⟩

theorem unwTF0_own {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} (h : UnwTF0 env tys B ann s) :
    OwnInv s ∧ s.kept.size ≤ s.heap.size := by
  obtain ⟨X, W1, rest, hh, pre, k, r, hfr, hk, hst, hkow, hac, hr, -, ⟨_, _, hU⟩, hks⟩ := unwTF0_parts h
  refine ⟨own_cells (unwInvR_own hU) rfl rfl rfl (fun a ha => .inl ?_) (linsUp_of_eq rfl)
    (Nat.le_of_eq (by simp [vOf, inlK])), hks⟩
  rcases isCell_clW.mp ha with hc | hc
  · exact isCell_clW.mpr (.inl (((clW_vOf hfr hk hst hac hr a).1).mp hc))
  · exact isCell_clW.mpr (.inr (by first | (rw [vOf, taskFrames_inlK hk hst]; exact hc) | (rw [vP, taskFrames_inlK hk hst]; exact hc)))

theorem unwTF0_others {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} (h : UnwTF0 env tys B ann s) : Others s := by
  obtain ⟨X, W1, rest, hh, pre, k, r, hfr, hk, hst, hkow, hac, hr, -, ⟨_, _, hU⟩, -⟩ := unwTF0_parts h
  exact others_of_clW (unwInvR_others hU) (taskFrames_inlK hk hst).symm rfl fun a hc => ((clW_vOf hfr hk hst hac hr a).1).mp hc

/-- The frames of a stack of `UnwTF` above its unwinding: none. -/
theorem unwTF0_live {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} (h : UnwTF0 env tys B ann s) :
    AllCode (s.frames.takeWhile (fun f => !isUnwind f)) := by
  obtain ⟨X, W1, rest, hh, pre, k, r, hfr, -⟩ := h
  rw [hfr]
  intro w hw
  simp [List.takeWhile, isUnwind] at hw

/-- `UnwTF` does not depend on the parts of the state that the scheduler changes. -/
theorem unwTF0_congr {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s s' : State} (h : UnwTF0 env tys B ann s)
    (hh : s'.heap = s.heap) (hk : s'.kept = s.kept) (hcp : s'.capture = s.capture)
    (hf : s'.frames = s.frames) (hl : s'.lins = s.lins) (hct : ContsSame s s')
    (hn : s.nextId ≤ s'.nextId) (hsc : ScopesKeep s s') (hrt : RootOf s' = RootOf s)
    (hsz : s.sims.size ≤ s'.sims.size := by sims_le)
    (hfh : ∀ b, ForkHeld s b → ForkHeld s' b := by fork_held)
    (hpd : ∀ fs, NoPend s fs → NoPend s' fs := by pend_keep) :
    UnwTF0 env tys B ann s' := by
  obtain ⟨X, W1, rest, h0, pre, k, r, hfr, hnd, hkr, hst, hkow, hnk, hnw, hncW, hX, hv⟩ := h
  obtain ⟨r', hr', hrs⟩ := hct.2.1 k r hkr
  have hkow' : r.owner = s'.cur := hkow.trans hct.2.2.2.symm
  have e : r' = r := by
    obtain ⟨h1, h2, h3 | ⟨h3, -⟩⟩ := hrs
    · cases r; cases r'; simp_all
    · exact absurd hst h3
  rw [e] at hr'
  have hol : ∀ bd G, ownList s' bd G = ownList s bd G := fun bd G => by
    unfold ownList
    congr 1
    funext l
    simp only [ownPred, hh, hk]
  have hcs : ContsSame (vOf s X W1 rest h0 true k r) (vOf s' X W1 rest h0 true k r) := by
    refine ⟨by simp only [vOf, inlK_size]; exact hct.1, fun j r0 hj => ?_, by
      rw [vOf, vOf, taskFrames_inlK hr' hst, taskFrames_inlK hkr hst]; exact hct.2.2⟩
    simp only [vOf, inlK_conts] at hj ⊢
    by_cases ej : j = k
    · subst ej
      simp only [↓reduceIte, hkr, hr', Option.map_some] at hj ⊢
      exact ⟨r0, hj, contSame_refl _⟩
    · simp only [ej, ↓reduceIte] at hj ⊢
      exact hct.2.1 j r0 hj
  refine ⟨X, W1, rest, h0, pre, k, r, hf.trans hfr, hnd, hr', hst, hkow', hnk, hnw,
    fun e => (hncW e).imp id (hpd _), ?_, ?_⟩
  · rcases hX with hX | ⟨G, hG, ⟨bd, hb, hnp, hGo, hall⟩ | ⟨bd, blk, p, pblk, st, kl, a, hP⟩⟩
    · exact .inl hX
    · refine .inr ⟨G, hG, .inl ⟨bd, hb, hnp, hGo, fun a ha => ?_⟩⟩
      rw [hol] at ha
      rw [hh]
      exact hall a ha
    · refine .inr ⟨G, hG, .inr ⟨bd, blk, p, pblk, st, kl, a, ?_⟩⟩
      rw [hh]; exact hP
  · rcases hv with hv | hv | ⟨hv, haa⟩
    · exact .inl (unwT_congr hv hh hk hcp rfl hl hcs (.of hsc hsz))
    · exact .inr (.inl (unwTH_congr hv hh hk hcp rfl hl hcs hn hsc hrt hsz
        fun b hb => (hfh b (hb.congr rfl rfl (.of_eq rfl))).congr rfl rfl (.of_eq rfl)))
    · exact .inr (.inr ⟨unwF_congr hv hh hk hcp rfl hl hcs (.of hsc hsz), haa⟩)

/-- A stack of `UnwTF` is not at the end of an unwinding, and not at the last `Return`. -/
theorem unwTF0_not_end {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} (h : UnwTF0 env tys B ann s) :
    ¬ UnwEnd s ∧ ¬ LastReturn env s := by
  obtain ⟨X, W1, rest, h0, pre, k, r, hfr, -⟩ := h
  constructor
  · rintro ⟨after, p, hfr'⟩
    rw [hfr] at hfr'
    simp at hfr'
  · rintro ⟨f, bd, blk, hfr', -⟩
    rw [hfr] at hfr'
    simp at hfr'

end Weft.Safety
