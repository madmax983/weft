/-
Track M, stage FK: the invariant of a task whose top frame is a `fork` mark.

A task that runs a `Fork` terminator pushes a `fork` mark on top of its frame `g`, which
waits for the tuple of the results of the branch tasks. `ForkWaits` is the invariant of
`g` (as `Waits` for a frame at a call), and `ForkTop` is the invariant of the whole stack
(as `StackInv0`, with the mark in place of the top frame).
-/
import Weft.Safety.Stack

namespace Weft.Safety

open Weft.Sem Weft.IR

/-- The tasks `ts` of a `fork` of scope `sid`: task number `k` has the scope `sid` and the
result shape `ks[k]` (stage FK). -/
def ForkTasks (s : State) (sid : Nat) (ts : List Nat) (ks : List VTy) : Prop :=
  ts.length = ks.length ∧ ∀ (k t : Nat), ts[k]? = some t →
    ∃ x : Weft.Sem.Task, s.tasks[t]? = some x ∧ x.scope = some sid ∧ x.shape = ks[k]?

theorem ForkTasks.keep {s s' : State} {sid : Nat} {ts : List Nat} {ks : List VTy}
    (h : ForkTasks s sid ts ks) (ht : TasksOld s s') : ForkTasks s' sid ts ks := by
  refine ⟨h.1, fun k t hk => ?_⟩
  obtain ⟨x, hx, hs, hsh⟩ := h.2 k t hk
  obtain ⟨x', hx', hs', hsh'⟩ := ht t x hx
  exact ⟨x', hx', hs'.trans hs, hsh'.trans hsh⟩

/-- Frame `g` (with the frames `fs` below it) waits at a `Fork` of the fragment for the
results of the tasks `ts` of scope `sid` (stage FK): as `Waits`, with the `Fork` terminator
in place of a call, and a destination local of a tuple shape `ks` with the result shapes of
the tasks. -/
structure ForkWaits (env : Env) (tys : Tys) (B : BodyId → Prop) (ann : BodyId → CellAnn × CellAnn)
    (s : State) (g : Frame) (fs : List SFrame) (sid : Nat) (ts : List Nat) : Prop where
  views : ∀ bd, env.prog.bodies[g.body]? = some bd → ViewsOk tys bd s g fs
  inB : B g.body
  owned : g.owned = []
  kont : TopKont env s (waitTop g) fs
  pos : ∃ (bd : Body) (blk : Block) (c0 i0 : Cells) (sites : Array SpawnId)
      (branches : Array Operand) (l : LocalId) (n : BlockId) (u : Option BlockId) (ks : List VTy),
    env.prog.bodies[g.body]? = some bd ∧ bd.blocks[g.block]? = some blk ∧
    (ann g.body).1[g.block]? = some (some c0) ∧ (ann g.body).2[g.block]? = some (some i0) ∧
    blk.cleanup = false ∧ g.stmt = blk.stmts.size ∧
    blk.term.kind = .Fork sites branches ⟨l, #[]⟩ n u ∧
    g.pending = some ⟨⟨l, #[]⟩, some n⟩ ∧ g.chain = false ∧
    kindOf tys bd l = some (.tuple ks) ∧ ForkTasks s sid ts ks ∧
    FrameInv tys bd { s with frames := .code g :: fs } g
      (c0.run (stmtsOps bd blk blk.stmts.size))
      ((i0.run (stmtsInit blk blk.stmts.size)).run (branches.toList.flatMap Operand.initOps))

/-- A frame that waits at a `Fork` keeps its invariant in a new state where its cells and
the cells of the frames below it have the same contents (as `waits_keepP`). -/
theorem forkWaits_keepP {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s s' : State} (g : Frame) (ws : List SFrame)
    (sid : Nat) (ts : List Nat) (h : ForkWaits env tys B ann s g ws sid ts)
    (hh : ∀ w ∈ (SFrame.code g :: ws), ∀ (l : LocalId) (a : Addr), w.cellOf l = some a →
      Keeps s s' a ∧ s'.kept.getD a false = s.kept.getD a false)
    (hkc : ∀ a : Addr, s.capture.getD a false = true →
      Keeps s s' a ∧ s'.capture.getD a false = true)
    (hks : s'.kept.size ≤ s'.heap.size) (hown : OwnInv s')
    (hsub : ∀ w ∈ (SFrame.code g :: ws), w ∈ s'.frames ∨ w ∈ parkFrames s')
    (hlk : ∀ w ∈ (SFrame.code g :: ws), ∀ (l : LocalId) (a : Addr), w.cellOf l = some a →
      LinKeepAt s s' a)
    (hct : s.conts.size ≤ s'.conts.size := by conts_le)
    (hsc : ScopesKeep s s' := by scopes_le) :
    ForkWaits env tys B ann s' g ws sid ts := by
  obtain ⟨hvw, hB, hwo, htk, bd, blk, c0, i0, sites, branches, l, n, u, ks, h1, h2, h3, h4, h0,
    h5, h6, h7, h8, h9, hft, hinv⟩ := h
  refine ⟨fun bd' hb' => views_keep (hvw bd' hb') rfl (fun l a h => .inl ⟨l, h⟩)
      (fun w hw y a hy => (hh w (List.mem_cons_of_mem _ hw) y a hy).1) hkc,
    hB, hwo, topKont_keep htk fun l' a ha =>
      (hh (.code g) (List.mem_cons_self ..) l' a ((cellOf_code g l' a).mpr ha)).1,
    bd, blk, c0, i0, sites, branches, l, n, u, ks, h1, h2, h3, h4, h0, h5, h6, h7, h8, h9,
    hft.keep hsc.2.2.2, ?_⟩
  refine inv_keep (s' := { s' with frames := .code g :: ws }) hinv ⟨ws, rfl⟩ ?_ hks rfl ?_
    (own_subC hown rfl rfl rfl fun a ⟨w, hw, l, hl⟩ =>
      (hsub w hw).elim (fun h => .inl ⟨w, h, l, hl⟩) (fun h => .inr ⟨w, h, l, hl⟩))
    (fun a hc => hkc a hc)
    (fun l' a ha => hlk (.code g) (List.mem_cons_self ..) l' a ((cellOf_code g l' a).mpr ha)) hct hsc
  · intro l' a ha
    exact hh (.code g) (List.mem_cons_self ..) l' a ((cellOf_code g l' a).mpr ha)
  · intro w hw l' b hb
    exact (hh w (List.mem_cons_of_mem _ hw) l' b hb).1

/-- The stack invariant of a task whose top frame is the `fork` mark of scope `sid` with the
tasks `ts` (stage FK): the frame `g` below the mark waits at the `Fork` (`ForkWaits`), the
scope is a scope of the task with the handlers of `g`, the frames below `g` wait
(`Chain`), and no two frames have a cell in common. -/
def ForkTop (env : Env) (tys : Tys) (B : BodyId → Prop) (ann : BodyId → CellAnn × CellAnn)
    (s : State) : Prop :=
  ∃ (sid : Nat) (ts : List Nat) (g : Frame) (fs : List SFrame),
    s.frames = .fork sid ts g.henv :: .code g :: fs ∧ ForkWaits env tys B ann s g fs sid ts ∧
    ScopeCur s sid g.henv ∧ Chain env tys B ann s g.body g.henv fs ∧
    List.Pairwise Disj s.frames ∧ (∀ p ∈ g.henv, p.2 < s.nextId)

/-- `ForkTop` holds in a new state with the same frames, where the cells of the frames
keep their values (as `stackInv0_keep`). -/
theorem forkTop_keep {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {S S' : State}
    (h : ForkTop env tys B ann S) (hfr' : S'.frames = S.frames)
    (hK : ∀ w ∈ S.frames, ∀ (l : LocalId) (a : Addr), w.cellOf l = some a →
      Keeps S S' a ∧ S'.kept.getD a false = S.kept.getD a false ∧ LinKeepAt S S' a)
    (hkc : ∀ a : Addr, S.capture.getD a false = true →
      Keeps S S' a ∧ S'.capture.getD a false = true)
    (hown' : OwnInv S') (hks' : S'.kept.size ≤ S'.heap.size)
    (hct : S.conts.size ≤ S'.conts.size) (hnid : S.nextId ≤ S'.nextId)
    (hcd : ∀ j h, ClauseDone S j h → ClauseDone S' j h) (hsco : ScopesKeep S S')
    (hro : RootOf S' = RootOf S ∨ RootOf S' = lastBody S.frames)
    (hsz : S.sims.size ≤ S'.sims.size) :
    ForkTop env tys B ann S' := by
  obtain ⟨sid, ts, g, ws, hfr, hW, hsc, hC, hd, hid⟩ := h
  have hgs : ∀ w ∈ (SFrame.code g :: ws), w ∈ S.frames := fun w hw => by
    rw [hfr]; exact List.mem_cons_of_mem _ hw
  have hws : ∀ w ∈ ws, w ∈ S.frames := fun w hw => hgs w (List.mem_cons_of_mem _ hw)
  have hro' : RootOf S' = RootOf S ∨ RootOf S' = lastBody (.code g :: ws) := by
    rcases hro with e | e
    · exact .inl e
    · refine .inr ?_
      rw [e, hfr]
      exact lastBody_suffix [.fork sid ts g.henv] g ws
  refine ⟨sid, ts, g, ws, hfr'.trans hfr,
    forkWaits_keepP g ws sid ts hW (fun w hw l a ha => ⟨(hK w (hgs w hw) l a ha).1,
      (hK w (hgs w hw) l a ha).2.1⟩) hkc hks' hown'
      (fun w hw => .inl (by rw [hfr']; exact hgs w hw))
      (fun w hw l a ha => (hK w (hgs w hw) l a ha).2.2) hct hsco,
    hsc.keep hsco,
    chain_keep ws g.body g.henv hC (fun w hw l a ha => ⟨(hK w (hws w hw) l a ha).1,
      (hK w (hws w hw) l a ha).2.1⟩) hkc hks' hown'
      (fun w hw => .inl (by rw [hfr']; exact hws w hw))
      (fun w hw l a ha => (hK w (hws w hw) l a ha).2.2) hct hnid hcd hsco
      (rootFits_re hC hro') hsz,
    by rw [hfr']; exact hd, fun p hp => Nat.lt_of_lt_of_le (hid p hp) hnid⟩

end Weft.Safety
