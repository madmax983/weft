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

/-- The scope `sid` of a `fork` (stage FK): a scope of the running task with the handlers
`h`, whose failure the task did not see, and with no chain (`fan`). -/
def ForkCur (s : State) (sid : Nat) (h : HEnv) : Prop :=
  ∃ sc : Weft.Sem.ScopeRec, s.scopes[sid]? = some sc ∧ sc.owner = s.cur ∧ sc.henv = h ∧
    sc.propagated = false ∧ sc.fan = none

/-- The steps keep the scopes of the running task with their handlers, their `propagated`
flag and their `fan` (stage FK). -/
def ScopesKeepP (s s' : State) : Prop :=
  ∀ (x : Nat) (sc : Weft.Sem.ScopeRec), s.scopes[x]? = some sc → sc.owner = s.cur →
    ∃ sc' : Weft.Sem.ScopeRec, s'.scopes[x]? = some sc' ∧ sc'.owner = sc.owner ∧
      sc'.henv = sc.henv ∧ sc'.propagated = sc.propagated ∧ sc'.fan = sc.fan ∧
      sc'.children = sc.children

/-- The tasks `ts` of a `fork` are children of its scope `sid` (stage FK): a wait for the
scope waits for them. -/
def ForkKids (s : State) (sid : Nat) (ts : List Nat) : Prop :=
  ∃ sc : Weft.Sem.ScopeRec, s.scopes[sid]? = some sc ∧ ∀ t ∈ ts, t ∈ sc.children

theorem ForkCur.keep {s s' : State} {sid : Nat} {h : HEnv} (hc : ForkCur s sid h)
    (hk : ScopesKeepP s s') (hcur : s'.cur = s.cur) : ForkCur s' sid h := by
  obtain ⟨sc, h1, h2, h3, h4, h5⟩ := hc
  obtain ⟨sc', e1, e2, e3, e4, e5, -⟩ := hk sid sc h1 h2
  exact ⟨sc', e1, by rw [e2, h2, hcur], by rw [e3, h3], by rw [e4, h4], by rw [e5, h5]⟩

theorem ForkKids.keep {s s' : State} {sid : Nat} {ts : List Nat} {h : HEnv} (hf : ForkKids s sid ts)
    (hc : ForkCur s sid h) (hk : ScopesKeepP s s') : ForkKids s' sid ts := by
  obtain ⟨sc, h1, h2, -⟩ := hc
  obtain ⟨sc0, e0, hts⟩ := hf
  rw [h1] at e0; cases e0
  obtain ⟨sc', e1, -, -, -, -, e6⟩ := hk sid sc h1 h2
  exact ⟨sc', e1, fun t ht => by rw [e6]; exact hts t ht⟩

theorem ForkCur.scopeCur {s : State} {sid : Nat} {h : HEnv} (hc : ForkCur s sid h) :
    ScopeCur s sid h :=
  let ⟨sc, h1, h2, h3, _⟩ := hc; ⟨sc, h1, h2, h3⟩

/-- The stack invariant of a task whose top frame is the `fork` mark of scope `sid` with the
tasks `ts` (stage FK): the frame `g` below the mark waits at the `Fork` (`ForkWaits`), the
scope is a scope of the task with the handlers of `g`, the frames below `g` wait
(`Chain`), and no two frames have a cell in common. -/
def ForkTop (env : Env) (tys : Tys) (B : BodyId → Prop) (ann : BodyId → CellAnn × CellAnn)
    (s : State) : Prop :=
  ∃ (sid : Nat) (ts : List Nat) (g : Frame) (fs : List SFrame),
    s.frames = .fork sid ts g.henv :: .code g :: fs ∧ ForkWaits env tys B ann s g fs sid ts ∧
    ForkCur s sid g.henv ∧ Chain env tys B ann s g.body g.henv fs ∧
    List.Pairwise Disj s.frames ∧ (∀ p ∈ g.henv, p.2 < s.nextId) ∧ ForkKids s sid ts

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
    (hsz : S.sims.size ≤ S'.sims.size) (hsp : ScopesKeepP S S')
    (hob : OthersHoldB S S' := by others_heapB) (hkm : KMineUp S S' := by kmine) :
    ForkTop env tys B ann S' := by
  obtain ⟨sid, ts, g, ws, hfr, hW, hsc, hC, hd, hid, hkd⟩ := h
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
    forkWaits_keepP (hob := hob) g ws sid ts hW (fun w hw l a ha => ⟨(hK w (hgs w hw) l a ha).1,
      (hK w (hgs w hw) l a ha).2.1⟩) hkc hks' hown'
      (fun w hw => .inl (by rw [hfr']; exact hgs w hw))
      (fun w hw l a ha => (hK w (hgs w hw) l a ha).2.2) hct hsco,
    hsc.keep hsp hsco.2.1,
    chain_keep (hob := hob) ws g.body g.henv hC (fun w hw l a ha => ⟨(hK w (hws w hw) l a ha).1,
      (hK w (hws w hw) l a ha).2.1⟩) hkc hks' hown'
      (fun w hw => .inl (by rw [hfr']; exact hws w hw))
      (fun w hw l a ha => (hK w (hws w hw) l a ha).2.2) hct hnid hcd hsco
      (rootFits_re hC hro') hsz,
    by rw [hfr']; exact hd, fun p hp => Nat.lt_of_lt_of_le (hid p hp) hnid, hkd.keep hsc hsp⟩

/-- A task that waits at its `fork` mark has the ownership invariant, and the `kept` table
has no more entries than the heap: the mark has no cell. -/
theorem forkTop_own {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} (h : ForkTop env tys B ann s) :
    OwnInv s ∧ s.kept.size ≤ s.heap.size := by
  obtain ⟨sid, ts, g, fs, hfr, hW, -, -, -, -⟩ := h
  obtain ⟨-, -, -, -, -, bd, blk, c0, i0, sites, branches, l, n, u, ks, -, -, -, -, -, -, -,
    -, -, -, -, hinv⟩ := hW
  refine ⟨own_sub hinv.own rfl rfl rfl (fun a ⟨w, hw, y, hy⟩ => ?_) (linsUp_of_eq rfl)
      (contsSame_of_eq rfl rfl), hinv.ksz⟩
  rw [hfr] at hw
  rcases List.mem_cons.mp hw with rfl | hw
  · simp [SFrame.cellOf] at hy
  · exact ⟨w, hw, y, hy⟩

/-- The frames of a task that waits at its `fork` mark are code frames and marks. -/
theorem forkTop_allCode {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} (h : ForkTop env tys B ann s) :
    AllCode s.frames := by
  obtain ⟨sid, ts, g, fs, hfr, hW, -, hC, -, -⟩ := h
  rw [hfr]
  intro w hw
  rcases List.mem_cons.mp hw with rfl | hw
  · exact .inr (.inr (.inr (.inr (.inr (.inr ⟨_, _, _, rfl⟩)))))
  rcases List.mem_cons.mp hw with rfl | hw
  · exact .inl ⟨g, rfl⟩
  · exact chain_code_nl hC (fun hl => hW.not_leaf hl) w hw

end Weft.Safety
