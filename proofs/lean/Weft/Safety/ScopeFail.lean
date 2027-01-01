/-
`fail` in a live frame for a child that failed (Track M, stage X4).

At a `ScopeWait` whose scope has a failure that its owner did not see, and at a `join` of a
child that failed or that a cancel ended, the machine runs `fail` with the handlers of the
frame. The frame never runs again: with no handler the root handler aborts the task (`UnwF`),
and a clause of the program runs with a fresh continuation that holds the frame (`DropT`).
-/
import Weft.Safety.Perform
namespace Weft.Safety
open Weft.Sem Weft.IR

/-- `fail m` with the handlers of the top frame `f`, whose frame invariant holds: no UB, and
the task unwinds to its end, or a clause of `Fail` runs with a fresh continuation. -/
theorem fail_live {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} (hP : ProgFrag env tys B ann) (htm : TmOk env tys B)
    {s : State} {f : Frame} {ws : List SFrame} {bd : Body} {c i : Cells}
    (hfr : s.frames = .code f :: ws) (hB : B f.body)
    (hb : env.prog.bodies[f.body]? = some bd) (hr : NoRegion env f.body) (hfo : f.owned = [])
    (hc : Chain env tys B ann s f.body f.henv ws) (hd : List.Pairwise Disj s.frames)
    (hnf : NoFresh s) (hO : Others s) (hinv : FrameInv tys bd s f c i)
    (hre : erefFree tys bd i = true) (hty : env.tys = tys)
    (hac : ∀ w ∈ ws, isUnwind w = false) (t : Weft.Sem.Task) (ht : s.tasks[s.cur]? = some t)
    (m : String) :
    Safe (failWith env m f.henv) s fun _ s' =>
      ((FreshInv env tys B ann s' ∨ (UnwF env s' ∧ AllAbort env tys B)) ∧ Still s s') ∧
        OthersStep s s' := by
  have hse : ({ s with frames := .code f :: ws } : State) = s := by rw [← hfr]
  by_cases hno : ∀ e, failEff env = some e → findH s.frames e (failOp env e) f.henv = none
  · refine safe_mono _ _ _ _ (safe_failWith_none htm s m f.henv t ht hno) ?_
    rintro _ _ ⟨msg, rfl⟩
    have h := abort_here hP htm.1 hfr hB hb hr hfo hc hd hnf hO hinv (.failed msg) hac
    exact ⟨⟨.inr h.1.1, h.1.2⟩, h.2⟩
  obtain ⟨e, hfe, hfh⟩ : ∃ e, failEff env = some e ∧
      findH s.frames e (failOp env e) f.henv ≠ none :=
    Classical.byContradiction fun hc => hno fun e he =>
      Classical.byContradiction fun hn => hc ⟨e, he, hn⟩
  obtain ⟨⟨idx, cl, outer⟩, hfs⟩ := Option.ne_none_iff_exists'.mp hfh
  rw [hfr] at hfs hd
  obtain ⟨R, _, _, _, _, _, _, _, _, _, _, hrun, hF, hS, hOS, -⟩ :=
    failWith_clause hP m (gT := f) (fs := ws) ⟨hB, hfo, bd, c, i, hb, erefFreeL_of hre, hse.symm ▸ hinv⟩ hc hnf
      (hse.symm ▸ hinv.own) hd hinv.ksz hO (fun w hw => hfr ▸ hw) htm.tmH hty hfe hfs
  rw [hse] at hrun
  unfold Safe; rw [hrun]
  exact ⟨⟨.inl hF, hS⟩, hOS⟩

/-- `fail_live` after the mark of a scope as propagated: the frames keep their facts, and
the step gives `StillD`. -/
theorem fail_live_sc {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} (hP : ProgFrag env tys B ann) (htm : TmOk env tys B)
    {s : State} {f : Frame} {ws : List SFrame} {bd : Body} {c i : Cells}
    (hfr : s.frames = .code f :: ws) (hB : B f.body)
    (hb : env.prog.bodies[f.body]? = some bd) (hr : NoRegion env f.body) (hfo : f.owned = [])
    (hc : Chain env tys B ann s f.body f.henv ws) (hd : List.Pairwise Disj s.frames)
    (hnf : NoFresh s) (hO : Others s) (hinv : FrameInv tys bd s f c i)
    (hre : erefFree tys bd i = true) (hty : env.tys = tys)
    (hac : ∀ w ∈ ws, isUnwind w = false) (t : Weft.Sem.Task) (ht : s.tasks[s.cur]? = some t)
    (m : String) (sc' : Array ScopeRec) (hup : ScopesUp s.cur s.scopes sc') :
    Safe (failWith env m f.henv) { s with scopes := sc' } fun _ s' =>
      ((FreshInv env tys B ann s' ∨ (UnwF env s' ∧ AllAbort env tys B)) ∧ StillD s s') ∧
        OthersStep s s' := by
  let Y : State := { s with scopes := sc' }
  have hk : ScopesKeep s Y := ScopesUp.keep hup rfl (.of_eq rfl)
  have hown : OwnInv Y := own_eq hinv.own rfl rfl rfl rfl (linsUp_of_eq rfl)
  have hinvY : FrameInv tys bd Y f c i :=
    inv_keep hinv hinv.top (fun _ _ _ => ⟨keeps_of_eq rfl, rfl⟩) hinv.ksz rfl
      (fun _ _ _ _ _ => keeps_of_eq rfl) hown
      (fun _ hc => ⟨keeps_of_eq rfl, hc⟩) (fun _ _ _ => linKeepAt_of_eq rfl) (Nat.le_refl _) hk
      (hot := fun _ => othersHold_of_heap (fun _ hb => hb.congr rfl rfl (ScopesUp.grow (s' := Y) hup))
        (fun _ _ => rfl))
  have hcY : Chain env tys B ann Y f.body f.henv ws :=
    chain_keep (hob := othersHoldB_of_eq (fun _ hb => hb.congr rfl rfl (ScopesUp.grow (s' := Y) hup)) rfl)
      ws f.body f.henv hc (fun _ _ _ _ _ => ⟨keeps_of_eq rfl, rfl⟩)
      (fun _ hx => ⟨keeps_of_eq rfl, hx⟩) hinv.ksz hown
      (fun w hw => .inl (by show w ∈ s.frames; rw [hfr]; exact List.mem_cons_of_mem _ hw))
      (fun _ _ _ _ _ => linKeepAt_of_eq rfl) (Nat.le_refl _) (Nat.le_refl _)
      (fun _ _ h => h.keep (contsSame_of_eq rfl)) hk
  refine safe_mono _ _ _ _ (fail_live hP htm (s := Y) hfr hB hb hr hfo hcY hd hnf hO hinvY hre hty hac
    t ht m) ?_
  rintro _ s' ⟨⟨h1, h2⟩, h3, h4, h5, h6⟩
  refine ⟨⟨h1, .of_sc h2 hup⟩, h3, h4, ⟨h5.1, h5.2.1, h5.2.2.1, h5.2.2.2.1, hk.trans h5.2.2.2.2.1,
    h5.2.2.2.2.2⟩, h6⟩

/-- `BgKeep` of two steps. -/
theorem BgKeep.trans {s1 s2 s3 : State} (h1 : BgKeep s1 s2) (h2 : BgKeep s2 s3) : BgKeep s1 s3 :=
  ⟨fun a ha => ⟨keeps_trans (h1.1 a ha).1 (h2.1 a (h1.1 a ha).2).1, (h2.1 a (h1.1 a ha).2).2⟩,
    Nat.le_trans h1.2.1 h2.2.1, Nat.le_trans h1.2.2.1 h2.2.2.1,
    fun j h hc => h2.2.2.2.1 j h (h1.2.2.2.1 j h hc), h1.2.2.2.2.1.trans h2.2.2.2.2.1,
    Nat.le_trans h1.2.2.2.2.2.1 h2.2.2.2.2.2.1, h1.2.2.2.2.2.2.1.trans h2.2.2.2.2.2.2.1,
    h1.kmA.trans h2.kmA h1.2.1 h1.2.2.2.2.1.2.1⟩

/-- `fail_live_sc` at a `join`: the frame moved the handle out of local `x` (its cell is
`a`) and it waits for a result that does not come. The facts are relative to the state `s`
before the move. -/
theorem fail_live_moved {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} (hP : ProgFrag env tys B ann) (htm : TmOk env tys B)
    {s : State} {f : Frame} {ws : List SFrame} {bd : Body} {c i : Cells}
    (hfr : s.frames = .code f :: ws) (hB : B f.body)
    (hb : env.prog.bodies[f.body]? = some bd) (hr : NoRegion env f.body) (hfo : f.owned = [])
    (hc : Chain env tys B ann s f.body f.henv ws) (hd : List.Pairwise Disj s.frames)
    (hvw : ViewsOk tys bd s f ws) (hnf : NoFresh s) (hO : Others s)
    (hinv : FrameInv tys bd s f c i) (hre : erefFree tys bd i = true) (hty : env.tys = tys)
    (hac : ∀ w ∈ ws, isUnwind w = false) (t : Weft.Sem.Task) (ht : s.tasks[s.cur]? = some t)
    (x : LocalId) (hx : i.has x = true) (a : Addr) (ha : f.cells[x]? = some (some a))
    (hfx : freeOf (targets tys bd) i x = true)
    (hkk : (∀ e, ¬ LocalFits tys bd x e) ∨ keptL bd x = false) (hux : upvarL bd x = false)
    (p : Option Ret)
    (m : String) (sc' : Array ScopeRec) (hup : ScopesUp s.cur s.scopes sc') :
    Safe (failWith env m f.henv)
      { withTop (storeCell s a .moved) { f with pending := p } with scopes := sc' } fun _ s' =>
      ((FreshInv env tys B ann s' ∨ (UnwF env s' ∧ AllAbort env tys B)) ∧ StillD s s') ∧
        OthersStep s s' := by
  let O : Addr → Prop := fun b => ∃ a : Addr, IsCellS s a ∧ b ∈ bufsAt s.heap a
  let f1 : Frame := { f with pending := p }
  let S1 : State := withTop (storeCell s a .moved) f1
  obtain ⟨hinvK, hftK⟩ := kill_inv (O := O) hinv x hx a ha hfx hkk hux
  have hfr1 : S1.frames = .code f1 :: ws := by
    show (withTop (storeCell s a .moved) f1).frames = _
    simp only [withTop, storeCell, hfr]
  have hS1 : S1 = { storeCell s a .moved with frames := .code f1 :: ws } := by
    show withTop (storeCell s a .moved) f1 = _
    simp only [withTop, storeCell, hfr]
  have hft : Foot f O s S1 := foot_withTop f f1 s _ hftK
  have hinv1 : FrameInv tys bd S1 f1 c (i.run [.kill x]) := by
    rw [hS1]
    exact inv_move hinvK ⟨ws, rfl⟩ rfl rfl rfl rfl rfl rfl (by show ws = s.frames.tail; rw [hfr]; rfl)
  have hcm : Calm s S1 := hft.2.2.2.1
  have hnew : NewCells f f1 s := fun l b hl => .inl ⟨l, hl, id⟩
  have hob1 : OthersHoldB s S1 := othersHoldB_of_view hinv.own
    (othersKept_of_foot hfr hO (notBuf_of_own hinv.own) hft (fun _ _ _ => ⟨rfl, rfl⟩) rfl hinv.own
      (notTaskBuf_of_own hinv.own hO) (fun _ _ _ => rfl)) hcm.1
  obtain ⟨hc1, hd1, -⟩ := frame_keepP (hob := hob1) hfr hfr1 hinv.own hinv1.own hinv1.ksz hc hd hvw hnew
    ⟨rfl, rfl⟩ hft.p
  have hOS : OthersStep s S1 := ⟨othersKept_of_foot hfr hO (notBuf_of_own hinv.own) hft
      (fun _ _ _ => ⟨rfl, rfl⟩) rfl hinv.own (notTaskBuf_of_own hinv.own hO) (fun _ _ _ => rfl), cellsFrom_top hfr hfr1 hnew hcm.conts.frames,
    bgKeep_of_footP hinv.own hfr (fun b ⟨a, ha, hm⟩ => hinv.own.capB a b ha.isCell hm) hft.p,
    markFrom_top hfr hfr1 hcm.conts.frames hcm.p.expired⟩
  have hO1 : Others S1 := Others.step' hO hOS.1 hOS.2.1 hcm.conts.2.2.1
  have hst : Still s S1 := ⟨hcm.1, hcm.2.1⟩
  have hsv := hcm.1
  simp only [schedView, Prod.mk.injEq] at hsv
  refine safe_mono _ _ _ _ (fail_live_sc hP htm (s := S1) hfr1 hB hb hr hfo hc1 hd1 (hnf.keep hcm.conts)
    hO1 hinv1 (erefFree_mono hre fun _ h => has_kill_of h) hty hac t (by rw [hsv.1, hsv.2.1]; exact ht) m sc' (by rw [hsv.2.2.2.2.2.1, hsv.2.1]; exact hup)) ?_
  rintro _ s' ⟨⟨h1, h2⟩, h3, h4, h5, h6⟩
  -- The cells of the other tasks are not cells of the frame.
  have hne : ∀ w ∈ taskFrames s, ∀ (l : LocalId) (b : Addr), w.cellOf l = some b →
      S1.heap[b]? = s.heap[b]? := by
    intro w hw l b hl
    have hab : b ≠ a := fun e => (hO w hw l b hl).2 (.code f)
      (List.mem_append_left _ (by rw [hfr]; exact List.mem_cons_self)) x
      (by rw [e]; exact (cellOf_code f x a).mpr ha)
    rw [hS1]; simp [storeCell, Ne.symm hab]
  refine ⟨⟨h1, StillD.of_still hst h2⟩, fun w hw hw' l b hl => ?_, fun w hw l b hl => ?_, hOS.2.2.1.trans h5,
    hOS.2.2.2.trans h6 hcm.2.2.2 h5.2.2.1⟩
  · have e := hne w hw l b hl
    obtain ⟨k1, k2, k3, k4⟩ := h3 w (by rw [hcm.conts.2.2.1]; exact hw) hw' l b hl
    refine ⟨by unfold Keeps at k1 ⊢; rw [← e]; exact k1, by rw [k2, hS1]; rfl, ?_, fun y hy => ?_⟩
    · intro v hv n e1 hn he1
      exact k3 v (by rw [e]; exact hv) n e1 hn (by rw [hS1]; exact he1)
    · -- A buffer of the cell is no cell: the store at `a` keeps it.
      have hab : b ≠ a := fun e => (hO w hw l b hl).2 (.code f)
        (List.mem_append_left _ (by rw [hfr]; exact List.mem_cons_self)) x
        (by rw [e]; exact (cellOf_code f x a).mpr ha)
      have hbc : IsCell s b := .inr ⟨w, List.mem_append_right _ hw, l, hl⟩
      have hca : IsCell s a := isCell_top ⟨_, hfr⟩ ha
      have hyS : y ∈ bufsAt S1.heap b := by
        rw [hS1]; show y ∈ bufsAt (storeCell s a .moved).heap b
        rw [bufsAt_store_other hinv.own hbc hca hab]; exact hy
      have hya : y ≠ a := fun e => (hinv.own.out b y hbc hy).1 (e ▸ hca)
      have ey : S1.heap[y]? = s.heap[y]? := by
        rw [hS1]; show (storeCell s a .moved).heap[y]? = _
        rw [storeCell_heap]; simp [Ne.symm hya]
      have k := k4 y hyS
      unfold Keeps at k ⊢; rw [← ey]; exact k
  · rcases h4 w hw l b hl with ⟨w0, hw0, l0, hl0⟩ | h
    · rcases hOS.2.1 w0 hw0 l0 b hl0 with h | h
      · exact .inl h
      · exact .inr h
    · exact .inr (Nat.le_trans hft.1 h)

end Weft.Safety
