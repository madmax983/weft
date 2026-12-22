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
    (hnf : NoFresh s) (hO : Others s) (hinv : FrameInv tys bd s f c i) (hty : env.tys = tys)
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
  obtain ⟨R, _, _, _, _, _, _, _, _, _, hrun, hF, hS, hOS, -⟩ :=
    failWith_clause hP m (gT := f) (fs := ws) ⟨hB, hfo, bd, c, i, hb, hse.symm ▸ hinv⟩ hc hnf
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
    (hnf : NoFresh s) (hO : Others s) (hinv : FrameInv tys bd s f c i) (hty : env.tys = tys)
    (hac : ∀ w ∈ ws, isUnwind w = false) (t : Weft.Sem.Task) (ht : s.tasks[s.cur]? = some t)
    (m : String) (sc' : Array ScopeRec) (hup : ScopesUp s.scopes sc') :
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
  have hcY : Chain env tys B ann Y f.body f.henv ws :=
    chain_keep ws f.body f.henv hc (fun _ _ _ _ _ => ⟨keeps_of_eq rfl, rfl⟩)
      (fun _ hx => ⟨keeps_of_eq rfl, hx⟩) hinv.ksz hown
      (fun w hw => .inl (by show w ∈ s.frames; rw [hfr]; exact List.mem_cons_of_mem _ hw))
      (fun _ _ _ _ _ => linKeepAt_of_eq rfl) (Nat.le_refl _) (Nat.le_refl _)
      (fun _ h => h.keep (contsSame_of_eq rfl)) hk
  refine safe_mono _ _ _ _ (fail_live hP htm (s := Y) hfr hB hb hr hfo hcY hd hnf hO hinvY hty hac
    t ht m) ?_
  rintro _ s' ⟨⟨h1, h2⟩, h3, h4, h5, h6⟩
  refine ⟨⟨h1, .of_sc h2 hup⟩, h3, h4, ⟨h5.1, h5.2.1, h5.2.2.1, h5.2.2.2.1, hk.trans h5.2.2.2.2.1,
    h5.2.2.2.2.2⟩, h6⟩

end Weft.Safety
