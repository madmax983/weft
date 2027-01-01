/-
The entry of an unwinding from a `perform` of `Fail` (Track M, stage M9 step D, part 3).

A `perform` of the standard effect `Fail` that no handler of the program takes goes to
the root handler (`rootOp`): it makes the text of the argument, then `abortTask` puts the
frames of the task into an unwinding. When each body of the fragment is `Abortable`, the
frames of the stack have the invariant of an unwinding (`FramesU`): `chain_U` gives it for
the frames that wait, and `top_U` for the top frame.
-/
import Weft.Safety.UnwindInv

namespace Weft.Safety

open Weft.Sem Weft.IR

/-- The cell value of a plain local has no linear id. -/
theorem cellVal_plain {tys : Tys} {bd : Body} {l : LocalId} {v : Val} (h : CellVal tys bd l v)
    (hp : plainL tys bd l = true) : NoLin v := by
  simp only [plainL, Bool.and_eq_true, Option.isNone_iff_eq_none, Bool.not_eq_true'] at hp
  exact h.noLin hp.1.1.1 hp.1.1.2 hp.1.2 hp.2

/-- A frame of an abortable body with a frame invariant is a frame of an unwinding. -/
theorem frameInv_U {env : Env} {tys : Tys} {bd : Body} {s : State} {f : Frame} {c i : Cells}
    (hinv : FrameInv tys bd s f c i) (hb : env.prog.bodies[f.body]? = some bd)
    (hab : Abortable env tys bd) (hr : NoRegion env f.body) (ho : f.owned = []) : FrameU env s f := by
  refine ⟨⟨bd, hb, hab.1, hinv.noEnv⟩, hr, ho, fun l a ha => ?_, hinv.distinct,
    fun bd' hb' l hl => by rw [hb] at hb'; cases hb'; exact (hinv.lent l hl).1,
    fun l a k ha hv => ⟨hinv.own.kont a k (isCell_top hinv.top ha) hv, (hinv.kmall l a k ha hv).2⟩⟩
  obtain ⟨-, v, hv, hcv⟩ := hinv.live l a ha
  have hnl : upvarL bd l = false → l ∉ f.lent := fun hnu hl => by
    have := (hinv.lent l hl).1
    rw [hnu] at this; cases this
  rcases hab.2 l with hu | ⟨hnu, hlin⟩
  · exact ⟨v, hv, .inl (cellVal_unw hcv hu), fun _ => cellVal_unw hcv hu⟩
  refine ⟨v, hv, ?_, fun hl => absurd hl (hnl hnu)⟩
  rcases hlin with ⟨x, ks, hk, htk, hfl, hg⟩ | htk
  rotate_left
  · -- A task handle local (stage X3).
    rcases hcv with ⟨h, -⟩ | ⟨-, b, _, rfl⟩ | ⟨k, hk', -⟩ | ⟨-, c, cs, os, e, rfl⟩ | ⟨-, t, rfl⟩
    · exact .inl (noLinT_of_noLinD _ _ h)
    · exact .inl (by simp [NoLinT])
    · rw [tskOf_of_own hk'] at htk; cases htk
    · exact .inl (by simp [NoLinT])
    · exact .inr (.inr (.inr ⟨t, rfl, (hinv.tsks.res l a t htk ha hv).1⟩))
  rcases hcv with ⟨h, -⟩ | ⟨-, b, _, rfl⟩ | ⟨k, hk', hv'⟩ | ⟨-, c, cs, os, e, rfl⟩ | ⟨ht, -⟩
  · exact .inl (noLinT_of_noLinD _ _ h)
  · exact .inl (by simp [NoLinT])
  · rw [hk] at hk'; cases hk'
    cases v with
    | strct x' fs id =>
      obtain ⟨rfl, hks⟩ := hv'
      have hnl0 : NoLin (.strct x' fs none) := noLin_of_valOk' (k := .strct x' ks) ⟨rfl, rfl, hks⟩ hfl
      cases id with
      | none => exact .inl (noLinT_of_noLinD _ _ hnl0)
      | some n =>
        obtain ⟨st, hst⟩ := hinv.own.lflag a n (isCell_top hinv.top ha) (by rw [cellId_some hv]; rfl)
        by_cases hl : st = .live
        · subst hl
          exact .inr (.inl ⟨x', fs, n, ks, rfl, flat_strct_id hnl0.flat, hks, hst, hg⟩)
        · exact .inr (.inr (.inl ⟨x', fs, n, st, rfl, hnl0, hst, hl⟩))
    | _ => exact hv'.elim
  · exact .inl (by simp [NoLinT])
  · rw [htk] at ht; cases ht

/-- A frame that waits is a frame of an unwinding. -/
theorem waits_U {env : Env} {tys : Tys} {B : BodyId → Prop} {ann : BodyId → CellAnn × CellAnn}
    {s : State} {g : Frame} {fs : List SFrame} {b : BodyId} (hP : ProgFrag env tys B ann)
    (hab : AllAbort env tys B)
    (h : Waits env tys B ann s g fs b) : FrameU env s g := by
  obtain ⟨bd, _, _, _, _, _, _, _, hbd, -, -, -, -, -, -, -, -, -, -, hinv⟩ := h.pos
  have hU := frameInv_U hinv hbd (hab.1 _ _ h.inB hbd) (hP.body _ h.inB).choose_spec.2.2 h.owned
  exact ⟨hU.body, hU.noRegion, hU.owned, hU.cells, hU.distinct, hU.lent, hU.kmine⟩

theorem chain_U {env : Env} {tys : Tys} {B : BodyId → Prop} {ann : BodyId → CellAnn × CellAnn}
    {s : State} (hP : ProgFrag env tys B ann)
    (hab : AllAbort env tys B) :
    (ws : List SFrame) → (b : BodyId) → (he : HEnv) →
      Chain env tys B ann s b he ws → (∀ w ∈ ws, isUnwind w = false) →
      ∀ w ∈ ws, (∃ g, w = .code g ∧ FrameU env s g) ∨ MarkU s w
  | [], _, _, _, _, _, hw => absurd hw (by simp)
  | .code g :: ws, b, _, ⟨hw0, _, hc⟩, hac, w, hw => by
    rcases List.mem_cons.mp hw with rfl | hw
    · exact .inl ⟨g, rfl, waits_U hP hab hw0⟩
    · exact chain_U hP hab ws g.body g.henv hc (fun w hw => hac w (List.mem_cons_of_mem _ hw)) w hw
  | .handle i c o :: .code g :: ws, b, _, ⟨hm0, hc⟩, hac, w, hw => by
    rcases List.mem_cons.mp hw with rfl | hw
    · exact .inr (.inl ⟨i, c, o, rfl⟩)
    rcases List.mem_cons.mp hw with rfl | hw
    · exact .inl ⟨g, rfl, waits_U hP hab hm0.waits⟩
    · exact chain_U hP hab ws g.body g.henv hc (fun w hw => hac w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw))) w hw
  | .clause k :: .code g :: ws, b, _, ⟨hw0, hcd, _, hc, _⟩, hac, w, hw => by
    rcases List.mem_cons.mp hw with rfl | hw
    · obtain ⟨r, hr, hst, -⟩ := hcd
      exact .inr (.inr (.inl ⟨k, r, rfl, hr, KMine.of_st hr hst⟩))
    rcases List.mem_cons.mp hw with rfl | hw
    · exact .inl ⟨g, rfl, waits_U hP hab hw0⟩
    · exact chain_U hP hab ws g.body g.henv hc (fun w hw => hac w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw))) w hw
  | .scope sid :: .code g :: ws, b, _, ⟨hw0, ⟨_, sc, hsc, how, _⟩, _, hc⟩, hac, w, hw => by
    rcases List.mem_cons.mp hw with rfl | hw
    · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨sid, sc, rfl, hsc, how⟩)))))
    rcases List.mem_cons.mp hw with rfl | hw
    · exact .inl ⟨g, rfl, waits_U hP hab hw0⟩
    · exact chain_U hP hab ws g.body g.henv hc (fun w hw => hac w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw))) w hw
  | .timeout id th :: .code g :: ws, b, _, ⟨hw0, _, _, _, hc⟩, hac, w, hw => by
    rcases List.mem_cons.mp hw with rfl | hw
    · exact .inr (.inr (.inr (.inl ⟨id, th, rfl⟩)))
    rcases List.mem_cons.mp hw with rfl | hw
    · exact .inl ⟨g, rfl, waits_U hP hab hw0⟩
    · exact chain_U hP hab ws g.body g.henv hc (fun w hw => hac w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw))) w hw
  | .sim si o :: .code g :: ws, b, _, ⟨hw0, _, _, ho, hsi, hc⟩, hac, w, hw => by
    rcases List.mem_cons.mp hw with rfl | hw
    · exact .inr (.inr (.inr (.inr (.inl ⟨si, by rw [ho], hsi⟩))))
    rcases List.mem_cons.mp hw with rfl | hw
    · exact .inl ⟨g, rfl, waits_U hP hab hw0⟩
    · exact chain_U hP hab ws g.body g.henv hc (fun w hw => hac w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw))) w hw
  | .handle _ _ _ :: [], _, _, h, _, _, _ => absurd h (by simp [Chain])
  | .handle _ _ _ :: .handle _ _ _ :: _, _, _, h, _, _, _ => absurd h (by simp [Chain])
  | .handle _ _ _ :: .clause _ :: _, _, _, h, _, _, _ => absurd h (by simp [Chain])
  | .handle _ _ _ :: .unwind .. :: _, _, _, h, _, _, _ => absurd h (by simp [Chain])
  | .handle _ _ _ :: .scope _ :: _, _, _, h, _, _, _ => absurd h (by simp [Chain])
  | .handle _ _ _ :: .timeout .. :: _, _, _, h, _, _, _ => absurd h (by simp [Chain])
  | .handle _ _ _ :: .sim .. :: _, _, _, h, _, _, _ => absurd h (by simp [Chain])
  | .handle _ _ _ :: .fork .. :: _, _, _, h, _, _, _ => absurd h (by simp [Chain])
  | .clause _ :: [], _, _, h, _, _, _ => absurd h (by simp [Chain])
  | .clause _ :: .handle _ _ _ :: _, _, _, h, _, _, _ => absurd h (by simp [Chain])
  | .clause _ :: .clause _ :: _, _, _, h, _, _, _ => absurd h (by simp [Chain])
  | .clause _ :: .unwind .. :: _, _, _, h, _, _, _ => absurd h (by simp [Chain])
  | .clause _ :: .scope _ :: _, _, _, h, _, _, _ => absurd h (by simp [Chain])
  | .clause _ :: .timeout .. :: _, _, _, h, _, _, _ => absurd h (by simp [Chain])
  | .clause _ :: .sim .. :: _, _, _, h, _, _, _ => absurd h (by simp [Chain])
  | .clause _ :: .fork .. :: _, _, _, h, _, _, _ => absurd h (by simp [Chain])
  | .unwind .. :: _, _, _, _, hac, _, _ => absurd (hac _ (List.mem_cons_self ..)) (by simp [isUnwind])
  | .scope _ :: [], _, _, h, _, _, _ => absurd h (by simp [Chain])
  | .scope _ :: .handle _ _ _ :: _, _, _, h, _, _, _ => absurd h (by simp [Chain])
  | .scope _ :: .clause _ :: _, _, _, h, _, _, _ => absurd h (by simp [Chain])
  | .scope _ :: .unwind .. :: _, _, _, h, _, _, _ => absurd h (by simp [Chain])
  | .scope _ :: .scope _ :: _, _, _, h, _, _, _ => absurd h (by simp [Chain])
  | .scope _ :: .timeout .. :: _, _, _, h, _, _, _ => absurd h (by simp [Chain])
  | .scope _ :: .sim .. :: _, _, _, h, _, _, _ => absurd h (by simp [Chain])
  | .scope _ :: .fork .. :: _, _, _, h, _, _, _ => absurd h (by simp [Chain])
  | .timeout _ _ :: [], _, _, h, _, _, _ => absurd h (by simp [Chain])
  | .timeout _ _ :: .handle _ _ _ :: _, _, _, h, _, _, _ => absurd h (by simp [Chain])
  | .timeout _ _ :: .clause _ :: _, _, _, h, _, _, _ => absurd h (by simp [Chain])
  | .timeout _ _ :: .unwind .. :: _, _, _, h, _, _, _ => absurd h (by simp [Chain])
  | .timeout _ _ :: .scope _ :: _, _, _, h, _, _, _ => absurd h (by simp [Chain])
  | .timeout _ _ :: .timeout .. :: _, _, _, h, _, _, _ => absurd h (by simp [Chain])
  | .timeout _ _ :: .sim .. :: _, _, _, h, _, _, _ => absurd h (by simp [Chain])
  | .timeout _ _ :: .fork .. :: _, _, _, h, _, _, _ => absurd h (by simp [Chain])
  | .sim _ _ :: [], _, _, h, _, _, _ => absurd h (by simp [Chain])
  | .sim _ _ :: .handle _ _ _ :: _, _, _, h, _, _, _ => absurd h (by simp [Chain])
  | .sim _ _ :: .clause _ :: _, _, _, h, _, _, _ => absurd h (by simp [Chain])
  | .sim _ _ :: .unwind .. :: _, _, _, h, _, _, _ => absurd h (by simp [Chain])
  | .sim _ _ :: .scope _ :: _, _, _, h, _, _, _ => absurd h (by simp [Chain])
  | .sim _ _ :: .timeout .. :: _, _, _, h, _, _, _ => absurd h (by simp [Chain])
  | .sim _ _ :: .sim .. :: _, _, _, h, _, _, _ => absurd h (by simp [Chain])
  | .sim _ _ :: .fork .. :: _, _, _, h, _, _, _ => absurd h (by simp [Chain])
  | .fork .. :: _, _, _, h, _, _, _ => absurd h (by simp [Chain])


/-- In a program with no scope, a chain with no unwinding has no mark of a scope (stage X). -/
theorem chain_noScope {env : Env} {tys : Tys} {B : BodyId → Prop} {ann : BodyId → CellAnn × CellAnn}
    {s : State} (hn : NoScopes env B) :
    (ws : List SFrame) → (b : BodyId) → (he : HEnv) →
      Chain env tys B ann s b he ws → (∀ w ∈ ws, isUnwind w = false) →
      ∀ w ∈ ws, NoScopeW w
  | [], _, _, _, _, _, hw => absurd hw (by simp)
  | .code g :: ws, _, _, ⟨_, _, hc⟩, hac, w, hw => by
    rcases List.mem_cons.mp hw with rfl | hw
    · exact ⟨fun _ e => (by cases e), fun _ _ _ e => (by cases e)⟩
    · exact chain_noScope hn ws g.body g.henv hc (fun w hw => hac w (List.mem_cons_of_mem _ hw)) w hw
  | .scope _ :: .code g :: ws, b, _, ⟨hw0, ⟨hsc, _⟩, _, _⟩, _, w, hw => by
    exfalso
    obtain ⟨bd, blk, sc, d, n, u, hbd, hblk, hk⟩ := hsc
    exact (hn _ _ hw0.inB hbd).1 _ blk sc d n u hblk hk
  | .handle _ _ _ :: .code g :: ws, _, _, ⟨_, hc⟩, hac, w, hw => by
    rcases List.mem_cons.mp hw with rfl | hw
    · exact ⟨fun _ e => (by cases e), fun _ _ _ e => (by cases e)⟩
    rcases List.mem_cons.mp hw with rfl | hw
    · exact ⟨fun _ e => (by cases e), fun _ _ _ e => (by cases e)⟩
    · exact chain_noScope hn ws g.body g.henv hc (fun w hw => hac w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw))) w hw
  | .clause _ :: .code g :: ws, _, _, ⟨_, _, _, hc, _⟩, hac, w, hw => by
    rcases List.mem_cons.mp hw with rfl | hw
    · exact ⟨fun _ e => (by cases e), fun _ _ _ e => (by cases e)⟩
    rcases List.mem_cons.mp hw with rfl | hw
    · exact ⟨fun _ e => (by cases e), fun _ _ _ e => (by cases e)⟩
    · exact chain_noScope hn ws g.body g.henv hc (fun w hw => hac w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw))) w hw
  | .timeout _ _ :: .code g :: ws, _, _, ⟨_, _, _, _, hc⟩, hac, w, hw => by
    rcases List.mem_cons.mp hw with rfl | hw
    · exact ⟨fun _ e => (by cases e), fun _ _ _ e => (by cases e)⟩
    rcases List.mem_cons.mp hw with rfl | hw
    · exact ⟨fun _ e => (by cases e), fun _ _ _ e => (by cases e)⟩
    · exact chain_noScope hn ws g.body g.henv hc (fun w hw => hac w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw))) w hw
  | .sim _ _ :: .code g :: ws, _, _, ⟨_, _, _, _, _, hc⟩, hac, w, hw => by
    rcases List.mem_cons.mp hw with rfl | hw
    · exact ⟨fun _ e => (by cases e), fun _ _ _ e => (by cases e)⟩
    rcases List.mem_cons.mp hw with rfl | hw
    · exact ⟨fun _ e => (by cases e), fun _ _ _ e => (by cases e)⟩
    · exact chain_noScope hn ws g.body g.henv hc (fun w hw => hac w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw))) w hw
  | .handle _ _ _ :: [], _, _, h, _, _, _ => absurd h (by simp [Chain])
  | .handle _ _ _ :: .handle _ _ _ :: _, _, _, h, _, _, _ => absurd h (by simp [Chain])
  | .handle _ _ _ :: .clause _ :: _, _, _, h, _, _, _ => absurd h (by simp [Chain])
  | .handle _ _ _ :: .unwind .. :: _, _, _, h, _, _, _ => absurd h (by simp [Chain])
  | .handle _ _ _ :: .scope _ :: _, _, _, h, _, _, _ => absurd h (by simp [Chain])
  | .handle _ _ _ :: .timeout .. :: _, _, _, h, _, _, _ => absurd h (by simp [Chain])
  | .handle _ _ _ :: .sim .. :: _, _, _, h, _, _, _ => absurd h (by simp [Chain])
  | .handle _ _ _ :: .fork .. :: _, _, _, h, _, _, _ => absurd h (by simp [Chain])
  | .clause _ :: [], _, _, h, _, _, _ => absurd h (by simp [Chain])
  | .clause _ :: .handle _ _ _ :: _, _, _, h, _, _, _ => absurd h (by simp [Chain])
  | .clause _ :: .clause _ :: _, _, _, h, _, _, _ => absurd h (by simp [Chain])
  | .clause _ :: .unwind .. :: _, _, _, h, _, _, _ => absurd h (by simp [Chain])
  | .clause _ :: .scope _ :: _, _, _, h, _, _, _ => absurd h (by simp [Chain])
  | .clause _ :: .timeout .. :: _, _, _, h, _, _, _ => absurd h (by simp [Chain])
  | .clause _ :: .sim .. :: _, _, _, h, _, _, _ => absurd h (by simp [Chain])
  | .clause _ :: .fork .. :: _, _, _, h, _, _, _ => absurd h (by simp [Chain])
  | .unwind .. :: _, _, _, _, hac, _, _ => absurd (hac _ (List.mem_cons_self ..)) (by simp [isUnwind])
  | .scope _ :: [], _, _, h, _, _, _ => absurd h (by simp [Chain])
  | .scope _ :: .handle _ _ _ :: _, _, _, h, _, _, _ => absurd h (by simp [Chain])
  | .scope _ :: .clause _ :: _, _, _, h, _, _, _ => absurd h (by simp [Chain])
  | .scope _ :: .unwind .. :: _, _, _, h, _, _, _ => absurd h (by simp [Chain])
  | .scope _ :: .scope _ :: _, _, _, h, _, _, _ => absurd h (by simp [Chain])
  | .scope _ :: .timeout .. :: _, _, _, h, _, _, _ => absurd h (by simp [Chain])
  | .scope _ :: .sim .. :: _, _, _, h, _, _, _ => absurd h (by simp [Chain])
  | .scope _ :: .fork .. :: _, _, _, h, _, _, _ => absurd h (by simp [Chain])
  | .timeout _ _ :: [], _, _, h, _, _, _ => absurd h (by simp [Chain])
  | .timeout _ _ :: .handle _ _ _ :: _, _, _, h, _, _, _ => absurd h (by simp [Chain])
  | .timeout _ _ :: .clause _ :: _, _, _, h, _, _, _ => absurd h (by simp [Chain])
  | .timeout _ _ :: .unwind .. :: _, _, _, h, _, _, _ => absurd h (by simp [Chain])
  | .timeout _ _ :: .scope _ :: _, _, _, h, _, _, _ => absurd h (by simp [Chain])
  | .timeout _ _ :: .timeout .. :: _, _, _, h, _, _, _ => absurd h (by simp [Chain])
  | .timeout _ _ :: .sim .. :: _, _, _, h, _, _, _ => absurd h (by simp [Chain])
  | .timeout _ _ :: .fork .. :: _, _, _, h, _, _, _ => absurd h (by simp [Chain])
  | .sim _ _ :: [], _, _, h, _, _, _ => absurd h (by simp [Chain])
  | .sim _ _ :: .handle _ _ _ :: _, _, _, h, _, _, _ => absurd h (by simp [Chain])
  | .sim _ _ :: .clause _ :: _, _, _, h, _, _, _ => absurd h (by simp [Chain])
  | .sim _ _ :: .unwind .. :: _, _, _, h, _, _, _ => absurd h (by simp [Chain])
  | .sim _ _ :: .scope _ :: _, _, _, h, _, _, _ => absurd h (by simp [Chain])
  | .sim _ _ :: .timeout .. :: _, _, _, h, _, _, _ => absurd h (by simp [Chain])
  | .sim _ _ :: .sim .. :: _, _, _, h, _, _, _ => absurd h (by simp [Chain])
  | .sim _ _ :: .fork .. :: _, _, _, h, _, _, _ => absurd h (by simp [Chain])
  | .fork .. :: _, _, _, h, _, _, _ => absurd h (by simp [Chain])

/-- A chain with no unwinding has no `fork` mark (stage FK): a `fork` mark is only on top
of a stack. -/
theorem chain_noFork {env : Env} {tys : Tys} {B : BodyId → Prop} {ann : BodyId → CellAnn × CellAnn}
    {s : State} :
    (ws : List SFrame) → (b : BodyId) → (he : HEnv) →
      Chain env tys B ann s b he ws → (∀ w ∈ ws, isUnwind w = false) →
      ∀ w ∈ ws, ∀ sid ts h, w ≠ .fork sid ts h
  | [], _, _, _, _, _, hw => absurd hw (by simp)
  | .code g :: ws, _, _, ⟨_, _, hc⟩, hac, w, hw => by
    rcases List.mem_cons.mp hw with rfl | hw
    · intro _ _ _ e; cases e
    · exact chain_noFork ws g.body g.henv hc (fun w hw => hac w (List.mem_cons_of_mem _ hw)) w hw
  | .scope _ :: .code g :: ws, _, _, ⟨_, _, _, hc⟩, hac, w, hw => by
    rcases List.mem_cons.mp hw with rfl | hw
    · intro _ _ _ e; cases e
    rcases List.mem_cons.mp hw with rfl | hw
    · intro _ _ _ e; cases e
    · exact chain_noFork ws g.body g.henv hc (fun w hw => hac w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw))) w hw
  | .handle _ _ _ :: .code g :: ws, _, _, ⟨_, hc⟩, hac, w, hw => by
    rcases List.mem_cons.mp hw with rfl | hw
    · intro _ _ _ e; cases e
    rcases List.mem_cons.mp hw with rfl | hw
    · intro _ _ _ e; cases e
    · exact chain_noFork ws g.body g.henv hc (fun w hw => hac w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw))) w hw
  | .clause _ :: .code g :: ws, _, _, ⟨_, _, _, hc, _⟩, hac, w, hw => by
    rcases List.mem_cons.mp hw with rfl | hw
    · intro _ _ _ e; cases e
    rcases List.mem_cons.mp hw with rfl | hw
    · intro _ _ _ e; cases e
    · exact chain_noFork ws g.body g.henv hc (fun w hw => hac w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw))) w hw
  | .timeout _ _ :: .code g :: ws, _, _, ⟨_, _, _, _, hc⟩, hac, w, hw => by
    rcases List.mem_cons.mp hw with rfl | hw
    · intro _ _ _ e; cases e
    rcases List.mem_cons.mp hw with rfl | hw
    · intro _ _ _ e; cases e
    · exact chain_noFork ws g.body g.henv hc (fun w hw => hac w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw))) w hw
  | .sim _ _ :: .code g :: ws, _, _, ⟨_, _, _, _, _, hc⟩, hac, w, hw => by
    rcases List.mem_cons.mp hw with rfl | hw
    · intro _ _ _ e; cases e
    rcases List.mem_cons.mp hw with rfl | hw
    · intro _ _ _ e; cases e
    · exact chain_noFork ws g.body g.henv hc (fun w hw => hac w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw))) w hw
  | .handle _ _ _ :: [], _, _, h, _, _, _ => absurd h (by simp [Chain])
  | .handle _ _ _ :: .handle _ _ _ :: _, _, _, h, _, _, _ => absurd h (by simp [Chain])
  | .handle _ _ _ :: .clause _ :: _, _, _, h, _, _, _ => absurd h (by simp [Chain])
  | .handle _ _ _ :: .unwind .. :: _, _, _, h, _, _, _ => absurd h (by simp [Chain])
  | .handle _ _ _ :: .scope _ :: _, _, _, h, _, _, _ => absurd h (by simp [Chain])
  | .handle _ _ _ :: .timeout .. :: _, _, _, h, _, _, _ => absurd h (by simp [Chain])
  | .handle _ _ _ :: .sim .. :: _, _, _, h, _, _, _ => absurd h (by simp [Chain])
  | .handle _ _ _ :: .fork .. :: _, _, _, h, _, _, _ => absurd h (by simp [Chain])
  | .clause _ :: [], _, _, h, _, _, _ => absurd h (by simp [Chain])
  | .clause _ :: .handle _ _ _ :: _, _, _, h, _, _, _ => absurd h (by simp [Chain])
  | .clause _ :: .clause _ :: _, _, _, h, _, _, _ => absurd h (by simp [Chain])
  | .clause _ :: .unwind .. :: _, _, _, h, _, _, _ => absurd h (by simp [Chain])
  | .clause _ :: .scope _ :: _, _, _, h, _, _, _ => absurd h (by simp [Chain])
  | .clause _ :: .timeout .. :: _, _, _, h, _, _, _ => absurd h (by simp [Chain])
  | .clause _ :: .sim .. :: _, _, _, h, _, _, _ => absurd h (by simp [Chain])
  | .clause _ :: .fork .. :: _, _, _, h, _, _, _ => absurd h (by simp [Chain])
  | .unwind .. :: _, _, _, _, hac, _, _ => absurd (hac _ (List.mem_cons_self ..)) (by simp [isUnwind])
  | .scope _ :: [], _, _, h, _, _, _ => absurd h (by simp [Chain])
  | .scope _ :: .handle _ _ _ :: _, _, _, h, _, _, _ => absurd h (by simp [Chain])
  | .scope _ :: .clause _ :: _, _, _, h, _, _, _ => absurd h (by simp [Chain])
  | .scope _ :: .unwind .. :: _, _, _, h, _, _, _ => absurd h (by simp [Chain])
  | .scope _ :: .scope _ :: _, _, _, h, _, _, _ => absurd h (by simp [Chain])
  | .scope _ :: .timeout .. :: _, _, _, h, _, _, _ => absurd h (by simp [Chain])
  | .scope _ :: .sim .. :: _, _, _, h, _, _, _ => absurd h (by simp [Chain])
  | .scope _ :: .fork .. :: _, _, _, h, _, _, _ => absurd h (by simp [Chain])
  | .timeout _ _ :: [], _, _, h, _, _, _ => absurd h (by simp [Chain])
  | .timeout _ _ :: .handle _ _ _ :: _, _, _, h, _, _, _ => absurd h (by simp [Chain])
  | .timeout _ _ :: .clause _ :: _, _, _, h, _, _, _ => absurd h (by simp [Chain])
  | .timeout _ _ :: .unwind .. :: _, _, _, h, _, _, _ => absurd h (by simp [Chain])
  | .timeout _ _ :: .scope _ :: _, _, _, h, _, _, _ => absurd h (by simp [Chain])
  | .timeout _ _ :: .timeout .. :: _, _, _, h, _, _, _ => absurd h (by simp [Chain])
  | .timeout _ _ :: .sim .. :: _, _, _, h, _, _, _ => absurd h (by simp [Chain])
  | .timeout _ _ :: .fork .. :: _, _, _, h, _, _, _ => absurd h (by simp [Chain])
  | .sim _ _ :: [], _, _, h, _, _, _ => absurd h (by simp [Chain])
  | .sim _ _ :: .handle _ _ _ :: _, _, _, h, _, _, _ => absurd h (by simp [Chain])
  | .sim _ _ :: .clause _ :: _, _, _, h, _, _, _ => absurd h (by simp [Chain])
  | .sim _ _ :: .unwind .. :: _, _, _, h, _, _, _ => absurd h (by simp [Chain])
  | .sim _ _ :: .scope _ :: _, _, _, h, _, _, _ => absurd h (by simp [Chain])
  | .sim _ _ :: .timeout .. :: _, _, _, h, _, _, _ => absurd h (by simp [Chain])
  | .sim _ _ :: .sim .. :: _, _, _, h, _, _, _ => absurd h (by simp [Chain])
  | .sim _ _ :: .fork .. :: _, _, _, h, _, _, _ => absurd h (by simp [Chain])
  | .fork .. :: _, _, _, h, _, _, _ => absurd h (by simp [Chain])


theorem MarkU.keep {s s' : State} {w : SFrame} (h : MarkU s w) (hc : ContsSame s s')
    (hsz : MarksLe s s' := by marks_le) : MarkU s' w :=
  h.keepSz (Nat.le_of_eq hc.size.symm) hsz

/-- The frames of a stack of the fragment whose top frame `f` has read the arguments of a
`perform` (state `s1`): with the top frame `g` (`f` with a new destination), they are the
frames of an unwinding when each body of the fragment is `Abortable`. -/
theorem fail_framesU {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} (hP : ProgFrag env tys B ann)
    (hab : AllAbort env tys B)
    {s s1 : State} {f g : Frame} {ws : List SFrame} {bd : Body} {c i : Cells} {O : Addr → Prop}
    (hfr : s.frames = .code f :: ws) (hs1f : s1.frames = .code f :: ws)
    (hc : Chain env tys B ann s f.body f.henv ws)
    (hd : List.Pairwise Disj s.frames) (hnf : NoFresh s) (hOt : Others s)
    (hinv1 : FrameInv tys bd s1 f c i) (hft : Foot f O s s1)
    (hO : ∀ w ∈ ws, ∀ (l : LocalId) (a : Addr), w.cellOf l = some a → ¬ O a)
    (hlt : ∀ w ∈ ws, ∀ (l : LocalId) (a : Addr), w.cellOf l = some a → a < s.heap.size)
    (hgc : g.cells = f.cells) (hgU : FrameU env s1 g) (hac : ∀ w ∈ ws, isUnwind w = false)
    (hgl : g.lent = f.lent := by lent_eq) :
    FramesU env s1 (.code g :: ws) := by
  rw [hfr] at hd
  have hdf := (List.pairwise_cons.mp hd).1
  have hcs : ContsSame s s1 := hft.2.2.2.1.conts
  refine ⟨own_cells hinv1.own rfl rfl rfl (fun a h => .inl ?_) (linsUp_of_eq rfl), ?_, ?_,
    hnf.keep hcs, (show Others (virt s s.frames) from hOt).virt (fun w hw l a ha => ?_)
      hcs.frames hcs.2.2.1 hft.1,
    lentIn_code (fun l hl => by rw [hgl] at hl; rw [hgc]; exact lentIn_head hinv1 hs1f l hl)
      (chain_lentIn _ ws _ _ (Nat.le_refl _) hc)⟩
  · exact isCell_same_top (s := s1) (f := f) (g := g) ⟨_, hs1f⟩ ⟨ws, rfl⟩ hgc
      (by rw [hs1f]; rfl) h (contsSame_of_eq rfl)
  · refine List.pairwise_cons.mpr ⟨fun w hw l1 l2 a h1 h2 => ?_, (List.pairwise_cons.mp hd).2⟩
    exact hdf w hw l1 l2 a (ownCell_same hgc hgl h1) h2
  · intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact .inl ⟨g, rfl, hgU⟩
    rcases chain_U hP hab ws f.body f.henv hc hac w hw with ⟨g', rfl, hU⟩ | hm
    · refine .inl ⟨g', rfl, frameU_keep hU (fun l a ha => ?_) (fun l a ha => ?_)
        (MarksLe.of hft.2.2.2.1.scopesLe hft.2.2.2.1.simsLe).tsk⟩
      · have ha' := (cellOf_code g' l a).mpr ha
        exact (hft.2.1 a (hlt _ hw l a ha')
          (fun j hn hj => hdf _ hw j l a (ownCell_code hn hj) ha') (hO _ hw l a ha')).1
      · have ha' := (cellOf_code g' l a).mpr ha
        exact linKeep_below hfr hft.2.2.2.2 rfl (List.mem_append_left _ hw) ha' (hlt _ hw l a ha')
          (fun j hn hj => hdf _ hw j l a (ownCell_code hn hj) ha') (hO _ hw l a ha')
    · exact .inr (hm.keep hcs (.of hft.2.2.2.1.scopesLe hft.2.2.2.1.simsLe))
  · rw [hfr]
    rcases List.mem_cons.mp hw with rfl | hw
    · exact ⟨.code f, List.mem_cons_self .., l, (cellOf_code f l a).mpr (hgc ▸ (cellOf_code g l a).mp ha)⟩
    · exact ⟨w, List.mem_cons_of_mem _ hw, l, ha⟩

/-- A `perform` of `Fail` that no handler takes, with arguments of shapes whose
definitions are in the type table: no UB, and the task aborts (`abortTask`) with the text
of the first argument. -/
theorem safe_rootOp_fail (env : Env) (e : EffectId) (op : OpIdx) (vs : List Val) (ks : List VTy)
    (s : State) (d : EffectDecl) (t : Weft.Sem.Task) (hd : env.tys.effects[e]? = some d)
    (hstd : isStd env e = true) (hn : d.name = "Fail") (ht : s.tasks[s.cur]? = some t)
    (hvs : ValOks ks vs) (ha : adtsInL env.tys ks = true) (Q : Unit → State → Prop)
    (hQ : ∀ msg, Q () { s with frames := [.unwind s.frames [] (.finish (.failed msg)) false []] }) :
    Safe (rootOp env e op vs) s Q := by
  have e1 : StateT.run (ExceptT.run (taskOf s.cur)) s = (.ok t, s) := by
    unfold taskOf; simp only [run_bind, run_get, ht]; rfl
  obtain ⟨sm, e2⟩ : ∃ sm, StateT.run (ExceptT.run (simOf s.cur)) s = (.ok sm, s) := by
    unfold simOf framesOf
    simp only [run_bind, run_get, beq_self_eq_true, ↓reduceIte, run_pure]
    cases simIn s.frames <;> exact ⟨_, rfl⟩
  unfold rootOp
  simp only [hd, hstd, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hn]
  unfold Safe
  simp only [run_bind, run_get, e1, e2]
  by_cases hc : (env.noRuntime && sm.isNone && !("Fail" == "Fail" && t.scope.isSome)) = true
  · simp only [hc, ↓reduceIte, run_bind]; exact trivial
  simp only [Bool.not_eq_true] at hc
  simp only [hc, Bool.false_eq_true, ↓reduceIte]
  cases vs with
  | nil => exact hQ ""
  | cons a tl =>
    show Safe (showVal env a true 0 >>= fun msg => abortTask (.failed msg)) s Q
    obtain ⟨k, ks', rfl⟩ : ∃ k ks', ks = k :: ks' := by cases ks <;> simp_all [ValOks]
    have hv : ValOk k a := hvs.1
    have hk : k.adtsIn env.tys = true := by simp only [adtsInL, Bool.and_eq_true] at ha; exact ha.1
    exact safe_bind _ _ s _ _ (showVal_safe env deepFuel k a true 0 s hv hk) fun msg s' e => by
      subst e; exact hQ msg

/-- The stack is an unwinding of the task that ends the task (M9 step D part 3). The
`kept` table has no more entries than the heap (M10 part 2). -/
def UnwF (env : Env) (s : State) : Prop :=
  ∃ r, UnwInvA env (.finish r) s ∧ s.kept.size ≤ s.heap.size ∧ EndR r

/-- The frames of an unwinding keep `FramesU` in a state with the same heap, tables and
continuations up to `ContsSame`. -/
theorem framesU_keepC {env : Env} {s s' : State} {W : List SFrame} (h : FramesU env s W)
    (hh : s'.heap = s.heap) (hk : s'.kept = s.kept) (hcp : s'.capture = s.capture)
    (hl : s'.lins = s.lins) (hct : ContsSame s s')
    (hsz : MarksLe s s' := by marks_le) : FramesU env s' W := by
  have hnf' := h.nf.keep hct
  refine ⟨own_cells h.own hh hk hcp (fun a ha => .inl ?_) (linsUp_of_eq hl), h.disj, ?_, hnf',
    h.ot.virt (fun w hw l a ha => ⟨w, hw, l, ha⟩) (by rw [hnf'.frames, h.nc]) hct.2.2.1
      (by first | (apply linsUp_of_eq; rw [hh]; done) | (apply linsUp_of_eq; rw [hh]; rfl) | (rw [hh]; exact Nat.le_refl _)),
    h.lentIn⟩
  · rcases ha with ⟨w, hw, l, hl'⟩ | ⟨w, hw, l, hl'⟩
    · exact .inl ⟨w, hw, l, hl'⟩
    · have hw' : w ∈ contFrames s' ++ taskFrames s' := hw
      rw [hnf'.frames, List.nil_append, hct.2.2.1] at hw'
      exact .inr ⟨w, List.mem_append_right _ hw', l, hl'⟩
  · intro w hw
    rcases h.each w hw with ⟨f, rfl, hf⟩ | hm
    · refine .inl ⟨f, rfl, hf.body, hf.noRegion, hf.owned, fun l a ha => ?_, hf.distinct, hf.lent,
        hf.kmine_of (fun _ _ h => h) (fun _ _ _ => by rw [hh]) hsz.km
          (Nat.le_of_eq hct.size.symm)⟩
      rw [hh]
      obtain ⟨v, hv, hn, hln⟩ := hf.cells l a ha
      exact ⟨v, hv, cellU_of_eq hn hl hsz.tsk, hln⟩
    · exact .inr (hm.keep hct hsz)

/-- `UnwInvR` in a state with the same frames, heap, tables and continuations up to
`ContsSame`. -/
theorem unwInvR_keepC {env : Env} {after : After} {rest : List SFrame} {s s' : State}
    (h : UnwInvR env after rest s)
    (hh : s'.heap = s.heap) (hk : s'.kept = s.kept) (hcp : s'.capture = s.capture)
    (hf : s'.frames = s.frames) (hl : s'.lins = s.lins) (hct : ContsSame s s')
    (hsz : MarksLe s s' := by marks_le) :
    UnwInvR env after rest s' := by
  obtain ⟨W, hA, hU⟩ := h
  exact ⟨W, by rw [hf]; exact hA.mono hsz.tsk, framesU_keepC hU hh hk hcp hl hct hsz⟩

/-- `UnwF` does not depend on the parts of the state that the scheduler changes. -/
theorem unwF_congr {env : Env} {s s' : State} (h : UnwF env s)
    (hh : s'.heap = s.heap) (hk : s'.kept = s.kept) (hcp : s'.capture = s.capture)
    (hf : s'.frames = s.frames) (hl : s'.lins = s.lins) (hct : ContsSame s s')
    (hsz : MarksLe s s' := by marks_le) : UnwF env s' := by
  obtain ⟨r, ⟨W, hA, hU⟩, hks, her⟩ := h
  exact ⟨r, ⟨W, by rw [hf]; exact hA.mono hsz.tsk, framesU_keepC hU hh hk hcp hl hct hsz⟩, by rw [hk, hh]; exact hks, her⟩

/-- A `sim` mark in the frames of an unwinding names a simulation of the state (stage X1). -/
theorem FramesU.simLt {env : Env} {s : State} {W : List SFrame} (h : FramesU env s W) :
    ∀ w ∈ W, ∀ si o, w = .sim si o → si < s.sims.size := by
  intro w hw si o e
  subst e
  rcases h.each _ hw with ⟨_, e, -⟩ | ⟨_, _, _, e⟩ | ⟨_, _, e, -⟩ | ⟨_, _, e⟩ | ⟨_, e, h⟩ |
    ⟨_, _, e, -⟩ | ⟨_, _, _, _, e, -⟩ <;> cases e
  exact h

/-- The frames of an unwinding are code frames and marks. -/
theorem FramesU.code {env : Env} {s : State} {W : List SFrame} (h : FramesU env s W) :
    AllCode W := fun w hw => by
  rcases h.each w hw with ⟨f, rfl, -⟩ | ⟨i, c, o, rfl⟩ | ⟨k, r, rfl, -⟩ | ⟨id, th, rfl⟩ |
    ⟨si, rfl, -⟩ | ⟨sid, sc, rfl, -⟩ | ⟨sid, ts, h, sc, rfl, -⟩
  · exact .inl ⟨f, rfl⟩
  · exact .inr (.inl ⟨i, c, o, rfl⟩)
  · exact .inr (.inr (.inl ⟨k, rfl⟩))
  · exact .inr (.inr (.inr (.inr (.inl ⟨id, th, rfl⟩))))
  · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨si, 0, rfl⟩)))))
  · exact .inr (.inr (.inr (.inl ⟨sid, rfl⟩)))
  · exact .inr (.inr (.inr (.inr (.inr (.inr ⟨sid, ts, h, rfl⟩)))))

/-- The state after `abortTask r`: one unwinding of all the frames, that ends the task
with `r`. -/
def abortedState (s : State) (r : TaskRes) : State :=
  { s with frames := [.unwind s.frames [] (.finish r) false []] }

/-- An abort of the task (`abortTask`) after a part of a step of the top frame `f` (state
`s1`, the top frame `f` with a new `pending`): when each body of the fragment is
`Abortable`, the frames are an unwinding to the end of the task (`UnwF`), and the step
keeps the view of the scheduler and the cells of the other tasks (U4a). -/
theorem abort_ok {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} (hP : ProgFrag env tys B ann)
    (hab : AllAbort env tys B)
    {s s1 : State} {f : Frame} {ws : List SFrame} {bd : Body} {c i c1 i1 : Cells}
    (hfr : s.frames = .code f :: ws) (hs1f : s1.frames = .code f :: ws) (hB : B f.body)
    (hb : env.prog.bodies[f.body]? = some bd) (hr : NoRegion env f.body) (hfo : f.owned = [])
    (hc : Chain env tys B ann s f.body f.henv ws) (hd : List.Pairwise Disj s.frames)
    (hnf : NoFresh s) (hO : Others s) (hinv : FrameInv tys bd s f c i)
    (hinv1 : FrameInv tys bd s1 f c1 i1)
    (hft : Foot f (fun b => ∃ a : Addr, IsCellS s a ∧ b ∈ bufsAt s.heap a) s s1)
    (p : Option Ret) (r : TaskRes) (hac : ∀ w ∈ ws, isUnwind w = false)
    (her : EndR r := by end_r) :
    (UnwF env (abortedState { s1 with frames := .code { f with pending := p } :: ws } r) ∧
      Still s (abortedState { s1 with frames := .code { f with pending := p } :: ws } r)) ∧
      OthersStep s (abortedState { s1 with frames := .code { f with pending := p } :: ws } r) := by
  have hnc := hnf.frames
  have hcm1 : Calm s s1 := hft.2.2.2.1
  -- The timeout marks: the frames of the unwinding are the frames before the abort.
  have hmf : MarkFrom s (abortedState { s1 with frames := .code { f with pending := p } :: ws } r) := by
    have hc1 : contFrames s1 = [] := by rw [hcm1.conts.frames, hnc]
    refine markFrom_flat (fun w hw => ?_) (fun x hx => .inl ?_)
    · have e : contFrames (abortedState { s1 with frames := .code { f with pending := p } :: ws } r) = [] := hc1
      change w ∈ flatU ([SFrame.unwind (.code { f with pending := p } :: ws) [] (.finish r) false []] ++
        contFrames (abortedState { s1 with frames := .code { f with pending := p } :: ws } r)) at hw
      rw [e, List.append_nil] at hw
      rcases mem_flatU.mp hw with hw | ⟨fs, ds, a, p', xs, hu, hm⟩
      · rw [List.mem_singleton.mp hw]; exact .inr (.inl rfl)
      · simp only [List.mem_singleton, SFrame.unwind.injEq] at hu
        rw [hu.1] at hm
        rcases List.mem_cons.mp hm with rfl | hm
        · exact .inl rfl
        · exact .inr (.inr (mem_flatU.mpr (.inl (List.mem_append_left _ (by rw [hfr]; exact List.mem_cons_of_mem _ hm)))))
    · have e : s1.expired = s.expired := hcm1.expired
      show x ∈ s1.expired
      rw [e]; exact hx
  refine ⟨⟨⟨r, ⟨_, .inl ⟨_, [], _, false, _, _, rfl, .base, abVs_nil, .inr rfl, rfl⟩, ?_⟩, hinv1.ksz, her⟩, hcm1.still.trans ⟨rfl, rfl⟩⟩,
    othersKept_of_foot hfr hO (notBuf_of_own hinv.own) hft (fun _ _ _ => ⟨rfl, rfl⟩) rfl
      hinv.own (notTaskBuf_of_own hinv.own hO) (fun _ _ _ => rfl),
    fun w hw y a hy => ?_,
    (bgKeep_of_footP hinv.own hfr (fun b (hb : ∃ a : Addr, IsCellS s a ∧ b ∈ bufsAt s.heap a) =>
      let ⟨a, ha, hm⟩ := hb; hinv.own.capB a b ha.isCell hm) hft.p : BgKeep s s1), hmf⟩
  rotate_left
  · have hc1 : contFrames s1 = [] := by rw [hcm1.conts.frames, hnc]
    rcases List.mem_append.mp hw with hw | hw
    · simp only [abortedState, List.mem_singleton] at hw; subst hw
      obtain ⟨w', hw', l', hl'⟩ := cellOf_unwind_mem hy
      rcases List.mem_cons.mp hw' with rfl | hw'
      · exact .inl ⟨.code f, by rw [hfr]; exact List.mem_cons_self .., l', hl'⟩
      · exact .inl ⟨w', by rw [hfr]; exact List.mem_cons_of_mem _ (List.mem_append_left _ hw'), l', hl'⟩
    · have hw' : w ∈ contFrames s1 := hw
      rw [hc1] at hw'; cases hw'
  have hfU := frameInv_U hinv1 hb (hab.1 _ _ hB hb) hr hfo
  have hgU : FrameU env s1 { f with pending := p } :=
    ⟨hfU.body, hfU.noRegion, hfU.owned, hfU.cells, hfU.distinct, hfU.lent, hfU.kmine⟩
  rw [List.append_nil]
  unfold abortedState
  exact framesU_congr (fail_framesU hP hab hfr hs1f hc hd hnf hO hinv1 hft
    (fun w hw l a ha ⟨a', ha', hm⟩ => (hinv.own.out a' a ha'.isCell hm).1
      (.inl ⟨w, by rw [hfr]; exact List.mem_cons_of_mem _ hw, l, ha⟩))
    (fun w hw l a ha => chain_lt _ f.body hc w hw l a ha) rfl hgU hac rfl)
    rfl rfl rfl rfl rfl

/-- The abort of a task at a step that keeps the state up to the abort: the top frame
`f` and the frames below it are those of `StackInv0`. -/
theorem abort_here {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} (hP : ProgFrag env tys B ann) (haa : AllAbort env tys B)
    {s : State} {f : Frame} {ws : List SFrame} {bd : Body} {c i : Cells}
    (hfr : s.frames = .code f :: ws) (hB : B f.body)
    (hb : env.prog.bodies[f.body]? = some bd) (hr : NoRegion env f.body) (hfo : f.owned = [])
    (hc : Chain env tys B ann s f.body f.henv ws) (hd : List.Pairwise Disj s.frames)
    (hnf : NoFresh s) (hO : Others s) (hinv : FrameInv tys bd s f c i) (r : TaskRes)
    (hac : ∀ w ∈ ws, isUnwind w = false) (her : EndR r := by end_r) :
    ((UnwF env (abortedState s r) ∧ AllAbort env tys B) ∧ Still s (abortedState s r)) ∧
      OthersStep s (abortedState s r) := by
  have hse : ({ s with frames := .code { f with pending := f.pending } :: ws } : State) = s := by
    rw [show (SFrame.code { f with pending := f.pending } :: ws) = s.frames from hfr.symm]
  have h := abort_ok hP haa hfr hfr hB hb hr hfo hc hd hnf hO hinv hinv (foot_refl f s) f.pending r hac
  rw [hse] at h
  exact ⟨⟨⟨h.1.1, haa⟩, h.1.2⟩, h.2⟩

/-- The abort of a task whose stack is `StackInv0` with no fresh continuation (U4a). -/
theorem abort_inv0 {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} (hP : ProgFrag env tys B ann) (haa : AllAbort env tys B)
    {s : State} (h0 : StackInv0 env tys B ann s) (hnf : NoFresh s) (hO : Others s) (r : TaskRes)
    (hac : ∀ w ∈ s.frames, isUnwind w = false) (her : EndR r := by end_r) :
    ((UnwF env (abortedState s r) ∧ AllAbort env tys B) ∧ Still s (abortedState s r)) ∧
      OthersStep s (abortedState s r) := by
  obtain ⟨f, ws, bd, hfr, hB, hb, hat, hch, hc, hd, hvw, hpm, hid, hfo, -⟩ := h0
  obtain ⟨-, hnr, ⟨blk, c0, i0, hblk, hc0, hi0, hcl, hle, hinv⟩, -⟩ := hat
  exact abort_here hP haa hfr hB hb hnr hfo hc hd hnf hO hinv r
    (fun w hw => hac w (by rw [hfr]; exact List.mem_cons_of_mem _ hw))

/-- Frames of code and marks have no unwinding. -/
theorem allCode_noUnwind {fs : List SFrame} (hc : AllCode fs) : fs.any isUnwind = false := by
  rw [List.any_eq_false]
  intro x hx
  rcases hc x hx with ⟨g, rfl⟩ | ⟨i, c, o, rfl⟩ | ⟨k, rfl⟩ | ⟨sid, rfl⟩ | ⟨id, th, rfl⟩ | ⟨si, so, rfl⟩ |
    ⟨sid, ts, h, rfl⟩ <;> simp [isUnwind]

/-- `checkInterrupt` in a cancelled task with no unwinding aborts the task (U4a). -/
theorem run_checkInterrupt_cancel (s : State) (t : Weft.Sem.Task) (ht : s.tasks[s.cur]? = some t)
    (hcn : t.cancel = true) (hc : AllCode s.frames) :
    StateT.run (ExceptT.run checkInterrupt) s = (.ok true, abortedState s .cancelled) := by
  unfold checkInterrupt defers framesOf taskOf abortTask
  simp only [run_bind, run_get, ht, run_pure, hcn, beq_self_eq_true, ↓reduceIte,
    allCode_noUnwind hc, Bool.not_false, Bool.and_self, run_modify]
  rfl

end Weft.Safety
