/-
The `resume` of a fresh record with nested records (Track M, stage N).

A fresh clause can `perform` an operation of an outer user handler before its `resume`.
Then the record of the clause is nested in the frames of the new fresh record. When the
clause of the new record does its `resume`, the parked frames come back on the stack.
The frame at the `perform` is the clause frame of the nested record: it gets the value
and goes on in its pre region, and its record is the fresh record of the top clause
frame. With no `with_timeout` function in the program, no timeout fires after the
value goes to the frame.
-/
import Weft.Safety.ReturnT
import Weft.Safety.ResumeMulti

namespace Weft.Safety
open Weft.Sem Weft.IR

/-- With no `with_timeout` function in the program, a chain has no timeout mark before
its first unwinding (stage N). -/
theorem chain_noTm {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} (htm : NoTmFn env) :
    ∀ (n : Nat) (ws : List SFrame) (b : BodyId) (he : HEnv), ws.length ≤ n →
      Chain env tys B ann s b he ws → ∀ (pre rest : List SFrame) (x : Nat) (th : HEnv),
        ws = pre ++ .timeout x th :: rest → (∀ w ∈ pre, isUnwind w = false) → False := by
  intro n
  induction n with
  | zero =>
    intro ws b he hn _ pre rest x th e _
    have := congrArg List.length e
    simp at this; omega
  | succ n ih =>
    intro ws b he hn hc pre rest x th e hu
    rcases chain_cases hc with rfl | ⟨g, fs, hw, hc', hcase⟩ |
        ⟨W, ab, af, p, k, rest', rfl, -, -⟩
    · cases pre <;> simp at e
    · have two : ∀ (a : SFrame), ws = a :: .code g :: fs → (∀ y z, a ≠ .timeout y z) → False := by
        intro a hws ha
        subst hws
        match pre, e with
        | [], e =>
          simp only [List.nil_append, List.cons.injEq] at e
          exact ha _ _ e.1
        | [_], e => simp at e
        | _ :: _ :: pre'', e =>
          simp only [List.cons_append, List.cons.injEq] at e
          exact ih fs g.body g.henv (by simp at hn; omega) hc' pre'' rest x th e.2.2
            (fun w hw => hu w (by simp [hw]))
      rcases hcase with ⟨rfl, -⟩ | ⟨i, c, o, rfl, -⟩ | ⟨k, rfl, -⟩ | ⟨sid, rfl, -⟩ |
          ⟨id, th', rfl, ⟨hat, -⟩, -⟩ | ⟨si, o, rfl, -⟩
      · match pre, e with
        | [], e => simp at e
        | _ :: pre', e =>
          simp only [List.cons_append, List.cons.injEq] at e
          exact ih fs g.body g.henv (by simp at hn; omega) hc' pre' rest x th e.2
            (fun w hw => hu w (by simp [hw]))
      · exact two _ rfl fun _ _ h => by cases h
      · exact two _ rfl fun _ _ h => by cases h
      · exact two _ rfl fun _ _ h => by cases h
      · match pre, e with
        | [], _ =>
          obtain ⟨_, _, fn, _, d, _, _, _, _, _, -, -, -, hfn, htf⟩ := hat
          exact htm fn d hfn htf
        | [_], e => simp at e
        | _ :: _ :: pre'', e =>
          simp only [List.cons_append, List.cons.injEq] at e
          exact ih fs g.body g.henv (by simp at hn; omega) hc' pre'' rest x th e.2.2
            (fun w hw => hu w (by simp [hw]))
      · exact two _ rfl fun _ _ h => by cases h
    · match pre, e with
      | [], e => simp at e
      | w :: _, e =>
        simp only [List.cons_append, List.cons.injEq] at e
        have := hu w List.mem_cons_self
        rw [← e.1] at this
        simp [isUnwind] at this


/-- `Parked` holds with more frames below that keep the head (stage N). -/
theorem parked_mono {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} {g : Frame} {fs fs' : List SFrame}
    {vk : VTy} (h : Parked env tys B ann s g fs vk) (hm : ∀ w ∈ fs, w ∈ fs')
    (hhd : fs'.head? = fs.head?)
    (hown : OwnInv s) (hsub : ∀ w ∈ SFrame.code g :: fs', w ∈ s.frames ∨ w ∈ contFrames s) :
    Parked env tys B ann s g fs' vk := by
  obtain ⟨hvw, hB, hwo, htk, her, bd, blk, c0, i0, cap, op, args, l, n, u, h1, h2, h3, h4, h0, h5, h6,
    h7, h8, h11, hinv⟩ := h
  have hk2 : (∃ j rest, fs = .clause j :: rest ∧ FreshK s j) →
      ∃ j rest, fs' = .clause j :: rest ∧ FreshK s j := by
    rintro ⟨j, rest, e, hf⟩
    cases fs' with
    | nil => rw [e] at hhd; cases hhd
    | cons w r' =>
      rw [e] at hhd
      simp only [List.head?_cons, Option.some.injEq] at hhd
      exact ⟨j, r', by rw [hhd], hf⟩
  refine ⟨fun bd' hb' => viewsOk_mono (hvw bd' hb') hm, hB, hwo,
    htk.imp (fun h => topKont_head h hhd) hk2, her,
    bd, blk, c0, i0, cap, op, args, l, n, u, h1, h2, h3, h4, h0, h5, h6, h7, h8, h11, ?_⟩
  refine inv_keepT (s' := { s with frames := .code g :: fs' }) hinv ⟨fs', rfl⟩
    (fun _ _ _ => ⟨keeps_of_eq rfl, rfl⟩) hinv.ksz
    (fun a ⟨w, hw, y, hy⟩ => ⟨w, hm w hw, y, hy⟩) (fun _ _ _ _ _ => keeps_of_eq rfl)
    (own_subC hown rfl rfl rfl fun a ⟨w, hw, l, hl⟩ =>
      (hsub w hw).elim (fun h => .inl ⟨w, h, l, hl⟩) (fun h => .inr ⟨w, park_of_cont h, l, hl⟩))
    (fun _ hc => ⟨keeps_of_eq rfl, hc⟩) (fun _ _ _ => linKeepAt_of_eq rfl) (Nat.le_refl _)
/-- `chain_ins` for `ChainF` (stage N). -/
theorem chainF_ins {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} {i k : Nat} {c : List Clause} {o : HEnv}
    {f' g : Frame} {fs : List SFrame} (hown : OwnInv s)
    (hW : ∀ b h W, MarkOk env tys B ann s h i c o g.henv b W (.code g :: fs) →
      MarkOk env tys B ann s h i c o f'.henv b (Waits env tys B ann s f' (.clause k :: .code g :: fs))
        (.code f' :: .clause k :: .code g :: fs))
    (hc : Chain env tys B ann s f'.body f'.henv (.clause k :: .code g :: fs))
    (Q : List SFrame) (b : BodyId) (h : HEnv) (hQu : ∀ w ∈ Q, isUnwind w = false)
    (hsub : ∀ w ∈ Q ++ .handle i c o :: .code f' :: .clause k :: .code g :: fs,
      w ∈ s.frames ∨ w ∈ contFrames s)
    (hch : ChainF env tys B ann s b h (Q ++ .handle i c o :: .code g :: fs)) :
    ChainF env tys B ann s b h (Q ++ .handle i c o :: .code f' :: .clause k :: .code g :: fs) := by
  rcases hch with hch | ⟨x, g', fs', e, hwt, hfk, hhe, hcg, hcb⟩
  · exact .inl (chain_ins hown hW hc Q.length Q b h (Nat.le_refl _) hQu hsub hch)
  · match Q, e, hQu, hsub with
    | [], e, _, _ => cases e
    | [_], e, _, _ => simp at e
    | y :: z :: Q'', e, hQu, hsub =>
      simp only [List.cons_append, List.cons.injEq] at e
      obtain ⟨rfl, rfl, rfl⟩ := e
      have hm : ∀ w ∈ Q'' ++ .handle i c o :: .code g :: fs,
          w ∈ Q'' ++ .handle i c o :: .code f' :: .clause k :: .code g :: fs := by
        intro w hw
        simp only [List.mem_append, List.mem_cons] at hw ⊢
        rcases hw with h | h | h | h
        · exact .inl h
        · exact .inr (.inl h)
        · exact .inr (.inr (.inr (.inr (.inl h))))
        · exact .inr (.inr (.inr (.inr (.inr h))))
      refine .inr ⟨x, g', _, rfl, waits_mono hwt hm (by cases Q'' <;> rfl) hown
        (fun w hw => hsub w (List.mem_cons_of_mem _ hw)), hfk, hhe,
        chain_ins hown hW hc Q''.length Q'' g'.body g'.henv (Nat.le_refl _)
          (fun w hw => hQu w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw)))
          (fun w hw => hsub w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw))) hcg, hcb⟩

theorem disj_clause_r {x : SFrame} {k : Nat} : Disj x (.clause k) := by
  intro _ _ _ _ h; simp [SFrame.cellOf] at h

theorem disj_clause_l {y : SFrame} {k : Nat} : Disj (.clause k) y := by
  intro _ _ _ h; simp [SFrame.ownCell] at h

theorem disj_handle_l {y : SFrame} {i : Nat} {c : List Clause} {o : HEnv} :
    Disj (.handle i c o) y := by
  intro _ _ _ h; simp [SFrame.ownCell] at h

/-- `NestW` holds when the frame `f'` and the clause mark `k` go below the `handle` mark
`i` of `below` (the `resume` of the top record, stage N). -/
theorem NestW.ins {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} {i k : Nat} {c : List Clause} {o : HEnv}
    {f' g : Frame} {fs : List SFrame} (hown : OwnInv s)
    (hW : ∀ b h W, MarkOk env tys B ann s h i c o g.henv b W (.code g :: fs) →
      MarkOk env tys B ann s h i c o f'.henv b (Waits env tys B ann s f' (.clause k :: .code g :: fs))
        (.code f' :: .clause k :: .code g :: fs))
    (hc : Chain env tys B ann s f'.body f'.henv (.clause k :: .code g :: fs)) :
    (n : Nat) → {F N : List SFrame} → {ids : List Nat} → {P : List SFrame} →
    NestW env tys B ann n s F N ids (P ++ .handle i c o :: .code g :: fs) →
    (hPu : ∀ w ∈ F ++ P, isUnwind w = false) →
    (hsub : ∀ w ∈ N ++ F ++ (P ++ .handle i c o :: .code f' :: .clause k :: .code g :: fs),
      w ∈ s.frames ∨ w ∈ contFrames s) →
    (hdj : ∀ x ∈ N ++ F ++ (P ++ .handle i c o :: .code g :: fs), Disj (.code f') x) →
    (hdx : ∀ x ∈ N ++ F ++ P, Disj x (.code f')) →
    NestW env tys B ann n s F N ids (P ++ .handle i c o :: .code f' :: .clause k :: .code g :: fs)
  | 0, _, _, _, _, h, _, _, _, _ => h
  | n + 1, F, N, ids, P, h, hPu, hsub, hdj, hdx => by
    rcases h with h | ⟨f1, j, Q1, r, f0, Q0, i', c', o', N', ids', vk, bd, hF, hk, hst, hm, hrf, hN,
        hids, hjn, hWn, hb, hpre, hd, hpk, hid, hcq, hcl, hQu, hnk, hkn, hlt1, hhd⟩
    · exact .inl h
    subst hF
    have hr0 : ∀ w ∈ r.frames, w ∈ N := fun w hw => by rw [hN]; exact List.mem_append_right _ hw
    have hrU : ∀ w ∈ r.frames, isUnwind w = false := by
      intro w hw
      rw [hrf] at hw
      simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | hw | rfl
      · rfl
      · exact hQu w hw
      · rfl
    have hQ1u : ∀ w ∈ Q1, isUnwind w = false := fun w hw =>
      hPu w (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw)))
    have hPu' : ∀ w ∈ P, isUnwind w = false := fun w hw => hPu w (List.mem_append_right _ hw)
    -- The inner records.
    have hWn' : NestW env tys B ann n s r.frames N' ids'
        ((Q1 ++ P) ++ .handle i c o :: .code f' :: .clause k :: .code g :: fs) := by
      refine NestW.ins hown hW hc n (P := Q1 ++ P) (by rw [List.append_assoc]; exact hWn)
        (fun w hw => ?_) (fun w hw => hsub w ?_) (fun w hw => hdj w ?_) (fun w hw => hdx w ?_)
      · rcases List.mem_append.mp hw with hw | hw
        · exact hrU w hw
        · rcases List.mem_append.mp hw with hw | hw
          · exact hQ1u w hw
          · exact hPu' w hw
      all_goals
        simp only [hN, List.mem_append, List.mem_cons] at hw ⊢
        grind
    -- The list membership of the old and new frames.
    have hmm : ∀ X : List SFrame, ∀ w ∈ X ++ (P ++ .handle i c o :: .code g :: fs),
        w ∈ X ++ (P ++ .handle i c o :: .code f' :: .clause k :: .code g :: fs) := by
      intro X w hw
      simp only [List.mem_append, List.mem_cons] at hw ⊢
      rcases hw with h | h | h | h | h
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr (.inr (.inr (.inl h)))))
      · exact .inr (.inr (.inr (.inr (.inr (.inr h)))))
    have hsubL : ∀ w ∈ SFrame.code f0 :: (Q0 ++ .handle i' c' o' ::
        (Q1 ++ (P ++ .handle i c o :: .code f' :: .clause k :: .code g :: fs))),
        w ∈ s.frames ∨ w ∈ contFrames s := by
      intro w hw
      refine hsub w ?_
      simp only [hN, hrf, List.mem_append, List.mem_cons] at hw ⊢
      grind
    have hmP : ∀ w ∈ Q0 ++ .handle i' c' o' :: (Q1 ++ (P ++ .handle i c o :: .code g :: fs)),
        w ∈ Q0 ++ .handle i' c' o' :: (Q1 ++ (P ++ .handle i c o :: .code f' :: .clause k ::
          .code g :: fs)) := by
      intro w hw
      have h := hmm (Q0 ++ .handle i' c' o' :: Q1) w (by simpa [List.append_assoc] using hw)
      simpa [List.append_assoc] using h
    have hpk' := parked_mono hpk hmP (by cases Q0 <;> rfl) hown hsubL
    have hcq' : ChainF env tys B ann s f0.body f0.henv
        (Q0 ++ .handle i' c' o' :: (Q1 ++ (P ++ .handle i c o :: .code f' :: .clause k ::
          .code g :: fs))) := by
      have e1 : Q0 ++ .handle i' c' o' :: (Q1 ++ (P ++ .handle i c o :: .code g :: fs)) =
          (Q0 ++ .handle i' c' o' :: (Q1 ++ P)) ++ .handle i c o :: .code g :: fs := by simp
      have e2 : Q0 ++ .handle i' c' o' :: (Q1 ++ (P ++ .handle i c o :: .code f' :: .clause k ::
          .code g :: fs)) = (Q0 ++ .handle i' c' o' :: (Q1 ++ P)) ++ .handle i c o :: .code f' ::
          .clause k :: .code g :: fs := by simp
      rw [e1] at hcq; rw [e2]; rw [e2] at hsubL
      refine chainF_ins hown hW hc _ _ _ (fun w hw => ?_) (fun w hw => hsubL w
        (List.mem_cons_of_mem _ hw)) hcq
      simp only [List.mem_append, List.mem_cons] at hw
      rcases hw with h | rfl | h | h
      · exact hQu w h
      · rfl
      · exact hQ1u w h
      · exact hPu' w h
    -- No two frames have a cell in common.
    have hd' : List.Pairwise Disj (.code f1 :: .clause j :: (N' ++ r.frames ++ Q1 ++
        (P ++ .handle i c o :: .code f' :: .clause k :: .code g :: fs))) := by
      have e1 : (SFrame.code f1 :: .clause j :: (N' ++ r.frames ++ Q1 ++
          (P ++ .handle i c o :: .code g :: fs))) =
          (SFrame.code f1 :: .clause j :: (N' ++ r.frames ++ Q1 ++ P ++ [.handle i c o])) ++
            (.code g :: fs) := by simp
      have e2 : (SFrame.code f1 :: .clause j :: (N' ++ r.frames ++ Q1 ++
          (P ++ .handle i c o :: .code f' :: .clause k :: .code g :: fs))) =
          (SFrame.code f1 :: .clause j :: (N' ++ r.frames ++ Q1 ++ P ++ [.handle i c o])) ++
            [.code f', .clause k] ++ (.code g :: fs) := by simp
      rw [e1] at hd; rw [e2]
      refine pairwise_insert hd (by simp [disj_clause_r]) (fun a ha x hx => ?_) (fun x hx y hy => ?_)
      · simp only [List.mem_cons, List.mem_append, List.not_mem_nil,
          or_false] at hx ha
        rcases hx with rfl | rfl
        · rcases ha with rfl | rfl | ha | rfl
          · exact hdx _ (by simp)
          · exact disj_clause_l
          · refine hdx a ?_
            simp only [hN, List.mem_append, List.mem_cons] at ha ⊢
            grind
          · exact disj_handle_l
        · exact disj_clause_r
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact hdj y (List.mem_append_right _ (List.mem_append_right _
            (List.mem_cons_of_mem _ hy)))
        · exact disj_clause_l
    exact .inr ⟨f1, j, Q1, r, f0, Q0, i', c', o', N', ids', vk, bd, rfl, hk, hst, hm, hrf, hN, hids,
      hjn, by rw [List.append_assoc] at hWn'; exact hWn', hb, hpre, hd', hpk', hid, hcq', hcl, hQu,
      hnk, hkn, hlt1, hhd⟩

/-- After the `resume` of the top record `k`, the frames of the fresh records are the
nested frames `N`: the records after `k` are settled (stage N). -/
theorem contFrames_resume_nest {s : State} {k : Nat} {r : ContRec} {N : List SFrame}
    {ids : List Nat} (hk : s.conts[k]? = some r) (hst : r.st = .fresh)
    (hcf : contFrames s = N ++ r.frames)
    (hoth : ∀ (j : Nat) (r' : ContRec), j ≠ k → j ∉ ids → s.conts[j]? = some r' → (r'.st ≠ .fresh ∨ r'.owner = s.cur) → Settled r')
    (hki : ∀ j ∈ ids, j < k) (r' : ContRec) (ho : r.owner = s.cur) :
    contFrames (resumeState s k r') = N := by
  have hlt : k < s.conts.size := lt_of_getElem? hk
  have hrk : s.conts[k] = r := by
    rw [Array.getElem?_eq_getElem hlt] at hk; cases hk; rfl
  have hC : (s.conts.toList.drop (k + 1)).flatMap (freshFrT s.cur) = [] := by
    refine List.flatMap_eq_nil_iff.mpr fun x hx => ?_
    obtain ⟨m, hm, e⟩ := List.getElem_of_mem hx
    rw [List.getElem_drop, Array.getElem_toList] at e
    have hm' : k + 1 + m < s.conts.size := by simp at hm; omega
    have hS := hoth (k + 1 + m) x (by omega) (fun h => by have := hki _ h; omega)
      (by rw [← e]; exact Array.getElem?_eq_getElem hm')
    unfold freshFrT
    by_cases hxo : x.owner = s.cur
    · simp only [hxo, ↓reduceIte]
      unfold freshFr
      cases e' : x.st with
      | fresh => exact absurd e' (hS (.inr hxo)).1
      | _ => simp
    · simp only [hxo, ↓reduceIte]
  have hsplit : s.conts.toList.flatMap (freshFrT s.cur) =
      (s.conts.toList.take k).flatMap (freshFrT s.cur) ++ freshFrT s.cur s.conts[k] ++
        (s.conts.toList.drop (k + 1)).flatMap (freshFrT s.cur) := by
    conv => lhs; rw [← List.take_append_drop k s.conts.toList]
    rw [List.drop_eq_getElem_cons (by simpa using hlt)]
    simp
  have hA : (s.conts.toList.take k).flatMap (freshFrT s.cur) = N := by
    have e := hcf
    unfold contFrames at e
    rw [hsplit, hC, hrk, List.append_nil] at e
    unfold freshFrT freshFr at e; rw [ite_eq_left ho, hst] at e
    exact List.append_cancel_right e
  show (s.conts.set! k { r' with st := .resumed, frames := [] }).toList.flatMap (freshFrT s.cur) = N
  rw [Array.set!_eq_setIfInBounds, Array.toList_setIfInBounds, List.set_eq_take_append_cons_drop]
  simp only [Array.length_toList, hlt, ↓reduceIte, List.flatMap_append, List.flatMap_cons, hA, hC]
  simp [freshFrT, freshFr]

/-- A fresh record other than `k` stays fresh after the `resume` of `k`. -/
theorem freshK_resume {s s2 : State} {k j : Nat} {r : ContRec} (hcs : ContsSame s s2)
    (hj : j ≠ k) (h : FreshK s j) : FreshK (resumeState s2 k r) j := by
  obtain ⟨r0, hr0, hst, ho⟩ := h
  obtain ⟨r1, hr1, -, -, hs1, hso⟩ := hcs.2.1 j r0 hr0
  refine ⟨r1, ?_, ?_, ?_⟩
  · rw [resumeState_conts]; simp [hj, hr1]
  · rcases hs1 with e | ⟨hne, -⟩
    · rw [e, hst]
    · exact absurd hst hne
  · rw [hso, ho]; exact hcs.2.2.2.symm

/-- The `resume` of the fresh record `k` keeps the records that are not fresh and the
records of `ids`, whose ids are smaller than `k` (stage N). -/
theorem contsGrowOn_resume {s s2 : State} {k : Nat} {r r2 : ContRec} {ids : List Nat}
    (hcs : ContsSame s s2) (hk : s.conts[k]? = some r) (hst : r.st = .fresh)
    (hki : ∀ j ∈ ids, j < k) : ContsGrowOn s (resumeState s2 k r2) ids := by
  refine ⟨?_, fun x r0 hr0 hx => ?_, hcs.2.2.2⟩
  · show s.conts.size ≤ (s2.conts.set! k _).size
    rw [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds, hcs.1]
    exact Nat.le_refl _
  · have hxk : x ≠ k := by
      rintro rfl
      rw [hk] at hr0; cases hr0
      rcases hx with h | h
      · exact h hst
      · exact absurd (hki _ h) (Nat.lt_irrefl _)
    obtain ⟨r1, hr1, hs1⟩ := hcs.2.1 x r0 hr0
    exact ⟨r1, by rw [resumeState_conts]; simp [hxk, hr1], hs1⟩

/-- A `resume` of the fresh record `k` of the top clause frame with nested records (stage N):
the parked frames come back on top of the clause frame, which waits at the `resume`. The
frame at the `perform` is the clause frame of the nested record `j`: it gets the value and
goes on at its next block, and `j` is now the fresh record of the top clause frame. -/
theorem stack_resume_nest (env : Env) (tys : Tys) (B : BodyId → Prop)
    (ann : BodyId → CellAnn × CellAnn) (hP : ProgFrag env tys B ann) (s : State)
    (hs : FreshInv env tys B ann s) (hnn : Nested s) (hO : Others s)
    (hk0 : ¬ ∀ f ws, s.frames = .code f :: ws → ∀ bd blk, env.prog.bodies[f.body]? = some bd →
      bd.blocks[f.block]? = some blk → f.stmt < blk.stmts.size)
    (hnr : ∀ f ws, s.frames = .code f :: ws → ∀ bd blk, env.prog.bodies[f.body]? = some bd →
      bd.blocks[f.block]? = some blk → blk.term.kind ≠ .Return)
    (hnrt : ∀ f ws, s.frames = .code f :: ws → ∀ bd blk, env.prog.bodies[f.body]? = some bd →
      bd.blocks[f.block]? = some blk → ¬ RootT env bd blk.term.kind)
    (hnj : ∀ f ws, s.frames = .code f :: ws → ∀ bd blk, env.prog.bodies[f.body]? = some bd →
      bd.blocks[f.block]? = some blk → ¬ IsJump blk.term.kind)
    (hns : ∀ f ws, s.frames = .code f :: ws → ∀ bd blk, env.prog.bodies[f.body]? = some bd →
      bd.blocks[f.block]? = some blk → ¬ SleepT env blk.term.kind)
    (hnu : ∀ f ws, s.frames = .code f :: ws → ∀ bd blk, env.prog.bodies[f.body]? = some bd →
      bd.blocks[f.block]? = some blk → ¬ UserCallT env blk.term.kind)
    (hnp : ∀ f ws, s.frames = .code f :: ws → ∀ bd blk, env.prog.bodies[f.body]? = some bd →
      bd.blocks[f.block]? = some blk → ∀ cap op args dest n u,
        blk.term.kind ≠ .Perform cap op args dest n u) :
    Safe (step env) s fun _ s' => (FreshInv env tys B ann s' ∧ Still s s') ∧ OthersStep s s' := by
  obtain ⟨f, ws, bd, k, r, f0, Q, i, c, o, g, fs, vk, N, ids, n00, hfr, hws, hB, hb, hat, hch, hvw,
    hpm, hid, hfo, hd, hra, hwg, hhe, hcg, hk, hrst, hrmx, hrf, hcf, hoth, hpk, hcq, hcl0x, hQux,
    hkcx, hmrx, hWn, hnk, hki, hnb, hkow⟩ := hs
  have hN : N ≠ [] := by
    rintro rfl
    obtain ⟨f', k', ws', r', hfr', hk', hne⟩ := hnn
    rw [hfr, hws] at hfr'
    simp only [List.cons.injEq, SFrame.code.injEq, SFrame.clause.injEq] at hfr'
    obtain ⟨-, rfl, -⟩ := hfr'
    rw [hk] at hk'; cases hk'
    exact hne (by rw [hcf]; rfl)
  obtain ⟨hKC, hNB, hpreR, hnm, hntm⟩ := hnb hN
  have hrm : r.multi = false := hrmx.resolve_right fun h => hnm h.1
  have hcl0 := And.intro hcl0x (And.intro hQux (And.intro hkcx hmrx))
  have hNlt := NestW.lt n00 hWn
  -- The nested record `j`: its clause frame is the parked frame `f0`.
  obtain ⟨n0', rfl⟩ : ∃ m, n00 = m + 1 := by
    cases n00 with
    | zero => exact absurd hWn.1 hN
    | succ m => exact ⟨m, rfl⟩
  obtain hW0 | ⟨f1n, j, Q1, rj, f0j, Q0, ij, cj, oj, N', ids', vkj, bdj, hF, hkj, hstj, hmj, hrfj,
      hNj, hidsj, hjlt, hWj, hbj, hprej, hdj, hpkj, hidj, hcqj, hclj, hQuj, hnkj, hkncj, hltj,
      hhdj⟩ := hWn
  · exact absurd hW0.1 hN
  rw [hrf] at hF
  simp only [List.cons.injEq, SFrame.code.injEq] at hF
  obtain ⟨hf1n, hQ1⟩ := hF
  subst f1n
  obtain ⟨Qt, hQe, hQ1e⟩ : ∃ Qt, Q = .clause j :: Qt ∧ Q1 = Qt ++ [.handle i c o] := by
    cases Q with
    | nil => simp at hQ1
    | cons w Qt =>
      simp only [List.cons_append, List.cons.injEq] at hQ1
      exact ⟨Qt, by rw [hQ1.1], hQ1.2.symm⟩
  obtain ⟨gj, Qv, hQt, hwj, hhej, hcgj, hcbj⟩ : ∃ gj Qv, Qt = .code gj :: Qv ∧
      Waits env tys B ann s gj (Qv ++ .handle i c o :: .code g :: fs) f0.body ∧ f0.henv = gj.henv ∧
      Chain env tys B ann s gj.body gj.henv (Qv ++ .handle i c o :: .code g :: fs) ∧
      ClauseBody env f0.body := by
    rw [hQe] at hcq
    rcases hcq with hch' | ⟨x, gj, fs', e, hwj, -, hhej, hcgj, hcbj⟩
    · exfalso
      rw [List.cons_append] at hch'
      obtain ⟨r0, hr0, hst0⟩ := chain_clause_nf hch'
      rw [hkj] at hr0; cases hr0; exact hst0 hstj
    · cases Qt with
      | nil => simp at e
      | cons w Qv =>
        simp only [List.cons_append, List.cons.injEq] at e
        obtain ⟨-, rfl, rfl⟩ := e
        exact ⟨gj, Qv, rfl, hwj, hhej, hcgj, hcbj⟩
  subst hQ1e
  rw [hQt] at hWj hdj hpkj hcqj
  simp only [List.cons_append, List.append_assoc,
    List.nil_append] at hWj hdj hpkj hcqj
  obtain ⟨-, -, ⟨blk, c0, i0, hblk, hc0, hi0, hcl, hle, hinv⟩, -⟩ := id hat
  have hb' := hat.body
  rw [hb] at hb'; cases hb'
  have hst : f.stmt = blk.stmts.size := by
    refine Nat.le_antisymm hle (Nat.not_lt.mp fun h => hk0 fun f' ws' hfr' bd' blk' hb' hblk' => ?_)
    rw [hfr] at hfr'
    have e := List.cons.inj hfr'
    injection e.1 with e1
    subst e1
    rw [hb] at hb'; cases hb'
    rw [hblk] at hblk'; cases hblk'
    exact h
  rw [hst] at hinv
  -- A clause that can not `resume` ends each block with `Return` or a root `perform`.
  have hnrA : ¬ RetAbort env tys B (ann f.body).2 bd := fun ⟨hrt, _⟩ => by
    rcases hrt.not_sleep hblk hcl (hns f ws hfr bd blk hb hblk) with hkR | hkR
    · exact hnr f ws hfr bd blk hb hblk hkR
    · exact hnrt f ws hfr bd blk hb hblk hkR.1
  obtain ⟨P, hPb, hPre⟩ := hra.resolve_right hnrA
  -- The block ends with the `resume`: it is not a jump and not a root `perform`.
  have hra : ResumeIn tys bd (ann f.body).2 vk f.block := by
    rcases hPre.1 f.block blk hPb hblk with h | ⟨-, ⟨n', hk', -⟩ | ⟨on, arms, o', hk', -⟩ | ⟨hR, -⟩ |
        hSP | ⟨cap, op, args, dest, n', u', hk', -⟩ | hCF⟩
    · exact h
    · exact absurd (.inl ⟨n', hk'⟩) (hnj f ws hfr bd blk hb hblk)
    · exact absurd (.inr ⟨on, arms, o', hk'⟩) (hnj f ws hfr bd blk hb hblk)
    · exact absurd hR.1 (hnrt f ws hfr bd blk hb hblk)
    · exact absurd hSP.sleepT (hns f ws hfr bd blk hb hblk)
    · exact absurd hk' (hnp f ws hfr bd blk hb hblk cap op args dest n' u')
    · exact absurd hCF.user (hnu f ws hfr bd blk hb hblk)
  -- A clause that can `resume` is not a clause of the `fail` of a timeout (U5e).
  obtain ⟨hpk, hid0⟩ := hpk.resolve_right fun ⟨_, h⟩ => hnrA h
  obtain ⟨blk2, i02, kl, arg, l, n, u, hblk2, hi02, hterm, hvk⟩ := hra
  rw [hblk] at hblk2; cases hblk2
  rw [hi0] at hi02; cases hi02
  obtain ⟨a, k', -, -, ha, hv, hlt, hkmk, -⟩ := resume_facts hP hB hb hblk hc0 hi0 hcl hinv hterm
  -- The continuation local holds `k` (`KontCell`): the `resume` is of `k`.
  have hkk : k' = k := by
    obtain ⟨kl0, t0, a0, hk0', hc0', hv0⟩ := hKC
    obtain ⟨t1, ht1, -⟩ := kont_of_resume (hP.kontRule hB hb) hblk hterm
    rw [ht1] at hk0'; cases hk0'
    rw [ha] at hc0'; cases hc0'
    rw [hv] at hv0; cases hv0; rfl
  subst k'
  -- The frames below the clause frame and the parked frames.
  have hLW : ∀ w ∈ SFrame.code f0 :: (Q ++ .handle i c o :: .code g :: fs), w ∈ ws ++ contFrames s := by
    intro w hw
    rw [hws, hcf, hrf]
    simp only [List.mem_append, List.mem_cons] at hw ⊢
    grind
  have hLlt : ∀ w ∈ SFrame.code f0 :: (Q ++ .handle i c o :: .code g :: fs), ∀ (l : LocalId)
      (a : Addr), w.cellOf l = some a → a < s.heap.size := by
    intro w hw l a ha
    rcases List.mem_cons.mp hw with rfl | hw
    · obtain ⟨-, -, _, _, _, -, hinv0⟩ := parkedT_inv (X := False) (.inl ⟨hpk, hid0⟩)
      exact addr_lt hinv0 ((cellOf_code _ l a).mp ha)
    · exact hcq.lt w hw l a ha
  have hWL : ∀ w ∈ ws ++ contFrames s,
      w = .clause k ∨ w ∈ N ∨ w ∈ SFrame.code f0 :: (Q ++ .handle i c o :: .code g :: fs) := by
    intro w hw
    rw [hws, hcf, hrf] at hw
    simp only [List.mem_append, List.mem_cons] at hw ⊢
    grind
  have hWlt : ∀ w ∈ ws ++ contFrames s, ∀ (l : LocalId) (a : Addr), w.cellOf l = some a →
      a < s.heap.size := by
    intro w hw l a ha
    rcases hWL w hw with rfl | hw' | hw'
    · simp [SFrame.cellOf] at ha
    · exact hNlt w hw' l a ha
    · exact hLlt w hw' l a ha

  have hcell : ∀ w ∈ ws ++ contFrames s, ∀ (l : LocalId) (a : Addr), w.cellOf l = some a →
      IsCell s a := by
    intro w hw l a ha
    rcases List.mem_append.mp hw with hw | hw
    · exact .inl ⟨w, by rw [hfr]; exact List.mem_cons_of_mem _ hw, l, ha⟩
    · exact .inr ⟨w, park_of_cont hw, l, ha⟩
  have hdis : ∀ w ∈ ws ++ contFrames s, Disj (.code f) w := fun w hw =>
    (List.pairwise_cons.mp hd).1 w ((fresh_rest_mem hws w).mp hw)
  have hlt0 : ∀ a, IsCell s a → a < s.heap.size := by
    rintro a (⟨w, hw, x, hx⟩ | ⟨w, hw, x, hx⟩)
    · rw [hfr] at hw
      rcases List.mem_cons.mp hw with rfl | hw'
      · exact addr_lt hinv ((cellOf_code f x a).mp hx)
      · exact hWlt w (List.mem_append_left _ hw') x a hx
    · rcases List.mem_append.mp hw with hw | hw
      · exact hWlt w (List.mem_append_right _ hw) x a hx
      · exact (hO w hw x a hx).1
  have hnotO : ∀ a, IsCell s a → ¬ ∃ a' : Addr, IsCellS s a' ∧ a ∈ bufsAt s.heap a' := by
    rintro a hca ⟨a', ha', hm⟩
    exact (hinv.own.out a' a ha'.isCell hm).1 hca
  -- The step: the continuation local, the argument, the wait, and the `resume`.
  refine (safe_congr _ _ s _ (run_step_code env s f ws bd blk hfr hb hblk)).mpr ?_
  simp only [show ¬ f.stmt < blk.stmts.size by omega, ↓reduceDIte, hterm]
  refine (safe_congr _ _ s _ (run_resume_term env bd s f ws kl arg ⟨l, #[]⟩ n u a k hfr
    (plain_of_inv hinv ha) hv)).mpr ?_
  refine safe_bind _ _ s _ _ (safe_and _ _ _ _ (opKindM_step
    (O := fun b => ∃ a : Addr, IsCellS s a ∧ b ∈ bufsAt s.heap a) hinv arg vk hvk)
    (opKindM_keepCellIf hinv arg vk hvk kl a ha (KontRule env.tys bd)
      fun hK => by obtain ⟨_, _, hm⟩ := kont_of_resume hK hblk hterm; exact hm)) ?_
  rintro v s1 ⟨⟨hvv, hinv1, hft⟩, hka⟩
  refine safe_bind _ _ s1 _
    (fun _ s' => s' = withTop s1 { f with pending := some ⟨⟨l, #[]⟩, some n⟩ })
    (by unfold await Safe; simp only [run_bind, run_top s1 f hinv1.top, run_setTop s1 f _ hinv1.top])
    ?_
  rintro _ s2 rfl
  have _hcm1 : Calm s s1 := hft.2.2.2.1
  have hcs2 : ContsSame s (withTop s1 { f with pending := some ⟨⟨l, #[]⟩, some n⟩ }) :=
    _hcm1.conts.eq_right (conts_withTop _ _)
  have hlt2 : k < (withTop s1 { f with pending := some ⟨⟨l, #[]⟩, some n⟩ }).conts.size := by
    rw [hcs2.size]; exact hlt
  obtain ⟨r'', hk'', hr1, hr2, hr3, -⟩ := hcs2.2.1 k r hk
  have hkow2 := hcs2.owner hk hk'' hkow.1
  have hkow1 : r''.owner = s1.cur := by rw [hkow2, cur_withTop]
  have hst'' : r''.st = .fresh := by
    rcases hr3 with e | ⟨hne, -⟩
    · rw [e, hrst]
    · exact absurd hrst hne
  have e := run_resume_fresh env _ k r'' v hk'' hst'' (hr2.trans hrm)
  unfold Safe; rw [e]
  change Safe (deliver env v)
    (resumeState (withTop s1 { f with pending := some ⟨⟨l, #[]⟩, some n⟩ }) k r'') _
  -- The state after the `resume`: the parked frames on top of the clause frame.
  have hs1f : s1.frames = .code f :: ws := by
    obtain ⟨xs, hxs⟩ := hinv1.top
    have htl := hft.2.2.1
    rw [hxs, hfr] at htl
    simp only [List.tail_cons] at htl
    rw [hxs, htl]
  have hw2 : withTop s1 { f with pending := some ⟨⟨l, #[]⟩, some n⟩ } =
      { s1 with frames := .code { f with pending := some ⟨⟨l, #[]⟩, some n⟩ } :: ws } := by
    unfold withTop; rw [hs1f]
  rw [hw2] at hk'' hcs2
  rw [hw2]
  have hcfe1 : contFrames s1 = contFrames s := _hcm1.conts.frames
  have hr''f : r''.frames = .code f0 :: (Q ++ [.handle i c o]) := hr1.trans hrf
  generalize hf1 : ({ f with pending := some ⟨⟨l, #[]⟩, some n⟩ } : Frame) = f1 at hk'' hcs2 ⊢
  have hf1c : f1.cells = f.cells := by rw [← hf1]
  have hf1v : f1.views = f.views := by rw [← hf1]
  have hf1e : f1.copyEnvs = f.copyEnvs := by rw [← hf1]
  have hf1h : f1.henv = f.henv := by rw [← hf1]
  have hf1b : f1.body = f.body := by rw [← hf1]
  have hf1l : f1.lent = f.lent := by rw [← hf1]
  generalize hS3 : resumeState { s1 with frames := .code f1 :: ws } k r'' = s3
  have h3heap : s3.heap = s1.heap := by rw [← hS3]; rfl
  have h3kept : s3.kept = s1.kept := by rw [← hS3]; rfl
  have h3cap : s3.capture = s1.capture := by rw [← hS3]; rfl
  have h3lins : s3.lins = s1.lins := by rw [← hS3]; rfl
  have h3nid : s3.nextId = s1.nextId := by rw [← hS3]; rfl
  have h3x : ∀ z ∈ s3.expired, z ∈ s.expired := by
    intro z hz
    have e : s3.expired = s1.expired := by rw [← hS3]; rfl
    rw [e, Calm.expired _hcm1] at hz; exact hz
  have h3sv : schedView s3 = schedView s1 := by rw [← hS3]; rfl
  have h3flow : s3.flow = s1.flow := by rw [← hS3]; rfl
  have h3fr : s3.frames = .code f0 :: (Q ++ .handle i c o :: .code f1 :: ws) := by
    rw [← hS3]; show r''.frames ++ _ = _; rw [hr''f]; simp
  have h3csz : s3.conts.size = s.conts.size := by
    rw [← hS3]; show (Array.set! _ _ _).size = _
    rw [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds]
    exact hcs2.size
  have h3cf : contFrames s3 = N := by
    rw [← hS3]
    refine contFrames_resume_nest hk'' hst'' ?_ (fun j0 r0 hj hjn hr0 ho0 => ?_) hki _ hkow1
    · show contFrames s1 = _
      rw [hcfe1, hcf, hr1]
    · exact hcs2.settled_back hr0 ho0 fun r1 hr1' ho1 => hoth j0 r1 hj hjn hr1' ho1

  have h3t : taskFrames s3 = taskFrames s := by
    rw [← hS3, taskFrames_resumeState hk'' hst'' hkow1]; exact _hcm1.conts.2.2.1
  rw [hws] at h3fr
  -- The frames of `s3`, the cells of `s3`, and the frames of the old lists.
  have hK : ∀ a, Keeps s s1 a → Keeps s s3 a := fun a h => by
    unfold Keeps at h ⊢; rw [h3heap]; exact h
  have hL3 : ∀ w ∈ SFrame.code f0 :: (Q ++ .handle i c o :: .code g :: fs), w ∈ s3.frames := by
    intro w hw
    rw [h3fr]
    simp only [List.mem_cons, List.mem_append] at hw ⊢
    rcases hw with h | (h | h | h | h)
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr (.inr (.inr (.inl h)))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr h)))))
  have hown3 : OwnInv s3 := by
    refine own_cells hinv1.own h3heap h3kept h3cap (fun a ha => .inl ?_) (by first | (apply linsUp_of_eq; rw [h3lins]; done) | (apply linsUp_of_eq; rw [h3lins]; rfl) | (rw [h3lins]; exact Nat.le_refl _))
      (Nat.le_of_eq (by rw [h3csz]; exact _hcm1.conts.1))
    rcases ha with ⟨w, hw, x, hx⟩ | ⟨w, hw, x, hx⟩
    · rw [h3fr] at hw
      simp only [List.mem_cons, List.mem_append] at hw
      rcases hw with rfl | (h | rfl | rfl | rfl | h)
      · exact .inr ⟨_, park_of_cont (by rw [hcfe1, hcf, hrf]; simp), x, hx⟩
      · exact .inr ⟨w, park_of_cont (by rw [hcfe1, hcf, hrf]; simp [h]), x, hx⟩
      · exact .inr ⟨_, park_of_cont (by rw [hcfe1, hcf, hrf]; simp), x, hx⟩
      · refine .inl ⟨.code f, by rw [hs1f]; exact List.mem_cons_self .., x, ?_⟩
        rw [cellOf_code] at hx ⊢; rw [← hf1c]; exact hx
      · exact .inl ⟨_, by rw [hs1f, hws]; simp, x, hx⟩
      · exact .inl ⟨w, by rw [hs1f, hws]; simp [h], x, hx⟩
    · rcases List.mem_append.mp hw with hw | hw
      · rw [h3cf] at hw
        exact .inr ⟨w, park_of_cont (by rw [hcfe1, hcf]; exact List.mem_append_left _ hw), x, hx⟩
      · exact .inr ⟨w, List.mem_append_right _ (by rw [_hcm1.conts.2.2.1, ← h3t]; exact hw), x, hx⟩
  have hks3 : s3.kept.size ≤ s3.heap.size := by rw [h3kept, h3heap]; exact hinv1.ksz
  have hct3 : s.conts.size ≤ s3.conts.size := Nat.le_of_eq h3csz.symm
  have hsc31 : ScopesKeep s1 s3 := by
    have e := h3sv; simp only [schedView, Prod.mk.injEq] at e
    first
      | exact ScopesKeep.of_eq e.2.2.2.2.2.1 e.2.1
      | exact ScopesKeep.of_eq e.2.2.2.2.2.1.symm e.2.1.symm
  have hsc3 : ScopesKeep s s3 := _hcm1.scopesLe.trans hsc31
  have hrt3 : RootOf s3 = RootOf s := by
    rw [← _hcm1.rootOf]
    first | exact rootOf_of_view h3sv | exact (rootOf_of_view h3sv).symm
  have hnid3 : s.nextId ≤ s3.nextId := by rw [h3nid]; exact _hcm1.nextId
  have hsz3 : s.sims.size ≤ s3.sims.size := by rw [sims_of_view h3sv]; exact _hcm1.simsLe
  have hcd3 : ∀ j h, ClauseDone s j h → ClauseDone s3 j h := by
    intro j h0 hj
    rw [← hS3]
    refine clauseDone_resume (fun r0 hr0 => ?_) (hj.keep hcs2)
    rw [hk''] at hr0; cases hr0
    exact hst''
  -- The cells of the old lists keep their values.
  have hbelowA : ∀ w ∈ ws ++ contFrames s, ∀ (x : LocalId) (a : Addr), w.cellOf x = some a →
      Keeps s s3 a ∧ s3.kept.getD a false = s.kept.getD a false := by
    intro w hw' x a ha
    obtain ⟨h1, h2, -⟩ := hft.2.1 a (hWlt w hw' x a ha)
      (fun x' hnx hx' => hdis w hw' x' x a (ownCell_code hnx hx') ha)
      (hnotO a (hcell w hw' x a ha))
    exact ⟨hK a h1, by rw [h3kept]; exact h2⟩
  have hbelow : ∀ w ∈ SFrame.code f0 :: (Q ++ .handle i c o :: .code g :: fs), ∀ (x : LocalId)
      (a : Addr), w.cellOf x = some a →
      Keeps s s3 a ∧ s3.kept.getD a false = s.kept.getD a false := fun w hw =>
    hbelowA w (hLW w hw)
  have hcap3 : ∀ a : Addr, s.capture.getD a false = true →
      Keeps s s3 a ∧ s3.capture.getD a false = true := by
    intro a ha
    obtain ⟨h1, h2⟩ := foot_capture hinv.own hfr (fun b ⟨a, ha, hm⟩ => hinv.own.capB a b ha.isCell hm)
      hft a ha
    exact ⟨hK a h1, by rw [h3cap]; exact h2⟩
  have hlkA : ∀ w ∈ ws ++ contFrames s, ∀ (x : LocalId)
      (a : Addr), w.cellOf x = some a → LinKeepAt s s3 a := by
    intro w hw' x a ha
    exact linKeep_below hfr hft.2.2.2.2 h3lins hw' ha (hWlt w hw' x a ha)
      (fun x' hnx hx' => hdis w hw' x' x a (ownCell_code hnx hx') ha)
      (hnotO a (hcell w hw' x a ha))
  have hlk3 : ∀ w ∈ SFrame.code f0 :: (Q ++ .handle i c o :: .code g :: fs), ∀ (x : LocalId)
      (a : Addr), w.cellOf x = some a → LinKeepAt s s3 a := fun w hw => hlkA w (hLW w hw)
  have hgL : ∀ w ∈ SFrame.code g :: fs,
      w ∈ SFrame.code f0 :: (Q ++ .handle i c o :: .code g :: fs) := fun w hw =>
    List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ hw))
  have hfL : ∀ w ∈ fs, w ∈ SFrame.code f0 :: (Q ++ .handle i c o :: .code g :: fs) :=
    fun w hw => hgL w (List.mem_cons_of_mem _ hw)
  have hQL : ∀ w ∈ Q ++ .handle i c o :: .code g :: fs,
      w ∈ SFrame.code f0 :: (Q ++ .handle i c o :: .code g :: fs) := fun w hw =>
    List.mem_cons_of_mem _ hw
  have hob3 : OthersHoldB s s3 := othersHoldB_of_view hinv.own
    (othersKept_of_foot hfr hO hnotO hft (fun _ _ _ => ⟨by rw [h3heap], by rw [h3kept]⟩) h3lins
      hinv.own (notTaskBuf_of_own hinv.own hO) (fun _ _ _ => by rw [h3heap]))
    (h3sv.trans _hcm1.1) (by
      rw [← hS3, heldFrames_resumeState (s := { s1 with frames := .code f1 :: ws }) hk'' hkow1]
      exact _hcm1.conts.held)
  have hkm3 : KMineUp s s3 := by
    rw [← hS3]
    exact KMineUp.trans (s2 := { s1 with frames := .code f1 :: ws }) _hcm1.conts.kmine
      (kmineUp_resume _ _ _) (Nat.le_of_eq _hcm1.conts.size.symm)
  have hwg3 := waits_keep (hob := hob3) g fs _ hwg (fun w hw => hbelow w (hgL w hw)) hcap3 hks3 hown3
    (fun w hw => .inl (hL3 w (hgL w hw))) (fun w hw => hlk3 w (hgL w hw)) hct3 hsc3 (hkm := hkm3)
  have hcg3 := chain_keep (hob := hob3) fs g.body g.henv hcg (fun w hw => hbelow w (hfL w hw)) hcap3 hks3 hown3
    (fun w hw => .inl (hL3 w (hfL w hw))) (fun w hw => hlk3 w (hfL w hw)) hct3 hnid3 hcd3 hsc3
    (fun h => h.of_eq hrt3) (hkm := hkm3)
  -- The records of `ids` and the records that are not fresh stay the same.
  have hgo : ContsGrowOn s s3 ids := by rw [← hS3]; exact contsGrowOn_resume hcs2 hk hrst hki
  have hjk : j ≠ k := fun e => by
    have := hki j (by rw [hidsj]; exact List.mem_cons_self); omega
  have hpk3 := parked_keep (hob := hob3) (hkm := hkm3) f0 _ vk hpk hbelow hcap3 hks3 hown3 (fun w hw => .inl (hL3 w hw))
    hlk3 hct3 hsc3 (hfk := fun x rest e hf => by
      rw [hQe] at e
      simp only [List.cons_append, List.cons.injEq, SFrame.clause.injEq] at e
      rw [← e.1, ← hS3]
      rw [← e.1] at hf
      exact freshK_resume hcs2 hjk hf)
  -- The clause frame waits at the `resume` for the handled body.
  have hk3 : s3.conts[k]? = some { r'' with st := .resumed, frames := [] } := by
    rw [← hS3, resumeState_conts]
    have hlt3 : k < ({ s1 with frames := .code f1 :: ws } : State).conts.size :=
      lt_of_getElem? hk''
    simp [hlt3]
  have hcdk : ClauseDone s3 k (TemplFor env tys ann f1.henv f1.body) :=
    ⟨{ r'' with st := .resumed, frames := [] }, hk3, by simp, .inl rfl⟩
  have hf1inv : FrameInv tys bd { s3 with frames := .code f1 :: .clause k :: .code g :: fs } f1
      (c0.run (stmtsOps bd blk blk.stmts.size))
      ((i0.run (stmtsInit blk blk.stmts.size)).run (#[arg].toList.flatMap Operand.initOps)) := by
    have e : (#[arg].toList.flatMap Operand.initOps) = arg.initOps := by simp
    rw [e, ← hws]
    have h1 := inv_keepT (s' := { s3 with frames := .code f :: ws })
      (hkm := by rw [← hS3]; exact kmineUp_resume _ k r'')
      (hbs := fun _ _ _ _ _ => by show s3.heap[_]? = _; rw [h3heap]) hinv1 ⟨ws, rfl⟩
      (fun _ _ _ => ⟨keeps_of_eq (by show s3.heap[_]? = _; rw [h3heap]),
        by show s3.kept.getD _ _ = _; rw [h3kept]⟩) hks3
      (.of_eq (by rw [hs1f])) (fun _ _ _ _ _ => keeps_of_eq (by show s3.heap[_]? = _; rw [h3heap]))
      (own_subC hown3 rfl rfl rfl fun a ⟨w, hw, x, hx⟩ => .inl (by
        rcases List.mem_cons.mp hw with rfl | hw
        · refine ⟨.code f1, by rw [h3fr]; simp, x, ?_⟩
          rw [cellOf_code] at hx ⊢; rw [hf1c]; exact hx
        · exact ⟨w, by rw [h3fr, ← hws]; simp [hw], x, hx⟩))
      (fun _ hc => ⟨keeps_of_eq (by show s3.heap[_]? = _; rw [h3heap]),
        by show s3.capture.getD _ _ = _; rw [h3cap]; exact hc⟩)
      (fun _ _ _ => linKeepAt_of_eq h3lins) (by rw [h3csz, ← _hcm1.conts.size]; exact Nat.le_refl _)
      hsc31
      (hot := fun _ => othersHold_of_heap (fun b hb => schedView_forkHeld h3sv b hb)
        (fun _ _ => by show s3.heap[_]? = _; rw [h3heap]))
    exact inv_move (s' := { s3 with frames := .code f1 :: ws }) (g := f1) h1 ⟨ws, rfl⟩ hf1c hf1e
      hf1v rfl rfl rfl rfl rfl (contsSame_of_eq rfl rfl) hf1h
  have hW : ∀ b h W, MarkOk env tys B ann s3 h i c o g.henv b W (.code g :: fs) →
      MarkOk env tys B ann s3 h i c o f1.henv b
        (Waits env tys B ann s3 f1 (.clause k :: .code g :: fs))
        (.code f1 :: .clause k :: .code g :: fs) := by
    rintro b h W ⟨hid1, hd1, hh1, hsite, hcc, hh, ho, hlt1, hlt2, hhb, -⟩
    refine ⟨hid1, hd1, hh1, hsite, hcc.keep (fun _ _ _ _ _ => keeps_of_eq rfl)
      (fun w hw => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw)), hh,
      ho.trans (hf1h.trans hhe).symm, hlt1, hlt2, hhb,
      fun b' hb' => ?_⟩
    obtain ⟨b2, bd2, k2, blk2, c2, i2, dest2, n2, u2, hB2, hb2, hblk2, hc2, hi2, hterm2⟩ := hsite
    obtain ⟨hd2, cb, capL, hh2, -, -, hok, -, -, hcls, hres, -⟩ :=
      hP.handle b2 bd2 hB2 hb2 k2 blk2 c2 i2 hblk2 hc2 hi2 hid1 dest2 n2 u2 hterm2
    rw [hh1] at hh2; cases hh2
    obtain ⟨cl, hcl1, hclb⟩ := hcl0.1
    obtain ⟨g0, hcc, -⟩ := hcc
    rw [hcc] at hcl1
    have hmem := (mem_siteClauses hcl1).1
    rw [hclb] at hmem
    obtain ⟨-, hroH, hroC⟩ := hres _ hmem bd hb f.block blk hblk _ _ _ _ _ hterm
    obtain ⟨cb', hbody, hro⟩ : ∃ cb', env.prog.bodies[b']? = some cb' ∧ RetOk tys cb' bd l := by
      rcases hb' with rfl | ⟨op, hop⟩
      · exact ⟨cb, by rw [← hhb]; exact hok.body, hroH⟩
      · obtain ⟨cbb, hcbb, -⟩ := hcls _ hop
        exact ⟨cbb, hcbb, hroC _ hop cbb hcbb⟩
    refine ⟨fun bd' hb' => ?_, hf1b ▸ hB, by rw [← hf1]; exact hfo, ?_,
      edge_of (bd := bd) (blk := blk) (hf1b ▸ hb) (by rw [← hf1]; exact hblk) (by
        rw [hterm]; exact .inr (.inr (.inr (.inl
        ⟨_, _, _, _, _, hid1, hd1, rfl, hh1, hb'.imp (fun e => hhb.trans e.symm) id,
          ⟨cl.op, by rw [hf1b]; exact hmem⟩⟩)))),
      by rw [← hf1]; exact hP.erefWL hB hb hblk hc0 hi0 hcl (by rw [hterm]; rfl) (by rw [hterm]; rfl),
      bd, blk, c0, i0, #[arg], l, n, cb',
      hf1b ▸ hb,
      by rw [← hf1]; exact hblk, by rw [← hf1]; exact hc0, by rw [← hf1]; exact hi0, hcl, by rw [← hf1]; exact hst,
      .inr (.inr (.inl ⟨kl, arg, u, hid1, hd1, hterm, rfl, hh1,
        hb'.imp (fun e => hhb.trans e.symm) id,
        ⟨cl.op, by rw [hf1b]; exact hmem⟩⟩)), by rw [← hf1], by rw [← hf1]; exact hch, hbody, hro,
      by rw [← hf1] at hf1inv ⊢; exact hf1inv⟩
    rotate_left
    · -- The clause frame keeps its continuation in its cell.
      refine ⟨kontTop_clause rfl, ?_⟩
      intro k0 rest hws' bd' hbd' hK _
      cases hws'
      change env.prog.bodies[f1.body]? = _ at hbd'
      rw [hf1b, hb] at hbd'; cases hbd'
      obtain ⟨t, hkl, -⟩ := kont_of_resume hK hblk hterm
      have hpn : (waitTop f1).block = n := by rw [← hf1]; rfl
      refine ⟨hpn ▸ (hK.res _ blk hblk _ _ _ _ _ hterm).2, kl, t, a, hkl,
        by show f1.cells[kl]? = _; rw [hf1c]; exact ha, ?_⟩
      rw [h3heap, hka hK]; exact hv
    rw [hf1b, hb] at hb'; cases hb'
    rw [← hws]
    refine views_keep (hot := fun _ => hob3) hvw hf1v (fun x a hx => .inl ⟨x, by rw [← hf1c]; exact hx⟩)
      (fun w hw y a hy => ?_) hcap3
    rw [hws] at hw
    rcases List.mem_cons.mp hw with rfl | hw
    · simp [SFrame.cellOf] at hy
    · exact (hbelow w (hgL w hw) y a hy).1
  have hQvu : ∀ w ∈ Qv, isUnwind w = false := fun w hw =>
    hcl0.2.1 w (by rw [hQe, hQt]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw))
  -- The frames `gj` and `Qv` below the clause mark of `j`, in `s3`.
  have hgjL : ∀ w ∈ SFrame.code gj :: (Qv ++ .handle i c o :: .code g :: fs),
      w ∈ SFrame.code f0 :: (Q ++ .handle i c o :: .code g :: fs) := by
    intro w hw
    rw [hQe, hQt]
    simp only [List.mem_cons, List.mem_append] at hw ⊢
    grind
  have hwj3 := waits_keep (hob := hob3) gj _ _ hwj (fun w hw => hbelow w (hgjL w hw)) hcap3 hks3 hown3
    (fun w hw => .inl (hL3 w (hgjL w hw))) (fun w hw => hlk3 w (hgjL w hw)) hct3 hsc3 (hkm := hkm3)
  have hcgj3 := chain_keep (hob := hob3) (hkm := hkm3) _ gj.body gj.henv hcgj
    (fun w hw => hbelow w (hgjL w (List.mem_cons_of_mem _ hw))) hcap3 hks3 hown3
    (fun w hw => .inl (hL3 w (hgjL w (List.mem_cons_of_mem _ hw))))
    (fun w hw => hlk3 w (hgjL w (List.mem_cons_of_mem _ hw))) hct3 hnid3 hcd3 hsc3
    (fun h => h.of_eq hrt3)
  have hcb1 : ClauseBody env f1.body := by
    obtain ⟨-, -, hid1, hd1, hh1, -, ⟨g0, hcc, -⟩, -⟩ :=
      chain_markAt Qv.length Qv gj.body gj.henv (Nat.le_refl _) hQvu hcgj3
    obtain ⟨cl, hcl1, hclb⟩ := hcl0.1
    rw [hcc] at hcl1
    exact ⟨hid1, hd1, hh1, cl.op, by rw [hf1b, ← hclb]; exact (mem_siteClauses hcl1).1⟩
  have hcK : Chain env tys B ann s3 f1.body f1.henv (.clause k :: .code g :: fs) :=
    ⟨hf1b ▸ hwg3, hcdk, hf1h.trans hhe, hcg3, hcb1, lentV_nil hk3 rfl⟩
  -- The frames of `s3` above the clause mark `k`.
  have h3fr' : s3.frames = .code f0 :: .clause j :: .code gj ::
      (Qv ++ .handle i c o :: .code f1 :: .clause k :: .code g :: fs) := by
    rw [h3fr, hQe, hQt]; simp
  have hsubN : ∀ w ∈ SFrame.clause j :: SFrame.code gj ::
      (Qv ++ .handle i c o :: .code f1 :: .clause k :: .code g :: fs),
      w ∈ s3.frames ∨ w ∈ contFrames s3 := fun w hw =>
    .inl (by rw [h3fr']; exact List.mem_cons_of_mem _ hw)
  have hcgjN := chain_ins hown3 hW hcK Qv.length Qv gj.body gj.henv (Nat.le_refl _) hQvu
    (fun w hw => hsubN w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw))) hcgj3
  have hmN : ∀ w ∈ Qv ++ .handle i c o :: .code g :: fs,
      w ∈ Qv ++ .handle i c o :: .code f1 :: .clause k :: .code g :: fs := by
    intro w hw
    simp only [List.mem_cons, List.mem_append] at hw ⊢
    grind
  have hwjN := waits_mono hwj3 hmN (by cases Qv <;> rfl) hown3
    (fun w hw => hsubN w (List.mem_cons_of_mem _ hw))
  -- No cell of `f1` is an own cell of the frames of the records, and the other way.
  have hA : OwnedIn (SFrame.code f :: ws) := by
    refine ownedIn_of_lentIn _ ⟨⟨fun g' e => ?_, fun _ _ _ _ _ e => by cases e⟩, ?_⟩
    · cases e; exact lentIn_head hinv hfr
    · rw [hws]
      exact lentIn_mark (fun _ e => by cases e) (fun _ _ _ _ _ e => by cases e)
        (lentIn_code (waits_lentIn hwg) (chain_lentIn _ fs _ _ (Nat.le_refl _) hcg))
  have hsc1 : SameCells (.code f1) (.code f) := fun x =>
    ⟨by simp only [SFrame.cellOf]; rw [hf1c], by simp only [SFrame.ownCell]; rw [hf1c, hf1l]⟩
  have hdT : List.Pairwise Disj (contFrames s ++ .code g :: fs) :=
    (List.pairwise_cons.mp (List.pairwise_cons.mp hd).2).2
  have hdj0 : ∀ x ∈ contFrames s ++ .code g :: fs, Disj (.code f1) x := by
    intro x hx l1 l2 a h1 h2
    rw [(hsc1 l1).2] at h1
    exact (List.pairwise_cons.mp hd).1 x (List.mem_cons_of_mem _ hx) l1 l2 a h1 h2
  have hdx0 : ∀ x ∈ contFrames s, Disj x (.code f1) := by
    intro x hx l1 l2 a h1 h2
    rw [(hsc1 l2).1] at h2
    obtain ⟨y, hy, l', hy'⟩ := hA (.code f) (List.mem_cons_self ..) l2 a h2
    rw [hws] at hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact (List.pairwise_cons.mp hd).1 x (List.mem_cons_of_mem _ (List.mem_append_left _ hx))
        l' l1 a hy' (ownCell_cellOf h1)
    rcases List.mem_cons.mp hy with rfl | hy
    · simp [SFrame.ownCell] at hy'
    · exact (List.pairwise_append.mp hdT).2.2 x hx y hy l1 l' a h1 (ownCell_cellOf hy')
  have hrfF : r.frames = .code f0 :: .clause j :: .code gj :: (Qv ++ [.handle i c o]) := by
    rw [hrf, hQe, hQt]; simp
  -- No two frames of the new stack have a cell in common.
  have hdJ : List.Pairwise Disj (.code f0 :: .clause j :: (N' ++ (rj.frames ++ .code gj ::
      (Qv ++ .handle i c o :: .code f1 :: .clause k :: .code g :: fs)))) := by
    have e1 : (SFrame.code f0 :: .clause j :: (N' ++ (rj.frames ++ .code gj ::
        (Qv ++ .handle i c o :: .code g :: fs)))) =
        (SFrame.code f0 :: .clause j :: (N' ++ rj.frames ++ .code gj :: Qv ++ [.handle i c o])) ++
          (.code g :: fs) := by simp
    have e2 : (SFrame.code f0 :: .clause j :: (N' ++ (rj.frames ++ .code gj ::
        (Qv ++ .handle i c o :: .code f1 :: .clause k :: .code g :: fs)))) =
        (SFrame.code f0 :: .clause j :: (N' ++ rj.frames ++ .code gj :: Qv ++ [.handle i c o])) ++
          [.code f1, .clause k] ++ (.code g :: fs) := by simp
    rw [e1] at hdj; rw [e2]
    refine pairwise_insert hdj (by simp [disj_clause_r]) (fun a ha x hx => ?_) (fun x hx y hy => ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · refine hdx0 a ?_
        rw [hcf, hNj, hrfF]
        simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at ha ⊢
        grind
      · exact disj_clause_r
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact hdj0 y (List.mem_append_right _ hy)
      · exact disj_clause_l
  -- The parked frame of `j` and its chain, in `s3` and with the new frames.
  have hjL : ∀ w ∈ SFrame.code f0j :: (Q0 ++ .handle ij cj oj :: .code gj ::
      (Qv ++ .handle i c o :: .code g :: fs)), w ∈ ws ++ contFrames s := by
    intro w hw
    rw [hws, hcf, hNj, hrfF, hrfj]
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hw ⊢
    grind
  have hjS : ∀ w ∈ SFrame.code f0j :: (Q0 ++ .handle ij cj oj :: .code gj ::
      (Qv ++ .handle i c o :: .code f1 :: .clause k :: .code g :: fs)),
      w ∈ s3.frames ∨ w ∈ contFrames s3 := by
    intro w hw
    rw [h3fr', h3cf, hNj, hrfj]
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hw ⊢
    grind
  have hjS0 : ∀ w ∈ SFrame.code f0j :: (Q0 ++ .handle ij cj oj :: .code gj ::
      (Qv ++ .handle i c o :: .code g :: fs)), w ∈ s3.frames ∨ w ∈ contFrames s3 := by
    intro w hw
    rw [h3fr', h3cf, hNj, hrfj]
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hw ⊢
    grind
  have hfkj : ∀ x rest, Q0 ++ .handle ij cj oj :: .code gj :: (Qv ++ .handle i c o :: .code g :: fs) =
      .clause x :: rest → FreshK s x → FreshK s3 x := by
    intro x rest e hf
    rcases hhdj x (head_of_handle e) with hx | ⟨r0, hr0, hst0⟩
    · exact hf.keepOn (by rw [hidsj]; exact List.mem_cons_of_mem _ hx) hgo
    · obtain ⟨r1, hr1, hst1, -⟩ := hf
      rw [hr0] at hr1; cases hr1
      exact absurd hst1 hst0
  have hpkj3 := parked_keep (hob := hob3) (hkm := hkm3) f0j _ vkj hpkj (fun w hw => hbelowA w (hjL w hw)) hcap3 hks3 hown3
    hjS0 (fun w hw => hlkA w (hjL w hw)) hct3 hsc3 (hfk := hfkj)
  have hmjL : ∀ w ∈ Q0 ++ .handle ij cj oj :: .code gj :: (Qv ++ .handle i c o :: .code g :: fs),
      w ∈ Q0 ++ .handle ij cj oj :: .code gj ::
        (Qv ++ .handle i c o :: .code f1 :: .clause k :: .code g :: fs) := by
    intro w hw
    simp only [List.mem_cons, List.mem_append] at hw ⊢
    grind
  have hpkjN := parked_mono hpkj3 hmjL (by cases Q0 <;> rfl) hown3 hjS
  have hcqj3 := hcqj.keep (hob := hob3) (hkm := hkm3) (fun w hw => hbelowA w (hjL w (List.mem_cons_of_mem _ hw))) hcap3 hks3
    hown3 (fun w hw => hjS0 w (List.mem_cons_of_mem _ hw))
    (fun w hw => hlkA w (hjL w (List.mem_cons_of_mem _ hw))) hct3 hnid3 hcd3 hsc3
    (fun h => h.of_eq hrt3) hsz3 hfkj
  have hcqjN : ChainF env tys B ann s3 f0j.body f0j.henv (Q0 ++ .handle ij cj oj :: .code gj ::
      (Qv ++ .handle i c o :: .code f1 :: .clause k :: .code g :: fs)) := by
    have e1 : Q0 ++ .handle ij cj oj :: .code gj :: (Qv ++ .handle i c o :: .code g :: fs) =
        (Q0 ++ .handle ij cj oj :: .code gj :: Qv) ++ .handle i c o :: .code g :: fs := by simp
    have e2 : Q0 ++ .handle ij cj oj :: .code gj ::
        (Qv ++ .handle i c o :: .code f1 :: .clause k :: .code g :: fs) =
        (Q0 ++ .handle ij cj oj :: .code gj :: Qv) ++
          .handle i c o :: .code f1 :: .clause k :: .code g :: fs := by simp
    rw [e1] at hcqj3; rw [e2]
    refine chainF_ins hown3 hW hcK _ _ _ (fun w hw => ?_) (fun w hw => hjS w
      (List.mem_cons_of_mem _ (by rw [e2]; exact hw))) hcqj3
    simp only [List.mem_append, List.mem_cons] at hw
    rcases hw with h | rfl | rfl | h
    · exact hQuj w h
    · rfl
    · rfl
    · exact hQvu w h
  -- The nested records below `j`.
  have hWL : ∀ w ∈ N' ++ rj.frames ++ .code gj :: (Qv ++ .handle i c o :: .code g :: fs),
      w ∈ ws ++ contFrames s := by
    intro w hw
    rw [hws, hcf, hNj, hrfF]
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hw ⊢
    grind
  have hWS0 : ∀ w ∈ N' ++ rj.frames ++ .code gj :: (Qv ++ .handle i c o :: .code g :: fs),
      w ∈ s3.frames ∨ w ∈ contFrames s3 := by
    intro w hw
    rw [h3fr', h3cf, hNj]
    simp only [List.mem_cons, List.mem_append] at hw ⊢
    grind
  have hWj3 := NestW.keepOn n0' hWj (fun w hw => hbelowA w (hWL w hw)) hcap3 hks3 hown3 hWS0
    (fun w hw => hlkA w (hWL w hw))
    (hgo.mono fun x hx => by rw [hidsj]; exact List.mem_cons_of_mem _ hx) hnid3 hsc3
    (.inl hrt3) hsz3
  have hWjN : NestW env tys B ann n0' s3 rj.frames N' ids' (.code gj ::
      (Qv ++ .handle i c o :: .code f1 :: .clause k :: .code g :: fs)) := by
    refine NestW.ins hown3 hW hcK n0' (P := .code gj :: Qv) (hWj3 hob3 hkm3) (fun w hw => ?_)
      (fun w hw => ?_) (fun x hx => hdj0 x ?_) (fun x hx => hdx0 x ?_)
    · simp only [List.mem_append, List.mem_cons] at hw
      rcases hw with h | rfl | h
      · rw [hrfj] at h
        simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at h
        rcases h with rfl | h | rfl
        · rfl
        · exact hQuj w h
        · rfl
      · rfl
      · exact hQvu w h
    · rw [h3fr', h3cf, hNj]
      simp only [List.mem_cons, List.mem_append] at hw ⊢
      grind
    · rw [hcf, hNj, hrfF]
      simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hx ⊢
      grind
    · rw [hcf, hNj, hrfF]
      simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hx ⊢
      grind
  -- The parked frame at the `perform`.
  obtain ⟨hvw0, hB0, hwo0, htk0, her0, bd0, blk0, c00, i00, cap, op, args, l0, n0, u0, hb0, hblk0, hc00, hi00,
    hcl00, hst0, hterm0, hpend0, hch0, hkl0, hinv0⟩ := hpk3
  have htys := hat.tyEq
  have hfrag0 := (frag_unique hP f0.body bd0 hB0 hb0).1
  have hrg := (frag_unique hP f0.body bd0 hB0 hb0).2
  have hltg : f0.block < bd0.blocks.size := lt_of_getElem? hblk0
  have hbeg : bd0.blocks[f0.block] = blk0 := by
    rw [Array.getElem?_eq_getElem hltg] at hblk0; exact Option.some.inj hblk0
  obtain ⟨hug, hul, hn1, hn2, hedge⟩ :=
    perform_facts (cap := cap) (op := op) (args := args) (l := l0) (n := n0) (u := u0)
  rw [← hterm0] at hug hul hn1 hn2 hedge
  obtain ⟨-, hops, -, hsucc⟩ := (hbeg ▸ hfrag0.cells.2.2 f0.block hltg) c00 hc00
  rw [blockOpsE, opsOk_append, run_envOps, ← stmtsOps_all] at hops
  have hcl : (c00.run (stmtsOps bd0 blk0 blk0.stmts.size)).has l0 = true := by
    simp only [Bool.and_eq_true] at hops
    exact opsOk_uses bd0 _ _ (fun op ho => hug op (List.mem_filter.mp ho).1) hops.2 l0
      (mem_envOps hul (hfrag0.pdests _ _ hblk0 _ _ _ _ _ _ hterm0))
  have h3tl : ∀ w ∈ Q ++ .handle i c o :: .code g :: fs, w ∈ s3.frames.tail := by
    intro w hw
    rw [h3fr]
    simp only [List.tail_cons, List.mem_append, List.mem_cons] at hw ⊢
    rcases hw with h | h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inr (.inr (.inl h))))
    · exact .inr (.inr (.inr (.inr (.inr h))))
  have h1 := inv_keepT (s' := s3) hinv0 ⟨_, h3fr⟩ (fun _ _ _ => ⟨keeps_of_eq rfl, rfl⟩) hks3
    (fun a ⟨w, hw, y, hy⟩ => ⟨w, h3tl w hw, y, hy⟩) (fun _ _ _ _ _ => keeps_of_eq rfl) hown3
    (fun _ hc => ⟨keeps_of_eq rfl, hc⟩) (fun _ _ _ => linKeepAt_of_eq rfl) (Nat.le_refl _)
  obtain ⟨b, hbc⟩ := h1.cell l0 hcl
  obtain ⟨-, old, ho, hcv⟩ := h1.live l0 b hbc
  have hB : bufsAt s3.heap b = [] :=
    bufsAt_some ho (flat_tree _ (hcv.flat (vecOf_of_kind hkl0) (ownOf_of_kind hkl0)
      (fnOf_of_kind hkl0) (tskOf_of_kind hkl0)))
  have hdrop : dropBufs s3.heap s3 b = s3 := by simp [dropBufs, dropAt_nil hB]
  have hdf0' : ∀ w ∈ SFrame.clause j :: (N' ++ (rj.frames ++ .code gj ::
      (Qv ++ .handle i c o :: .code f1 :: .clause k :: .code g :: fs))), Disj (.code f0) w :=
    (List.pairwise_cons.mp hdJ).1
  have hL4 : ∀ w ∈ Q ++ .handle i c o :: .code f1 :: .clause k :: .code g :: fs,
      w ∈ SFrame.clause j :: (N' ++ (rj.frames ++ .code gj ::
        (Qv ++ .handle i c o :: .code f1 :: .clause k :: .code g :: fs))) := by
    intro w hw
    rw [hQe, hQt] at hw
    simp only [List.mem_cons, List.mem_append] at hw ⊢
    grind
  have hmem3 : ∀ w ∈ Q ++ .handle i c o :: .code g :: fs,
      w ∈ Q ++ .handle i c o :: .code f1 :: .clause k :: .code g :: fs := fun w hw => by
    have h := h3tl w hw; rw [h3fr] at h; exact h
  -- The parked frame at its next block.
  obtain ⟨t, ht, hsub⟩ := hsucc n0 hn1
  obtain ⟨-, -, hisucc⟩ := (hbeg ▸ hfrag0.init.2.2 f0.block hltg) i00 hi00
  obtain ⟨t', ht', -, hsub'⟩ := hisucc n0 hn1
  have hnl : n0 < bd0.blocks.size := hfrag0.cells.1 ▸ lt_of_getElem? ht
  have hncl : bd0.blocks[n0].cleanup = false := by
    obtain ⟨b', hb', hc'⟩ := (hfrag0.blocks f0.block blk0 c00 i00 hblk0 hc00 hi00 hcl00).2.2.1 n0
      hn2
    rw [Array.getElem?_eq_getElem hnl] at hb'; cases hb'; exact hc'
  rw [Body.blockOps, run_append, run_usesOnly _ _ hug, ← stmtsOps_all] at hsub
  rw [Body.initBlockOps, run_append, ← stmtsInit_all, hedge] at hsub'
  have hlsz : l0 < ((i00.run (stmtsInit blk0 blk0.stmts.size)).run
      (blk0.term.kind.initOps bd0.ret)).size := by
    rw [← h1.fsz]; exact lt_of_getElem? hbc
  have h2 := store_inv h1 l0 b hbc vk hkl0 v hvv hlsz
  have hbs : b < s3.heap.size := addr_lt h1 hbc
  -- The value goes to the parked frame.
  refine safe_mono _ s3 _ _ (deliver_dropN env s3 f0 _ v l0 b old n0 h3fr hch0 hpend0
    (plain_of_inv h1 hbc) ho hown3 hrg (hcv.notTask (tskOf_of_kind hkl0))) ?_
  rintro _ s4 ⟨htop, hheap, hkept, hcapt, htl, hli, hcm, hfl4⟩
  rw [hdrop] at hheap
  obtain ⟨xs, hxs⟩ := htop
  rw [hxs] at htl; simp only [List.tail_cons] at htl; subst htl
  suffices H : ((FreshInv env tys B ann s4 ∧ Still s s4) ∧ OthersStep s s4) ∧
      ∀ s', LateFire s4 s' → False from H.1
  have h3 := inv_move (s' := s4)
    (g := { f0 with pending := none, chain := false, block := n0, stmt := 0 })
    h2 ⟨_, hxs⟩ rfl rfl rfl hheap hkept hcapt (by rw [hxs]; show _ = s3.frames.tail; rw [h3fr]; rfl)
    hli hcm.conts rfl
  have htc := hfrag0.tedges f0.block blk0 c00 hblk0 hc00 n0 hn1 t ht
  rw [Body.blockOps, run_append, run_usesOnly _ _ hug, ← stmtsOps_all] at htc
  have h4 := inv_sub h3 hsub hsub' (hfrag0.closed n0 t' ht') htc
  -- A cell of a frame below the parked frame keeps its value.
  have hkx : ∀ w ∈ SFrame.clause j :: (N' ++ (rj.frames ++ .code gj ::
      (Qv ++ .handle i c o :: .code f1 :: .clause k :: .code g :: fs))), ∀ (y : LocalId)
      (x : Addr), w.cellOf y = some x →
      Keeps s3 s4 x ∧ s4.kept.getD x false = s3.kept.getD x false := by
    intro w hw y x hx
    have hxb : b ≠ x := fun e => hdf0' w hw l0 y x
      (ownCell_code (h1.notLent (hfrag0.udests _ _ hblk0 _ (by rw [hterm0]; rfl))) (e ▸ hbc)) hx
    refine ⟨keeps_of_eq ?_, by rw [hkept]⟩
    rw [hheap, storeCell_heap]
    simp [hxb]
  have hkc4 : ∀ a : Addr, s3.capture.getD a false = true →
      Keeps s3 s4 a ∧ s4.capture.getD a false = true := by
    intro a ha
    have hcb : IsCell s3 b := .inl ⟨.code f0, by rw [h3fr]; exact List.mem_cons_self ..,
      l0, (cellOf_code f0 l0 b).mpr hbc⟩
    have hxb : b ≠ a := fun e => by rw [← e, hown3.capC b hcb] at ha; cases ha
    refine ⟨keeps_of_eq ?_, by rw [hcapt]; exact ha⟩
    rw [hheap, storeCell_heap]
    simp [hxb]
  have hc4 : contFrames s4 = N := by rw [hcm.conts.frames]; exact h3cf
  have hIn : ∀ w ∈ ws ++ contFrames s, w ∈ s.frames ++ contFrames s := fun w hw => by
    rw [hfr]
    rcases List.mem_append.mp hw with hw | hw
    · exact List.mem_append_left _ (List.mem_cons_of_mem _ hw)
    · exact List.mem_append_right _ hw
  have hT4 : ∀ w ∈ s4.frames ++ contFrames s4,
      w = .code { f0 with pending := none, chain := false, block := n0, stmt := 0 } ∨
        w = .code f1 ∨ w ∈ ws ++ contFrames s := by
    intro w hw
    rw [hxs, hc4] at hw
    rw [hws, hcf, hrf]
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hw ⊢
    grind
  have hmf : MarkFrom s s4 := by
    refine markFrom_sub (fun w hw => ?_) (fun x hx => .inl ?_)
    · rcases hT4 w hw with rfl | rfl | h
      · exact .inl rfl
      · exact .inl rfl
      · exact .inr (hIn w h)
    · have e : s4.expired = s.expired :=
        congrArg (fun v => v.2.2.2.2.2.2.2.2) (hcm.1.trans (h3sv.trans _hcm1.1))
      rw [e]; exact hx
  have hOS : OthersStep s s4 := by
    have hbcS : IsCell s b := .inr ⟨.code f0, List.mem_append_left _ (by rw [hcf, hrf]; simp), l0,
      (cellOf_code f0 l0 b).mpr hbc⟩
    refine ⟨othersKept_of_foot hfr hO hnotO hft (fun a _ ⟨w, hw, y, hy⟩ => ?_) (by rw [hli, h3lins])
      hinv.own (notTaskBuf_of_own hinv.own hO) (fun y _ ⟨w, hw, x, a', hx, hy⟩ => by
        have hyb : ¬ b = y := fun e =>
          (hinv.own.out a' y (.inr ⟨w, List.mem_append_right _ hw, x, hx⟩) hy).1 (e ▸ hbcS)
        rw [hheap, storeCell_heap]; simp [hyb, h3heap]),
      fun w hw y a hy => ?_, ⟨fun a ha => ?_, Nat.le_trans hct3 (Nat.le_of_eq hcm.conts.size.symm),
      Nat.le_trans hnid3 hcm.nextId, fun j h0 hj => (hcd3 j h0 hj).keep hcm.conts,
      hsc3.trans hcm.scopesLe, Nat.le_trans hsz3 hcm.simsLe,
      (_hcm1.conts.templEq.trans (by rw [← hS3]; exact templEq_resumeState hk'' hst'' hkow1)).trans
        hcm.conts.templEq,
      KMineAll.trans (s2 := s3) (KMineAll.trans (s2 := s1) _hcm1.conts.kmineA
        (by rw [← hS3]; exact kmineA_resume _ _ _ hk'' hkow1 (hr2.trans hrm)) (Nat.le_of_eq _hcm1.conts.size.symm)
        _hcm1.conts.2.2.2)
        hcm.conts.kmineA hct3 (by rw [← hS3]; exact _hcm1.conts.2.2.2)⟩, hmf⟩
    · have hba : b ≠ a := fun e => (hO w hw y a hy).2 (.code f0)
        (List.mem_append_right _ (by rw [hcf, hrf]; simp)) l0
        ((cellOf_code f0 l0 a).mpr (e ▸ hbc))
      refine ⟨?_, by rw [hkept, h3kept]⟩
      rw [hheap, storeCell_heap]
      simp [hba, h3heap]
    · rcases hT4 w hw with rfl | rfl | h
      · exact .inl ⟨.code f0, hIn _ (hLW _ (List.mem_cons_self ..)), y,
          (cellOf_code f0 y a).mpr ((cellOf_code _ y a).mp hy)⟩
      · exact .inl ⟨.code f, by rw [hfr]; exact List.mem_append_left _ (List.mem_cons_self ..), y,
          (cellOf_code f y a).mpr (hf1c ▸ (cellOf_code f1 y a).mp hy)⟩
      · exact .inl ⟨w, hIn w h, y, hy⟩
    · obtain ⟨h1, h2⟩ := hcap3 a ha
      obtain ⟨h3, h4⟩ := hkc4 a h2
      exact ⟨keeps_trans h1 h3, h4⟩
  have hne0 : n0 ≠ bd0.entry := fun e => hfrag0.entry _ _ hblk0 (by
    show bd0.entry ∈ blk0.term.kind.succs
    rw [← e]; exact hn1)
  -- The frames of `s4` below the clause frame of `j`.
  have hfrJ : s4.frames = .code { f0 with pending := none, chain := false, block := n0, stmt := 0 } ::
      .clause j :: .code gj :: (Qv ++ .handle i c o :: .code f1 :: .clause k :: .code g :: fs) := by
    rw [hxs, hQe, hQt]; simp
  have hS4 : ∀ w ∈ SFrame.clause j :: (N' ++ (rj.frames ++ .code gj ::
      (Qv ++ .handle i c o :: .code f1 :: .clause k :: .code g :: fs))),
      w ∈ s4.frames ∨ w ∈ contFrames s4 := by
    intro w hw
    rw [hfrJ, hc4, hNj]
    simp only [List.mem_cons, List.mem_append] at hw ⊢
    grind
  have hlk4 : ∀ w ∈ SFrame.clause j :: (N' ++ (rj.frames ++ .code gj ::
      (Qv ++ .handle i c o :: .code f1 :: .clause k :: .code g :: fs))), ∀ (y : LocalId) (x : Addr),
      w.cellOf y = some x → LinKeepAt s3 s4 x := fun _ _ _ _ _ => linKeepAt_of_eq hli
  have hgJ : ∀ w ∈ SFrame.code gj :: (Qv ++ .handle i c o :: .code f1 :: .clause k :: .code g :: fs),
      w ∈ SFrame.clause j :: (N' ++ (rj.frames ++ .code gj ::
        (Qv ++ .handle i c o :: .code f1 :: .clause k :: .code g :: fs))) := by
    intro w hw
    simp only [List.mem_cons, List.mem_append] at hw ⊢
    grind
  have hpJ : ∀ w ∈ SFrame.code f0j :: (Q0 ++ .handle ij cj oj :: .code gj ::
      (Qv ++ .handle i c o :: .code f1 :: .clause k :: .code g :: fs)),
      w ∈ SFrame.clause j :: (N' ++ (rj.frames ++ .code gj ::
        (Qv ++ .handle i c o :: .code f1 :: .clause k :: .code g :: fs))) := by
    intro w hw
    rw [hrfj]
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hw ⊢
    grind
  have hNJ : ∀ w ∈ N' ++ rj.frames ++ .code gj ::
      (Qv ++ .handle i c o :: .code f1 :: .clause k :: .code g :: fs),
      w ∈ SFrame.clause j :: (N' ++ (rj.frames ++ .code gj ::
        (Qv ++ .handle i c o :: .code f1 :: .clause k :: .code g :: fs))) := by
    intro w hw
    simp only [List.mem_cons, List.mem_append] at hw ⊢
    grind
  have hct4 : s3.conts.size ≤ s4.conts.size := Nat.le_of_eq hcm.conts.size.symm
  have hob4 : OthersHoldB s3 s4 := othersHoldB_store' hown3
    (.inl ⟨_, by rw [h3fr]; exact List.mem_cons_self .., l0, (cellOf_code f0 l0 b).mpr hbc⟩)
    (fun _ hb' => (schedView_forkHeld (h3sv.trans _hcm1.1).symm _ hb').ne_run hO
      (List.mem_append_right _ (by rw [hcf, hrf]; simp)) ((cellOf_code f0 l0 b).mpr hbc))
    (fun x hx => by rw [hheap, storeCell_heap]; simp [Ne.symm hx]) (by fork_held)
  have hwj4 := waits_keep (hob := hob4) gj _ _ hwjN (fun w hw => hkx w (hgJ w hw)) hkc4 h4.ksz h4.own
    (fun w hw => hS4 w (hgJ w hw)) (fun w hw => hlk4 w (hgJ w hw)) hct4 hcm.scopesLe
  have hcgj4 := chain_keep (hob := hob4) _ gj.body gj.henv hcgjN
    (fun w hw => hkx w (hgJ w (List.mem_cons_of_mem _ hw))) hkc4 h4.ksz h4.own
    (fun w hw => hS4 w (hgJ w (List.mem_cons_of_mem _ hw)))
    (fun w hw => hlk4 w (hgJ w (List.mem_cons_of_mem _ hw))) hct4 hcm.nextId
    (fun _ _ h => h.keep hcm.conts) hcm.scopesLe (fun h => h.of_eq hcm.rootOf)
  have hpkj4 := parked_keep (hob := hob4) f0j _ vkj hpkjN (fun w hw => hkx w (hpJ w hw)) hkc4 h4.ksz h4.own
    (fun w hw => hS4 w (hpJ w hw)) (fun w hw => hlk4 w (hpJ w hw)) hct4 hcm.scopesLe
    (hfk := fun _ _ _ h => h.keep hcm.conts)
  have hcqj4 := hcqjN.keep (hob := hob4) (fun w hw => hkx w (hpJ w (List.mem_cons_of_mem _ hw))) hkc4 h4.ksz
    h4.own (fun w hw => hS4 w (hpJ w (List.mem_cons_of_mem _ hw)))
    (fun w hw => hlk4 w (hpJ w (List.mem_cons_of_mem _ hw))) hct4 hcm.nextId
    (fun _ _ h => h.keep hcm.conts) hcm.scopesLe (fun h => h.of_eq hcm.rootOf) hcm.simsLe
    (fun _ _ _ h => h.keep hcm.conts)
  have hWj4 := NestW.keep (hob := hob4) n0' hWjN (fun w hw => hkx w (hNJ w hw)) hkc4 h4.ksz h4.own
    (fun w hw => hS4 w (hNJ w hw)) (fun w hw => hlk4 w (hNJ w hw)) hcm.conts.grow hcm.nextId
    hcm.scopesLe (.inl hcm.rootOf) hcm.simsLe
  -- The record of `j` in `s4`.
  have hjI : j ∈ ids := by rw [hidsj]; exact List.mem_cons_self
  obtain ⟨r3, hr3, ef3, em3, es3⟩ := hgo.2.1 j rj hkj (.inr hjI)
  obtain ⟨r4, hr4, ef4, em4, es4⟩ := hcm.conts.2.1 j r3 hr3
  have hOI4 : OwnedIds s4 ids := by
    have h1 : OwnedIds { s1 with frames := .code f1 :: ws } ids := fun x hx r' hr' => by
      exact (hkow.2.keep hcs2) x hx r' hr'
    have h3 : OwnedIds s3 ids := by
      rw [← hS3]
      intro x hx r' hr'
      rw [resumeState_conts] at hr'
      have hxk : x ≠ k := Nat.ne_of_lt (hki x hx)
      simp only [hxk, false_and, ↓reduceIte] at hr'
      exact h1 x hx r' hr'
    exact h3.keep hcm.conts
  have hst4 : r4.st = .fresh := by
    have h3 : r3.st = .fresh := by
      rcases es3 with e | ⟨hne, -⟩
      · rw [e, hstj]
      · exact absurd hstj hne
    rcases es4 with e | ⟨hne, -⟩
    · rw [e, h3]
    · exact absurd h3 hne
  have hr4f : r4.frames = rj.frames := ef4.trans ef3
  have hbdj : bdj = bd0 := by rw [hb0] at hbj; exact (Option.some.inj hbj).symm
  subst bdj
  have hpn : pendNext f0 = n0 := by simp [pendNext, hpend0]
  have hnres : ∀ ko arg dest n u, blk0.term.kind ≠ .Resume ko arg dest n u := by
    rw [hterm0]; intro _ _ _ _ _ h; cases h
  refine ⟨⟨⟨⟨{ f0 with pending := none, chain := false, block := n0, stmt := 0 }, _, bd0, j, r4, f0j,
    Q0, ij, cj, oj, gj, _, vkj, N', ids', n0', hfrJ, rfl, hB0, hb0,
    ⟨hb0, hrg, ⟨bd0.blocks[n0], t, t', Array.getElem?_eq_getElem hnl, ht, ht', hncl,
      Nat.zero_le _, ?_⟩, htys, noGuard_start rfl⟩, rfl, ?_, .inl hne0,
    fun p hp => Nat.lt_of_lt_of_le (hid0 p hp) (Nat.le_trans hnid3 hcm.nextId), hwo0, ?_,
    .inl (by rw [← hpn]; exact hprej), hwj4, hhej, hcgj4, hr4, hst4, .inl (em4.trans (em3.trans hmj)),
    hr4f.trans hrfj, by rw [hc4, hNj, hr4f], ?_,
    .inl ⟨hpkj4, fun p hp => Nat.lt_of_lt_of_le (hidj p hp) (Nat.le_trans hnid3 hcm.nextId)⟩,
    hcqj4, hclj, hQuj, fun h => absurd h.1 hne0, fun h => absurd h hnm, by rw [hr4f]; exact hWj4,
    hnkj, hjlt, ?_, hOI4 j hjI r4 hr4,
    fun x hx => hOI4 x (by rw [hidsj]; exact List.mem_cons_of_mem _ hx)⟩, ?_⟩, hOS⟩, ?_⟩
  · simp only [stmtsOps, stmtsInit, List.take_zero, List.flatMap_nil]
    exact h4
  · have hmV : ∀ w ∈ Q ++ .handle i c o :: .code g :: fs, w ∈ SFrame.clause j :: .code gj ::
        (Qv ++ .handle i c o :: .code f1 :: .clause k :: .code g :: fs) := fun w hw => by
      have h := hmem3 w hw
      rw [hQe, hQt] at h; simpa using h
    exact views_keep (viewsOk_mono (hvw0 bd0 hb0) hmV) rfl (fun x a hx => .inl ⟨x, hx⟩)
      (fun w hw y a hy => (hkx w (by
        simp only [List.mem_cons, List.mem_append] at hw ⊢; grind) y a hy).1) hkc4 fun _ => hob4
  · rw [hc4, hNj, List.append_assoc]
    exact pairwise_sameCells (CellsEq.cons (x := .code f0) (fun _ => ⟨rfl, rfl⟩)
      (forall₂_sameCells_refl _)) hdJ
  · -- The other records are settled.
    intro x r' hxj hxn hr' ho
    obtain ⟨r3', hr3', hs3⟩ := hcm.conts.back hr'
    refine Settled.keep ?_ hs3
    have hcur3 : s3.cur = s.cur := by rw [← hS3]; exact hcs2.2.2.2
    have ho3 := hs3.rel_back ho (hcm.conts.2.2.2.trans hcur3)
    have hr3'' := hr3'
    rw [← hS3, resumeState_conts] at hr3''
    split at hr3''
    · cases hr3''
      exact settled_of_nil (fun e => by cases e) rfl (hr2.trans hrm)
    · rename_i hn
      have hxk : x ≠ k := fun e => hn ⟨e, lt_of_getElem? hk''⟩
      obtain ⟨r0, hr0, hs0⟩ := hcs2.back hr3''
      refine Settled.keep (hoth x r0 hxk ?_ hr0 (hs0.rel_back ho3 rfl)) hs0
      rw [hidsj]
      intro h
      rcases List.mem_cons.mp h with h | h
      · exact hxj h
      · exact hxn h
  · -- The continuation local of `f0` holds `j`.
    intro hN'
    obtain ⟨⟨kl, t0, a, hkl, hca, hva⟩, hnbj, hprj⟩ := hkncj hN'
    have hnt := (hnbj.2.2.2 f0.block blk0 hprj hblk0).2 hnres
    rw [hterm0] at hnt
    obtain ⟨-, -, -, -, -, hdst⟩ := hnt
    have hlk : l0 ≠ kl := hdst kl t0 hkl
    have hab : a ≠ b := fun e => hlk (h1.distinct l0 kl b hbc (e ▸ hca))
    refine ⟨⟨kl, t0, a, hkl, hca, ?_⟩, hnbj, ?_, hnm, hntm⟩
    · have h3 := keeps_kont (hbelow (.code f0) (List.mem_cons_self ..) kl a
        ((cellOf_code f0 kl a).mpr hca)).1 hva
      rw [hheap, storeCell_heap]
      simp [Ne.symm hab, h3]
    · have hpr := ((hnbj.2.2.2 f0.block blk0 hprj hblk0).2 hnres).1 n0
        (by rw [hterm0]; simp [TermKind.normalSuccs])
      exact hpr
  · -- The schedule does not change.
    refine ⟨hcm.1.trans (h3sv.trans _hcm1.1), ?_⟩
    have hlt' : f0.block < n0 := by rw [← hpn]; exact hltj
    rw [hfl4 hlt', h3flow, _hcm1.2.1]
  · -- No timeout fires: no frame below the clause frame of `j` is a timeout mark.
    rintro s' ⟨x, th, pre, rest, hfr4, hpu, -, -⟩
    rw [hfrJ] at hfr4
    match pre, hfr4, hpu with
    | [], e, _ => simp at e
    | [_], e, _ => simp at e
    | [_, _], e, _ => simp at e
    | _ :: _ :: _ :: pre', e, hpu =>
      simp only [List.cons_append, List.cons.injEq] at e
      exact chain_noTm hntm _ _ gj.body gj.henv (Nat.le_refl _) hcgj4 pre' rest x th e.2.2.2
        (fun w hw => hpu w (by simp [hw]))

end Weft.Safety
