/-
Live linear values in an unwinding: the machine steps (Track M, M10 stage U5f.4).

A cell of a frame of an unwinding can hold a live linear value of `LinV`: a flat struct
whose record is live and has the flag "has `on abort`". The unwinder takes such a value
out of its cell (`extractLinear` gives `.moved` and the value), sets its record to
aborted (`abortFound`) and puts the value on the abort list of an unwinding, which runs
its `on abort` function later. The lemmas of this file give these machine steps:

* `run_extractLinear_lin`: the extraction of a `LinV` value;
* `run_abortFound_live`: `abortFound` of live values with distinct ids;
* `run_unwindLoop`: the loop of `UnwindExit` and of `unwindFrame` over the own cells of
  a frame, whose cells hold values of `NoLinT` or of `LinV`.
-/
import Weft.Safety.Unwind

namespace Weft.Safety

open Weft.Sem Weft.IR

/-- A loop over a list with an accumulator that grows by a function of each element, and
an invariant that can read the rest of the list. -/
theorem run_forIn_rest_accG {α β} (xs : List α) (b : β) (F : α → β → M (ForInStep β))
    (g : α → State → State) (k : α → β → β) (P : List α → State → Prop)
    (hF : ∀ a ys s b, P (a :: ys) s →
      StateT.run (ExceptT.run (F a b)) s = (.ok (.yield (k a b)), g a s))
    (hP : ∀ a ys s, P (a :: ys) s → P ys (g a s)) (s : State) (hs : P xs s) :
    StateT.run (ExceptT.run (forIn xs b F)) s =
      (.ok (xs.foldl (fun b a => k a b) b), xs.foldl (fun s a => g a s) s) := by
  induction xs generalizing s b with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.forIn_cons, run_bind, hF a xs s b hs, List.foldl_cons]
    exact ih _ _ (hP a xs s hs)

/-- The extraction of a live linear struct whose record is live: the cell gets `.moved`,
and the value is found. The state does not change. -/
theorem run_extractLinear_lin {t : State} {a : AdtId} {fs : List Val} {n : Nat} {fl : Bool}
    (hl : t.lins[n]? = some (.live, fl)) :
    StateT.run (ExceptT.run (extractLinear (.strct a fs (some n)))) t =
      (.ok (.moved, [.strct a fs (some n)]), t) := by
  have : ∀ f, StateT.run (ExceptT.run (extractLinear.go (f + 1) (.strct a fs (some n)))) t =
      (.ok (.moved, [.strct a fs (some n)]), t) := by
    intro f
    simp only [extractLinear.go, run_bind, run_get, hl]
    rfl
  exact this 99999

/-- The extraction of a linear struct whose record is not live and whose fields have no
linear id (U5f.4d): nothing is found, and the value stays. -/
theorem run_extractLinear_dead {t : State} {a : AdtId} {fs : List Val} {n : Nat} {st : LinSt}
    {fl : Bool} (hl : t.lins[n]? = some (st, fl)) (hst : st ≠ .live)
    (hf : NoLin (.strct a fs none)) :
    StateT.run (ExceptT.run (extractLinear (.strct a fs (some n)))) t =
      (.ok (.strct a fs (some n), []), t) := by
  have hb : (some st == some LinSt.live) = false := by
    cases st <;> first | rfl | exact absurd rfl hst
  have key : ∀ f, flatDepth < f + 1 →
      StateT.run (ExceptT.run (extractLinear.go (f + 1) (.strct a fs (some n)))) t =
        (.ok (.strct a fs (some n), []), t) := by
    intro f hlt
    have hn := run_extractLinear_noLin flatDepth (f + 1) _ t hf hlt
    simp only [extractLinear.go] at hn ⊢
    simp only [run_bind, run_get, hl, Option.map_some, hb, Bool.false_eq_true, ↓reduceIte] at hn ⊢
    revert hn
    generalize (ExceptT.run (forIn fs ((#[] : Array Val), ([] : List Val)) fun x __s => do
      let __x ← extractLinear.go f x
      pure (ForInStep.yield (__s.fst.push __x.fst, __s.snd ++ __x.snd)))).run t = R
    rcases R with ⟨_ | p, s'⟩
    · intro h; cases h
    · change ((Except.ok (Val.strct a p.1.toList none, p.2), s') : Except _ _ × State) = _ →
        ((Except.ok (Val.strct a p.1.toList (some n), p.2), s') : Except _ _ × State) = _
      intro h
      simp only [Prod.mk.injEq, Except.ok.injEq, Val.strct.injEq, true_and, and_true] at h ⊢
      exact h
  exact key (deepFuel - 1) (by decide)

theorem eq_live_of_beq {o : Option LinSt} (h : (o == some LinSt.live) = true) :
    o = some .live := by
  rcases o with _ | st
  · cases h
  · cases st <;> first | rfl | cases h

/-- The value that the unwinder finds in the cell at `a` of state `S`: a struct with a
live linear id, a live task handle (stage X3), or nothing (a struct whose record is not
live is dropped, U5f.4d). -/
def foundAt (S : State) (a : Addr) : List Val :=
  match S.heap[a]? with
  | some (some (.strct x fs (some n))) =>
    if S.lins[n]?.map (·.1) == some LinSt.live then [.strct x fs (some n)] else []
  | some (some (.task t)) =>
    if S.tasks[t]?.map (·.handle) == some LinSt.live then [.task t] else []
  | _ => []

/-- The tasks of the handles that the unwinder drops with the cell at `a` of state `S`
(stage X3): the handle in the cell, if it is not live. -/
def dropTsk (S : State) (a : Addr) : List Nat :=
  match S.heap[a]? with
  | some (some (.task t)) =>
    if S.tasks[t]?.map (·.handle) == some LinSt.live then [] else [t]
  | _ => []

theorem foundAt_noLin {S : State} {a : Addr} {v : Val}
    (hv : S.heap[a]? = some (some v)) (hn : NoLinT flatDepth v) : foundAt S a = [] := by
  unfold foundAt; rw [hv]
  cases v with
  | strct x fs l =>
    have : l = none := hn.1
    subst this; rfl
  | task t => exact absurd rfl (hn.notTask t)
  | _ => rfl

theorem dropTsk_nil {S : State} {a : Addr} (h : ∀ t, S.heap[a]? ≠ some (some (.task t))) :
    dropTsk S a = [] := by
  unfold dropTsk; split
  · rename_i t e; exact absurd e (h t)
  · rfl

theorem foundAt_lin {env : Env} {S : State} {a : Addr} {v : Val}
    (hv : S.heap[a]? = some (some v)) (hl : LinV env S v) : foundAt S a = [v] := by
  obtain ⟨x, fs, n, ks, rfl, -, -, hn, -⟩ := hl
  unfold foundAt; rw [hv]; simp only [hn, Option.map_some]; rfl

theorem foundAt_dead {S : State} {a : Addr} {v : Val}
    (hv : S.heap[a]? = some (some v)) (hd : DeadV S v) : foundAt S a = [] := by
  obtain ⟨x, fs, n, st, rfl, -, hn, hst⟩ := hd
  unfold foundAt; rw [hv]
  have : (some st == some LinSt.live) = false := by
    cases st <;> first | rfl | exact absurd rfl hst
  simp only [hn, Option.map_some, this]; rfl

theorem foundAt_none {S : State} {a : Addr} (hv : ∀ v, S.heap[a]? ≠ some (some v)) :
    foundAt S a = [] := by
  unfold foundAt
  cases e : S.heap[a]? with
  | none => rfl
  | some o =>
    cases o with
    | none => rfl
    | some v => exact absurd e (hv v)

theorem foldl_append_found (h : State) (xs : List Addr) (b : List Val) :
    xs.foldl (fun b a => b ++ foundAt h a) b = b ++ xs.flatMap (foundAt h) := by
  induction xs generalizing b with
  | nil => simp
  | cons a xs ih => simp only [List.foldl_cons, ih, List.flatMap_cons, List.append_assoc]

/-- The table of linear records after the abort of the values `L`: the record of each
linear id of `L` is aborted, with its flag. -/
def abortLins (ls : Array (LinSt × Bool)) : List Val → Array (LinSt × Bool)
  | [] => ls
  | v :: L => abortLins (match linIdOf v with
      | some n => ls.set! n (.aborted, true)
      | none => ls) L

theorem abortLins_other (ls : Array (LinSt × Bool)) (L : List Val) (m : Nat)
    (hm : ∀ v ∈ L, linIdOf v ≠ some m) : (abortLins ls L)[m]? = ls[m]? := by
  induction L generalizing ls with
  | nil => rfl
  | cons v L ih =>
    unfold abortLins
    rw [ih _ fun w hw => hm w (List.mem_cons_of_mem _ hw)]
    cases e : linIdOf v with
    | none => rfl
    | some n =>
      have hne : n ≠ m := fun e' => hm v (List.mem_cons_self ..) (by rw [e, e'])
      simp only [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_ne hne]

theorem abortLins_size (ls : Array (LinSt × Bool)) (L : List Val) :
    (abortLins ls L).size = ls.size := by
  induction L generalizing ls with
  | nil => rfl
  | cons v L ih =>
    unfold abortLins
    rw [ih]
    cases linIdOf v with
    | none => rfl
    | some n => simp

/-- The abort of values whose records have the flag keeps the flag of each record. -/
theorem abortLins_flag (ls : Array (LinSt × Bool)) (L : List Val) (m : Nat) (e : LinSt × Bool)
    (hm : ls[m]? = some e) (hfl : ∀ v ∈ L, ∀ n, linIdOf v = some n → ∃ st, ls[n]? = some (st, true)) :
    ∃ st, (abortLins ls L)[m]? = some (st, e.2) := by
  induction L generalizing ls e with
  | nil => exact ⟨e.1, hm⟩
  | cons v L ih =>
    unfold abortLins
    cases ev : linIdOf v with
    | none => exact ih ls e hm fun w hw => hfl w (List.mem_cons_of_mem _ hw)
    | some n =>
      obtain ⟨stn, hn⟩ := hfl v (List.mem_cons_self ..) n ev
      have hfl' : ∀ w ∈ L, ∀ n', linIdOf w = some n' →
          ∃ st, (ls.set! n (.aborted, true))[n']? = some (st, true) := by
        intro w hw n' hn'
        obtain ⟨st, hst⟩ := hfl w (List.mem_cons_of_mem _ hw) n' hn'
        simp only [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
        split
        · rename_i e'; subst e'
          have : n < ls.size := lt_of_lins? hn
          simp [this]
        · exact ⟨st, hst⟩
      by_cases e' : n = m
      · subst e'
        have hlt : n < ls.size := lt_of_lins? hm
        have h1 : (ls.set! n (.aborted, true))[n]? = some (.aborted, true) := by
          simp [Array.set!_eq_setIfInBounds, hlt]
        rw [hm] at hn; cases hn
        dsimp only
        obtain ⟨st, hst⟩ := ih _ _ h1 hfl'
        exact ⟨st, hst⟩
      · have h1 : (ls.set! n (.aborted, true))[m]? = some e := by
          simp only [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_ne e']; exact hm
        dsimp only
        exact ih _ _ h1 hfl'

/-- The ids of a list of values: each value has a linear id, and no two have the same
id, or it is a task handle (stage X3). -/
def LiveIds (t : State) (L : List Val) : Prop :=
  (∀ v ∈ L, (∃ x fs n, v = .strct x fs (some n) ∧ t.lins[n]? = some (.live, true)) ∨
      ∃ k, v = .task k) ∧
    L.Pairwise fun v w => linIdOf v = none ∨ linIdOf v ≠ linIdOf w

/-- What `abortFound` does with the values `L` (stage X3), with the table of tasks `ts` and
the list of dropped handles `D`: the values whose `on abort` runs, the new table and the new
list. The handle of a live task becomes aborted; a handle that is not live is dropped. -/
def abRun (ts : Array Weft.Sem.Task) (D : List Nat) :
    List Val → List Val × Array Weft.Sem.Task × List Nat
  | [] => ([], ts, D)
  | .task k :: L =>
    if ts[k]?.map (·.handle) == some LinSt.live then
      let r := abRun (ts.modify k fun x => { x with handle := .aborted }) D L
      (.task k :: r.1, r.2)
    else abRun ts (k :: D) L
  | v :: L => let r := abRun ts D L; (v :: r.1, r.2)

theorem abRun_strct (ts : Array Weft.Sem.Task) (D : List Nat) (x : AdtId) (fs : List Val)
    (n : Option Nat) (L : List Val) : abRun ts D (.strct x fs n :: L) =
      (.strct x fs n :: (abRun ts D L).1, (abRun ts D L).2) := rfl

theorem abRun_task (ts : Array Weft.Sem.Task) (D : List Nat) (k : Nat) (L : List Val) :
    abRun ts D (.task k :: L) =
      if ts[k]?.map (·.handle) == some LinSt.live then
        (.task k :: (abRun (ts.modify k fun x => { x with handle := .aborted }) D L).1,
          (abRun (ts.modify k fun x => { x with handle := .aborted }) D L).2)
      else abRun ts (k :: D) L := rfl

/-- Each value that `abortFound` gives back is a value of its list. -/
theorem abRun_sub (ts : Array Weft.Sem.Task) (D : List Nat) (L : List Val) :
    ∀ v ∈ (abRun ts D L).1, v ∈ L := by
  induction L generalizing ts D with
  | nil => intro v h; exact h
  | cons w L ih =>
    have key : ∀ (ts : Array Weft.Sem.Task) (D : List Nat),
        ∀ v ∈ w :: (abRun ts D L).1, v ∈ w :: L := by
      intro ts D v h
      rcases List.mem_cons.mp h with rfl | h
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (ih _ _ v h)
    cases w with
    | task k =>
      rw [abRun_task]
      split
      · exact key _ _
      · intro v h; exact List.mem_cons_of_mem _ (ih _ _ v h)
    | _ => exact key _ _

/-- `abortFound` changes only the handles of the tasks of its list. -/
theorem abRun_tasks (ts : Array Weft.Sem.Task) (D : List Nat) (L : List Val) (j : Nat) :
    (abRun ts D L).2.1[j]? = ts[j]? ∨ (.task j ∈ L ∧
      (abRun ts D L).2.1[j]? = (ts[j]?).map fun x => { x with handle := .aborted }) := by
  induction L generalizing ts D with
  | nil => exact .inl rfl
  | cons w L ih =>
    have key : ∀ (D : List Nat), (abRun ts D L).2.1[j]? = ts[j]? ∨ (.task j ∈ w :: L ∧
        (abRun ts D L).2.1[j]? = (ts[j]?).map fun x => { x with handle := .aborted }) := fun D =>
      (ih ts D).imp id fun h => ⟨List.mem_cons_of_mem _ h.1, h.2⟩
    cases w with
    | task k =>
      rw [abRun_task]
      split
      · dsimp only
        have hm := ih (ts.modify k fun x => { x with handle := .aborted }) D
        rw [Array.getElem?_modify] at hm
        by_cases e : k = j
        · subst e
          simp only [↓reduceIte, Option.map_map] at hm
          refine .inr ⟨List.mem_cons_self .., ?_⟩
          rcases hm with hm | hm
          · exact hm
          · exact hm.2
        · simp only [e, ↓reduceIte] at hm
          exact hm.imp id fun h => ⟨List.mem_cons_of_mem _ h.1, h.2⟩
      · exact key _
    | _ => exact key _

theorem run_unwindLin_live (env : Env) {t : State} {x : AdtId} {fs : List Val} {n : Nat}
    (hn : t.lins[n]? = some (.live, true)) :
    StateT.run (ExceptT.run (unwindLin env (.strct x fs (some n)))) t =
      (.ok true, { t with lins := t.lins.set! n (.aborted, true) }) := by
  simp only [unwindLin, run_bind, run_get, hn, run_modify, run_pure]

theorem run_unwindLin_task (env : Env) (t : State) (k : Nat) :
    StateT.run (ExceptT.run (unwindLin env (.task k))) t =
      if (t.tasks[k]?.map (·.handle) == some LinSt.live) = true then
        (.ok true, { t with tasks := t.tasks.modify k fun x => { x with handle := .aborted } })
      else (.ok false, t) := by
  simp only [unwindLin, run_bind, run_get]
  split
  · simp only [run_bind, run_modify, run_pure]
  · simp only [run_pure]

theorem toList_foldl_push (L : List Val) (arr : Array Val) :
    (L.foldl (fun b a => b.push a) arr).toList = arr.toList ++ L := by
  induction L generalizing arr with
  | nil => simp
  | cons v L ih => simp only [List.foldl_cons, ih, Array.toList_push, List.append_assoc,
      List.singleton_append]

/-- `abortFound` of live linear structs with distinct ids, whose records have the flag, and
of task handles (`abRun`): each record becomes aborted, and the values are returned (their
`on abort` runs later). -/
theorem run_abortFound_live (env : Env) (t : State) (L : List Val) (hL : LiveIds t L) :
    StateT.run (ExceptT.run (abortFound env L)) t =
      (.ok (abRun t.tasks t.droppedTasks L).1, { t with
        lins := abortLins t.lins L, tasks := (abRun t.tasks t.droppedTasks L).2.1
        droppedTasks := (abRun t.tasks t.droppedTasks L).2.2 }) := by
  suffices H : ∀ (L : List Val) (t : State) (b : Array Val), LiveIds t L →
      StateT.run (ExceptT.run (do
        let r ← forIn L b fun v live => do
          let b ← unwindLin env v
          if b = true then pure (ForInStep.yield (live.push v))
          else do dropVal v; pure (ForInStep.yield live)
        pure r.toList : M (List Val))) t =
      (.ok (b.toList ++ (abRun t.tasks t.droppedTasks L).1), { t with
        lins := abortLins t.lins L, tasks := (abRun t.tasks t.droppedTasks L).2.1
        droppedTasks := (abRun t.tasks t.droppedTasks L).2.2 }) by
    unfold abortFound
    exact H L t #[] hL
  intro L
  induction L with
  | nil => intro t b _; simp only [List.forIn_nil, run_bind, run_pure, abRun, List.append_nil, abortLins]
  | cons v L ih =>
    intro t b ⟨hl, hp⟩
    have hp1 := List.pairwise_cons.mp hp
    simp only [List.forIn_cons]
    rcases hl v (List.mem_cons_self ..) with ⟨x, fs, n, rfl, hn⟩ | ⟨k, rfl⟩
    · have hL' : LiveIds { t with lins := t.lins.set! n (.aborted, true) } L := by
        refine ⟨fun w hw => ?_, hp1.2⟩
        rcases hl w (List.mem_cons_of_mem _ hw) with ⟨x', fs', n', rfl, hn'⟩ | h
        · refine .inl ⟨x', fs', n', rfl, ?_⟩
          have hne : n ≠ n' := fun e => (hp1.1 _ hw).elim (fun h => by cases h)
            (fun h => h (by rw [e]; rfl))
          show (t.lins.set! n (.aborted, true))[n']? = _
          simp only [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_ne hne]
          exact hn'
        · exact .inr h
      have := ih _ (b.push (.strct x fs (some n))) hL'
      simp only [run_bind] at this
      simp only [run_bind, run_unwindLin_live env hn, run_pure, ↓reduceIte]
      refine this.trans ?_
      rw [abRun_strct, Array.toList_push, List.append_assoc]
      rfl
    · have hL' : ∀ (ts : Array Weft.Sem.Task) (D : List Nat),
          LiveIds { t with tasks := ts, droppedTasks := D } L := fun ts D =>
        ⟨fun w hw => hl w (List.mem_cons_of_mem _ hw), hp1.2⟩
      rw [abRun_task]
      by_cases hh : (t.tasks[k]?.map (·.handle) == some LinSt.live) = true
      · have := ih _ (b.push (.task k)) (hL' (t.tasks.modify k fun x => { x with handle := .aborted })
          t.droppedTasks)
        simp only [run_bind] at this
        simp only [run_bind, run_unwindLin_task, hh, run_pure, ↓reduceIte]
        refine this.trans ?_
        rw [Array.toList_push, List.append_assoc]
        rfl
      · have := ih _ b (hL' t.tasks (k :: t.droppedTasks))
        simp only [run_bind] at this
        simp only [run_bind, run_unwindLin_task, hh, run_pure, Bool.false_eq_true, ↓reduceIte,
          run_dropVal_task]
        exact this

/-- A flat value in a cell owns no buffer. -/
theorem bufsAt_flat {h : Array (Option Val)} {a : Addr} {v : Val} (hv : h[a]? = some (some v))
    (hf : Flat v) : bufsAt h a = [] := by
  unfold bufsAt; simp only [hv, flat_tree h hf, Option.getD_some]

/-- The unwinder takes the value of a cell of an unwinding apart: a value of `NoLinT`
stays and its buffers are freed; a value of `LinV` or a live task handle is found and the
cell gets `.moved`, which frees nothing; a handle that is not live is dropped. -/
theorem cell_extract_drop {env : Env} {S t : State} {a : Addr} {v : Val} (hown : OwnInv S)
    (hc : IsCell S a) (hv : t.heap[a]? = some (some v)) (ht : t.heap[a]? = S.heap[a]?)
    (hsame : SameAt S.heap t.heap (bufsAt S.heap a)) (hl : t.lins = S.lins)
    (hts : t.tasks = S.tasks) (hu : CellU env S v) :
    ∃ r, StateT.run (ExceptT.run (extractLinear v)) t = (.ok (r, foundAt S a), t) ∧
      StateT.run (ExceptT.run (dropVal r)) t = (.ok (), { (dropAt S.heap a).foldl freeState t with
        droppedTasks := dropTsk S a ++ t.droppedTasks }) := by
  have hv0 : S.heap[a]? = some (some v) := ht ▸ hv
  have hnd0 : (∀ t, v ≠ .task t) → dropTsk S a = [] := fun h =>
    dropTsk_nil fun t e => h t (by rw [hv0] at e; cases e; rfl)
  have hdt : ∀ (xs : List Addr) (t : State), (xs.foldl freeState t).droppedTasks = t.droppedTasks := by
    intro xs
    induction xs with
    | nil => intro t; rfl
    | cons a xs ih => intro t; exact ih _
  have hself : ∀ (xs : List Addr), { xs.foldl freeState t with
      droppedTasks := [] ++ t.droppedTasks } = xs.foldl freeState t := fun xs => by
    rw [List.nil_append, ← hdt xs t]
  rcases hu with hn | hlv
  · rw [hnd0 hn.notTask, hself]
    obtain ⟨hbt, hnd⟩ := dropCell_free S t a v hown hc hv ht hsame hn.notTask
    refine ⟨v, ?_, run_dropVal_free v t _ hbt hnd⟩
    rw [foundAt_noLin hv0 hn]
    exact run_extractLinear_cell hown hc hv ht hsame hn
  rcases hlv with hlv | hdv | ⟨k, rfl, -⟩
  · rw [hnd0 hlv.notTask, hself]
    have hfl := hlv.flat
    have hf0 := foundAt_lin hv0 hlv
    obtain ⟨x, fs, n, ks, rfl, -, -, hn, -⟩ := hlv
    refine ⟨.moved, ?_, ?_⟩
    · rw [hf0]; exact run_extractLinear_lin (by rw [hl]; exact hn)
    · rw [dropAt_nil (bufsAt_flat hv0 hfl), run_dropVal_flat _ _ flat_moved]; rfl
  · rw [hnd0 hdv.notTask, hself]
    have hfl := hdv.flat
    have hf0 := foundAt_dead hv0 hdv
    obtain ⟨x, fs, n, st, rfl, hnl, hn, hst⟩ := hdv
    refine ⟨.strct x fs (some n), ?_, ?_⟩
    · rw [hf0]; exact run_extractLinear_dead (by rw [hl]; exact hn) hst hnl
    · rw [dropAt_nil (bufsAt_flat hv0 hfl), run_dropVal_flat _ _ hfl]; rfl
  · -- A task handle (stage X3).
    have hb : bufsAt S.heap a = [] := by
      unfold bufsAt; simp only [hv0, treeDepth, treeBufs, Option.getD_none]
    rw [dropAt_nil hb]
    unfold foundAt dropTsk
    simp only [hv0]
    by_cases hh : (S.tasks[k]?.map (·.handle) == some LinSt.live) = true
    · refine ⟨.moved, ?_, ?_⟩
      · simp only [hh, ↓reduceIte]
        show StateT.run (ExceptT.run (extractLinear.go (99999 + 1) (.task k))) t = _
        simp only [extractLinear.go, run_bind, run_get, hts, hh, ↓reduceIte, run_pure]
      · simp only [hh, ↓reduceIte]; rw [run_dropVal_flat _ _ flat_moved]; rfl
    · refine ⟨.task k, ?_, ?_⟩
      · simp only [hh, Bool.false_eq_true, ↓reduceIte]
        show StateT.run (ExceptT.run (extractLinear.go (99999 + 1) (.task k))) t = _
        simp only [extractLinear.go, run_bind, run_get, hts, hh, Bool.false_eq_true, ↓reduceIte, run_pure]
      · simp only [hh, Bool.false_eq_true, ↓reduceIte]; rfl

theorem mem_foundAt {h : State} {a : Addr} {x : Val} (hx : x ∈ foundAt h a) :
    h.heap[a]? = some (some x) ∧ ((∃ fs y n, x = .strct y fs (some n) ∧
      h.lins[n]?.map (·.1) = some LinSt.live) ∨ ∃ k, x = .task k) := by
  unfold foundAt at hx
  split at hx
  · rename_i y fs n e
    split at hx
    · rename_i hl
      rw [List.mem_singleton] at hx; subst hx
      exact ⟨e, .inl ⟨fs, y, n, rfl, eq_live_of_beq hl⟩⟩
    · cases hx
  · rename_i k e
    split at hx
    · rw [List.mem_singleton] at hx; subst hx
      exact ⟨e, .inr ⟨k, rfl⟩⟩
    · cases hx
  · cases hx

/-- The values that the unwinder finds in distinct cells of `OwnInv` with values of
`NoLinT` or `LinV` are live, with distinct ids. -/
theorem liveIds_found {env : Env} {S t : State} {xs : List Addr} (hown : OwnInv S)
    (hc : ∀ a ∈ xs, IsCell S a) (hnd : xs.Nodup) (hl : t.lins = S.lins)
    (hu : ∀ a ∈ xs, ∀ v, S.heap[a]? = some (some v) → CellU env S v) :
    LiveIds t (xs.flatMap (foundAt S)) := by
  refine ⟨fun v hv => ?_, ?_⟩
  · obtain ⟨a, ha, hx⟩ := List.mem_flatMap.mp hv
    obtain ⟨hva, ⟨fs, y, n, rfl, hlv⟩ | hk⟩ := mem_foundAt hx
    rotate_left
    · exact .inr hk
    rcases hu a ha _ hva with hn | ⟨_, _, n', _, e, -, -, hn', -⟩ | ⟨_, _, n', st, e, -, hn', hst⟩ | ⟨_, e, -⟩
    rotate_right
    · cases e
    · exact absurd hn.1 (by simp)
    · cases e
      exact .inl ⟨y, fs, n, rfl, by rw [hl]; exact hn'⟩
    · cases e
      rw [hn'] at hlv; cases hlv; exact absurd rfl hst
  · rw [List.pairwise_flatMap]
    refine ⟨fun a _ => ?_, ?_⟩
    · unfold foundAt; split
      · split <;> simp
      · split <;> simp
      · simp
    · refine List.Pairwise.imp_of_mem (R := fun a b => a ≠ b) ?_ (List.nodup_iff_pairwise_ne.mp hnd)
      intro a b ha hb hab x hx y hy
      obtain ⟨hxa, ⟨fs, x', n, rfl, -⟩ | ⟨k, rfl⟩⟩ := mem_foundAt hx
      rotate_left
      · exact .inl rfl
      refine .inr fun e => ?_
      obtain ⟨hyb, ⟨gs, y', m, rfl, -⟩ | ⟨k, rfl⟩⟩ := mem_foundAt hy
      rotate_left
      · cases e
      simp only [linIdOf] at e
      cases e
      exact hab (hown.luniq a b n (hc a ha) (hc b hb) (by rw [cellId_some hxa]; rfl)
        (by rw [cellId_some hyb]; rfl))

/-- The loop over the cells to drop, with the handles that it drops (stage X3). -/
theorem foldl_dropTsk (h : Array (Option Val)) (S : State) (xs : List Addr) (t : State) :
    xs.foldl (fun t a => { dropState h t a with droppedTasks := dropTsk S a ++ t.droppedTasks }) t =
      { xs.foldl (dropState h) t with
        droppedTasks := xs.foldl (fun D a => dropTsk S a ++ D) t.droppedTasks } := by
  have key : ∀ (xs : List Addr) (t : State) (D : List Nat),
      xs.foldl (dropState h) { t with droppedTasks := D } =
        { xs.foldl (dropState h) t with droppedTasks := D } := by
    intro xs
    have hf : ∀ (ys : List Addr) (t : State) (D : List Nat),
        ys.foldl freeState { t with droppedTasks := D } =
          { ys.foldl freeState t with droppedTasks := D } := by
      intro ys
      induction ys with
      | nil => intro t D; rfl
      | cons a ys ih => intro t D; exact ih (freeState t a) D
    induction xs with
    | nil => intro t D; rfl
    | cons a xs ih =>
      intro t D
      simp only [List.foldl_cons]
      rw [← ih]
      congr 1
      unfold dropState
      rw [hf]; rfl
  induction xs generalizing t with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.foldl_cons]
    rw [ih]
    dsimp only
    rw [key]

/-- What `abortFound` does with the values in the own cells of frame `f` (stage X3): the
values that go on the abort list, the table of tasks and the dropped handles. -/
def popOut (s : State) (bd : Body) (f : Frame) : List Val × Array Weft.Sem.Task × List Nat :=
  abRun s.tasks ((ownList s bd f).foldl (fun D a => dropTsk s a ++ D) s.droppedTasks)
    ((ownList s bd f).flatMap (foundAt s))

theorem popOut_nil {s : State} {bd : Body} {f : Frame}
    (h : (ownList s bd f).flatMap (foundAt s) = []) : (popOut s bd f).1 = [] := by
  unfold popOut; rw [h]; rfl

/-- The state after the end of the own cells of frame `f` in an unwinding (U5f.4): its
cells are dropped (`endState`), the records of the linear values in them are aborted, the
task handles in them end (`popOut`), and the frames are `fr`. -/
def abortPop (s : State) (bd : Body) (f : Frame) (fr : List SFrame) : State :=
  { s with heap := (endState s (ownList s bd f)).heap, lins := abortLins s.lins ((ownList s bd f).flatMap (foundAt s)), tasks := (popOut s bd f).2.1, droppedTasks := (popOut s bd f).2.2, frames := fr }

/-- `UnwindExit` of a frame on an unwinding, whose cells have values of `NoLinT` or of
`LinV` and that owns no closure cell: the frame ends as at a `Return` (`endState`), the
records of its linear values become aborted, and the values go on the abort list of the
unwinding (U5f.4). -/
theorem run_unwindExitL (env : Env) (bd : Body) (s : State) (f : Frame) (fs : List SFrame)
    (ab : List Val) (after : After) (pre : Bool) (kids : List Nat) (ws : List SFrame)
    (hfr : s.frames = .code f :: .unwind fs ab after pre kids :: ws)
    (hb : env.prog.bodies[f.body]? = some bd) (hfo : f.owned = []) (hown : OwnInv s)
    (hc : ∀ a ∈ ownList s bd f, IsCell s a) (hnd : (ownList s bd f).Nodup)
    (hu : ∀ a ∈ ownList s bd f, ∀ v, s.heap[a]? = some (some v) →
      CellU env s v) :
    StateT.run (ExceptT.run (execTerm env bd .UnwindExit)) s =
      (.ok (), abortPop s bd f
        (.unwind fs (ab ++ (popOut s bd f).1) after pre kids :: ws)) := by
  have ht : TopIs s f := ⟨_, hfr⟩
  unfold execTerm
  simp only [run_bind, run_top s f ht, run_pop s _ _ hfr]
  rw [run_ownCells env _ f bd hb, hfo]
  have hol : (List.range f.cells.size).reverse.filterMap
      (ownPred { s with frames := .unwind fs ab after pre kids :: ws } bd f) = ownList s bd f := rfl
  simp only [hol, List.append_nil]
  rw [run_forIn_rest_accG _ _ _ (fun a t => { dropState s.heap t a with droppedTasks := dropTsk s a ++ t.droppedTasks })
    (fun a b => b ++ foundAt s a)
    (fun ys t => (∀ a ∈ ys, IsCell s a) ∧ ys.Nodup ∧ DropRest s t ys ∧ (t.lins = s.lins ∧ t.tasks = s.tasks) ∧
      ∀ a ∈ ys, ∀ v, s.heap[a]? = some (some v) → CellU env s v) ?_ ?_
    { s with frames := .unwind fs ab after pre kids :: ws }
    ⟨hc, hnd, fun a _ => ⟨rfl, fun _ _ => rfl⟩, ⟨rfl, rfl⟩, hu⟩]
  rotate_left
  · intro a ys t b ⟨hsub, _, hr, hlt, hu⟩
    obtain ⟨ht, hsame⟩ := hr a (List.mem_cons_self ..)
    simp only [run_bind, run_get]
    split
    · rename_i v hv
      obtain ⟨r, h1, h2⟩ := cell_extract_drop hown (hsub a (List.mem_cons_self ..)) hv ht hsame hlt.1 hlt.2
        (hu a (List.mem_cons_self ..) v (ht ▸ hv))
      simp only [run_bind, h1, h2, List.contains_nil, Bool.not_false, ↓reduceIte, run_free]
      rfl
    · rename_i hv
      have hb0 := dropCell_none s t a ht (fun v e => hv v e)
      simp only [List.contains_nil, Bool.not_false, ↓reduceIte, run_bind, run_free]
      have hd0 : dropAt s.heap a = [] := dropAt_nil hb0
      rw [foundAt_none (fun v e => hv v (ht.trans e)), dropTsk_nil (fun k e => hv _ (ht.trans e))]
      simp only [dropState, hd0, List.foldl_nil, List.append_nil, List.nil_append]
      rfl
  · intro a ys t ⟨hsub, hn, hr, hlt, hu⟩
    exact ⟨fun b hb => hsub b (List.mem_cons_of_mem _ hb), (List.nodup_cons.mp hn).2,
      dropRest_step s t a ys hown hsub hn hr, ⟨(lins_dropState ..).trans hlt.1, (tasks_dropState ..).trans hlt.2⟩,
      fun b hb => hu b (List.mem_cons_of_mem _ hb)⟩
  rw [foldl_append_found, List.nil_append]
  have hS : (ownList s bd f).foldl (fun t a => { dropState s.heap t a with
      droppedTasks := dropTsk s a ++ t.droppedTasks }) { s with frames := .unwind fs ab after pre kids :: ws } =
      { endState s (ownList s bd f) with
        frames := .unwind fs ab after pre kids :: ws
        droppedTasks := (ownList s bd f).foldl (fun D a => dropTsk s a ++ D) s.droppedTasks } := by
    rw [foldl_dropTsk, foldl_dropState_frames]; rfl
  rw [hS]
  have hL := liveIds_found (t := { endState s (ownList s bd f) with
    frames := .unwind fs ab after pre kids :: ws
    droppedTasks := (ownList s bd f).foldl (fun D a => dropTsk s a ++ D) s.droppedTasks })
    hown hc hnd (lins_endState _ _) hu
  simp only [run_abortFound_live env _ _ hL]
  unfold addToUnwind abortPop popOut
  simp only [run_bind, run_get, run_modify, List.nil_append, lins_endState, tasks_endState]
  rw [endState_eq]

/-- The state after `UnwindValue` of the cell at `a` with the live linear value (or the
live task handle, stage X3) `v`: the cell has `.moved`, the record of `v` is aborted, the
table of tasks is `ts`, and an inner unwinding with `v` on its abort list is on top. -/
def abortCell (s : State) (a : Addr) (v : Val) (ts : Array Weft.Sem.Task) : State :=
  { storeCell s a .moved with lins := abortLins s.lins [v], tasks := ts, frames := .unwind [] [v] (.deliver .unit) true [] :: s.frames }

/-- `UnwindValue` of a whole local of the top frame whose cell holds a live linear struct
(U5f.4): the cell gets `.moved`, the record becomes aborted, and an inner unwinding with
the value on its abort list goes on top. -/
theorem run_unwindValue_lin (env : Env) (bd : Body) (s : State) (g : Frame) (l : LocalId)
    (a : Addr) (act : UnwindAction) (x : AdtId) (fs : List Val) (n : Nat) (ht : TopIs s g)
    (hcl : g.cells[l]? = some (some a)) (hv : s.heap[a]? = some (some (.strct x fs (some n))))
    (hn : s.lins[n]? = some (.live, true)) :
    StateT.run (ExceptT.run (execStmt env bd (.UnwindValue ⟨l, #[]⟩ act))) s =
      (.ok (), abortCell s a (.strct x fs (some n)) s.tasks) := by
  have hL : LiveIds (storeCell s a .moved) [.strct x fs (some n)] :=
    ⟨fun v hv' => by
      rw [List.mem_singleton] at hv'; subst hv'; exact .inl ⟨x, fs, n, rfl, hn⟩, List.pairwise_singleton _ _⟩
  simp only [execStmt, unwindPlace, run_bind, run_top s g ht, hcl, Option.join,
    Option.bind_some, id_eq]
  simp only [Array.forIn_toList.symm, List.forIn_nil, run_pure, run_get, hv,
    Option.bind_some, Val.get?, id_eq, run_bind, run_extractLinear_lin hn,
    run_store_cell s a _ _ hv, run_abortFound_live env _ _ hL]
  rfl

/-- `UnwindValue` of a whole local of the top frame whose cell holds a task handle (stage
X3): a live handle becomes aborted, and an inner unwinding with it goes on top; another
handle is dropped. -/
theorem run_unwindValue_task (env : Env) (bd : Body) (s : State) (g : Frame) (l : LocalId)
    (a : Addr) (act : UnwindAction) (k : Nat) (ht : TopIs s g)
    (hcl : g.cells[l]? = some (some a)) (hv : s.heap[a]? = some (some (.task k))) :
    StateT.run (ExceptT.run (execStmt env bd (.UnwindValue ⟨l, #[]⟩ act))) s =
      if (s.tasks[k]?.map (·.handle) == some LinSt.live) = true then
        (.ok (), abortCell s a (.task k) (s.tasks.modify k fun x => { x with handle := .aborted }))
      else (.ok (), s) := by
  have hx : StateT.run (ExceptT.run (extractLinear (.task k))) s =
      if (s.tasks[k]?.map (·.handle) == some LinSt.live) = true then (.ok (.moved, [.task k]), s)
      else (.ok (.task k, []), s) := by
    show StateT.run (ExceptT.run (extractLinear.go (99999 + 1) (.task k))) s = _
    simp only [extractLinear.go, run_bind, run_get]
    split <;> rfl
  by_cases hh : (s.tasks[k]?.map (·.handle) == some LinSt.live) = true
  · simp only [hh, ↓reduceIte] at hx ⊢
    have hL : LiveIds (storeCell s a .moved) [.task k] :=
      ⟨fun v hv' => .inr ⟨k, List.mem_singleton.mp hv'⟩, List.pairwise_singleton _ _⟩
    simp only [execStmt, unwindPlace, run_bind, run_top s g ht, hcl, Option.join,
      Option.bind_some, id_eq]
    simp only [Array.forIn_toList.symm, List.forIn_nil, run_pure, run_get, hv,
      Option.bind_some, Val.get?, id_eq, run_bind, hx,
      run_store_cell s a _ _ hv, run_abortFound_live env _ _ hL]
    have e : abRun (storeCell s a .moved).tasks (storeCell s a .moved).droppedTasks [.task k] =
        ([.task k], s.tasks.modify k fun x => { x with handle := .aborted }, s.droppedTasks) := by
      rw [abRun_task, ite_eq_left (show ((storeCell s a .moved).tasks[k]?.map (·.handle) ==
        some LinSt.live) = true from hh)]
      rfl
    rw [e]
    rfl
  · simp only [hh, Bool.false_eq_true, ↓reduceIte] at hx ⊢
    simp only [execStmt, unwindPlace, run_bind, run_top s g ht, hcl, Option.join,
      Option.bind_some, id_eq]
    simp only [Array.forIn_toList.symm, List.forIn_nil, run_pure, run_get, hv,
      Option.bind_some, Val.get?, id_eq, run_bind, hx,
      run_store_cell s a _ _ hv, storeCell_same s a _ hv]
    rfl

/-- `checkInterrupt` with a code frame on an unwinding on top: the unwinding defers the
interrupts, no timeout mark is above it, and no scope: nothing happens. -/
theorem run_checkInterrupt_codeU (s : State) (g : Frame) (W : List SFrame) (ab : List Val)
    (af : After) (p : Bool) (k : List Nat) (r : List SFrame) (t : Weft.Sem.Task)
    (hfr : s.frames = .code g :: .unwind W ab af p k :: r) (ht : s.tasks[s.cur]? = some t) :
    StateT.run (ExceptT.run checkInterrupt) s = (.ok false, s) := by
  have hdf : StateT.run (ExceptT.run (defers s.cur)) s = (.ok true, s) := by
    unfold defers framesOf
    simp only [run_bind, run_get, beq_self_eq_true, ↓reduceIte, run_pure, hfr, List.any_cons,
      isUnwind, Bool.false_or, Bool.true_or]
  have hlt : StateT.run (ExceptT.run lateTimeout) s = (.ok false, s) := by
    unfold lateTimeout
    by_cases he : s.expired.isEmpty = true
    · simp only [run_bind, run_get, he, ↓reduceIte, run_pure]
    · simp only [run_bind, run_get, he, Bool.false_eq_true, ↓reduceIte, hfr, outerMark,
        isUnwind, run_pure]
  unfold checkInterrupt taskOf
  simp only [run_bind, run_get, ht, run_pure, hdf, Bool.not_true, Bool.and_false,
    Bool.false_eq_true, ↓reduceIte, hlt, liveFrames, framesOf, beq_self_eq_true, hfr]
  rfl

/-- The children of the scopes in the frames `fs` are done (stage X), so an unwinding of
these frames does not wait. -/
def NoPend (s : State) (fs : List SFrame) : Prop :=
  ∃ out, StateT.run (ExceptT.run (childrenIn fs)) s = (.ok out, s) ∧
    StateT.run (ExceptT.run (notDone out)) s = (.ok [], s)

/-- If the top of the stack is an unwinding (stage X), it has no child to wait for, or it
looked at its scopes before, and its next frame is not the mark of a scope, and the next
value of its abort list is not a task handle (stage X3: the unwinder cancels the task). The scheduler
proof takes the other steps (`RunN.lean`), because they change other tasks. -/
def NoWait (s : State) : Prop :=
  ∀ fs ab af p Y, s.frames = .unwind fs ab af p [] :: Y →
    (p = false → NoPend s fs) ∧ (ab = [] → ∀ w more, fs = w :: more → NoScopeW w) ∧
      ∀ k more, ab ≠ .task k :: more

theorem noPend_of_nil {s : State} {fs : List SFrame}
    (h : StateT.run (ExceptT.run (childrenIn fs)) s = (.ok [], s)) : NoPend s fs :=
  ⟨[], h, rfl⟩

theorem noPend_nil (s : State) : NoPend s [] :=
  noPend_of_nil (by rw [show childrenIn [] = childrenIn.go (99999 + 1) [] from rfl]; rfl)

/-- A run of `m` reads only the scopes and the records of the state, and does not change
the state: each state with the scopes and the records of `s` gives the same result. -/
def ReadSC {α} (m : M α) (s : State) : Prop :=
  ∃ e, ∀ t : State, t.scopes = s.scopes → t.conts = s.conts →
    StateT.run (ExceptT.run m) t = (e, t)

theorem ReadSC.bind {α β} {m : M α} {f : α → M β} {s : State} (h : ReadSC m s)
    (hf : ∀ a, ReadSC (f a) s) : ReadSC (m >>= f) s := by
  obtain ⟨e, he⟩ := h
  rcases e with e | a
  · exact ⟨.error e, fun t h1 h2 => by simp only [run_bind, he t h1 h2]⟩
  · obtain ⟨e', he'⟩ := hf a
    exact ⟨e', fun t h1 h2 => by simp only [run_bind, he t h1 h2]; exact he' t h1 h2⟩

theorem readSC_forIn {α β} (xs : List α) (F : α → β → M (ForInStep β)) (s : State)
    (hF : ∀ a ∈ xs, ∀ b, ReadSC (F a b) s) : ∀ b, ReadSC (forIn xs b F) s := by
  induction xs with
  | nil => intro b; exact ⟨.ok b, fun _ _ _ => rfl⟩
  | cons a xs ih =>
    intro b
    rw [List.forIn_cons]
    refine (hF a (List.mem_cons_self ..) b).bind fun st => ?_
    cases st with
    | done b' => exact ⟨.ok b', fun _ _ _ => rfl⟩
    | yield b' => exact ih (fun a' ha' => hF a' (List.mem_cons_of_mem _ ha')) b'

/-- `childrenIn` reads only the scopes and the records of the state. -/
theorem readSC_childrenIn_go (n : Nat) : ∀ (fs : List SFrame) (s : State),
    ReadSC (childrenIn.go n fs) s := by
  induction n with
  | zero => intro fs s; exact ⟨.error .fuel, fun _ _ _ => rfl⟩
  | succ n ih =>
    intro fs s
    unfold childrenIn.go
    refine (readSC_forIn fs _ s (fun a _ b => ?_) []).bind fun out => ⟨.ok out, fun _ _ _ => rfl⟩
    cases a with
    | scope sid =>
      exact ⟨.ok (.yield (b ++ ((s.scopes[sid]?).map (·.children)).getD [])), fun t h1 _ => by
        simp only [run_bind, run_get, run_pure, h1]⟩
    | fork sid ts h =>
      exact ⟨.ok (.yield (b ++ ((s.scopes[sid]?).map (·.children)).getD [])), fun t h1 _ => by
        simp only [run_bind, run_get, run_pure, h1]⟩
    | clause k =>
      obtain ⟨e, he⟩ := ih ((((s.conts[k]?).map (·.frames)).getD [])) s
      rcases e with e | out
      · exact ⟨.error e, fun t h1 h2 => by
          simp only [run_bind, run_get, h2, he t h1 h2]⟩
      · exact ⟨.ok (.yield (b ++ out)), fun t h1 h2 => by
          simp only [run_bind, run_get, h2, he t h1 h2, run_pure]⟩
    | unwind inner ab af p ys =>
      obtain ⟨e, he⟩ := ih inner s
      rcases e with e | out
      · exact ⟨.error e, fun t h1 h2 => by simp only [run_bind, he t h1 h2]⟩
      · exact ⟨.ok (.yield (b ++ out)), fun t h1 h2 => by
          simp only [run_bind, he t h1 h2, run_pure]⟩
    | _ => exact ⟨.ok (.yield b), fun _ _ _ => rfl⟩


/-- An unwinding that has no child to wait for makes the step of an unwinding that looked
at its scopes before. -/
theorem run_step_pre (env : Env) (s : State) (fs : List SFrame) (ab : List Val) (af : After)
    (pre : Bool) (Y : List SFrame) (hfr : s.frames = .unwind fs ab af pre [] :: Y)
    (h : pre = false → NoPend s fs) :
    StateT.run (ExceptT.run (step env)) s =
      StateT.run (ExceptT.run (unwindStep env))
        { s with frames := .unwind fs ab af true [] :: Y } := by
  unfold step
  simp only [run_bind, run_get, hfr]
  unfold unwindStep
  simp only [run_bind, run_get, hfr, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  cases pre
  · obtain ⟨out, h1, h2⟩ := h rfl
    simp only [Bool.not_false, ↓reduceIte, run_bind, h1, h2, List.isEmpty_nil, Bool.not_true,
      Bool.false_eq_true]
    cases ab <;> cases fs <;> rfl
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases ab <;> cases fs <;> rfl

/-- A flat value that comes to a frame in chain mode is dropped. -/
theorem run_deliver_chain (env : Env) (s : State) (g : Frame) (rest : List SFrame) (v : Val)
    (hfr : s.frames = .code g :: rest) (hch : g.chain = true) (hv : Flat v) :
    StateT.run (ExceptT.run (deliver env v)) s = (.ok (), s) := by
  show StateT.run (ExceptT.run (deliver.go (99999 + 1) env v)) s = _
  rw [deliver.go]
  simp only [run_bind, run_get, hfr, hch, ↓reduceIte, run_dropVal_flat _ _ hv]

/-- The end of the inner unwinding of a frame `g` in chain mode (U5f.4): the unwinding
leaves, the unit value goes to `g`, which drops it, and no interrupt comes. -/
theorem run_unwindStep_innerEnd (env : Env) (s : State) (g : Frame) (fs : List SFrame)
    (after : After) (rest : List SFrame) (t : Weft.Sem.Task)
    (hfr : s.frames = .unwind [] [] (.deliver .unit) true [] :: .code g :: .unwind fs [] after true [] :: rest)
    (hch : g.chain = true) (ht : s.tasks[s.cur]? = some t) :
    StateT.run (ExceptT.run (unwindStep env)) s =
      (.ok (), { s with frames := .code g :: .unwind fs [] after true [] :: rest }) := by
  have hci := run_checkInterrupt_codeU { s with frames := .code g :: .unwind fs [] after true [] :: rest }
    g fs [] after true [] rest t rfl ht
  have hd := run_deliver_chain env { s with frames := .code g :: .unwind fs [] after true [] :: rest }
    g _ .unit rfl hch (by simp [Flat, Data])
  unfold unwindStep
  simp only [run_bind, run_get, hfr, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    run_modify, hd]
  split
  · simp only [run_bind, hci, run_pure]
  · rfl

/-- `run_unwindStep_innerEnd` for an inner unwinding that has not started (U5g.6a): it finds
no child task in its frames, then it ends in the same way. -/
theorem run_unwindStep_innerEndP (env : Env) (s : State) (g : Frame) (fs : List SFrame)
    (after : After) (rest : List SFrame) (t : Weft.Sem.Task) (pre : Bool)
    (hfr : s.frames = .unwind [] [] (.deliver .unit) pre [] :: .code g :: .unwind fs [] after true [] :: rest)
    (hch : g.chain = true) (ht : s.tasks[s.cur]? = some t) :
    StateT.run (ExceptT.run (unwindStep env)) s =
      (.ok (), { s with frames := .code g :: .unwind fs [] after true [] :: rest }) := by
  have e : StateT.run (ExceptT.run (unwindStep env)) s = StateT.run (ExceptT.run (step env)) s := by
    unfold step; simp only [run_bind, run_get, hfr]
  rw [e, run_step_pre env s _ _ _ pre _ hfr fun _ => noPend_nil s]
  exact run_unwindStep_innerEnd env _ g fs after rest t rfl hch ht

end Weft.Safety
