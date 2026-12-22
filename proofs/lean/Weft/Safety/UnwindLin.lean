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
live linear id, or nothing (a struct whose record is not live is dropped, U5f.4d). -/
def foundAt (S : State) (a : Addr) : List Val :=
  match S.heap[a]? with
  | some (some (.strct x fs (some n))) =>
    if S.lins[n]?.map (·.1) == some LinSt.live then [.strct x fs (some n)] else []
  | _ => []

theorem foundAt_noLin {S : State} {a : Addr} {v : Val}
    (hv : S.heap[a]? = some (some v)) (hn : NoLinT flatDepth v) : foundAt S a = [] := by
  unfold foundAt; rw [hv]
  cases v with
  | strct x fs l =>
    have : l = none := hn.1
    subst this; rfl
  | _ => rfl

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
id. -/
def LiveIds (t : State) (L : List Val) : Prop :=
  (∀ v ∈ L, ∃ x fs n, v = .strct x fs (some n) ∧ t.lins[n]? = some (.live, true)) ∧
    L.Pairwise fun v w => linIdOf v ≠ linIdOf w

theorem toList_foldl_push (L : List Val) (arr : Array Val) :
    (L.foldl (fun b a => b.push a) arr).toList = arr.toList ++ L := by
  induction L generalizing arr with
  | nil => simp
  | cons v L ih => simp only [List.foldl_cons, ih, Array.toList_push, List.append_assoc,
      List.singleton_append]

/-- `abortFound` of live linear structs with distinct ids, whose records have the flag:
each record becomes aborted, and all the values are returned (their `on abort` runs
later). -/
theorem run_abortFound_live (env : Env) (t : State) (L : List Val) (hL : LiveIds t L) :
    StateT.run (ExceptT.run (abortFound env L)) t =
      (.ok L, { t with lins := abortLins t.lins L }) := by
  unfold abortFound
  simp only [run_bind]
  rw [run_forIn_rest_accG L #[] _
    (fun v u => { u with lins := match linIdOf v with
      | some n => u.lins.set! n (.aborted, true)
      | none => u.lins })
    (fun v b => b.push v)
    (fun ys u => LiveIds u ys) ?_ ?_ t hL]
  · simp only [run_pure, toList_foldl_push, List.nil_append]
    congr 1
    have key : ∀ (L : List Val) (u : State), List.foldl (fun s a =>
        { s with lins := match linIdOf a with
          | some n => s.lins.set! n (.aborted, true)
          | none => s.lins }) u L = { u with lins := abortLins u.lins L } := by
      intro L
      induction L with
      | nil => intro u; rfl
      | cons v L ih =>
        intro u
        simp only [List.foldl_cons]
        rw [ih]
        rfl
    exact key L t
  · rintro v ys u b ⟨hl, -⟩
    obtain ⟨x, fs, n, rfl, hn⟩ := hl _ (List.mem_cons_self ..)
    simp only [unwindLin, run_bind, run_get, hn, run_modify, run_pure, ↓reduceIte, linIdOf]
  · rintro v ys u ⟨hl, hp⟩
    refine ⟨fun w hw => ?_, (List.pairwise_cons.mp hp).2⟩
    obtain ⟨x, fs, n, rfl, hn⟩ := hl w (List.mem_cons_of_mem _ hw)
    refine ⟨x, fs, n, rfl, ?_⟩
    have hne := (List.pairwise_cons.mp hp).1 _ hw
    obtain ⟨x', fs', n', rfl, -⟩ := hl _ (List.mem_cons_self ..)
    have hne' : n' ≠ n := fun e => hne (by rw [e]; rfl)
    show (u.lins.set! n' (.aborted, true))[n]? = _
    simp only [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_ne hne']
    exact hn

/-- A flat value in a cell owns no buffer. -/
theorem bufsAt_flat {h : Array (Option Val)} {a : Addr} {v : Val} (hv : h[a]? = some (some v))
    (hf : Flat v) : bufsAt h a = [] := by
  unfold bufsAt; simp only [hv, flat_tree h hf, Option.getD_some]

/-- The unwinder takes the value of a cell of an unwinding apart: a value of `NoLinT`
stays and its buffers are freed; a value of `LinV` is found and the cell gets `.moved`,
which frees nothing. -/
theorem cell_extract_drop {env : Env} {S t : State} {a : Addr} {v : Val} (hown : OwnInv S)
    (hc : IsCell S a) (hv : t.heap[a]? = some (some v)) (ht : t.heap[a]? = S.heap[a]?)
    (hsame : SameAt S.heap t.heap (bufsAt S.heap a)) (hl : t.lins = S.lins)
    (hu : NoLinT flatDepth v ∨ LinV env S v ∨ DeadV S v) :
    ∃ r, StateT.run (ExceptT.run (extractLinear v)) t = (.ok (r, foundAt S a), t) ∧
      StateT.run (ExceptT.run (dropVal r)) t = (.ok (), (dropAt S.heap a).foldl freeState t) := by
  have hv0 : S.heap[a]? = some (some v) := ht ▸ hv
  rcases hu with hn | hlv
  · obtain ⟨hbt, hnd⟩ := dropCell_free S t a v hown hc hv ht hsame hn.notTask
    refine ⟨v, ?_, run_dropVal_free v t _ hbt hnd⟩
    rw [foundAt_noLin hv0 hn]
    exact run_extractLinear_cell hown hc hv ht hsame hn
  rcases hlv with hlv | hdv
  · have hfl := hlv.flat
    have hf0 := foundAt_lin hv0 hlv
    obtain ⟨x, fs, n, ks, rfl, -, -, hn, -⟩ := hlv
    refine ⟨.moved, ?_, ?_⟩
    · rw [hf0]; exact run_extractLinear_lin (by rw [hl]; exact hn)
    · rw [dropAt_nil (bufsAt_flat hv0 hfl), run_dropVal_flat _ _ flat_moved]; rfl
  · have hfl := hdv.flat
    have hf0 := foundAt_dead hv0 hdv
    obtain ⟨x, fs, n, st, rfl, hnl, hn, hst⟩ := hdv
    refine ⟨.strct x fs (some n), ?_, ?_⟩
    · rw [hf0]; exact run_extractLinear_dead (by rw [hl]; exact hn) hst hnl
    · rw [dropAt_nil (bufsAt_flat hv0 hfl), run_dropVal_flat _ _ hfl]; rfl

theorem mem_foundAt {h : State} {a : Addr} {x : Val} (hx : x ∈ foundAt h a) :
    h.heap[a]? = some (some x) ∧ ∃ fs y n, x = .strct y fs (some n) ∧
      h.lins[n]?.map (·.1) = some LinSt.live := by
  unfold foundAt at hx
  split at hx
  · rename_i y fs n e
    split at hx
    · rename_i hl
      rw [List.mem_singleton] at hx; subst hx
      exact ⟨e, fs, y, n, rfl, eq_live_of_beq hl⟩
    · cases hx
  · cases hx

/-- The values that the unwinder finds in distinct cells of `OwnInv` with values of
`NoLinT` or `LinV` are live, with distinct ids. -/
theorem liveIds_found {env : Env} {S t : State} {xs : List Addr} (hown : OwnInv S)
    (hc : ∀ a ∈ xs, IsCell S a) (hnd : xs.Nodup) (hl : t.lins = S.lins)
    (hu : ∀ a ∈ xs, ∀ v, S.heap[a]? = some (some v) → NoLinT flatDepth v ∨ LinV env S v ∨ DeadV S v) :
    LiveIds t (xs.flatMap (foundAt S)) := by
  refine ⟨fun v hv => ?_, ?_⟩
  · obtain ⟨a, ha, hx⟩ := List.mem_flatMap.mp hv
    obtain ⟨hva, fs, y, n, rfl, hlv⟩ := mem_foundAt hx
    rcases hu a ha _ hva with hn | ⟨_, _, n', _, e, -, -, hn', -⟩ | ⟨_, _, n', st, e, -, hn', hst⟩
    · exact absurd hn.1 (by simp)
    · cases e
      exact ⟨y, fs, n, rfl, by rw [hl]; exact hn'⟩
    · cases e
      rw [hn'] at hlv; cases hlv; exact absurd rfl hst
  · rw [List.pairwise_flatMap]
    refine ⟨fun a _ => ?_, ?_⟩
    · unfold foundAt; split
      · split <;> simp
      · simp
    · refine List.Pairwise.imp_of_mem (R := fun a b => a ≠ b) ?_ (List.nodup_iff_pairwise_ne.mp hnd)
      intro a b ha hb hab x hx y hy e
      obtain ⟨hxa, fs, x', n, rfl, -⟩ := mem_foundAt hx
      obtain ⟨hyb, gs, y', m, rfl, -⟩ := mem_foundAt hy
      simp only [linIdOf] at e
      cases e
      exact hab (hown.luniq a b n (hc a ha) (hc b hb) (by rw [cellId_some hxa]; rfl)
        (by rw [cellId_some hyb]; rfl))

/-- The state after the end of the own cells of frame `f` in an unwinding (U5f.4): its
cells are dropped (`endState`), the records of the linear values in them are aborted, and
the frames are `fr`. -/
def abortPop (s : State) (bd : Body) (f : Frame) (fr : List SFrame) : State :=
  { s with heap := (endState s (ownList s bd f)).heap, lins := abortLins s.lins ((ownList s bd f).flatMap (foundAt s)), frames := fr }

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
      NoLinT flatDepth v ∨ LinV env s v ∨ DeadV s v) :
    StateT.run (ExceptT.run (execTerm env bd .UnwindExit)) s =
      (.ok (), abortPop s bd f
        (.unwind fs (ab ++ (ownList s bd f).flatMap (foundAt s)) after pre kids :: ws)) := by
  have ht : TopIs s f := ⟨_, hfr⟩
  unfold execTerm
  simp only [run_bind, run_top s f ht, run_pop s _ _ hfr]
  rw [run_ownCells env _ f bd hb, hfo]
  have hol : (List.range f.cells.size).reverse.filterMap
      (ownPred { s with frames := .unwind fs ab after pre kids :: ws } bd f) = ownList s bd f := rfl
  simp only [hol, List.append_nil]
  rw [run_forIn_rest_accG _ _ _ (fun a t => dropState s.heap t a) (fun a b => b ++ foundAt s a)
    (fun ys t => (∀ a ∈ ys, IsCell s a) ∧ ys.Nodup ∧ DropRest s t ys ∧ t.lins = s.lins ∧
      ∀ a ∈ ys, ∀ v, s.heap[a]? = some (some v) → NoLinT flatDepth v ∨ LinV env s v ∨ DeadV s v) ?_ ?_
    { s with frames := .unwind fs ab after pre kids :: ws }
    ⟨hc, hnd, fun a _ => ⟨rfl, fun _ _ => rfl⟩, rfl, hu⟩]
  rotate_left
  · intro a ys t b ⟨hsub, _, hr, hlt, hu⟩
    obtain ⟨ht, hsame⟩ := hr a (List.mem_cons_self ..)
    simp only [run_bind, run_get]
    split
    · rename_i v hv
      obtain ⟨r, h1, h2⟩ := cell_extract_drop hown (hsub a (List.mem_cons_self ..)) hv ht hsame hlt
        (hu a (List.mem_cons_self ..) v (ht ▸ hv))
      simp only [run_bind, h1, h2, List.contains_nil, Bool.not_false, ↓reduceIte, run_free]
      rfl
    · rename_i hv
      have hb0 := dropCell_none s t a ht (fun v e => hv v e)
      simp only [List.contains_nil, Bool.not_false, ↓reduceIte, run_bind, run_free]
      have hd0 : dropAt s.heap a = [] := dropAt_nil hb0
      rw [foundAt_none (fun v e => hv v (ht.trans e))]
      simp only [dropState, hd0, List.foldl_nil, List.append_nil]
      rfl
  · intro a ys t ⟨hsub, hn, hr, hlt, hu⟩
    exact ⟨fun b hb => hsub b (List.mem_cons_of_mem _ hb), (List.nodup_cons.mp hn).2,
      dropRest_step s t a ys hown hsub hn hr, by rw [lins_dropState]; exact hlt,
      fun b hb => hu b (List.mem_cons_of_mem _ hb)⟩
  rw [foldl_append_found, List.nil_append]
  rw [show (List.foldl (fun t a => dropState s.heap t a) { s with frames := .unwind fs ab after pre kids :: ws }
      (ownList s bd f)) = { endState s (ownList s bd f) with frames := .unwind fs ab after pre kids :: ws } from
    foldl_dropState_frames s.heap _ s _]
  have hL := liveIds_found (t := { endState s (ownList s bd f) with frames := .unwind fs ab after pre kids :: ws })
    hown hc hnd (lins_endState _ _) hu
  simp only [run_abortFound_live env _ _ hL]
  unfold addToUnwind abortPop
  simp only [run_bind, run_get, run_modify, List.nil_append, lins_endState]
  rw [endState_eq]

/-- The state after `UnwindValue` of the cell at `a` with the live linear value `v`: the
cell has `.moved`, the record of `v` is aborted, and an inner unwinding with `v` on its
abort list is on top. -/
def abortCell (s : State) (a : Addr) (v : Val) : State :=
  { storeCell s a .moved with lins := abortLins s.lins [v], frames := .unwind [] [v] (.deliver .unit) true [] :: s.frames }

/-- `UnwindValue` of a whole local of the top frame whose cell holds a live linear struct
(U5f.4): the cell gets `.moved`, the record becomes aborted, and an inner unwinding with
the value on its abort list goes on top. -/
theorem run_unwindValue_lin (env : Env) (bd : Body) (s : State) (g : Frame) (l : LocalId)
    (a : Addr) (act : UnwindAction) (x : AdtId) (fs : List Val) (n : Nat) (ht : TopIs s g)
    (hcl : g.cells[l]? = some (some a)) (hv : s.heap[a]? = some (some (.strct x fs (some n))))
    (hn : s.lins[n]? = some (.live, true)) :
    StateT.run (ExceptT.run (execStmt env bd (.UnwindValue ⟨l, #[]⟩ act))) s =
      (.ok (), abortCell s a (.strct x fs (some n))) := by
  have hL : LiveIds (storeCell s a .moved) [.strct x fs (some n)] :=
    ⟨fun v hv' => by
      rw [List.mem_singleton] at hv'; subst hv'; exact ⟨x, fs, n, rfl, hn⟩, List.pairwise_singleton _ _⟩
  simp only [execStmt, unwindPlace, run_bind, run_top s g ht, hcl, Option.join,
    Option.bind_some, id_eq]
  simp only [Array.forIn_toList.symm, List.forIn_nil, run_pure, run_get, hv,
    Option.bind_some, Val.get?, id_eq, run_bind, run_extractLinear_lin hn,
    run_store_cell s a _ _ hv, run_abortFound_live env _ _ hL]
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
looked at its scopes before, and its next frame is not the mark of a scope. The scheduler
proof takes the other steps (`RunN.lean`), because they change other tasks. -/
def NoWait (s : State) : Prop :=
  ∀ fs ab af p Y, s.frames = .unwind fs ab af p [] :: Y →
    (p = false → NoPend s fs) ∧ (ab = [] → ∀ sid more, fs ≠ .scope sid :: more)

theorem noPend_of_nil {s : State} {fs : List SFrame}
    (h : StateT.run (ExceptT.run (childrenIn fs)) s = (.ok [], s)) : NoPend s fs :=
  ⟨[], h, rfl⟩

theorem noPend_nil (s : State) : NoPend s [] :=
  noPend_of_nil (by rw [show childrenIn [] = childrenIn.go (99999 + 1) [] from rfl]; rfl)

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
