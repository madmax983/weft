/-
The unwinding after a timeout (Track M, M10 stage U5b).

A `with_timeout` block whose deadline passed times out at the next `checkInterrupt` of
its task (`LateFire`): the frames up to its mark start an unwinding with
`after = .fail "timeout" h`, on the frames `rest` below the mark. `UnwT` is the
invariant of that unwinding: `UnwInvR` on `rest`, each body of the fragment can abort
(`TmOk`, from the `Chain` case of the mark), and no handler of `rest` takes `Fail`. At
its end `fail` of `Fail` goes to the root handler, and the task aborts (`UnwF`).
-/
import Weft.Safety.ClauseRet
import Weft.Safety.ForkInv
namespace Weft.Safety
open Weft.Sem Weft.IR

theorem noU_cons {x : SFrame} {Q : List SFrame} (hx : isUnwind x = false)
    (h : ∀ w ∈ Q, isUnwind w = false) : ∀ w ∈ x :: Q, isUnwind w = false := by
  intro w hw
  rcases List.mem_cons.mp hw with rfl | hw
  · exact hx
  · exact h w hw

/-- A mark whose end is an interrupt of the frames above it (stage X): a scope mark (its
scope can fail) or a timeout mark. -/
def IntMark (w : SFrame) : Prop := (∃ sid, w = .scope sid) ∨ ∃ id h, w = .timeout id h

/-- A frame that waits at a `Scope`: the body above its mark is of `Inner`. -/
theorem Waits.inner_scope {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} {g : Frame} {fs : List SFrame} {b : BodyId}
    (h : Waits env tys B ann s g fs b) (hat : AtScope env g) : Inner env tys B b := by
  obtain ⟨bd, blk, sc, d, n, u, hb, hblk, hk⟩ := hat
  have he := h.edge bd blk hb hblk
  rw [hk] at he
  refine .root (j := g.block) h.inB hb hblk (hk ▸ .inl ?_)
  rcases he with ⟨_, _, _, _, _, _, _, _, e, -⟩ | ⟨_, _, _, _, _, _, _, e, -⟩ | ⟨_, _, _, _, _, e, -⟩ |
    ⟨_, _, _, _, _, _, _, e, -⟩ | ⟨sc', sd, dest, n', u', e, hsd, hb'⟩
  · cases e
  · cases e
  · cases e
  · cases e
  · exact ⟨sc', sd, dest, n', u', e, hsd, hb'⟩

/-- A frame that waits at a call of `with_timeout`: the body above its mark is of
`Inner`. -/
theorem Waits.inner_timeout {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} {g : Frame} {fs : List SFrame} {b : BodyId}
    (h : Waits env tys B ann s g fs b) (hat : AtTimeout env g) : Inner env tys B b := by
  obtain ⟨bd, blk, fn, ty, d, args, dest, caps, n, u, hb, hblk, hk, hd, hdb, hi⟩ := hat
  have he := h.edge bd blk hb hblk
  rw [hk] at he
  refine .root (j := g.block) h.inB hb hblk (hk ▸ .inr (.inl ?_))
  rcases he with ⟨_, _, _, _, _, _, _, d', e, hd', hc⟩ | ⟨_, _, _, _, _, _, _, e, -⟩ |
    ⟨_, _, _, _, _, e, -⟩ | ⟨_, _, _, _, _, _, _, e, -⟩ | ⟨_, _, _, _, _, e, -⟩
  · cases e
    rw [hd] at hd'; cases hd'
    rcases hc with hc | ⟨-, x, src, hm, hsm, hsb⟩
    · rw [hdb] at hc; cases hc
    · exact ⟨_, _, _, _, _, _, _, d, x, src, rfl, hd, hdb, hi, hm, hsm, hsb⟩
  · cases e
  · cases e
  · cases e
  · cases e

/-- The body above a frame of `Inner` that waits is of `Inner`. -/
theorem Waits.inner_step {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} {g : Frame} {fs : List SFrame} {b : BodyId}
    (h : Waits env tys B ann s g fs b) (hi : Inner env tys B g.body) : Inner env tys B b := by
  obtain ⟨bd, blk, -, -, -, -, -, -, hb, hblk, -⟩ := h.pos
  exact .step hi hb hblk (h.edge bd blk hb hblk)

/-- The task that runs is a child of a scope (stage X). -/
def IsChild (s : State) : Prop := ∀ x, s.tasks[s.cur]? = some x → x.scope ≠ none

/-- A body above a mark of `IntMark`, or a body of a child task, is of `Inner` (stage X). -/
theorem chain_inner {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} :
    ∀ (n : Nat) (ws : List SFrame), ws.length ≤ n → ∀ (b : BodyId) (h : HEnv),
      Chain env tys B ann s b h ws → NoU ws → ((∃ w ∈ ws, IntMark w) ∨ IsChild s) →
      Inner env tys B b := by
  intro n
  induction n with
  | zero =>
    intro ws hn b h hc _ hi
    rw [List.length_eq_zero_iff.mp (Nat.le_zero.mp hn)] at hc hi
    obtain ⟨-, ⟨x, hx, hs⟩ | ⟨_, -, -, h, -⟩⟩ := hc
    · rcases hi with ⟨w, hw, -⟩ | hi
      · cases hw
      · exact absurd hs (hi x hx)
    · exact h
  | succ n ih =>
    intro ws hn b h hc hnu hi
    unfold Chain at hc
    split at hc
    · obtain ⟨-, ⟨x, hx, hs⟩ | ⟨_, -, -, h, -⟩⟩ := hc
      · rcases hi with ⟨w, hw, -⟩ | hi
        · cases hw
        · exact absurd hs (hi x hx)
      · exact h
    · rename_i g fs
      obtain ⟨hw, -, hc'⟩ := hc
      refine hw.inner_step (ih fs (by simp at hn; omega) _ _ hc' hnu.tail (hi.imp ?_ id))
      rintro ⟨w, hw, hm⟩
      rcases List.mem_cons.mp hw with rfl | hw
      · rcases hm with ⟨_, e⟩ | ⟨_, _, e⟩ <;> cases e
      · exact ⟨w, hw, hm⟩
    · rename_i i c o g fs
      obtain ⟨hm0, hc'⟩ := hc
      refine hm0.waits.inner_step (ih fs (by simp at hn; omega) _ _ hc' hnu.tail.tail (hi.imp ?_ id))
      rintro ⟨w, hw, hm⟩
      rcases List.mem_cons.mp hw with rfl | hw
      · rcases hm with ⟨_, e⟩ | ⟨_, _, e⟩ <;> cases e
      rcases List.mem_cons.mp hw with rfl | hw
      · rcases hm with ⟨_, e⟩ | ⟨_, _, e⟩ <;> cases e
      · exact ⟨w, hw, hm⟩
    · rename_i k g fs
      obtain ⟨hw, -, -, hc', -⟩ := hc
      refine hw.inner_step (ih fs (by simp at hn; omega) _ _ hc' hnu.tail.tail (hi.imp ?_ id))
      rintro ⟨w, hw, hm⟩
      rcases List.mem_cons.mp hw with rfl | hw
      · rcases hm with ⟨_, e⟩ | ⟨_, _, e⟩ <;> cases e
      rcases List.mem_cons.mp hw with rfl | hw
      · rcases hm with ⟨_, e⟩ | ⟨_, _, e⟩ <;> cases e
      · exact ⟨w, hw, hm⟩
    · exact hc.1.inner_scope hc.2.1.1
    · exact hc.1.inner_timeout hc.2.1.1
    · rename_i si o g fs
      obtain ⟨hw, -, -, -, -, hc'⟩ := hc
      refine hw.inner_step (ih fs (by simp at hn; omega) _ _ hc' hnu.tail.tail (hi.imp ?_ id))
      rintro ⟨w, hw, hm⟩
      rcases List.mem_cons.mp hw with rfl | hw
      · rcases hm with ⟨_, e⟩ | ⟨_, _, e⟩ <;> cases e
      rcases List.mem_cons.mp hw with rfl | hw
      · rcases hm with ⟨_, e⟩ | ⟨_, _, e⟩ <;> cases e
      · exact ⟨w, hw, hm⟩
    · exact absurd (hnu _ (List.mem_cons_self ..)) (by simp [isUnwind])
    · exact absurd (hnu _ (List.mem_cons_self ..)) (by simp [isUnwind])
    · exact hc.elim

/-- The first mark with id `id` in a chain whose handlers hold `(e, id)`: it is the mark
of a handler of effect `e` (`MarkOk`), above a frame `g` that waits for each clause body
of the handler. -/
theorem chain_find {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} (n : Nat) :
    ∀ (ws : List SFrame), ws.length ≤ n → ∀ (b : BodyId) (H : HEnv),
      Chain env tys B ann s b H ws → ∀ (e : EffectId) (id j : Nat),
      (e, id) ∈ H → ws.findIdx? (isMark id) = some j →
      ∃ Q c o g fs hid hd, ws = Q ++ .handle id c o :: .code g :: fs ∧ Q.length = j ∧
        (∀ w ∈ Q, isUnwind w = false) ∧
        env.prog.handlers[hid]? = some hd ∧ HandleSite env B ann hid ∧
        ClausesOk env tys s hd c (.code g :: fs) ∧
        hd.effect = e ∧ o = g.henv ∧ id < s.nextId ∧ (∀ p ∈ o, p.2 < id) ∧
        (∀ b', ClauseOf hd b' → Waits env tys B ann s g fs b') ∧
        Chain env tys B ann s g.body g.henv fs := by
  induction n with
  | zero =>
    intro ws hl b H _ e id j _ hj
    rw [List.length_eq_zero_iff.mp (Nat.le_zero.mp hl)] at hj; simp at hj
  | succ n ih =>
    intro ws hl b H hc e id j hm hj
    rcases chain_cases hc with rfl | ⟨g, fs, hw, hc', ⟨rfl, hHe⟩ | ⟨i, c, o, rfl, hmk⟩ | ⟨k, rfl, -, hHe, -⟩ |
      ⟨sid, rfl, -, hHe⟩ | ⟨tid, th, rfl, -, hHe, -⟩ | ⟨si, so, rfl, -, hHe, -, -⟩⟩ |
      ⟨W, ab, af, p, k, rest, rfl, hB, -⟩
    rotate_right
    · rw [hB.1] at hm; cases hm
    · simp at hj
    · simp only [List.findIdx?_cons, isMark, Bool.false_eq_true, ↓reduceIte] at hj
      obtain ⟨j', hj', rfl⟩ := Option.map_eq_some_iff.mp hj
      obtain ⟨Q, c, o, g', fs', hid, hd, e1, e2, hQu, rest⟩ :=
        ih fs (by simp at hl; omega) g.body g.henv hc' e id j' (hHe ▸ hm) hj'
      exact ⟨.code g :: Q, c, o, g', fs', hid, hd, by rw [e1]; rfl, by simp [e2], noU_cons rfl hQu, rest⟩
    · obtain ⟨hid, hd, hh, hsite, hcp, hHo, hog, hi, hlt, -, hW⟩ := hmk
      have hWc : ∀ b', ClauseOf hd b' → Waits env tys B ann s g fs b' := fun b' h => hW b' (.inr h)
      by_cases hii : i = id
      · subst hii
        simp only [List.findIdx?_cons, isMark, beq_self_eq_true, ↓reduceIte,
          Option.some.injEq] at hj
        subst hj
        have he : hd.effect = e := by
          rw [hHo] at hm
          rcases List.mem_cons.mp hm with h | h
          · exact (Prod.mk.inj h).1.symm
          · exact absurd (hlt _ h) (Nat.lt_irrefl _)
        exact ⟨[], c, o, g, fs, hid, hd, rfl, rfl, fun _ h => absurd h (by simp), hh, hsite, hcp, he, hog, hi, hlt, hWc, hc'⟩
      · have hne : (i == id) = false := by simpa using hii
        simp only [List.findIdx?_cons, isMark, hne, Bool.false_eq_true, ↓reduceIte] at hj
        obtain ⟨j1, hj1, rfl⟩ := Option.map_eq_some_iff.mp hj
        obtain ⟨j', hj', rfl⟩ := Option.map_eq_some_iff.mp hj1
        have hm' : (e, id) ∈ g.henv := by
          rw [hHo] at hm
          rcases List.mem_cons.mp hm with h | h
          · exact absurd (Prod.mk.inj h).2.symm hii
          · exact hog ▸ h
        obtain ⟨Q, c', o', g', fs', hid', hd', e1, e2, hQu, rest⟩ :=
          ih fs (by simp at hl; omega) g.body g.henv hc' e id j' hm' hj'
        exact ⟨.handle i c o :: .code g :: Q, c', o', g', fs', hid', hd', by rw [e1]; rfl,
          by simp [e2], noU_cons rfl (noU_cons rfl hQu), rest⟩
    · simp only [List.findIdx?_cons, isMark, Bool.false_eq_true, ↓reduceIte] at hj
      obtain ⟨j1, hj1, rfl⟩ := Option.map_eq_some_iff.mp hj
      obtain ⟨j', hj', rfl⟩ := Option.map_eq_some_iff.mp hj1
      obtain ⟨Q, c, o, g', fs', hid, hd, e1, e2, hQu, rest⟩ :=
        ih fs (by simp at hl; omega) g.body g.henv hc' e id j' (hHe ▸ hm) hj'
      exact ⟨.clause k :: .code g :: Q, c, o, g', fs', hid, hd, by rw [e1]; rfl, by simp [e2],
        noU_cons rfl (noU_cons rfl hQu), rest⟩
    · simp only [List.findIdx?_cons, isMark, Bool.false_eq_true, ↓reduceIte] at hj
      obtain ⟨j1, hj1, rfl⟩ := Option.map_eq_some_iff.mp hj
      obtain ⟨j', hj', rfl⟩ := Option.map_eq_some_iff.mp hj1
      obtain ⟨Q, c, o, g', fs', hid, hd, e1, e2, hQu, rest⟩ :=
        ih fs (by simp at hl; omega) g.body g.henv hc' e id j' (hHe ▸ hm) hj'
      exact ⟨.scope sid :: .code g :: Q, c, o, g', fs', hid, hd, by rw [e1]; rfl, by simp [e2],
        noU_cons rfl (noU_cons rfl hQu), rest⟩
    · simp only [List.findIdx?_cons, isMark, Bool.false_eq_true, ↓reduceIte] at hj
      obtain ⟨j1, hj1, rfl⟩ := Option.map_eq_some_iff.mp hj
      obtain ⟨j', hj', rfl⟩ := Option.map_eq_some_iff.mp hj1
      obtain ⟨Q, c, o, g', fs', hid, hd, e1, e2, hQu, rest⟩ :=
        ih fs (by simp at hl; omega) g.body g.henv hc' e id j' (hHe ▸ hm) hj'
      exact ⟨.timeout tid th :: .code g :: Q, c, o, g', fs', hid, hd, by rw [e1]; rfl, by simp [e2],
        noU_cons rfl (noU_cons rfl hQu), rest⟩
    · simp only [List.findIdx?_cons, isMark, Bool.false_eq_true, ↓reduceIte] at hj
      obtain ⟨j1, hj1, rfl⟩ := Option.map_eq_some_iff.mp hj
      obtain ⟨j', hj', rfl⟩ := Option.map_eq_some_iff.mp hj1
      obtain ⟨Q, c, o, g', fs', hid, hd, e1, e2, hQu, rest⟩ :=
        ih fs (by simp at hl; omega) g.body g.henv hc' e id j' (hHe ▸ hm) hj'
      exact ⟨.sim si so :: .code g :: Q, c, o, g', fs', hid, hd, by rw [e1]; rfl, by simp [e2],
        noU_cons rfl (noU_cons rfl hQu), rest⟩

/-- No handler of the chain below the top frame takes an effect that no handler of the
program takes. -/
theorem findH_noHandler {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} {b : BodyId} {H : HEnv} {ws : List SFrame}
    (hc : Chain env tys B ann s b H ws) (e : EffectId) (op : OpIdx) (g : Frame)
    (hn : ∀ (hid : HandlerId) (hd : HandlerDecl), env.prog.handlers[hid]? = some hd → hd.effect ≠ e) :
    findH (.code g :: ws) e op H = none := by
  cases hfh : findH (.code g :: ws) e op H with
  | none => rfl
  | some t =>
    obtain ⟨idx, cl, outer⟩ := t
    obtain ⟨id', c, hmem, hfi, -, -⟩ := findH_some _ e op H idx cl outer hfh
    simp only [List.findIdx?_cons, isMark, Bool.false_eq_true, ↓reduceIte] at hfi
    obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.mp hfi
    obtain ⟨Q, c', o', g, fs, hid', hd', hws, hQ, -, hh, hsite, hcp, heff, -⟩ :=
      chain_find ws.length ws (Nat.le_refl _) b H hc e id' j hmem hj
    exact absurd heff (hn hid' hd' hh)

/-- A live mark of an interrupt in a chain (U5b, stage X4): the frame below it waits at the
call of `with_timeout` or at the `Scope`, the frames below that frame are a chain, and the
mark has the handlers of that frame. -/
theorem chain_mark {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} : ∀ (n : Nat) (ws : List SFrame) (b : BodyId)
    (he : HEnv), ws.length ≤ n → Chain env tys B ann s b he ws →
    ∀ (pre : List SFrame) (mk : SFrame) (rest : List SFrame), IntMark mk →
    ws = pre ++ mk :: rest → (∀ x ∈ pre, isUnwind x = false) →
    ∃ g fs, rest = .code g :: fs ∧
      Chain env tys B ann s g.body g.henv fs ∧ (∃ b', Waits env tys B ann s g fs b') ∧
      ((∃ id, mk = .timeout id g.henv ∧ AtTimeout env g ∧ TmOk env tys B) ∨
       ∃ sid, mk = .scope sid ∧ AtScope env g ∧ ScopeCur s sid g.henv)
  | 0, ws, _, _, hn, _, pre, _, _, _, hws, _ => by
    have : ws.length = 0 := Nat.le_zero.mp hn
    rw [hws] at this; simp at this
  | n + 1, ws, b, he, hn, hc, pre, mk, rest, hmk, hws, hpre => by
    rcases chain_cases hc with rfl | ⟨g, fs, hwt, hcf, hcase⟩ | ⟨W, ab, af, p, k, rest', rfl, -⟩
    rotate_right
    · rcases pre with _ | ⟨x, pre⟩
      · simp only [List.nil_append, List.cons.injEq] at hws
        obtain ⟨rfl, -⟩ := hws
        rcases hmk with ⟨_, e⟩ | ⟨_, _, e⟩ <;> cases e
      · simp only [List.cons_append, List.cons.injEq] at hws
        obtain ⟨rfl, -⟩ := hws
        exact absurd (hpre _ (List.mem_cons_self ..)) (by simp [isUnwind])
    · cases pre <;> simp at hws
    have ih : ∀ p', fs = p' ++ mk :: rest → (∀ x ∈ p', isUnwind x = false) →
        (fs.length + 1 ≤ ws.length) → _ :=
      fun p' e hp hl => chain_mark n fs g.body g.henv (by omega) hcf p' mk rest hmk e hp
    rcases hcase with ⟨rfl, -⟩ | ⟨i, c, o, rfl, -⟩ | ⟨k, rfl, -, -⟩ | ⟨sid, rfl, hat, -⟩ |
      ⟨id', th, rfl, hat, -, hth⟩ | ⟨si, so, rfl, -⟩
    · rcases pre with _ | ⟨x, pre⟩
      · simp only [List.nil_append, List.cons.injEq] at hws
        obtain ⟨rfl, -⟩ := hws
        rcases hmk with ⟨_, e⟩ | ⟨_, _, e⟩ <;> cases e
      · simp only [List.cons_append, List.cons.injEq] at hws
        exact ih pre hws.2 (fun x hx => hpre x (List.mem_cons_of_mem _ hx)) (by simp)
    all_goals
      rcases pre with _ | ⟨x, _ | ⟨y, pre⟩⟩
      · simp only [List.nil_append, List.cons.injEq] at hws
        obtain ⟨rfl, rfl⟩ := hws
        first
        | (rcases hmk with ⟨_, e⟩ | ⟨_, _, e⟩ <;> cases e; done)
        | exact ⟨g, fs, rfl, hcf, ⟨_, hwt⟩, .inr ⟨_, rfl, hat⟩⟩
        | exact ⟨g, fs, rfl, hcf, ⟨_, hwt⟩, .inl ⟨_, by rw [hth], hat⟩⟩
      · simp only [List.cons_append, List.nil_append, List.cons.injEq] at hws
        obtain ⟨-, rfl, -⟩ := hws
        rcases hmk with ⟨_, e⟩ | ⟨_, _, e⟩ <;> cases e
      · simp only [List.cons_append, List.cons.injEq] at hws
        exact ih pre hws.2.2
          (fun x hx => hpre x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))) (by simp)

/-- `chain_mark` for a timeout mark. -/
theorem chain_markT {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} {ws : List SFrame} {b : BodyId} {he : HEnv}
    (hc : Chain env tys B ann s b he ws) {pre : List SFrame} {id : Nat} {h : HEnv}
    {rest : List SFrame} (hws : ws = pre ++ .timeout id h :: rest)
    (hpre : ∀ x ∈ pre, isUnwind x = false) :
    ∃ g fs, rest = .code g :: fs ∧ h = g.henv ∧ TmOk env tys B ∧
      Chain env tys B ann s g.body g.henv fs ∧ (∃ b', Waits env tys B ann s g fs b') ∧
      AtTimeout env g := by
  obtain ⟨g, fs, h1, h2, h3, ⟨id', e, h4, h5⟩ | ⟨sid, e, -⟩⟩ :=
    chain_mark ws.length ws b he (Nat.le_refl _) hc pre _ rest (.inr ⟨id, h, rfl⟩) hws hpre
  · cases e; exact ⟨g, fs, h1, rfl, h5, h2, h3, h4⟩
  · cases e

theorem IntAt.mark {s : State} {mk : SFrame} {m : String} {h : HEnv} {xs : List Nat}
    {sc' : Array Weft.Sem.ScopeRec} (hi : IntAt s mk m h xs sc')
    (hnf : ∀ sid ts h, mk ≠ .fork sid ts h) : IntMark mk := by
  rcases hi with ⟨id, rfl, -⟩ | ⟨sid, sc, rfl | ⟨ts, h', rfl⟩, -⟩
  · exact .inr ⟨_, _, rfl⟩
  · exact .inl ⟨_, rfl⟩
  · exact absurd rfl (hnf sid ts h')

/-- The invariant of an unwinding after a timeout (U5b): an unwinding on the frames `rest`
below the mark, with `fail("timeout")` with the handlers `h` of the mark after it. Each
body of the fragment can abort, and no handler of `rest` takes `fail` of `Fail`. -/
def UnwT (env : Env) (tys : Tys) (B : BodyId → Prop) (s : State) : Prop :=
  ∃ m h rest, UnwInvR env (.fail m h) rest s ∧ s.kept.size ≤ s.heap.size ∧
    TmOk env tys B ∧ (∀ e, failEff env = some e → findH rest e (failOp env e) h = none) ∧ (rest ≠ [] ∧ BotFits rest)

/-- The unwinding after a timeout whose `fail` a handler of the program takes (U5e): as
`UnwD`, the frame `g` below the unwinding waits at the call of `with_timeout` and keeps
its full invariant, and so do the frames `fs` below it. -/
def UnwTH (env : Env) (tys : Tys) (B : BodyId → Prop) (ann : BodyId → CellAnn × CellAnn)
    (s : State) : Prop :=
  ∃ (m : String) (g : Frame) (fs : List SFrame) (b : BodyId),
    UnwInvR env (.fail m g.henv) (.code g :: fs) s ∧ WaitsK env tys B ann s g fs b ∧
    AtMark env g ∧ Chain env tys B ann s g.body g.henv fs ∧ s.kept.size ≤ s.heap.size ∧ TmOk env tys B ∧ env.tys = tys

/-- A timeout that fires after a part of a step of the top frame `f` (state `s1`, the top
frame `f` with a new `pending`): the frames are the unwinding of `UnwT`, and the step
keeps the view of the scheduler up to the expired id, and the cells of the other tasks
(U5b). -/
theorem late_ok {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} (hP : ProgFrag env tys B ann)
    {s s1 : State} {f : Frame} {ws : List SFrame} {bd : Body} {c i c1 i1 : Cells}
    (hfr : s.frames = .code f :: ws) (hs1f : s1.frames = .code f :: ws) (hB : B f.body)
    (hb : env.prog.bodies[f.body]? = some bd) (hr : NoRegion env f.body) (hfo : f.owned = [])
    (hc : Chain env tys B ann s f.body f.henv ws) (hd : List.Pairwise Disj s.frames)
    (hnf : NoFresh s) (hO : Others s) (hinv : FrameInv tys bd s f c i)
    (hinv1 : FrameInv tys bd s1 f c1 i1)
    (hft : Foot f (fun b => ∃ a : Addr, IsCellS s a ∧ b ∈ bufsAt s.heap a) s s1)
    (p : Option Ret) (hty : env.tys = tys) {S' : State}
    (hso : ScopesOk env tys B s)
    (hL : IntFire { s1 with frames := .code { f with pending := p } :: ws } S') :
    ((UnwT env tys B S' ∨ UnwTH env tys B ann S') ∧ StillD s S') ∧ OthersStep s S' := by
  have hmL := markFrom_int hL
  have hLn := hL.nextId
  obtain ⟨mk, m, h, xs, sc', pre, rest, hSf, hpre, hi, rfl⟩ := hL
  rcases pre with _ | ⟨x, pre⟩
  · rcases hi with ⟨_, rfl, -⟩ | ⟨_, _, rfl | ⟨_, _, rfl⟩, -⟩ <;> simp at hSf
  simp only [List.cons_append, List.cons.injEq] at hSf
  obtain ⟨hx, hws⟩ := hSf
  have hpre' : ∀ y ∈ pre, isUnwind y = false := fun y hy => hpre y (List.mem_cons_of_mem _ hy)
  -- The mark is above each unwinding, so the stack has no unwinding below `f`.
  have hac : ∀ w ∈ ws, isUnwind w = false := by
    rcases chain_code ws f.body f.henv hc with h0 | ⟨W, ab, af, p', k, rest', rfl, -⟩
    · exact h0.noU
    · exfalso
      rcases pre with _ | ⟨y, pre⟩
      · simp only [List.nil_append, List.cons.injEq] at hws
        have := hi.noU
        rw [← hws.1] at this; cases this
      · simp only [List.cons_append, List.cons.injEq] at hws
        obtain ⟨rfl, -⟩ := hws
        exact absurd (hpre' _ (List.mem_cons_self ..)) (by simp [isUnwind])
  obtain ⟨g, fs, hrest, hcf, ⟨b', hwg⟩, hmk⟩ :=
    chain_mark ws.length ws f.body f.henv (Nat.le_refl _) hc pre mk rest
      (hi.mark fun sid ts h' e => chain_noFork ws f.body f.henv hc hac mk
        (by rw [hws]; exact List.mem_append_right _ (List.mem_cons_self ..)) sid ts h' e) hws hpre'
  have hcm0 : Calm s s1 := hft.2.2.2.1
  have hs1sc : s1.scopes = s.scopes := by
    have hv := hcm0.1; simp only [schedView, Prod.mk.injEq] at hv; exact hv.2.2.2.2.2.1
  have hs1cur : s1.cur = s.cur := by
    have hv := hcm0.1; simp only [schedView, Prod.mk.injEq] at hv; exact hv.2.1
  have hup : ScopesUp s.cur s.scopes sc' := hs1sc ▸ hs1cur ▸ hi.up
  obtain ⟨hhg, htm, hat⟩ : h = g.henv ∧ TmOk env tys B ∧ AtMark env g := by
    rcases hmk with ⟨id, rfl, h1, h2⟩ | ⟨sid, rfl, h1, sc0, h2, -, h3⟩
    · rcases hi with ⟨_, e, -⟩ | ⟨_, _, e | ⟨_, _, e⟩, -⟩
      · cases e; exact ⟨rfl, h2, .inl h1⟩
      · cases e
      · cases e
    · rcases hi with ⟨_, e, -⟩ | ⟨_, sc, e | ⟨_, _, e⟩, h4, h5, -, -, h6, -⟩
      · cases e
      · cases e
        have h4 : s.scopes[sid]? = some sc := hs1sc ▸ h4
        rw [h2] at h4; cases h4
        obtain ⟨h7, h8, -⟩ := (hso sid _ h2).1 (by rw [h5]; simp)
        exact ⟨h6.symm.trans h3, h7.tmOk h8, .inr (.inl h1)⟩
      · cases e
  obtain ⟨⟨⟨r', ⟨W0, hA, hFU⟩, hks, -⟩, hst⟩, hos⟩ :=
    abort_ok hP htm.1 hfr hs1f hB hb hr hfo hc hd hnf hO hinv hinv1 hft p .cancelled hac
  have hW0 : W0 = (SFrame.code { f with pending := p } :: ws) ++ [] := by
    exact hA.base rfl
  rw [hW0] at hFU
  have hcm1 : Calm s s1 := hft.2.2.2.1
  generalize hS' : ({ { s1 with frames := .code { f with pending := p } :: ws } with
    expired := ({ s1 with frames := .code { f with pending := p } :: ws } : State).expired.filter
      (fun x => !xs.contains x), scopes := sc',
    frames := .unwind (x :: pre ++ [mk]) [] (.fail m h) false [] :: rest } :
      State) = S'
  have hU : UnwInvR env (.fail m h) rest S' := by
    refine unwInvR_one (fs := x :: pre ++ [mk]) (ab := []) (pre := false)
      (by rw [← hS']) abVs_nil (.inr rfl) ?_
    have e : x :: pre ++ [mk] ++ rest =
        (SFrame.code { f with pending := p } :: ws) ++ [] := by
      rw [hx, hws]; simp
    rw [e, ← hS']
    exact framesU_congr hFU rfl rfl rfl rfl rfl rfl
      (.of (ScopesUp.keep hi.up rfl (.of_eq rfl)) (Nat.le_refl _))
  have hks' : S'.kept.size ≤ S'.heap.size := by rw [← hS']; exact hks
  have hSt : StillD s S' := by
    have hv := hst.1
    simp only [schedView, abortedState, Prod.mk.injEq] at hv
    obtain ⟨h1, h2, h3, h4, h5, -, h7, h8, h9⟩ := hv
    refine ⟨[], xs, ⟨?_, by rw [← hS']; show s1.flow = s.flow; exact hcm1.2.1⟩,
      .of_eq (by rw [← hS']; exact h1), by rw [← hS']; exact hup⟩
    rw [← hS']
    simp only [schedView, tmDels, tmKeep_nil, filter_all_true, Prod.mk.injEq]
    exact ⟨trivial, h2, h3, h4, h5, trivial, h7, h8, by rw [h9]⟩
  have hOS : OthersStep s S' := by
    rw [← hS']
    refine ⟨hos.1, ?_, ?_⟩
    · intro w hw l a ha
      rcases List.mem_append.mp hw with hw | hw
      · rcases List.mem_cons.mp hw with rfl | hw
        · obtain ⟨w', hw', l', hl'⟩ := cellOf_unwind_mem ha
          rcases List.mem_cons.mp hw' with e | hw'
          · rw [e, ← hx] at hl'
            exact .inl ⟨.code f, by rw [hfr]; exact List.mem_append_left _ (List.mem_cons_self ..),
              l', hl'⟩
          · rcases List.mem_append.mp hw' with hw' | hw'
            · refine .inl ⟨w', ?_, l', hl'⟩
              rw [hfr, hws]
              exact List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_append_left _ hw'))
            · rw [List.mem_singleton.mp hw', hi.noCell] at hl'; cases hl'
        · refine .inl ⟨w, ?_, l, ha⟩
          rw [hfr, hws]
          exact List.mem_append_left _ (List.mem_cons_of_mem _
            (List.mem_append_right _ (List.mem_cons_of_mem _ hw)))
      · have hw' : w ∈ contFrames s1 := hw
        rw [hcm1.conts.frames, hnf.frames] at hw'
        cases hw'
    · refine ⟨⟨hos.2.2.1.1, hos.2.2.1.2.1, hos.2.2.1.2.2.1, hos.2.2.1.2.2.2.1, by rw [hS']; exact hSt.scopesLe,
        hos.2.2.1.2.2.2.2.2⟩, MarkFrom.trans (s2 := { s1 with frames := .code { f with pending := p } :: ws })
        (markFrom_top hfr rfl hcm1.conts.frames hcm1.expired) hmL hcm1.2.2.2 (Nat.le_of_eq hLn.symm)⟩
  refine ⟨⟨?_, hSt⟩, hOS⟩
  by_cases hno : ∀ e, failEff env = some e → findH rest e (failOp env e) h = none
  · exact .inl ⟨_, h, rest, hU, hks', htm, hno, by rw [hrest]; simp, by rw [hrest]; exact botFits_code hcf⟩
  -- A handler of the program takes the `fail` (U5e): the frames below the mark keep
  -- their invariant.
  have hU2 : UnwInvR env (.fail m g.henv) (.code g :: fs) S' := hhg ▸ hrest ▸ hU
  have hown' := unwInvR_own hU2
  have hsub : ∀ w ∈ (SFrame.code g :: fs), w ∈ S'.frames ∨ w ∈ contFrames S' :=
    fun w hw => .inl (unwInvR_rest hU2 w hw)
  have hScS := hSt.scopesLe
  subst hS'
  have hdf : ∀ w ∈ ws, Disj (.code f) w := (List.pairwise_cons.mp (hfr ▸ hd)).1
  have hlt := chain_lt ws f.body hc
  have hO1 : ∀ a, IsCell s a → ¬ ∃ a' : Addr, IsCellS s a' ∧ a ∈ bufsAt s.heap a' :=
    fun a ha ⟨a', ha', hm⟩ => (hinv.own.out a' a ha'.isCell hm).1 ha
  have hO2 : ∀ b, (∃ a' : Addr, IsCellS s a' ∧ b ∈ bufsAt s.heap a') →
      s.capture.getD b false = false := fun b ⟨a', ha', hm⟩ => hinv.own.capB a' b ha'.isCell hm
  have hwr : ∀ w ∈ SFrame.code g :: fs, w ∈ ws := fun w hw => by
    rw [hws, hrest]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hw)
  have hh : ∀ w ∈ (SFrame.code g :: fs), ∀ (l : LocalId) (a : Addr), w.cellOf l = some a →
      Keeps s s1 a ∧ s1.kept.getD a false = s.kept.getD a false := by
    intro w hw l a ha
    have hw' := hwr w hw
    obtain ⟨hk1, hk2, -⟩ := hft.2.1 a (hlt w hw' l a ha)
      (fun j hn hj => hdf w hw' j l a (ownCell_code hn hj) ha)
      (hO1 a (.inl ⟨w, by rw [hfr]; exact List.mem_cons_of_mem _ hw', l, ha⟩))
    exact ⟨hk1, hk2⟩
  have hkc := foot_capture hinv.own hfr hO2 hft
  have hlk : ∀ w ∈ (SFrame.code g :: fs), ∀ (l : LocalId) (a : Addr), w.cellOf l = some a →
      LinKeepAt s s1 a := fun w hw l a ha =>
    linKeep_below hfr hft.2.2.2.2 rfl (List.mem_append_left _ (hwr w hw)) ha
      (hlt w (hwr w hw) l a ha) (fun j hn hj => hdf w (hwr w hw) j l a (ownCell_code hn hj) ha)
      (hO1 a (.inl ⟨w, by rw [hfr]; exact List.mem_cons_of_mem _ (hwr w hw), l, ha⟩))
  have hct : s.conts.size ≤ s1.conts.size := Nat.le_of_eq hcm1.conts.size.symm
  have hob : OthersHoldB s s1 := othersHoldB_of_view hinv.own
    (othersKept_of_foot hfr hO hO1 hft (fun _ _ _ => ⟨rfl, rfl⟩) rfl hinv.own
      (notTaskBuf_of_own hinv.own hO) (fun _ _ _ => rfl)) hcm1.1
  have hobX : ∀ X : State, X.heap = s1.heap → X.tasks = s1.tasks → X.cur = s1.cur →
      X.scopes = sc' → OthersHoldB s X := fun X h1 h2 h3 h4 =>
    hob.right h1 fun _ hb => hb.congr h3 h2 (ScopesUp.grow (s := s1) (s' := X) (by rw [h4, hs1sc]; exact hup))
  refine .inr ⟨_, g, fs, b', hU2, .inl (waits_keep (hob := hobX _ rfl rfl rfl rfl) (hkm := hcm1.conts.kmine) g fs b' hwg hh hkc hks' hown' hsub hlk hct hScS), hat,
    ?_, hks', htm, hty⟩
  exact chain_keep (hob := hobX _ rfl rfl rfl rfl) (hkm := hcm1.conts.kmine) fs g.body g.henv hcf (fun w hw => hh w (List.mem_cons_of_mem _ hw)) hkc hks'
    hown' (fun w hw => hsub w (List.mem_cons_of_mem _ hw))
    (fun w hw => hlk w (List.mem_cons_of_mem _ hw)) hct hcm1.2.2.2 (fun _ _ h => h.keep hcm1.conts)
    hScS (fun h => h.of_eq hcm1.rootOf)

/-- A timeout that fires before a step of the top frame changes the state (U5b). -/
theorem late_here {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} (hP : ProgFrag env tys B ann)
    {s : State} {f : Frame} {ws : List SFrame} {bd : Body} {c i : Cells}
    (hfr : s.frames = .code f :: ws) (hB : B f.body)
    (hb : env.prog.bodies[f.body]? = some bd) (hr : NoRegion env f.body) (hfo : f.owned = [])
    (hc : Chain env tys B ann s f.body f.henv ws) (hd : List.Pairwise Disj s.frames)
    (hnf : NoFresh s) (hO : Others s) (hinv : FrameInv tys bd s f c i) (hty : env.tys = tys)
    {S' : State} (hso : ScopesOk env tys B s) (hL : IntFire s S') :
    ((UnwT env tys B S' ∨ UnwTH env tys B ann S') ∧ StillD s S') ∧ OthersStep s S' := by
  have hse : ({ s with frames := .code { f with pending := f.pending } :: ws } : State) = s := by
    rw [show (SFrame.code { f with pending := f.pending } :: ws) = s.frames from hfr.symm]
  rw [← hse] at hL
  exact late_ok hP hfr hfr hB hb hr hfo hc hd hnf hO hinv hinv (foot_refl f s) f.pending hty hso hL

/-- A timeout that fires in a task whose stack is `StackInv0` (U5b). -/
theorem late_inv0 {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} (hP : ProgFrag env tys B ann)
    {s : State} (h0 : StackInv0 env tys B ann s) (hnf : NoFresh s) (hO : Others s) {S' : State}
    (hso : ScopesOk env tys B s) (hL : IntFire s S') :
    ((UnwT env tys B S' ∨ UnwTH env tys B ann S') ∧ StillD s S') ∧ OthersStep s S' := by
  obtain ⟨f, ws, bd, hfr, hB, hb, hat, hch, hc, hd, hvw, hpm, hid, hfo, -⟩ := h0
  obtain ⟨-, hnr, ⟨blk, c0, i0, hblk, hc0, hi0, hcl, hle, hinv⟩, hty⟩ := hat
  exact late_here hP hfr hB hb hnr hfo hc hd hnf hO hinv hty hso hL

/-- The unwinding after a timeout has no frame left: the next step runs `fail`. -/
def UnwTEnd (s : State) : Prop :=
  ∃ m h rest pre, s.frames = .unwind [] [] (.fail m h) pre [] :: rest

/-- A step of the unwinding after a timeout that is not at its end: no UB, and `UnwT`
holds after it (U5b). -/
theorem unwT_step (env : Env) (tys : Tys) (B : BodyId → Prop) (s : State)
    (h : UnwT env tys B s) (he : ¬ UnwTEnd s)
    (hab : ¬ UnwAb s) (hnw : NoWait s)
    (htk : ∃ t, s.tasks[s.cur]? = some t ∧ t.simWorker = 0) (hTd : TemplDrop env s) :
    Safe (step env) s fun _ s' =>
      (UnwT env tys B s' ∧ StillD s s') ∧ OthersKept s s' ∧ BgKeepS s s' ∧ MarkFrom s s' := by
  obtain ⟨m, hh, rest, hU, hks, htm, hfh, hne⟩ := h
  refine safe_mono _ s _ _ (unw_step env (.fail m hh) rest s hU
    (fun pre e => he ⟨m, hh, rest, pre, e⟩) hab hnw htk hTd) ?_
  rintro _ s' ⟨hU', hS, hMF, hRK⟩
  obtain ⟨-, -, hkept, -, -, -, -, hsz, -⟩ := id hRK
  exact ⟨⟨⟨m, hh, rest, hU', by rw [hkept, hsz]; exact hks, htm, hfh, hne⟩, hS⟩, hRK.others, hRK.bg hS,
    hMF⟩

/-- A step of the unwinding of `UnwTH` that is not at its end: no UB, and `UnwTH` holds
after it (U5e). -/
theorem unwTH_step (env : Env) (tys : Tys) (B : BodyId → Prop)
    (ann : BodyId → CellAnn × CellAnn) (s : State) (h : UnwTH env tys B ann s)
    (he : ¬ UnwTEnd s) (hab : ¬ UnwAb s) (hnw : NoWait s)
    (htk : ∃ t, s.tasks[s.cur]? = some t ∧ t.simWorker = 0) (hTd : TemplDrop env s) :
    Safe (step env) s fun _ s' =>
      (UnwTH env tys B ann s' ∧ StillD s s') ∧ OthersKept s s' ∧ BgKeepS s s' ∧ MarkFrom s s' := by
  obtain ⟨m, g, fs, b, hU, hW, hat, hC, hks, htm, hty⟩ := h
  refine safe_mono _ s _ _ (unw_step env (.fail m g.henv) (.code g :: fs) s hU
    (fun pre e => he ⟨m, g.henv, .code g :: fs, pre, e⟩) hab hnw htk hTd) ?_
  rintro _ s' ⟨hU', hS, hMF, hRK⟩
  obtain ⟨hrc, hcap, hkept, hcapt, hlins, hcs, hnid, hsz, -⟩ := id hRK
  have hown' := unwInvR_own hU'
  have hsub : ∀ w ∈ (SFrame.code g :: fs), w ∈ s'.frames ∨ w ∈ contFrames s' :=
    fun w hw => .inl (unwInvR_rest hU' w hw)
  have hh : ∀ w ∈ (SFrame.code g :: fs), ∀ (l' : LocalId) (x : Addr), w.cellOf l' = some x →
      Keeps s s' x ∧ s'.kept.getD x false = s.kept.getD x false :=
    fun w hw l' x hx => ⟨keeps_of_eq (hrc w hw l' x hx), by rw [hkept]⟩
  have hkc : ∀ x : Addr, s.capture.getD x false = true →
      Keeps s s' x ∧ s'.capture.getD x false = true :=
    fun x hx => ⟨keeps_of_eq (hcap x hx), by rw [hcapt]; exact hx⟩
  have hks' : s'.kept.size ≤ s'.heap.size := by rw [hkept, hsz]; exact hks
  have hct : s.conts.size ≤ s'.conts.size := by rw [hcs.1]; exact Nat.le_refl _
  have hob : OthersHoldB s s' := othersHoldB_of_kept (unwInvR_own hU) hRK.others
    (fun w hw => List.mem_append_left _ (by rw [hcs.2.2.1]; exact hw)) hS.forkHeld
  refine ⟨⟨⟨m, g, fs, b, hU', waitsK_keep (hob := hob) g fs b hW hh hkc hks' hown' hsub
    (fun w hw l a ha => hlins.2 w (List.mem_append_left _ hw) l a ha) hct hS.scopesLe, hat, ?_, hks', htm, hty⟩, hS⟩, hRK.others, hRK.bg hS, hMF⟩
  exact chain_keep (hob := hob) fs g.body g.henv hC (fun w hw => hh w (List.mem_cons_of_mem _ hw)) hkc hks'
    hown' (fun w hw => hsub w (List.mem_cons_of_mem _ hw))
    (fun w hw l a ha => hlins.2 w (List.mem_append_left _ (List.mem_cons_of_mem _ hw)) l a ha) hct (by first | (apply linsUp_of_eq; rw [hnid]; done) | (apply linsUp_of_eq; rw [hnid]; rfl) | (rw [hnid]; exact Nat.le_refl _))
    (fun _ _ h => h.keepD hcs) hS.scopesLe

/-- `checkInterrupt` with an unwinding on top does nothing: the unwinding defers the
interrupts, and no frame is live. -/
theorem safe_checkInterrupt_unw (s : State) (t : Weft.Sem.Task) (ht : s.tasks[s.cur]? = some t)
    (fs : List SFrame) (ab : List Val) (after : After) (pre : Bool)
    (kids : List Nat) (rest : List SFrame) (hfr : s.frames = .unwind fs ab after pre kids :: rest) :
    Safe checkInterrupt s fun _ s' => s' = s := by
  have hdf : StateT.run (ExceptT.run (defers s.cur)) s = (.ok true, s) := by
    unfold defers framesOf
    simp only [run_bind, run_get, beq_self_eq_true, ↓reduceIte, run_pure, hfr, List.any_cons,
      isUnwind, Bool.true_or]
  unfold checkInterrupt taskOf lateTimeout liveFrames framesOf
  by_cases he : s.expired.isEmpty = true <;>
  · simp only [Safe, run_bind, run_get, ht, run_pure, hdf, Bool.not_true, Bool.and_false,
      Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, hfr, List.takeWhile_cons, isUnwind,
      Bool.not_true, List.reverse_nil, List.findSome?_nil, he, outerMark]

/-- `fail m` with the handlers `hh`, when no handler of the stack takes it (U5c, stage X4):
the root handler (or, with no effect `Fail`, `failWith` itself) aborts the task. -/
theorem safe_failWith_none {env : Env} {tys : Tys} {B : BodyId → Prop} (htm : TmOk env tys B)
    (S : State) (m : String) (hh : HEnv) (t : Weft.Sem.Task) (ht : S.tasks[S.cur]? = some t)
    (hfh : ∀ e, failEff env = some e → findH S.frames e (failOp env e) hh = none) :
    Safe (failWith env m hh) S fun _ s2 => ∃ msg, s2 = abortedState S (.failed msg) := by
  unfold failWith
  cases hfe : failEff env with
  | none =>
    simp only [failEff] at hfe
    simp only [hfe]
    unfold abortTask
    exact safe_modify _ _ _ ⟨m, rfl⟩
  | some e =>
    have hfe' := hfe
    simp only [failEff] at hfe
    simp only [hfe]
    obtain ⟨d, hd, hstd, hn⟩ := htm.2.1 e hfe'
    have hf0 : findH S.frames e (failOp env e) hh = none := hfh e hfe'
    unfold failOp at hf0
    unfold perform findHandler
    simp only [Safe, run_bind, run_get, run_pure, hf0]
    exact safe_rootOp_fail env e _ [.str m] [.str] S d t hd hstd hn ht ⟨trivial, trivial⟩ rfl _
      fun msg => ⟨msg, rfl⟩

/-- The end of the unwinding after a timeout (U5c): `fail("timeout")` finds no handler,
so the root handler (or, with no effect `Fail`, `failWith` itself) aborts the task. The
frames below the mark are the frames of the new unwinding (`UnwF`). -/
theorem unwT_end (env : Env) (tys : Tys) (B : BodyId → Prop) (s : State)
    (h : UnwT env tys B s) (he : UnwTEnd s) (t : Weft.Sem.Task)
    (ht : s.tasks[s.cur]? = some t) :
    Safe (step env) s fun _ s' =>
      ((UnwF env s' ∧ AllAbort env tys B) ∧ Still s s') ∧ OthersStep s s' := by
  obtain ⟨m, hh, rest, hU, hks, htm, hfh, -⟩ := h
  obtain ⟨m', hh', rest', pre, hfr⟩ := he
  obtain ⟨W, hA, hFU⟩ := hU
  obtain ⟨hW, hrr, haf, -⟩ := unwAt_end hA hfr (.inl (by simp))
  cases haf
  subst rest'
  have hFU' : FramesU env s rest := hW ▸ hFU
  let S0 : State := { s with frames := rest }
  -- The state after the abort, for a text `msg`.
  let A : String → State := fun msg =>
    { S0 with frames := [.unwind S0.frames [] (.finish (.failed msg)) false []] }
  have hA : ∀ msg, ((UnwF env (A msg) ∧ AllAbort env tys B) ∧ Still s (A msg)) ∧
      OthersStep s (A msg) := by
    intro msg
    refine ⟨⟨⟨⟨.failed msg, ⟨_, .inl ⟨rest, [], _, false, _, _, rfl, .base, abVs_nil, .inr rfl, rfl⟩, ?_⟩, hks, by end_r⟩, htm.1⟩, ⟨rfl, rfl⟩⟩,
      othersKept_of_eq rfl rfl rfl, ?_, ⟨fun _ h => ⟨keeps_of_eq rfl, h⟩, Nat.le_refl _,
        Nat.le_refl _, fun _ _ h => h, ScopesKeep.refl _, Nat.le_refl _, .refl _, KMineAll.of_eq rfl⟩, ?_⟩
    · rw [List.append_nil]
      exact framesU_congr hFU' rfl rfl rfl rfl rfl rfl
    · intro w hw l a ha
      rcases List.mem_append.mp hw with hw | hw
      · simp only [A, List.mem_singleton] at hw; subst hw
        obtain ⟨w', hw', l', hl'⟩ := cellOf_unwind_mem ha
        exact .inl ⟨w', List.mem_append_left _ (by rw [hfr]; exact List.mem_cons_of_mem _ hw'),
          l', hl'⟩
      · exact .inl ⟨w, List.mem_append_right _ hw, l, ha⟩
    · -- The frames of the new unwinding are the frames below the old one.
      refine markFrom_flat (fun w hw => ?_) (fun x hx => .inl hx)
      change w ∈ flatU ([SFrame.unwind rest [] (.finish (.failed msg)) false []] ++ contFrames s) at hw
      rcases mem_flatU.mp hw with hw | ⟨fs1, ds, a1, p1, xs1, hu, hm⟩
      · rcases List.mem_append.mp hw with hw | hw
        · rw [List.mem_singleton.mp hw]; exact .inr (.inl rfl)
        · exact .inr (.inr (mem_flatU.mpr (.inl (List.mem_append_right _ hw))))
      · rcases List.mem_append.mp hu with hu | hu
        · simp only [List.mem_singleton, SFrame.unwind.injEq] at hu
          rw [hu.1] at hm
          exact .inr (.inr (mem_flatU.mpr (.inl (List.mem_append_left _
            (by rw [hfr]; exact List.mem_cons_of_mem _ hm)))))
        · exact .inr (.inr (mem_flatU.mpr (.inr ⟨fs1, ds, a1, p1, xs1, List.mem_append_right _ hu, hm⟩)))
  have hck : ∀ msg, Safe (get >>= fun st =>
      if (st.flow != Flow.done) = true then (checkInterrupt >>= fun _ => pure ()) else pure () :
      M Unit) (A msg) fun _ s' => ((UnwF env s' ∧ AllAbort env tys B) ∧ Still s s') ∧
        OthersStep s s' := by
    intro msg
    refine safe_bind _ _ _ _ (fun st s' => s' = A msg ∧ st = A msg) ⟨rfl, rfl⟩ ?_
    rintro st s3 ⟨rfl, rfl⟩
    split
    · refine safe_bind _ _ _ _ _ (safe_checkInterrupt_unw (A msg) t ht rest [] _ false [] [] rfl) ?_
      rintro _ _ rfl
      exact hA msg
    · exact hA msg
  have hmain : Safe (failWith env m hh >>= fun _ => (get >>= fun st =>
      if (st.flow != Flow.done) = true then (checkInterrupt >>= fun _ => pure ()) else pure () :
      M Unit)) S0 fun _ s' => ((UnwF env s' ∧ AllAbort env tys B) ∧ Still s s') ∧
        OthersStep s s' := by
    exact safe_bind _ _ S0 _ (fun _ s2 => ∃ msg, s2 = A msg) (safe_failWith_none htm S0 m hh t ht hfh)
      fun _ s2 ⟨msg, e⟩ => e ▸ hck msg
  unfold Safe
  rw [run_step_pre env s _ _ _ pre _ hfr fun _ => noPend_nil s]
  unfold unwindStep
  simp only [run_bind, run_get, Bool.not_true, Bool.false_eq_true, ↓reduceIte, run_modify]
  unfold Safe at hmain
  simp only [run_bind, run_get] at hmain
  exact hmain

/-- The unwinding after a timeout is not the end of the unwinding of the task: there
are frames below it. -/
theorem unwT_not_end {env : Env} {tys : Tys} {B : BodyId → Prop} {s : State}
    (h : UnwT env tys B s) : ¬ UnwEnd s := by
  rintro ⟨after, pre, hfr⟩
  obtain ⟨_, _, rest, ⟨_, hA, -⟩, -, -, -, hne⟩ := h
  exact hne.1 (unwAt_end hA hfr (.inr fun g ys e => by cases e)).2.1.symm

/-- The unwinding of `UnwTH` is not the end of the unwinding of the task. -/
theorem unwTH_not_end {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} (h : UnwTH env tys B ann s) : ¬ UnwEnd s := by
  rintro ⟨after, pre, hfr⟩
  obtain ⟨_, g, fs, b, ⟨_, hA, -⟩, -⟩ := h
  cases (unwAt_end hA hfr (.inr fun g ys e => by cases e)).2.1

/-- `UnwTH` does not depend on the parts of the state that the scheduler changes. -/
theorem unwTH_congr {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s s' : State} (h : UnwTH env tys B ann s)
    (hh : s'.heap = s.heap) (hk : s'.kept = s.kept) (hcp : s'.capture = s.capture)
    (hf : s'.frames = s.frames) (hl : s'.lins = s.lins) (hct : ContsSame s s')
    (hn : s.nextId ≤ s'.nextId) (hsc : ScopesKeep s s') (hrt : RootOf s' = RootOf s)
    (hsz : s.sims.size ≤ s'.sims.size := by sims_le)
    (hfh : ∀ b, ForkHeld s b → ForkHeld s' b := by fork_held) :
    UnwTH env tys B ann s' := by
  obtain ⟨m, g, fs, b, hU, hW, hat, hC, hks, htm, hty⟩ := h
  have hU' : UnwInvR env (.fail m g.henv) (.code g :: fs) s' := by
    exact unwInvR_keepC hU hh hk hcp hf hl hct (.of hsc hsz)
  have hown' := unwInvR_own hU'
  have hsub : ∀ w ∈ (SFrame.code g :: fs), w ∈ s'.frames ∨ w ∈ contFrames s' :=
    fun w hw => .inl (unwInvR_rest hU' w hw)
  have hks' : s'.kept.size ≤ s'.heap.size := by rw [hk, hh]; exact hks
  have hct' : s.conts.size ≤ s'.conts.size := by rw [hct.1]; exact Nat.le_refl _
  refine ⟨m, g, fs, b, hU', waitsK_keep (hob := othersHoldB_of_eq hfh hh) g fs b hW
    (fun _ _ _ _ _ => ⟨keeps_of_eq (by rw [hh]), by rw [hk]⟩)
    (fun _ hx => ⟨keeps_of_eq (by rw [hh]), by rw [hcp]; exact hx⟩) hks' hown' hsub
    (fun _ _ _ _ _ => linKeepAt_of_eq hl) hct' hsc, hat, ?_, hks', htm, hty⟩
  exact chain_keep (hob := othersHoldB_of_eq hfh hh) fs g.body g.henv hC (fun _ _ _ _ _ => ⟨keeps_of_eq (by rw [hh]), by rw [hk]⟩)
    (fun _ hx => ⟨keeps_of_eq (by rw [hh]), by rw [hcp]; exact hx⟩) hks' hown'
    (fun w hw => hsub w (List.mem_cons_of_mem _ hw)) (fun _ _ _ _ _ => linKeepAt_of_eq hl) hct' hn
    (fun _ _ h => h.keep hct) hsc (fun h => h.of_eq hrt)

/-- `UnwT` does not depend on the parts of the state that the scheduler changes. -/
theorem unwT_congr {env : Env} {tys : Tys} {B : BodyId → Prop} {s s' : State}
    (h : UnwT env tys B s)
    (hh : s'.heap = s.heap) (hk : s'.kept = s.kept) (hcp : s'.capture = s.capture)
    (hf : s'.frames = s.frames) (hl : s'.lins = s.lins) (hct : ContsSame s s')
    (hsz : MarksLe s s' := by marks_le) :
    UnwT env tys B s' := by
  obtain ⟨m, h0, rest, hU, hks, hto, hfd, hne⟩ := h
  exact ⟨m, h0, rest, unwInvR_keepC hU hh hk hcp hf hl hct hsz, by rw [hk, hh]; exact hks, hto, hfd, hne⟩

/-- The end of an unwinding to a clause frame that waits (`UnwD`): the value goes to the
frame, and `checkInterrupt` runs. The stack is `StackInv0` again, or a cancelled task
aborts (U4a), or an expired timeout fires (U5b). -/
theorem unwD_end (env : Env) (tys : Tys) (B : BodyId → Prop)
    (ann : BodyId → CellAnn × CellAnn) (hP : ProgFrag env tys B ann) (s : State)
    (h : UnwD env tys B ann s) (he : UnwDEnd s) (t : Weft.Sem.Task)
    (ht : s.tasks[s.cur]? = some t) (hca : t.cancel = true → AllAbort env tys B)
    (hso : ScopesOk env tys B s) :
    Safe (step env) s fun _ s' =>
      (((StackInv0 env tys B ann s' ∧ NoFresh s') ∧ Steady s s') ∧ OthersKept s s' ∧ Others s' ∧
        BgKeep s s' ∧ MarkFrom s s' ∧ PreMoveS env tys s') ∨
      (t.cancel = true ∧ ((UnwF env s' ∧ AllAbort env tys B) ∧ Steady s s') ∧ OthersKept s s' ∧
        Others s' ∧ BgKeep s s' ∧ MarkFrom s s') ∨
      (((UnwT env tys B s' ∨ UnwTH env tys B ann s') ∧ Steady s s') ∧ OthersKept s s' ∧
        Others s' ∧ BgKeep s s' ∧ MarkFrom s s') := by
  obtain ⟨v, g, fs, b, bd, l, n, k, hU, hW, hC, hid, hks, hbd, hp, hkl, hvk, hty, -⟩ := h
  obtain ⟨v', g', fs', pre, hfr, hgch⟩ := he
  obtain ⟨W, hA, hFU⟩ := hU
  obtain ⟨e1, e2, e3, -⟩ := unwAt_end hA hfr (.inr fun g0 ys e => by
    have e' := (List.cons.inj e).1
    cases e'; exact hgch)
  subst e1
  obtain ⟨e4, rfl⟩ := List.cons.inj e2
  cases e4
  cases e3
  have hFU' : FramesU env s (.code g :: fs') := by simpa using hFU
  have hmain : Safe (deliver env v >>= fun _ => (get >>= fun st =>
      if (st.flow != Flow.done) = true then (checkInterrupt >>= fun _ => pure ()) else pure ()) :
      M Unit) { s with frames := .code g :: fs' }
      (fun _ s' => (((StackInv0 env tys B ann s' ∧ NoFresh s') ∧ Steady s s') ∧
        OthersKept s s' ∧ Others s' ∧ BgKeep s s' ∧ MarkFrom s s' ∧ PreMoveS env tys s') ∨
      (t.cancel = true ∧ ((UnwF env s' ∧ AllAbort env tys B) ∧ Steady s s') ∧ OthersKept s s' ∧
        Others s' ∧ BgKeep s s' ∧ MarkFrom s s') ∨
      (((UnwT env tys B s' ∨ UnwTH env tys B ann s') ∧ Steady s s') ∧ OthersKept s s' ∧
        Others s' ∧ BgKeep s s' ∧ MarkFrom s s')) := by
    have hsub : ∀ w ∈ (SFrame.code g :: fs'), w ∈ ({ s with frames := .code g :: fs' } : State).frames ∨
        w ∈ contFrames ({ s with frames := .code g :: fs' } : State) := fun w hw => .inl hw
    have hW1 : Waits env tys B ann { s with frames := .code g :: fs' } g fs' b :=
      waits_keep g fs' b hW (fun _ _ _ _ _ => ⟨keeps_of_eq rfl, rfl⟩)
        (fun _ hx => ⟨keeps_of_eq rfl, hx⟩) hks hFU'.own hsub (fun _ _ _ _ _ => linKeepAt_of_eq rfl)
        (Nat.le_refl _)
    have hC1 : Chain env tys B ann { s with frames := .code g :: fs' } g.body g.henv fs' :=
      chain_keep fs' g.body g.henv hC (fun _ _ _ _ _ => ⟨keeps_of_eq rfl, rfl⟩)
        (fun _ hx => ⟨keeps_of_eq rfl, hx⟩) hks hFU'.own
        (fun w hw => hsub w (List.mem_cons_of_mem _ hw)) (fun _ _ _ _ _ => linKeepAt_of_eq rfl)
        (Nat.le_refl _) (Nat.le_refl _) (fun _ _ h => h.keep (contsSame_of_eq rfl))
    refine safe_bind _ _ _ _ _ (deliver_waits env tys B ann hP _ g fs' b bd l n k v rfl hW1 hC1 hid
      hks hFU'.disj hFU'.own hbd hp hkl hvk hty hFU'.ot) ?_
    rintro _ s2 ⟨⟨⟨⟨h0, hnu2⟩, hcm⟩, hOS⟩, hpm2⟩
    have hOK : OthersKept s s2 := hOS.1
    have hBG : BgKeep s s2 := hOS.2.2.1
    have hMF : MarkFrom s s2 := by
      refine MarkFrom.trans (s2 := { s with frames := .code g :: fs' }) ?_ hOS.2.2.2 (Nat.le_refl _) hOS.2.2.1.2.2.1
      refine markFrom_sub (fun w hw => .inr ?_) (fun x hx => .inl hx)
      rcases List.mem_append.mp hw with hw | hw
      · exact List.mem_append_left _ (by rw [hfr]; exact List.mem_cons_of_mem _ hw)
      · exact List.mem_append_right _ hw
    have hO2 : Others s2 := hFU'.ot.step' hOS.1 hOS.2.1 hcm.conts.2.2.1
    have hnf2 : NoFresh s2 := hFU'.nf.keep hcm.conts
    have hS : Steady s s2 := hcm.steady
    refine safe_bind _ _ s2 _ (fun st s' => s' = s2 ∧ st = s2) ⟨rfl, rfl⟩ ?_
    rintro st s3 ⟨e1, e2⟩
    subst e2; subst e1
    split
    · have hv2 := hcm.1
      simp only [schedView, Prod.mk.injEq] at hv2
      have ht2 : s3.tasks[s3.cur]? = some t := by rw [hv2.1, hv2.2.1]; exact ht
      have hc2 : AllCode s3.frames := by
        obtain ⟨f2, ws3, _, hfr2, -, -, -, -, hc2, -⟩ := h0
        rw [hfr2]
        rcases chain_code' f2 ws3 hc2 with h | ⟨_, _, _, _, _, _, _, e, _⟩
        · exact h
        · rw [hfr2, e] at hnu2
          exact absurd (hnu2 _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))) (by simp [isUnwind])
      cases hcn : t.cancel
      · refine safe_bind _ _ s3 _ _ (safe_checkInterruptF s3 t ht2 hcn hc2) ?_
        rintro _ s4 (⟨-, rfl, -⟩ | ⟨-, hL⟩)
        · exact .inl ⟨⟨⟨h0, hnf2⟩, hS⟩, hOK, hO2, hBG, hMF, hpm2⟩
        · -- An expired timeout fires (U5b), or a child of a scope failed (stage X4).
          have hML := hMF.trans (markFrom_int hL) hBG.2.2.1 (Nat.le_of_eq hL.nextId.symm)
          obtain ⟨⟨hT, hst⟩, hOS'⟩ := late_inv0 hP h0 hnf2 hO2 (hso.of_view hcm.1) hL
          have hBG := hBG.int hL
          obtain ⟨_, _, _, _, _, _, _, -, -, -, rfl⟩ := hL
          have hO4 := hO2.step' hOS'.1 hOS'.2.1 rfl
          exact .inr (.inr ⟨⟨hT, hS.trans hst.steady⟩, hOK, hO4, hBG, hML⟩)
      · -- A cancelled task aborts (U4a).
        refine safe_bind _ _ s3 _ _ (safe_checkInterrupt_cancel s3 t ht2 hcn hc2) ?_
        rintro _ _ rfl
        obtain ⟨⟨hU, hst⟩, hOS'⟩ := abort_inv0 hP (hca hcn) h0 hnf2 hO2 .cancelled hnu2
        exact .inr (.inl ⟨rfl, ⟨hU, hS.trans hst.steady⟩, hOK, hO2.step' hOS'.1 hOS'.2.1 rfl, hBG,
          hMF.trans hOS'.2.2.2 hBG.2.2.1 hOS'.2.2.1.2.2.1⟩)
    · exact .inl ⟨⟨⟨h0, hnf2⟩, hS⟩, hOK, hO2, hBG, hMF, hpm2⟩
  unfold Safe
  rw [run_step_pre env s _ _ _ pre _ hfr fun _ => noPend_nil s]
  unfold unwindStep
  simp only [run_bind, run_get, Bool.not_true, Bool.false_eq_true, ↓reduceIte, run_modify]
  unfold Safe at hmain
  simp only [run_bind, run_get] at hmain
  exact hmain

end Weft.Safety
