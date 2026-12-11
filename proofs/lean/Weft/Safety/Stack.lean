/-
The stack of frames (Track M, stage M5): the top frame steps in a body of the
fragment, and each frame below it waits at a call of the fragment for its result.
The cells of two frames are not the same. A step keeps this invariant
(`stack_step`): a step in the top frame, a call (a new frame on top), and a `Return`
to a waiting frame.
-/
import Weft.Safety.Entry
import Weft.Safety.Push

namespace Weft.Safety

open Weft.Sem Weft.IR

/-- Two stack frames have no cell in common. -/
def Disj (x y : SFrame) : Prop :=
  ∀ (l₁ l₂ : LocalId) (a : Addr), x.cellOf l₁ = some a → y.cellOf l₂ = some a → False

/-- A call of the native function `Vec.new` whose result goes to a whole `Vec` local
(M6 part 4). -/
def NewCall (env : Env) (tys : Tys) (bd : Body) (fn : FnId) (args : Array Operand)
    (dest : Place) (n : Option BlockId) : Prop :=
  ∃ d nn e, n = some nn ∧ dest.proj = #[] ∧ args = #[] ∧ env.prog.fns[fn]? = some d ∧
    d.body = none ∧ d.intrinsic = none ∧ env.externs.find? (·.f == fn) = none ∧
    d.name = "Vec.new" ∧ vecOf tys bd dest.local = some e

/-- A call of the native function `Vec.push` on a receiver (M6 part 4). -/
def PushCall (env : Env) (tys : Tys) (bd : Body) (i : Cells) (fn : FnId) (args : Array Operand)
    (dest : Place) (n : Option BlockId) : Prop :=
  ∃ d nn, n = some nn ∧ dest.proj = #[] ∧ env.prog.fns[fn]? = some d ∧
    d.body = none ∧ d.intrinsic = none ∧ env.externs.find? (·.f == fn) = none ∧
    d.name = "Vec.push" ∧ PushOk tys bd i args dest.local

/-- A call of the native function `Vec.len` on a receiver (M6 part 4). -/
def LenCall (env : Env) (tys : Tys) (bd : Body) (i : Cells) (fn : FnId) (args : Array Operand)
    (dest : Place) (n : Option BlockId) : Prop :=
  ∃ d nn, n = some nn ∧ dest.proj = #[] ∧ env.prog.fns[fn]? = some d ∧
    d.body = none ∧ d.intrinsic = none ∧ env.externs.find? (·.f == fn) = none ∧
    d.name = "Vec.len" ∧ LenOk tys bd i args dest.local

/-- A call of a native function of the fragment, in init state `i`. -/
def NativeCall (env : Env) (tys : Tys) (bd : Body) (i : Cells) (fn : FnId) (args : Array Operand)
    (dest : Place) (n : Option BlockId) : Prop :=
  NewCall env tys bd fn args dest n ∨ PushCall env tys bd i fn args dest n ∨
    LenCall env tys bd i fn args dest n

/-- A native function has no body. -/
theorem NativeCall.noBody {env : Env} {tys : Tys} {bd : Body} {i : Cells} {fn : FnId}
    {args : Array Operand} {dest : Place} {n : Option BlockId}
    (h : NativeCall env tys bd i fn args dest n) :
    ∃ d, env.prog.fns[fn]? = some d ∧ d.body = none := by
  rcases h with ⟨d, -, -, -, -, -, hd, hb, -⟩ | ⟨d, -, -, -, hd, hb, -⟩ | ⟨d, -, -, -, hd, hb, -⟩
  all_goals exact ⟨d, hd, hb⟩

/-- The program of the fragment: the bodies `B`, each with a cell annotation and an
init annotation (`ann`). Each body of `B` is of the fragment, and each call in it
calls a body of `B` with arguments of the kinds of the parameters. -/
structure ProgFrag (env : Env) (tys : Tys) (B : BodyId → Prop)
    (ann : BodyId → CellAnn × CellAnn) : Prop where
  body : ∀ b, B b → ∃ bd, env.prog.bodies[b]? = some bd ∧ Frag tys bd (ann b).1 (ann b).2 ∧
    NoRegion env b
  call : ∀ b bd, B b → env.prog.bodies[b]? = some bd →
    ∀ (k : BlockId) (blk : Block) (c0 i0 : Cells), bd.blocks[k]? = some blk →
    (ann b).1[k]? = some (some c0) → (ann b).2[k]? = some (some i0) →
    ∀ fn ty args dest caps n u, blk.term.kind = .Call (.Fn fn ty) args dest caps n u →
    (∃ d cb_id cb nn kr, n = some nn ∧ dest.proj = #[] ∧ env.prog.fns[fn]? = some d ∧
      d.body = some cb_id ∧ B cb_id ∧ EntryOk env cb_id cb ∧
      ArgsTyped tys bd cb [] (i0.run (stmtsInit blk blk.stmts.size)) args.toList
        cb.params.toList ∧
      kindOf tys cb cb.ret = some kr ∧ kindOf tys bd dest.local = some kr) ∨
    NativeCall env tys bd (i0.run (stmtsInit blk blk.stmts.size)) fn args dest n

/-- Frame `g` (with the frames `fs` below it) waits at a call of the fragment for
the result of body `b`. -/
structure Waits (env : Env) (tys : Tys) (B : BodyId → Prop) (ann : BodyId → CellAnn × CellAnn)
    (s : State) (g : Frame) (fs : List SFrame) (b : BodyId) : Prop where
  inB : B g.body
  pos : ∃ (bd : Body) (blk : Block) (c0 i0 : Cells) (fn : FnId) (ty : Array TyId)
      (args : Array Operand) (l : LocalId) (caps : CapArgs) (n : BlockId) (u : Option BlockId)
      (d : FnDecl),
    env.prog.bodies[g.body]? = some bd ∧ bd.blocks[g.block]? = some blk ∧
    (ann g.body).1[g.block]? = some (some c0) ∧ (ann g.body).2[g.block]? = some (some i0) ∧
    blk.cleanup = false ∧ g.stmt = blk.stmts.size ∧ blk.term.kind = .Call (.Fn fn ty) args ⟨l, #[]⟩ caps (some n) u ∧
    g.pending = some ⟨⟨l, #[]⟩, some n⟩ ∧ g.chain = false ∧
    env.prog.fns[fn]? = some d ∧ d.body = some b ∧
    FrameInv tys bd { s with frames := .code g :: fs } g
      (c0.run (stmtsOps bd blk blk.stmts.size))
      ((i0.run (stmtsInit blk blk.stmts.size)).run (args.toList.flatMap Operand.initOps))

/-- Each frame of `ws` waits for the result of the frame above it; the top one waits
for body `b`. -/
def Chain (env : Env) (tys : Tys) (B : BodyId → Prop) (ann : BodyId → CellAnn × CellAnn)
    (s : State) : BodyId → List SFrame → Prop
  | _, [] => True
  | b, .code g :: fs => Waits env tys B ann s g fs b ∧ Chain env tys B ann s g.body fs
  | _, _ => False

/-- The stack invariant: the top frame is at a body of the fragment, the frames below
it wait, and no two frames have a cell in common. -/
def StackInv (env : Env) (tys : Tys) (B : BodyId → Prop) (ann : BodyId → CellAnn × CellAnn)
    (s : State) : Prop :=
  ∃ f ws bd, s.frames = .code f :: ws ∧ B f.body ∧ env.prog.bodies[f.body]? = some bd ∧
    At env tys bd (ann f.body).1 (ann f.body).2 s f ∧ f.chain = false ∧
    Chain env tys B ann s f.body ws ∧ List.Pairwise Disj s.frames

/-- The frames of a chain keep their invariants in a new state where their cells
have the same contents. -/
theorem chain_keep {env : Env} {tys : Tys} {B : BodyId → Prop} {ann : BodyId → CellAnn × CellAnn}
    {s s' : State} (ws : List SFrame) (b : BodyId) (h : Chain env tys B ann s b ws)
    (hh : ∀ w ∈ ws, ∀ (l : LocalId) (a : Addr), w.cellOf l = some a →
      Keeps s s' a ∧ s'.kept.getD a false = s.kept.getD a false)
    (hks : s'.kept.size ≤ s'.heap.size) (hown : OwnInv s') (hsub : ∀ w ∈ ws, w ∈ s'.frames) :
    Chain env tys B ann s' b ws := by
  induction ws generalizing b with
  | nil => trivial
  | cons w ws ih =>
    cases w with
    | code g =>
      obtain ⟨⟨hB, bd, blk, c0, i0, fn, ty, args, l, caps, n, u, d, h1, h2, h3, h4, h0, h5, h6, h7,
        h8, h9, h10, hinv⟩, hc⟩ := h
      refine ⟨⟨hB, bd, blk, c0, i0, fn, ty, args, l, caps, n, u, d, h1, h2, h3, h4, h0, h5, h6, h7,
        h8, h9, h10, ?_⟩, ih _ hc (fun w hw => hh w (List.mem_cons_of_mem _ hw))
          (fun w hw => hsub w (List.mem_cons_of_mem _ hw))⟩
      refine inv_keep (s' := { s' with frames := .code g :: ws }) hinv ⟨ws, rfl⟩ ?_ hks rfl ?_
        (own_sub hown rfl rfl fun a ⟨w, hw, l, hl⟩ => ⟨w, hsub w hw, l, hl⟩)
      · intro l' a ha
        exact hh (.code g) (List.mem_cons_self ..) l' a ((cellOf_code g l' a).mpr ha)
      · intro w hw l' b hb
        exact (hh w (List.mem_cons_of_mem _ hw) l' b hb).1
    | _ => exact absurd h (by simp [Chain])

theorem readsOk_append (u : Cells) (xs ys : List CellOp) :
    readsOk u (xs ++ ys) = (readsOk u xs && readsOk (u.run xs) ys) := by
  induction xs generalizing u with
  | nil => simp [readsOk, Cells.run]
  | cons x xs ih =>
    simp only [List.cons_append, readsOk, ih, Bool.and_assoc]
    rfl

theorem readsOk_uses (u : Cells) (ops : List CellOp) (hu : UsesOnly ops)
    (h : readsOk u ops = true) (l : LocalId) (hl : CellOp.use l ∈ ops) : u.has l = true := by
  induction ops with
  | nil => cases hl
  | cons op ops ih =>
    obtain ⟨j, rfl⟩ := hu op (List.mem_cons_self ..)
    simp only [readsOk, Bool.and_eq_true] at h
    have hst : u.step (.use j) = u := run_usesOnly u [.use j] (fun o ho => by
      simp at ho; exact ⟨j, ho⟩)
    rcases List.mem_cons.mp hl with e | hl
    · cases e; exact h.1
    · rw [hst] at h
      exact ih (fun o ho => hu o (List.mem_cons_of_mem _ ho)) h.2 hl

/-- The cells of the frames of a chain are in the heap. -/
theorem chain_lt {env : Env} {tys : Tys} {B : BodyId → Prop} {ann : BodyId → CellAnn × CellAnn}
    {s : State} (ws : List SFrame) (b : BodyId) (h : Chain env tys B ann s b ws) :
    ∀ w ∈ ws, ∀ (l : LocalId) (a : Addr), w.cellOf l = some a → a < s.heap.size := by
  induction ws generalizing b with
  | nil => intro w hw; cases hw
  | cons w ws ih =>
    cases w with
    | code g =>
      obtain ⟨⟨-, bd, blk, c0, i0, fn, ty, args, l, caps, n, u, d, -, -, -, -, -, -, -, -, -,
        -, -, hinv⟩, hc⟩ := h
      intro w hw l' a ha
      rcases List.mem_cons.mp hw with rfl | hw
      · exact addr_lt hinv ((cellOf_code g l' a).mp ha)
      · exact ih _ hc w hw l' a ha
    | _ => exact absurd h (by simp [Chain])

theorem frag_unique {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} (hP : ProgFrag env tys B ann) (b : BodyId) (bd : Body)
    (hB : B b) (hb : env.prog.bodies[b]? = some bd) :
    Frag tys bd (ann b).1 (ann b).2 ∧ NoRegion env b := by
  obtain ⟨bd', hb', hf, hr⟩ := hP.body b hB
  rw [hb] at hb'; cases hb'
  exact ⟨hf, hr⟩

theorem calm_argCells (cb : Body) (args : List Val) (s : State) :
    Calm s (argCells cb args s).2 := by
  have : ∀ (xs : List (LocalId × Val)) (p : Array (Option Addr) × State),
      Calm p.2 (xs.foldl (fun p x => argStep x p) p).2 := by
    intro xs
    induction xs with
    | nil => intro p; exact calm_same rfl rfl
    | cons x xs ih =>
      intro p
      simp only [List.foldl_cons]
      refine (ih _).trans ?_
      unfold argStep; split <;> exact calm_same rfl rfl
  exact this _ _

theorem calm_callState (b : BodyId) (cb : Body) (f : Frame) (dest : Place)
    (next : Option BlockId) (vs : List Val) (s : State) :
    Calm s (callState b cb f dest next vs s) :=
  (calm_argCells cb vs _ : Calm _ _).trans (calm_withTop s _)

/-- A step of the top frame that keeps it in its body, with the cells of the frame
and their buffers as its footprint, keeps the stack invariant. -/
theorem stack_frame (env : Env) (tys : Tys) (B : BodyId → Prop)
    (ann : BodyId → CellAnn × CellAnn) (s : State) (f : Frame)
    (ws : List SFrame) (bd : Body) (hfr : s.frames = .code f :: ws) (hB : B f.body)
    (hb : env.prog.bodies[f.body]? = some bd) (hat : At env tys bd (ann f.body).1 (ann f.body).2 s f)
    (hch : f.chain = false) (hc : Chain env tys B ann s f.body ws)
    (hd : List.Pairwise Disj s.frames)
    (hstep : Safe (step env) s fun _ s' =>
      (∃ g, At env tys bd (ann f.body).1 (ann f.body).2 s' g ∧ NewCells f g s ∧
        g.body = f.body ∧ g.chain = f.chain) ∧
      Foot f (fun b => ∃ (l : LocalId) (a : Addr), f.cells[l]? = some (some a) ∧
        b ∈ bufsAt s.heap a) s s') :
    Safe (step env) s fun _ s' => StackInv env tys B ann s' ∧ Calm s s' := by
  refine safe_mono _ s _ _ hstep ?_
  rintro _ s' ⟨⟨g, hat', hnew, hgb, hgc⟩, hft⟩
  refine ⟨?_, hft.2.2.2⟩
  obtain ⟨xs, hxs⟩ := hat'.pos.choose_spec.choose_spec.choose_spec.2.2.2.2.2.top
  have htl := hft.2.2.1
  rw [hxs, hfr] at htl
  simp only [List.tail_cons] at htl
  subst htl
  have hlt := chain_lt _ f.body hc
  have hdis : ∀ w ∈ xs, Disj (.code f) w := (List.pairwise_cons.mp (hfr ▸ hd)).1
  have hks : s'.kept.size ≤ s'.heap.size :=
    hat'.pos.choose_spec.choose_spec.choose_spec.2.2.2.2.2.ksz
  refine ⟨g, xs, bd, hxs, hgb ▸ hB, hgb ▸ hb, hgb ▸ hat', hgc ▸ hch, hgb ▸ ?_, ?_⟩
  · refine chain_keep _ f.body hc ?_ hks
      hat'.pos.choose_spec.choose_spec.choose_spec.2.2.2.2.2.own
      (fun w hw => by rw [hxs]; exact List.mem_cons_of_mem _ hw)
    intro w hw l a ha
    have hca : IsCell s a := ⟨w, by rw [hfr]; exact List.mem_cons_of_mem _ hw, l, ha⟩
    refine hft.2.1 a (hlt w hw l a ha) ?_ ?_
    · intro l' hl'
      exact hdis w hw l' l a ((cellOf_code f l' a).mpr hl') ha
    · rintro ⟨l', a', hl', hm⟩
      exact (hat.pos.choose_spec.choose_spec.choose_spec.2.2.2.2.2.own.out a' a
        (isCell_top hat.pos.choose_spec.choose_spec.choose_spec.2.2.2.2.2.top hl') hm).1 hca
  · rw [hxs]
    refine List.pairwise_cons.mpr ⟨?_, (List.pairwise_cons.mp (hfr ▸ hd)).2⟩
    intro w hw l₁ l₂ a h₁ h₂
    rcases hnew l₁ a ((cellOf_code g l₁ a).mp h₁) with ⟨l', hl'⟩ | hge
    · exact hdis w hw l' l₂ a ((cellOf_code f l' a).mpr hl') h₂
    · exact absurd (hlt w hw l₂ a h₂) (Nat.not_lt.mpr hge)

/-- A step of the top frame inside its body keeps the stack invariant. -/
theorem stack_inner (env : Env) (tys : Tys) (B : BodyId → Prop)
    (ann : BodyId → CellAnn × CellAnn) (hP : ProgFrag env tys B ann) (s : State) (f : Frame)
    (ws : List SFrame) (bd : Body) (hfr : s.frames = .code f :: ws) (hB : B f.body)
    (hb : env.prog.bodies[f.body]? = some bd) (hat : At env tys bd (ann f.body).1 (ann f.body).2 s f)
    (hch : f.chain = false) (hc : Chain env tys B ann s f.body ws)
    (hd : List.Pairwise Disj s.frames)
    (hnr : ∀ blk, bd.blocks[f.block]? = some blk → f.stmt = blk.stmts.size →
      blk.term.kind.leaves = false) :
    Safe (step env) s fun _ s' => StackInv env tys B ann s' ∧ Calm s s' :=
  -- The step may change the buffers of the cells of `f`: no cell of a frame below.
  stack_frame env tys B ann s f ws bd hfr hB hb hat hch hc hd
    (step_at env tys bd _ _ s f (frag_unique hP f.body bd hB hb).1 hat hnr
      fun l a h _ hb => ⟨l, a, h, hb⟩)

/-- The state of a frame of the fragment at the entry of its body. -/
theorem at_entry (env : Env) (tys : Tys) (cb : Body) (ca ia : CellAnn) (s : State)
    (g : Frame) (hb : env.prog.bodies[g.body]? = some cb) (hr : NoRegion env g.body)
    (htys : env.tys = tys) (hfrag : Frag tys cb ca ia) (hblk : g.block = cb.entry) (hst : g.stmt = 0)
    (hcl : ∀ blk, cb.blocks[cb.entry]? = some blk → blk.cleanup = false)
    (hinv : FrameInv tys cb s g cb.entryCells cb.entryInit) :
    At env tys cb ca ia s g := by
  obtain ⟨t, ht, hsub⟩ := hfrag.cells.2.1
  obtain ⟨t', ht', hsub'⟩ := hfrag.init.2.1
  have hlt : cb.entry < cb.blocks.size := hfrag.cells.1 ▸ lt_of_getElem? ht
  refine ⟨hb, hr, ⟨cb.blocks[cb.entry], t, t', ?_, ?_, ?_, hcl _ (Array.getElem?_eq_getElem hlt),
    ?_, ?_⟩, htys⟩
  · rw [hblk]; exact Array.getElem?_eq_getElem hlt
  · rw [hblk]; exact ht
  · rw [hblk]; exact ht'
  · rw [hst]; exact Nat.zero_le _
  · rw [hst]
    simp only [stmtsOps, stmtsInit, List.take_zero, List.flatMap_nil]
    exact inv_sub hinv hsub hsub'

/-- A call of the fragment keeps the stack invariant: the callee frame is on top at
its entry, and the caller waits. -/
theorem stack_call (env : Env) (tys : Tys) (B : BodyId → Prop)
    (ann : BodyId → CellAnn × CellAnn) (hP : ProgFrag env tys B ann) (s : State) (f : Frame)
    (ws : List SFrame) (bd : Body) (hfr : s.frames = .code f :: ws) (hB : B f.body)
    (hb : env.prog.bodies[f.body]? = some bd) (hat : At env tys bd (ann f.body).1 (ann f.body).2 s f)
    (hch : f.chain = false) (hc : Chain env tys B ann s f.body ws)
    (hd : List.Pairwise Disj s.frames) (blk : Block)
    (hblk : bd.blocks[f.block]? = some blk) (hend : f.stmt = blk.stmts.size)
    (fn : FnId) (ty : Array TyId) (args : Array Operand) (dest : Place) (caps : CapArgs)
    (n : Option BlockId) (u : Option BlockId)
    (hk : blk.term.kind = .Call (.Fn fn ty) args dest caps n u) :
    Safe (step env) s fun _ s' => StackInv env tys B ann s' ∧ Calm s s' := by
  have htys := hat.tyEq
  have hat1 := hat
  obtain ⟨-, -, ⟨blk', c0, i0, hblk', hc0, hi0, hcl, -, hinv⟩, -⟩ := hat
  rw [hblk] at hblk'; cases hblk'
  obtain ⟨d, cb_id, cb, nn, kr, rfl, hproj, hd', hdb, hBc, he, hty, -, -⟩ |
      ⟨d, nn, e, rfl, hproj, hargs, hd', hdb, hi, hx, hnm, he⟩ |
      ⟨d, nn, rfl, hproj, hd', hdb, hi, hx, hnm, hok⟩ | ⟨d, nn, rfl, hproj, hd', hdb, hi, hx, hnm, hok⟩ :=
    hP.call f.body bd hB hb f.block blk c0 i0 hblk hc0 hi0 fn ty args dest caps n u hk
  rotate_left
  · -- A call of `Vec.new`: one step of the frame.
    obtain ⟨l, pj⟩ := dest
    simp only at hproj
    subst hproj hargs
    have hfrag := (frag_unique hP f.body bd hB hb).1
    have hlt' : f.block < bd.blocks.size := lt_of_getElem? hblk
    have hbe : bd.blocks[f.block] = blk := by
      rw [Array.getElem?_eq_getElem hlt'] at hblk; exact Option.some.inj hblk
    have hug : UsesOnly blk.term.kind.useOps := by
      rw [hk]
      exact usesOnly_append (usesOnly_append (fun _ h => by cases h) (usesOnly_flatMap _))
        (usesOnly_place _)
    obtain ⟨-, hops, -, -⟩ := (hbe ▸ hfrag.cells.2.2 f.block hlt') c0 hc0
    rw [Body.blockOps, opsOk_append, ← stmtsOps_all] at hops
    have hcl' : (c0.run (stmtsOps bd blk blk.stmts.size)).has l = true := by
      simp only [Bool.and_eq_true] at hops
      refine opsOk_uses bd _ _ hug hops.2 l ?_
      rw [hk]; simp [TermKind.useOps, Place.useOps]
    rw [hend] at hinv
    obtain ⟨b, hbc⟩ := hinv.cell l hcl'
    have hlt0 : ∀ a, IsCell s a → a < s.heap.size := by
      rintro a ⟨w, hw, x, hx⟩
      rw [hfr] at hw
      rcases List.mem_cons.mp hw with rfl | hw'
      · exact addr_lt hinv ((cellOf_code f x a).mp hx)
      · exact chain_lt _ f.body hc w hw' x a hx
    exact stack_frame env tys B ann s f ws bd hfr hB hb hat1 hch hc hd
      (new_step env tys bd _ _ s f hfrag hat1 blk hblk hend fn ty l caps nn u hk d hd' hdb hi hx
        hnm e he hch hlt0 b hbc fun l a h x hx => ⟨l, a, h, hx⟩)
  · -- A call of `Vec.push`: one step of the frame.
    obtain ⟨l, pj⟩ := dest
    simp only at hproj
    subst hproj
    have hfrag := (frag_unique hP f.body bd hB hb).1
    exact stack_frame env tys B ann s f ws bd hfr hB hb hat1 hch hc hd
      (push_step env tys bd _ _ s f hfrag hat1 blk hblk hend fn ty args l caps nn u hk d hd' hdb hi
        hx hnm hch (fun i1 hi1 => by rw [hi0] at hi1; cases hi1; exact hok)
        fun l a h x hx => ⟨l, a, h, hx⟩)
  · -- A call of `Vec.len`: one step of the frame.
    obtain ⟨l, pj⟩ := dest
    simp only at hproj
    subst hproj
    have hfrag := (frag_unique hP f.body bd hB hb).1
    exact stack_frame env tys B ann s f ws bd hfr hB hb hat1 hch hc hd
      (len_step env tys bd _ _ s f hfrag hat1 blk hblk hend fn ty args l caps nn u hk d hd' hdb hi
        hx hnm hch fun i1 hi1 => by rw [hi0] at hi1; cases hi1; exact hok)
  obtain ⟨l, pj⟩ := dest
  simp only at hproj
  subst hproj
  have hat0 : At env tys bd (ann f.body).1 (ann f.body).2 s f :=
    ⟨hb, (frag_unique hP f.body bd hB hb).2, ⟨blk, c0, i0, hblk, hc0, hi0, hcl, by omega, hinv⟩,
      htys⟩
  refine safe_mono _ s _ _ (call_step (O := fun _ => False) env tys bd _ _ s f hat0 blk c0 i0 hblk hc0 hi0 hend fn ty
    args ⟨l, #[]⟩ caps nn u hk d cb_id cb hd' hdb he hty) ?_
  rintro _ s' ⟨vs, s1, fs, hfs, hfr1, hinv1, hft, hs', hG, hfr', hsz, hold, hnew⟩
  rw [hfr] at hfs; cases hfs
  refine ⟨?_, Calm.trans (hs' ▸ calm_callState _ _ _ _ _ _ _) hft.2.2.2⟩
  have hlt := chain_lt _ f.body hc
  have hs1 : s.heap.size ≤ s1.heap.size := hft.1
  have hks : s'.kept.size ≤ s'.heap.size := hG.ksz
  have hfl : ∀ (l' : LocalId) (a : Addr), f.cells[l']? = some (some a) → a < s1.heap.size :=
    fun l' a ha => addr_lt hinv1 ha
  have hd0 := hfr ▸ hd
  have hdf : ∀ w ∈ ws, Disj (.code f) w := (List.pairwise_cons.mp hd0).1
  -- A cell of a frame below keeps its value or its shape from `s` to `s'`.
  have hbelow : ∀ w ∈ ws, ∀ (l' : LocalId) (a : Addr), w.cellOf l' = some a →
      Keeps s s' a ∧ s'.kept.getD a false = s.kept.getD a false := by
    intro w hw l' a ha
    have hal := hlt w hw l' a ha
    have hnf : ∀ j : LocalId, f.cells[j]? ≠ some (some a) :=
      fun j hj => hdf w hw j l' a ((cellOf_code f j a).mpr hj) ha
    obtain ⟨hk1, hk2⟩ := hft.2.1 a hal hnf id
    obtain ⟨hk3, hk4⟩ := hold a (Nat.lt_of_lt_of_le hal hs1)
    exact ⟨keeps_trans hk1 (keeps_of_eq hk3), hk4.trans hk2⟩
  generalize hGdef : entryFrame cb_id cb f.henv
    (argCells cb vs (withTop s1 { f with pending := some ⟨⟨l, #[]⟩, some nn⟩ })) = G at hG hfr' hnew
  have hGb : G.body = cb_id := by rw [← hGdef]; rfl
  refine ⟨G, .code { f with pending := some ⟨⟨l, #[]⟩, some nn⟩ } :: ws, cb, hfr', hGb ▸ hBc,
    hGb ▸ he.body, ?_, by rw [← hGdef]; rfl, ?_, ?_⟩
  · have hfc := (frag_unique hP cb_id cb hBc he.body).1
    exact at_entry env tys cb _ _ s' G (hGb ▸ he.body) (hGb ▸ he.reg) htys (hGb ▸ hfc)
      (by rw [← hGdef]; rfl) (by rw [← hGdef]; rfl) he.entry hG
  · refine ⟨⟨hB, bd, blk, c0, i0, fn, ty, args, l, caps, nn, u, d, hb, hblk, hc0, hi0, hcl, hend, hk,
      rfl, hch, hd', hGb ▸ hdb, ?_⟩, ?_⟩
    · have h1 := inv_keep (s' := { s' with frames := .code f :: ws }) hinv1 ⟨ws, rfl⟩
        (fun l' a ha => ⟨keeps_of_eq (hold a (hfl l' a ha)).1, (hold a (hfl l' a ha)).2⟩) hks
        (by rw [hfr1])
        (fun w hw l' b hb => keeps_of_eq (hold b (Nat.lt_of_lt_of_le
          (hlt w (by rw [hfr1] at hw; exact hw) l' b hb) hs1)).1)
        (own_sub hG.own rfl rfl fun a ⟨w, hw, l', hl⟩ => by
          rcases List.mem_cons.mp hw with rfl | hw
          · exact ⟨.code { f with pending := some ⟨⟨l, #[]⟩, some nn⟩ },
              by rw [hfr']; exact List.mem_cons_of_mem _ (List.mem_cons_self ..), l', hl⟩
          · exact ⟨w, by rw [hfr']; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw),
              l', hl⟩)
      exact inv_move h1 ⟨ws, rfl⟩ rfl rfl rfl rfl rfl rfl
    · exact chain_keep _ f.body hc hbelow hks hG.own
        (fun w hw => by rw [hfr']; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw))
  · rw [hfr']
    refine List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨?_, (List.pairwise_cons.mp hd0).2⟩⟩
    · intro w hw l₁ l₂ a h₁ h₂
      have hge := hnew l₁ a ((cellOf_code G l₁ a).mp h₁)
      rcases List.mem_cons.mp hw with rfl | hw
      · exact absurd (hfl l₂ a ((cellOf_code _ l₂ a).mp h₂)) (Nat.not_lt.mpr hge)
      · exact absurd (Nat.lt_of_lt_of_le (hlt w hw l₂ a h₂) hs1) (Nat.not_lt.mpr hge)
    · exact hdf

theorem mem_ownList {s : State} {bd : Body} {f : Frame} {x : Addr} (h : x ∈ ownList s bd f) :
    ∃ l : LocalId, f.cells[l]? = some (some x) := by
  simp only [ownList, List.mem_filterMap] at h
  obtain ⟨l, -, hl⟩ := h
  refine ⟨l, ?_⟩
  simp only [ownPred] at hl
  split at hl
  · cases hl
  · generalize hc : f.cells[l]? = c at hl
    rcases c with _ | _ | a'
    · cases hl
    · cases hl
    · have : a' = x := by
        revert hl
        cases (s.heap[a']? matches some (some _)) && !(s.kept.getD a' false) <;> simp
      subst this; rfl

theorem storeCell_size (s : State) (a : Addr) (x : Val) :
    (storeCell s a x).heap.size = s.heap.size := by
  simp [storeCell]

theorem heap_size_foldl_free (xs : List Addr) (s : State) :
    (xs.foldl freeState s).heap.size = s.heap.size := by
  induction xs generalizing s with
  | nil => rfl
  | cons a xs ih => simp only [List.foldl_cons]; rw [ih]; simp [freeState]

/-- A `Return` of the top frame to the frame that waits below it keeps the stack
invariant: the caller gets the result in its destination local and goes on at the
next block. -/
theorem stack_return (env : Env) (tys : Tys) (B : BodyId → Prop)
    (ann : BodyId → CellAnn × CellAnn) (hP : ProgFrag env tys B ann) (s : State) (f g : Frame)
    (rest : List SFrame) (bd : Body) (hfr : s.frames = .code f :: .code g :: rest)
    (hB : B f.body) (hb : env.prog.bodies[f.body]? = some bd)
    (hat : At env tys bd (ann f.body).1 (ann f.body).2 s f)
    (hc : Chain env tys B ann s f.body (.code g :: rest))
    (hd : List.Pairwise Disj s.frames) (blk : Block)
    (hblk : bd.blocks[f.block]? = some blk) (hend : f.stmt = blk.stmts.size)
    (hk : blk.term.kind = .Return) :
    Safe (step env) s fun _ s' => StackInv env tys B ann s' ∧ Calm s s' := by
  have htys := hat.tyEq
  obtain ⟨-, -, ⟨blk', c0, i0, hblk', hc0, hi0, -, -, hinv⟩, -⟩ := hat
  rw [hblk] at hblk'; cases hblk'
  rw [hend] at hinv
  have hfrag := (frag_unique hP f.body bd hB hb).1
  have hlt : f.block < bd.blocks.size := lt_of_getElem? hblk
  have hbe : bd.blocks[f.block] = blk := by
    rw [Array.getElem?_eq_getElem hlt] at hblk; exact Option.some.inj hblk
  -- The result of the frame has a value.
  obtain ⟨-, hrd, -⟩ := (hbe ▸ hfrag.init.2.2 f.block hlt) i0 hi0
  rw [Body.initBlockOps, readsOk_append, ← stmtsInit_all, hk] at hrd
  have hret : (i0.run (stmtsInit blk blk.stmts.size)).has bd.ret = true := by
    simp only [Bool.and_eq_true] at hrd
    exact readsOk_uses _ [.use bd.ret] (fun o ho => by simp at ho; exact ⟨_, ho⟩) hrd.2 bd.ret
      (by simp)
  -- The caller.
  obtain ⟨⟨hBg, bdg, blkg, c0g, i0g, fn, ty, args, l, caps, n, u, d, hbg, hblkg, hc0g, hi0g,
    hclg, hendg, hkg, hpg, hchg, hdg, hdbg, hinvg⟩, hcr⟩ := hc
  obtain ⟨d', cb_id, cb, nn, kr, hnn, -, hd'', hdb', -, he, hty, hkcb, hkl⟩ | hnat :=
    hP.call g.body bdg hBg hbg g.block blkg c0g i0g hblkg hc0g hi0g fn ty args _ caps _ u hkg
  rotate_left
  · -- The caller waits for a body: it is not at a call of a native.
    obtain ⟨d', hd'', hdb'⟩ := hnat.noBody
    rw [hdg] at hd''; cases hd''; rw [hdbg] at hdb'; cases hdb'
  rw [hdg] at hd''; cases hd''
  rw [hdbg] at hdb'; cases hdb'
  rw [he.body] at hb; cases hb
  obtain ⟨a, v, k, ha, hv, hkr, hvk⟩ := hinv.init _ hret (refKindOf_of_kind hkcb) (vecOf_of_kind hkcb) (vrefOf_of_kind hkcb)
  rw [hkcb] at hkr; cases hkr
  cases hnn
  have hfragg := (frag_unique hP g.body bdg hBg hbg).1
  have hrg := (frag_unique hP g.body bdg hBg hbg).2
  have hltg : g.block < bdg.blocks.size := lt_of_getElem? hblkg
  have hbeg : bdg.blocks[g.block] = blkg := by
    rw [Array.getElem?_eq_getElem hltg] at hblkg; exact Option.some.inj hblkg
  have hug : UsesOnly blkg.term.kind.useOps := by
    rw [hkg]
    exact usesOnly_append (usesOnly_append (fun _ h => by cases h) (usesOnly_flatMap _))
      (usesOnly_place _)
  -- The destination local of the caller has a cell.
  obtain ⟨-, hops, -, hsucc⟩ := (hbeg ▸ hfragg.cells.2.2 g.block hltg) c0g hc0g
  rw [Body.blockOps, opsOk_append, ← stmtsOps_all] at hops
  have hcl : (c0g.run (stmtsOps bdg blkg blkg.stmts.size)).has l = true := by
    simp only [Bool.and_eq_true] at hops
    refine opsOk_uses bdg _ _ hug hops.2 l ?_
    rw [hkg]; simp [TermKind.useOps, Place.useOps]
  obtain ⟨b, hbc⟩ := hinvg.cell l hcl
  obtain ⟨-, old, ho, hfl⟩ := hinvg.live l b hbc
  -- No cell of the callee is a cell of the caller or of a frame below it.
  have hd0 := hfr ▸ hd
  have hdf : ∀ w ∈ (SFrame.code g :: rest), Disj (.code f) w := (List.pairwise_cons.mp hd0).1
  have hdg' : ∀ w ∈ rest, Disj (.code g) w :=
    (List.pairwise_cons.mp (List.pairwise_cons.mp hd0).2).1
  have hnf : ∀ (w : SFrame), w ∈ (SFrame.code g :: rest) → ∀ (l' : LocalId) (x : Addr),
      w.cellOf l' = some x → x ∉ ownList (storeCell s a .moved) bd f ∧ x ≠ a := by
    intro w hw l' x hx
    refine ⟨fun hm => ?_, fun he' => ?_⟩
    · obtain ⟨j, hj⟩ := mem_ownList hm
      exact hdf w hw j l' x ((cellOf_code f j x).mpr hj) hx
    · subst he'; exact hdf w hw bd.ret l' x ((cellOf_code f _ x).mpr ha) hx
  have hgb := hnf (.code g) (List.mem_cons_self ..) l b ((cellOf_code g l b).mpr hbc)
  -- The end of the callee drops its own cells: no cell of a frame below is one of
  -- them or one of their buffers.
  have hax : a < s.heap.size := addr_lt hinv ha
  have ht1 : TopIs (storeCell s a .moved) f := topIs_storeCell s f a .moved hinv.top
  have hown1 : OwnInv (storeCell s a .moved) :=
    own_store_flat hinv.own (isCell_top hinv.top ha) hax flat_moved
  have hcl1 : ∀ x ∈ ownList (storeCell s a .moved) bd f, IsCell (storeCell s a .moved) x :=
    fun x hx => by obtain ⟨j, hj⟩ := mem_ownList hx; exact isCell_top ht1 hj
  have hnd1 : (ownList (storeCell s a .moved) bd f).Nodup := ownList_nodup hinv.distinct
  have hcb : ∀ x, IsCell (storeCell s a .moved) x → ∀ y ∈ ownList (storeCell s a .moved) bd f,
      x ∉ bufsAt (storeCell s a .moved).heap y :=
    fun x hx y hy hm => (hown1.out y x (hcl1 y hy) hm).1 hx
  have hcs : ∀ w ∈ (SFrame.code g :: rest), ∀ (l' : LocalId) (x : Addr), w.cellOf l' = some x →
      IsCell (storeCell s a .moved) x :=
    fun w hw l' x hx => ⟨w, by show w ∈ s.frames; rw [hfr]; exact List.mem_cons_of_mem _ hw, l', hx⟩
  obtain ⟨fs, hfs⟩ := hinv.top
  rw [hfr] at hfs; cases hfs
  refine (safe_congr _ _ s _ (run_step_code env s f _ bd blk hfr (he.body) hblk)).mpr ?_
  simp only [show ¬ f.stmt < blk.stmts.size by omega, ↓reduceDIte, hk]
  refine safe_mono _ s _ _ (return_to_code env bd s f g rest a v l b old n hfr he.body ha hv hown1 hcl1
    hnd1 hchg hpg (plain_of_inv hinvg hbc) (fun e => hgb.2 e.symm) hgb.1
    (hcb b (hcs _ (List.mem_cons_self ..) l b ((cellOf_code g l b).mpr hbc))) ho (hfl.flat (vecOf_of_kind hkl)) hrg) ?_
  rintro _ s' ⟨htop, hheap, hkept, htl, hcm⟩
  refine ⟨?_, hcm⟩
  obtain ⟨xs, hxs⟩ := htop
  rw [hxs] at htl; simp only [List.tail_cons] at htl; subst htl
  -- The state after the pop, before the store of the result.
  let P := popState (storeCell s a .moved) bd f (.code g :: xs)
  have hPh : ∀ x : Addr, x ∉ ownList (storeCell s a .moved) bd f → x ≠ a →
      (∀ y ∈ ownList (storeCell s a .moved) bd f, x ∉ bufsAt (storeCell s a .moved).heap y) →
      P.heap[x]? = s.heap[x]? := by
    intro x hx hxa hxb
    show (endState (storeCell s a .moved) (ownList (storeCell s a .moved) bd f)).heap[x]? = _
    rw [heap_endState _ _ _ hx hxb]
    have hne : ¬ a = x := fun h => hxa h.symm
    simp only [storeCell, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds, hne,
      ↓reduceIte]
  have hPk : P.kept = s.kept := by
    show (endState (storeCell s a .moved) (ownList (storeCell s a .moved) bd f)).kept = _
    rw [kept_endState]; rfl
  have hPs : P.heap.size = s.heap.size := by
    show (endState (storeCell s a .moved) (ownList (storeCell s a .moved) bd f)).heap.size = _
    rw [size_endState, storeCell_size]
  have hbP : b < P.heap.size := hPs ▸ addr_lt hinvg hbc
  have hsh : ∀ x : Addr, x ≠ b → x ∉ ownList (storeCell s a .moved) bd f → x ≠ a →
      (∀ y ∈ ownList (storeCell s a .moved) bd f, x ∉ bufsAt (storeCell s a .moved).heap y) →
      s'.heap[x]? = s.heap[x]? := by
    intro x hxb hx hxa hbx
    rw [hheap, heap_storeCell P b x v hbP]
    have hne : ¬ b = x := fun h => hxb h.symm
    simp only [hne, ↓reduceIte]
    exact hPh x hx hxa hbx
  have hks : s'.kept.size ≤ s'.heap.size := by
    rw [hkept, hheap]
    show s.kept.size ≤ (storeCell P b v).heap.size
    rw [storeCell_size]
    exact Nat.le_trans hinv.ksz (Nat.le_of_eq hPs.symm)
  -- The caller at its next block.
  obtain ⟨t, ht, hsub⟩ := hsucc n (by rw [hkg]; simp [TermKind.succs, TermKind.normalSuccs])
  obtain ⟨-, -, hisucc⟩ := (hbeg ▸ hfragg.init.2.2 g.block hltg) i0g hi0g
  obtain ⟨t', ht', -, hsub'⟩ := hisucc n (by rw [hkg]; simp [TermKind.succs, TermKind.normalSuccs])
  have hnl : n < bdg.blocks.size := hfragg.cells.1 ▸ lt_of_getElem? ht
  have hncl : bdg.blocks[n].cleanup = false := by
    obtain ⟨b', hb', hc'⟩ := (hfragg.blocks g.block blkg c0g i0g hblkg hc0g hi0g hclg).2.2 n
      (by rw [hkg]; simp [TermKind.normalSuccs])
    rw [Array.getElem?_eq_getElem hnl] at hb'; cases hb'; exact hc'
  rw [Body.blockOps, run_append, run_usesOnly _ _ hug, ← stmtsOps_all] at hsub
  rw [Body.initBlockOps, run_append, ← stmtsInit_all, hkg] at hsub'
  simp only [TermKind.initOps, List.nil_append, operandsInit, TermKind.edgeOps, ↓reduceIte,
    Place.writeOps, Array.isEmpty_empty] at hsub'
  have h1 : FrameInv tys bdg P g (c0g.run (stmtsOps bdg blkg blkg.stmts.size))
      ((i0g.run (stmtsInit blkg blkg.stmts.size)).run (args.toList.flatMap Operand.initOps)) := by
    -- The pop frees only cells of the callee: the buffers of the other cells stay.
    have hownP : OwnInv P := by
      refine own_change hown1 (fun x ⟨w, hw, l', hl'⟩ =>
        ⟨w, by show w ∈ s.frames; rw [hfr]; exact List.mem_cons_of_mem _ hw, l', hl'⟩)
        (by rw [hPk]; rfl) (by rw [hPs, storeCell_size]) fun x hx => ?_
      rcases heap_endState_ch _ _ x hx with h | ⟨y, hy, hm⟩
      · refine ⟨fun ⟨w, hw, l', hl'⟩ => (hnf w hw l' x hl').1 h, Or.inl (hcl1 x h)⟩
      · refine ⟨fun ⟨w, hw, l', hl'⟩ => hcb x (hcs w hw l' x hl') y hy hm,
          Or.inr ⟨y, hcl1 y hy, fun ⟨w, hw, l', hl'⟩ => (hnf w hw l' y hl').1 hy, hm⟩⟩
    refine inv_keep (s' := P) hinvg ⟨xs, rfl⟩ ?_
      (by rw [hPk]; exact Nat.le_trans hinv.ksz (Nat.le_of_eq hPs.symm)) rfl ?_ hownP
    · intro l' x hx
      have := hnf (.code g) (List.mem_cons_self ..) l' x ((cellOf_code g l' x).mpr hx)
      exact ⟨keeps_of_eq (hPh x this.1 this.2
        (hcb x (hcs _ (List.mem_cons_self ..) l' x ((cellOf_code g l' x).mpr hx)))), by rw [hPk]⟩
    · intro w hw l' x hx
      have := hnf w (List.mem_cons_of_mem _ hw) l' x hx
      exact keeps_of_eq (hPh x this.1 this.2 (hcb x (hcs w (List.mem_cons_of_mem _ hw) l' x hx)))
  have hlsz : l < ((i0g.run (stmtsInit blkg blkg.stmts.size)).run
      (args.toList.flatMap Operand.initOps)).size := by
    rw [← hinvg.fsz]; exact lt_of_getElem? hbc
  have h2 := store_inv h1 l b hbc _ hkl v hvk hlsz
  have h3 := inv_move (s' := s')
    (g := { g with pending := none, chain := false, block := n, stmt := 0 })
    h2 ⟨xs, hxs⟩ rfl rfl rfl hheap (by rw [hkept, ← hPk]; rfl) (by rw [hxs]; rfl)
  have h4 := inv_sub h3 hsub hsub'
  refine ⟨{ g with pending := none, chain := false, block := n, stmt := 0 }, xs, bdg, hxs, hBg,
    hbg, ⟨hbg, hrg, ⟨bdg.blocks[n], t, t', Array.getElem?_eq_getElem hnl, ht, ht', hncl,
      Nat.zero_le _, ?_⟩, htys⟩, rfl, ?_, ?_⟩
  · simp only [stmtsOps, stmtsInit, List.take_zero, List.flatMap_nil]
    exact h4
  · refine chain_keep xs g.body hcr ?_ hks h4.own
      (fun w hw => by rw [hxs]; exact List.mem_cons_of_mem _ hw)
    intro w hw l' x hx
    have hn := hnf w (List.mem_cons_of_mem _ hw) l' x hx
    have hxb : x ≠ b := fun e => hdg' w hw l l' x ((cellOf_code g l x).mpr (e ▸ hbc)) hx
    exact ⟨keeps_of_eq (hsh x hxb hn.1 hn.2 (hcb x (hcs w (List.mem_cons_of_mem _ hw) l' x hx))),
      by rw [hkept]⟩
  · rw [hxs]
    exact List.pairwise_cons.mpr ⟨fun w hw => hdg' w hw,
      (List.pairwise_cons.mp (List.pairwise_cons.mp hd0).2).2⟩

/-- The top frame is the last frame and returns: the task ends (out of stage M5). -/
def LastReturn (env : Env) (s : State) : Prop :=
  ∃ f bd blk, s.frames = [.code f] ∧ env.prog.bodies[f.body]? = some bd ∧
    bd.blocks[f.block]? = some blk ∧ f.stmt = blk.stmts.size ∧ blk.term.kind = .Return

/-- The main theorem of stage M5: a step of a stack of frames of the fragment has no
UB and keeps the stack invariant, but at the `Return` of the last frame (the end of
the task). -/
theorem stack_step (env : Env) (tys : Tys) (B : BodyId → Prop)
    (ann : BodyId → CellAnn × CellAnn) (hP : ProgFrag env tys B ann) (s : State)
    (hs : StackInv env tys B ann s) (hl : ¬ LastReturn env s) :
    Safe (step env) s fun _ s' => StackInv env tys B ann s' ∧ Calm s s' := by
  obtain ⟨f, ws, bd, hfr, hB, hb, hat, hch, hc, hd⟩ := hs
  obtain ⟨blk, c0, i0, hblk, hc0, hi0, hcl, hle, -⟩ := hat.pos
  have hb' := hat.body
  rw [hb] at hb'; cases hb'
  by_cases hst : f.stmt = blk.stmts.size
  · have hbf := (frag_unique hP f.body bd hB hb).1.blocks f.block blk c0 i0 hblk hc0 hi0 hcl
    cases hkd : blk.term.kind with
    | Return =>
      cases ws with
      | nil => exact absurd ⟨f, bd, blk, hfr, hb, hblk, hst, hkd⟩ hl
      | cons w rest =>
        cases w with
        | code g =>
          exact stack_return env tys B ann hP s f g rest bd hfr hB hb hat hc hd blk hblk hst hkd
        | _ => exact absurd hc (by simp [Chain])
    | Call callee args dest caps n u =>
      cases callee with
      | Fn fn ty =>
        exact stack_call env tys B ann hP s f ws bd hfr hB hb hat hch hc hd blk hblk hst
          fn ty args dest caps n u hkd
      | Value o =>
        exfalso
        rcases hbf.2.1 with h | h | h <;> rw [hkd] at h <;> simp [callFrag, termFrag] at h
    | _ =>
      refine stack_inner env tys B ann hP s f ws bd hfr hB hb hat hch hc hd ?_
      intro blk' hblk' _
      rw [hblk] at hblk'; cases hblk'
      rw [hkd]; rfl
  · refine stack_inner env tys B ann hP s f ws bd hfr hB hb hat hch hc hd ?_
    intro blk' hblk' he
    rw [hblk] at hblk'; cases hblk'
    exact absurd he hst

end Weft.Safety
