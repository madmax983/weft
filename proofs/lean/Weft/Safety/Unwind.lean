/-
The unwinder (Track M, stage M9 step D).

Part 1: a frame in chain mode (`chain = true`) runs the cleanup blocks of its body
(`AtC`). The cleanup blocks of a body of `CFrag` have statements of the fragment and end
with a `Goto` to a cleanup block or with `UnwindExit`. `run_unwindExit`: `UnwindExit` of a
frame whose cells hold no linear id and that owns no closure cell ends the frame as a
`Return` does (`popState`), and the unwinding below it gets no value.
-/
import Weft.Safety.Return
import Weft.Safety.UnwindVal
import Weft.Safety.Entry

namespace Weft.Safety

open Weft.Sem Weft.IR

variable {O : Addr → Prop}

/-- A loop over a list with an accumulator that each step keeps, and an invariant that
can read the rest of the list. -/
theorem run_forIn_rest_acc {α β} (xs : List α) (b : β) (F : α → β → M (ForInStep β))
    (g : α → State → State) (P : List α → State → Prop)
    (hF : ∀ a ys s, P (a :: ys) s → StateT.run (ExceptT.run (F a b)) s = (.ok (.yield b), g a s))
    (hP : ∀ a ys s, P (a :: ys) s → P ys (g a s)) (s : State) (hs : P xs s) :
    StateT.run (ExceptT.run (forIn xs b F)) s = (.ok b, xs.foldl (fun s a => g a s) s) := by
  induction xs generalizing s with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.forIn_cons, run_bind, hF a xs s hs, List.foldl_cons]
    exact ih _ (hP a xs s hs)

theorem foldl_freeState_frames (xs : List Addr) (t : State) (fr : List SFrame) :
    xs.foldl freeState { t with frames := fr } = { xs.foldl freeState t with frames := fr } := by
  induction xs generalizing t with
  | nil => rfl
  | cons a xs ih => exact ih (freeState t a)

theorem foldl_dropState_frames (h : Array (Option Val)) (xs : List Addr) (t : State)
    (fr : List SFrame) :
    xs.foldl (dropState h) { t with frames := fr } = { xs.foldl (dropState h) t with frames := fr } := by
  induction xs generalizing t with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.foldl_cons]
    have : dropState h { t with frames := fr } a = { dropState h t a with frames := fr } := by
      unfold dropState
      rw [foldl_freeState_frames]
      rfl
    rw [this, ih]

theorem run_abortFound_nil (env : Env) (s : State) :
    StateT.run (ExceptT.run (abortFound env [])) s = (.ok [], s) := rfl


/-- `UnwindExit` of a frame on an unwinding, whose cells have values with no linear id
and that owns no closure cell: the frame ends as at a `Return` (`endState`), and the
unwinding gets no value. -/
theorem run_unwindExit (env : Env) (bd : Body) (s : State) (f : Frame) (fs : List SFrame)
    (ab : List Val) (after : After) (pre : Bool) (kids : List Nat) (ws : List SFrame)
    (hfr : s.frames = .code f :: .unwind fs ab after pre kids :: ws)
    (hb : env.prog.bodies[f.body]? = some bd) (hfo : f.owned = []) (hown : OwnInv s)
    (hc : ∀ a ∈ ownList s bd f, IsCell s a) (hnd : (ownList s bd f).Nodup)
    (hnl : ∀ a ∈ ownList s bd f, ∀ v, s.heap[a]? = some (some v) → NoLinT flatDepth v) :
    StateT.run (ExceptT.run (execTerm env bd .UnwindExit)) s =
      (.ok (), popState s bd f (.unwind fs ab after pre kids :: ws)) := by
  have ht : TopIs s f := ⟨_, hfr⟩
  unfold execTerm
  simp only [run_bind, run_top s f ht, run_pop s _ _ hfr]
  rw [run_ownCells env _ f bd hb, hfo]
  have hol : (List.range f.cells.size).reverse.filterMap
      (ownPred { s with frames := .unwind fs ab after pre kids :: ws } bd f) = ownList s bd f := rfl
  simp only [hol, List.append_nil]
  rw [run_forIn_rest_acc _ _ _ (fun a t => dropState s.heap t a)
    (fun ys t => (∀ a ∈ ys, IsCell s a) ∧ ys.Nodup ∧ DropRest s t ys ∧
      ∀ a ∈ ys, ∀ v, s.heap[a]? = some (some v) → NoLinT flatDepth v) ?_ ?_
    { s with frames := .unwind fs ab after pre kids :: ws }
    ⟨hc, hnd, fun a _ => ⟨rfl, fun _ _ => rfl⟩, hnl⟩]
  rotate_left
  · intro a ys t ⟨hsub, _, hr, hnl⟩
    obtain ⟨ht, hsame⟩ := hr a (List.mem_cons_self ..)
    simp only [run_bind, run_get]
    split
    · rename_i v hv
      have hnv : NoLinT flatDepth v := hnl a (List.mem_cons_self ..) v (ht ▸ hv)
      obtain ⟨hbt, hnd'⟩ := dropCell_free s t a v hown (hsub a (List.mem_cons_self ..)) hv ht hsame
        hnv.notTask
      simp only [run_bind,
        run_extractLinear_cell hown (hsub a (List.mem_cons_self ..)) hv ht hsame hnv,
        run_dropVal_free v t _ hbt hnd', List.contains_nil, Bool.not_false, ↓reduceIte,
        run_free, List.append_nil]
      rfl
    · rename_i hv
      have hb0 := dropCell_none s t a ht (fun v e => hv v e)
      simp only [List.contains_nil, Bool.not_false, ↓reduceIte, run_bind, run_free]
      have hd0 : dropAt s.heap a = [] := dropAt_nil hb0
      simp only [dropState, hd0, List.foldl_nil]
      rfl
  · intro a ys t ⟨hsub, hn, hr, hnl⟩
    exact ⟨fun b hb => hsub b (List.mem_cons_of_mem _ hb), (List.nodup_cons.mp hn).2,
      dropRest_step s t a ys hown hsub hn hr, fun b hb => hnl b (List.mem_cons_of_mem _ hb)⟩
  simp only [run_abortFound_nil]
  rw [show (List.foldl (fun t a => dropState s.heap t a) { s with frames := .unwind fs ab after pre kids :: ws }
      (ownList s bd f)) = { endState s (ownList s bd f) with frames := .unwind fs ab after pre kids :: ws } from
    foldl_dropState_frames s.heap _ s _]
  unfold addToUnwind popState
  simp only [run_bind, run_get, run_modify, List.nil_append, List.append_nil]

/-- A cleanup block of the fragment (M9 step D): statements of the fragment, then a `Goto`
to a cleanup block or `UnwindExit`. -/
def BlockFragC (tys : Tys) (bd : Body) (c0 i0 : Cells) (blk : Block) : Prop :=
  (∀ k (hk : k < blk.stmts.size), stmtFrag tys bd (c0.run (stmtsOps bd blk k))
    (i0.run (stmtsInit blk k)) blk.stmts[k].kind = true) ∧
  (blk.term.kind = .UnwindExit ∨
    ∃ b blk', blk.term.kind = .Goto b ∧ bd.blocks[b]? = some blk' ∧ blk'.cleanup = true)

/-- The cleanup blocks of body `bd` are of the fragment, and (first cut of step D) no local
of the body is a `Vec` local, an owning local or a function local: no cell of a frame of
the body holds a linear id or owns a buffer. -/
structure CFrag (tys : Tys) (bd : Body) (ca ia : CellAnn) : Prop where
  blocks : ∀ (b : BlockId) (blk : Block) (c0 i0 : Cells), bd.blocks[b]? = some blk →
    ca[b]? = some (some c0) → ia[b]? = some (some i0) → blk.cleanup = true →
    BlockFragC tys bd c0 i0 blk
  plain : ∀ l : LocalId, vecOf tys bd l = none ∧ ownOf tys bd l = none ∧ fnOf tys bd l = false

/-- The top frame `f` is in chain mode at a cleanup block of body `bd` that the analyses
reach, and the frame invariant holds with the states before its next statement (as `At`
for a cleanup block). -/
structure AtC (env : Env) (tys : Tys) (bd : Body) (ca ia : CellAnn) (s : State) (f : Frame) :
    Prop where
  body : env.prog.bodies[f.body]? = some bd
  noRegion : NoRegion env f.body
  pos : ∃ (blk : Block) (c0 i0 : Cells), bd.blocks[f.block]? = some blk ∧
    ca[f.block]? = some (some c0) ∧ ia[f.block]? = some (some i0) ∧ blk.cleanup = true ∧
    f.stmt ≤ blk.stmts.size ∧
    FrameInv tys bd s f (c0.run (stmtsOps bd blk f.stmt)) (i0.run (stmtsInit blk f.stmt))
  chain : f.chain = true
  tyEq : env.tys = tys

/-- A statement step of a frame in chain mode at a cleanup block of `CFrag`. -/
theorem stmtC_at (env : Env) (tys : Tys) (bd : Body) (ca ia : CellAnn) (s : State)
    (f : Frame) (hcf : CFrag tys bd ca ia) (hat : AtC env tys bd ca ia s f)
    (hvw : ViewVals tys bd s f) (hvr : ViewRefs tys bd s f)
    (hO : ∀ (l : LocalId) (a : Addr), f.cells[l]? = some (some a) → ∀ b ∈ bufsAt s.heap a, O b)
    (hclo : ∀ blk, bd.blocks[f.block]? = some blk → ∀ (j : Nat) (hj : j < blk.stmts.size),
      StmtClo env tys blk.stmts[j].kind) (hlt : ∀ a, IsCell s a → a < s.heap.size)
    (hk0 : ∀ blk, bd.blocks[f.block]? = some blk → f.stmt < blk.stmts.size) :
    Safe (step env) s fun _ s' =>
      (∃ g, AtC env tys bd ca ia s' g ∧ NewCells f g s ∧ g.body = f.body ∧
        Moved bd f g ∧ g.block = f.block) ∧ Foot f O s s' := by
  obtain ⟨hb, hr, ⟨blk, c0, i0, hblk, hc0, hi0, hcl, hle, hinv⟩, hch, htys⟩ := hat
  have hbf := hcf.blocks f.block blk c0 i0 hblk hc0 hi0 hcl
  have hk := hk0 blk hblk
  refine safe_mono _ s _ _ (stmt_gen env tys bd s f hb htys blk c0 i0 hblk hk
    (.inl (hbf.1 f.stmt hk)) hinv hvw hvr hO hclo hlt) ?_
  rintro _ s' ⟨⟨cs, h3, hnc, -⟩, hfoot⟩
  exact ⟨⟨{ f with stmt := f.stmt + 1, cells := cs }, ⟨hb, hr, ⟨blk, c0, i0, hblk, hc0, hi0,
    hcl, hk, h3⟩, hch, htys⟩, hnc, rfl, ⟨rfl, rfl, rfl, Or.inl ⟨rfl, rfl⟩, rfl⟩, rfl⟩, hfoot⟩

/-- A `Goto` from the end of a cleanup block to a cleanup block comes to the start of the
successor, in chain mode. -/
theorem gotoC_at (env : Env) (tys : Tys) (bd : Body) (ca ia : CellAnn) (s : State)
    (f : Frame) (hfrag : Frag tys bd ca ia) (hb : env.prog.bodies[f.body]? = some bd)
    (hr : NoRegion env f.body) (htys : env.tys = tys) (hch : f.chain = true) (blk : Block)
    (c0 i0 : Cells)
    (hblk : bd.blocks[f.block]? = some blk) (hc0 : ca[f.block]? = some (some c0))
    (hi0 : ia[f.block]? = some (some i0)) (b : BlockId) (hs : b ∈ blk.term.kind.succs)
    (hbc : ∀ blk', bd.blocks[b]? = some blk' → blk'.cleanup = true)
    (hinv : FrameInv tys bd s f (c0.run (bd.blockOps blk))
      ((i0.run (bd.initBlockOps blk)).run (blk.term.kind.edgeOps b))) :
    Safe (goto env b) s fun _ s' =>
      (∃ g, AtC env tys bd ca ia s' g ∧ NewCells f g s ∧ g.body = f.body ∧ Moved bd f g) ∧
        FootP f O s s' := by
  have hlt : f.block < bd.blocks.size := lt_of_getElem? hblk
  have hbe : bd.blocks[f.block] = blk := by
    rw [Array.getElem?_eq_getElem hlt] at hblk; exact Option.some.inj hblk
  obtain ⟨-, -, -, hcs⟩ := (hbe ▸ hfrag.cells.2.2 f.block hlt) c0 hc0
  obtain ⟨-, -, his⟩ := (hbe ▸ hfrag.init.2.2 f.block hlt) i0 hi0
  obtain ⟨t, ht, hsub⟩ := hcs b hs
  obtain ⟨t', ht', -, hsub'⟩ := his b hs
  have hbl : b < bd.blocks.size := hfrag.cells.1 ▸ lt_of_getElem? ht
  refine safe_mono _ s _ _ (goto_post env s f b hinv.top hr) ?_
  rintro _ s' ⟨htop, hh, hk, hcp, htl, hli, hcm, -⟩
  refine ⟨⟨{ f with block := b, stmt := 0 }, ⟨hb, hr, ⟨bd.blocks[b], t, t',
    Array.getElem?_eq_getElem hbl, ht, ht', hbc _ (Array.getElem?_eq_getElem hbl),
    Nat.zero_le _, ?_⟩, hch, htys⟩,
    fun l a h => Or.inl ⟨l, h, id⟩, rfl, ⟨rfl, rfl, rfl, Or.inr ⟨blk, hblk, hs, rfl⟩, rfl⟩⟩,
    footP_frames f s s' hh hk hcp htl hcm⟩
  have h1 := inv_move hinv htop rfl rfl rfl hh hk hcp htl hli
  exact inv_sub h1 hsub hsub' (hfrag.closed b t' ht')
    (hfrag.tedges f.block blk c0 hblk hc0 b hs t ht)

/-- The step of a frame in chain mode at the `Goto` that ends a cleanup block of `CFrag`:
the frame comes to the start of the next cleanup block. -/
theorem gotoC_step (env : Env) (tys : Tys) (bd : Body) (ca ia : CellAnn) (s : State)
    (f : Frame) (hfrag : Frag tys bd ca ia) (hcf : CFrag tys bd ca ia)
    (hat : AtC env tys bd ca ia s f) (blk : Block) (hblk : bd.blocks[f.block]? = some blk)
    (he : f.stmt = blk.stmts.size) (b : BlockId) (hg : blk.term.kind = .Goto b) :
    Safe (step env) s fun _ s' =>
      (∃ g, AtC env tys bd ca ia s' g ∧ NewCells f g s ∧ g.body = f.body ∧ Moved bd f g) ∧
        FootP f O s s' := by
  obtain ⟨hb, hr, ⟨blk', c0, i0, hblk', hc0, hi0, hcl, hle, hinv⟩, hch, htys⟩ := hat
  rw [hblk] at hblk'; cases hblk'
  obtain ⟨fs, hfr⟩ := hinv.top
  refine (safe_congr _ _ s _ (run_step_code env s f fs bd blk hfr hb hblk)).mpr ?_
  simp only [show ¬ f.stmt < blk.stmts.size by omega, ↓reduceDIte, hg]
  have hbf := hcf.blocks f.block blk c0 i0 hblk hc0 hi0 hcl
  obtain ⟨b', blk', hg', hb', hcl'⟩ : ∃ b' blk', blk.term.kind = .Goto b' ∧
      bd.blocks[b']? = some blk' ∧ blk'.cleanup = true := by
    rcases hbf.2 with h | h
    · rw [hg] at h; cases h
    · exact h
  rw [hg] at hg'; cases hg'
  rw [he] at hinv
  refine gotoC_at env tys bd ca ia s f hfrag hb hr htys hch blk c0 i0 hblk hc0 hi0 b
    (by rw [hg]; simp [TermKind.succs, TermKind.normalSuccs])
    (fun blk'' h'' => by rw [hb'] at h''; cases h''; exact hcl') ?_
  rw [Body.blockOps, Body.initBlockOps, run_append, run_append, ← stmtsOps_all, ← stmtsInit_all, hg]
  exact hinv

/-- A statement of a cleanup block of the first cut of step D: `Dead`, `UnwindValue` of a
whole local, or `UnwindKont` (U5g: with no fresh continuation it changes nothing). -/
def lightStmt : StmtKind → Bool
  | .Dead _ => true
  | .UnwindValue p _ => p.proj.isEmpty
  | .UnwindKont _ => true
  | _ => false

/-- The cleanup blocks of body `bd` are of the first cut of step D: their statements are
`lightStmt`, and each ends with `UnwindExit` or a `Goto` to a cleanup block. Each unwind
successor of a block is a cleanup block. -/
structure LightBody (bd : Body) : Prop where
  stmts : ∀ (b : BlockId) (blk : Block), bd.blocks[b]? = some blk → blk.cleanup = true →
    ∀ (j : Nat) (hj : j < blk.stmts.size), lightStmt blk.stmts[j].kind = true
  term : ∀ (b : BlockId) (blk : Block), bd.blocks[b]? = some blk → blk.cleanup = true →
    blk.term.kind = .UnwindExit ∨
      ∃ b' blk', blk.term.kind = .Goto b' ∧ bd.blocks[b']? = some blk' ∧ blk'.cleanup = true
  pads : ∀ (b : BlockId) (blk : Block) (p : BlockId), bd.blocks[b]? = some blk →
    blk.term.kind.unwindSucc = some p → ∃ blk', bd.blocks[p]? = some blk' ∧ blk'.cleanup = true

/-- Block `b` of body `bd` is a cleanup block. -/
def isCleanupB (bd : Body) (b : BlockId) : Bool := (bd.blocks[b]?.map (·.cleanup)).getD false

/-- The Bool check of `LightBody` for one block. -/
def lightBlockB (bd : Body) (blk : Block) : Bool :=
  (!blk.cleanup || (blk.stmts.all (fun st => lightStmt st.kind) &&
    match blk.term.kind with
    | .UnwindExit => true
    | .Goto b' => isCleanupB bd b'
    | _ => false)) &&
  match blk.term.kind.unwindSucc with
  | some p => isCleanupB bd p
  | none => true

/-- The Bool check of `LightBody`: the cleanup blocks of the body are of the first cut of
step D. -/
def lightBodyB (bd : Body) : Bool :=
  bd.blocks.all (lightBlockB bd)

theorem isCleanupB_sound {bd : Body} {b : BlockId} (h : isCleanupB bd b = true) :
    ∃ blk, bd.blocks[b]? = some blk ∧ blk.cleanup = true := by
  unfold isCleanupB at h
  cases hb : bd.blocks[b]? with
  | none => rw [hb] at h; cases h
  | some blk => rw [hb] at h; exact ⟨blk, rfl, h⟩

theorem lightBodyB_sound {bd : Body} (h : lightBodyB bd = true) : LightBody bd := by
  unfold lightBodyB at h
  have hb : ∀ (b : BlockId) (blk : Block), bd.blocks[b]? = some blk → lightBlockB bd blk = true := by
    intro b blk hblk
    have hlt : b < bd.blocks.size := lt_of_getElem? hblk
    rw [Array.getElem?_eq_getElem hlt] at hblk; cases hblk
    exact (Array.all_eq_true.mp h) b hlt
  refine ⟨fun b blk hblk hc j hj => ?_, fun b blk hblk hc => ?_, fun b blk p hblk hp => ?_⟩
  · have h1 := hb b blk hblk
    simp only [lightBlockB, hc, Bool.not_true, Bool.false_or, Bool.and_eq_true] at h1
    exact (Array.all_eq_true.mp h1.1.1) j hj
  · have h1 := hb b blk hblk
    simp only [lightBlockB, hc, Bool.not_true, Bool.false_or, Bool.and_eq_true] at h1
    have h2 := h1.1.2
    revert h2
    cases blk.term.kind with
    | UnwindExit => intro _; exact .inl rfl
    | Goto b' =>
      intro h2
      obtain ⟨blk', h3, h4⟩ := isCleanupB_sound h2
      exact .inr ⟨b', blk', rfl, h3, h4⟩
    | _ => intro h2; cases h2
  · have h1 := hb b blk hblk
    simp only [lightBlockB, hp, Bool.and_eq_true] at h1
    exact isCleanupB_sound h1.2

/-- A terminator that does not wait, call, perform, fail or block (U5f.2b). -/
def LeafT (k : TermKind) : Prop :=
  k = .Return ∨ k = .UnwindExit ∨ k = .Unreachable ∨ (∃ n, k = .Goto n) ∨
    ∃ on arms o, k = .Switch on arms o

/-- The effect of a capability operand, from the types only (U5f.6): an effect row, or a
whole local of a capability type. -/
def capE (tys : Tys) (bd : Body) : CapOperand → Option EffectId
  | .Row e => some e
  | .Local ⟨x, px⟩ =>
    if px.isEmpty then
      match kindOf tys bd x with
      | some (.cap e) => some e
      | _ => none
    else if isEnvL bd x then
      match px.toList with
      | [.Field j] => envCapB tys bd j
      | _ => none
    else none

/-- A `perform` of a standard effect that is not `Fail`, and no handler of the program
takes the effect (U5f.6a): in a body of `B` the root handler takes it (`RootOk`), so the
frame does not wait. -/
def RootT (env : Env) (bd : Body) (k : TermKind) : Prop :=
  ∃ cap op args dest n u e d, k = .Perform cap op args dest n u ∧ capE env.tys bd cap = some e ∧
    env.tys.effects[e]? = some d ∧ isStd env e = true ∧ d.name ≠ "Fail" ∧
    ∀ (hid : HandlerId) (hd : HandlerDecl), env.prog.handlers[hid]? = some hd → hd.effect ≠ e

/-- A call of the native function `sleep` (U5f.6a): the task blocks, and no frame is
pushed. -/
def SleepT (env : Env) (k : TermKind) : Prop :=
  ∃ fn ty args dest caps n u d, k = .Call (.Fn fn ty) args dest caps n u ∧
    env.prog.fns[fn]? = some d ∧ d.body = none ∧ d.intrinsic = none ∧ d.name = "sleep"

/-- A terminator of the body of an `on abort` function (U5f.6a): a leaf terminator, a
`perform` that the root handler takes, or a call of `sleep` (`SleepT`, U5f.6c). No frame
goes above the frame of the function. -/
def OnAbT (env : Env) (bd : Body) (k : TermKind) : Prop :=
  LeafT k ∨ RootT env bd k ∨ SleepT env k

/-- Body `b` of an `on abort` function pushes no frame (U5f.2b, U5f.6a): each terminator is
of `OnAbT`. So its frame is the only frame above the unwinding, and no interrupt, `fail` or
frame of a callee comes above it: `checkInterrupt` defers while the unwinding is on the
stack. Its result has a flat shape, so the unwinding drops it with no change of state
(U5f.3). -/
def LeafB (env : Env) (b : BodyId) : Prop :=
  ∀ bd, env.prog.bodies[b]? = some bd → (kindOf env.tys bd bd.ret).isSome = true ∧
    ∀ (j : Nat) (blk : Block), bd.blocks[j]? = some blk → OnAbT env bd blk.term.kind

/-- The body of the `on abort` function of type `a`, as `runOnAbort` finds it (U5f.4). -/
def onAbFnOf (env : Env) (a : AdtId) : Option BodyId :=
  ((env.tys.adts[a]?.bind (·.on_abort)).bind fun n =>
    env.prog.fns.toList.find? (fun d => d.name == n && d.body.isSome)).bind (·.body)

/-- Type `a`, with fields of the shapes `ks`, has an `on abort` function that the unwinder
can run (U5f.4): a leaf body with one parameter, of the shape of the value, and with no
environment. -/
def OnAbGood (env : Env) (a : AdtId) (ks : List VTy) : Prop :=
  ∃ ob cb p, onAbFnOf env a = some ob ∧ EntryOk env ob cb ∧ LeafB env ob ∧ parsOf cb = [p] ∧
    linOf env.tys cb p = some (.lin a ks) ∧ envSizeB env.tys cb = 0

/-- A linear value in a cell of a frame of an unwinding (U5f.4b): a struct with a linear id
and flat fields, whose record has the flag "has `on abort`", of a type with an `on abort`
function that the unwinder can run. -/
def LinV (env : Env) (s : State) (v : Val) : Prop :=
  ∃ a fs n ks, v = .strct a fs (some n) ∧ Flat v ∧ ValOks ks fs ∧
    s.lins[n]? = some (.live, true) ∧ OnAbGood env a ks

/-- A cell that keeps its live linear record keeps a value of `LinV`. -/
theorem LinV.keep {env : Env} {s s' : State} {v : Val} {c : Addr} (h : LinV env s v)
    (hl : LinKeepAt s s' c) (hv : s.heap[c]? = some (some v)) : LinV env s' v := by
  obtain ⟨a, fs, n, ks, rfl, hf, hks, hn, hg⟩ := h
  exact ⟨a, fs, n, ks, rfl, hf, hks, hl _ hv n (.live, true) rfl hn, hg⟩

theorem LinV.of_eq {env : Env} {s s' : State} {v : Val} (h : LinV env s v)
    (e : s'.lins = s.lins) : LinV env s' v := by
  obtain ⟨a, fs, n, ks, rfl, hf, hks, hn, hg⟩ := h
  exact ⟨a, fs, n, ks, rfl, hf, hks, by rw [e]; exact hn, hg⟩

theorem LinV.flat {env : Env} {s : State} {v : Val} (h : LinV env s v) : Flat v := by
  obtain ⟨a, fs, n, ks, rfl, hf, -⟩ := h
  exact hf

theorem LinV.notTask {env : Env} {s : State} {v : Val} (h : LinV env s v) : ∀ t, v ≠ .task t := by
  obtain ⟨a, fs, n, ks, rfl, -⟩ := h
  intro t e; cases e

/-- A linear value whose record is not live (U5f.4d): the body consumed it, and the cell
keeps the struct. Its fields have no linear id, so the unwinder drops it and finds
nothing. -/
def DeadV (s : State) (v : Val) : Prop :=
  ∃ a fs n st, v = .strct a fs (some n) ∧ NoLin (.strct a fs none) ∧
    s.lins[n]? = some (st, true) ∧ st ≠ .live

theorem DeadV.of_eq {s s' : State} {v : Val} (h : DeadV s v) (e : s'.lins = s.lins) :
    DeadV s' v := by
  obtain ⟨a, fs, n, st, rfl, hf, hn, hst⟩ := h
  exact ⟨a, fs, n, st, rfl, hf, by rw [e]; exact hn, hst⟩

theorem DeadV.keep {s s' : State} {v : Val} {c : Addr} (h : DeadV s v)
    (hl : LinKeepAt s s' c) (hv : s.heap[c]? = some (some v)) : DeadV s' v := by
  obtain ⟨a, fs, n, st, rfl, hf, hn, hst⟩ := h
  exact ⟨a, fs, n, st, rfl, hf, hl _ hv n (st, true) rfl hn, hst⟩

theorem DeadV.flat {s : State} {v : Val} (h : DeadV s v) : Flat v := by
  obtain ⟨a, fs, n, st, rfl, hf, -⟩ := h
  exact flat_strct_id hf.flat

theorem DeadV.notTask {s : State} {v : Val} (h : DeadV s v) : ∀ t, v ≠ .task t := by
  obtain ⟨a, fs, n, st, rfl, -⟩ := h
  intro t e; cases e

/-- A task handle in a cell of a frame of an unwinding (stage X3): the task is a child of a
scope, and it comes after the running task. The handle can be live, used or aborted. -/
def TskV (s : State) (v : Val) : Prop := ∃ t, v = .task t ∧ ResT s t

/-- The value of a cell of an unwinding: it has no linear id outside its buffers (stage
U1), or it is a linear value of `LinV` (U5f.4b), a consumed one of `DeadV` (U5f.4d), or a
task handle (`TskV`, stage X3). -/
def CellU (env : Env) (s : State) (v : Val) : Prop :=
  NoLinT flatDepth v ∨ LinV env s v ∨ DeadV s v ∨ TskV s v

/-- The value of a cell of an unwinding keeps its kind when the linear table stays. -/
theorem cellU_of_eq {env : Env} {s s' : State} {v : Val}
    (h : CellU env s v) (e : s'.lins = s.lins) (hz : ∀ t, ResT s t → ResT s' t) : CellU env s' v :=
  h.imp id (Or.imp (LinV.of_eq · e) (Or.imp (DeadV.of_eq · e) fun ⟨t, e, h⟩ => ⟨t, e, hz t h⟩))

/-- The value of a cell of an unwinding keeps its kind when the cell keeps its linear
record. -/
theorem cellU_keep {env : Env} {s s' : State} {v : Val} {c : Addr}
    (h : CellU env s v) (hl : LinKeepAt s s' c) (hv : s.heap[c]? = some (some v))
    (hz : ∀ t, ResT s t → ResT s' t) : CellU env s' v :=
  h.imp id (Or.imp (·.keep hl hv) (Or.imp (·.keep hl hv) fun ⟨t, e, h⟩ => ⟨t, e, hz t h⟩))

/-- A value on the abort list of an unwinding (U5f.4): a flat struct with a linear id of a
type whose `on abort` function the unwinder can run, or a task handle (stage X3). Its
record is aborted. -/
def AbV (env : Env) (s : State) (v : Val) : Prop :=
  (∃ a fs n ks, v = .strct a fs (some n) ∧ Flat v ∧ ValOks ks fs ∧ OnAbGood env a ks) ∨ TskV s v

/-- Each value of the abort list `ab` is of `AbV`. -/
def AbVs (env : Env) (s : State) (ab : List Val) : Prop := ∀ v ∈ ab, AbV env s v

theorem AbVs.mono {env : Env} {s s' : State} {ab : List Val} (h : AbVs env s ab)
    (hz : ∀ t, ResT s t → ResT s' t) : AbVs env s' ab :=
  fun v hv => (h v hv).imp id fun ⟨t, e, h⟩ => ⟨t, e, hz t h⟩

theorem LinV.abV {env : Env} {s s' : State} {v : Val} (h : LinV env s v) : AbV env s' v := by
  obtain ⟨a, fs, n, ks, rfl, hf, hks, -, hg⟩ := h
  exact .inl ⟨a, fs, n, ks, rfl, hf, hks, hg⟩

/-- Frame `g` runs its cleanup chain at a cleanup block of its body. -/
def ChainAt (env : Env) (g : Frame) : Prop :=
  g.chain = true ∧ ∃ bd blk, env.prog.bodies[g.body]? = some bd ∧ bd.blocks[g.block]? = some blk ∧
    blk.cleanup = true ∧ g.stmt ≤ blk.stmts.size

/-- No frame of the list is an unwinding. -/
def NoU (ws : List SFrame) : Prop := ∀ w ∈ ws, isUnwind w = false

theorem noU_code {g : Frame} {ws : List SFrame} (h : NoU ws) : NoU (.code g :: ws) := by
  intro w hw
  rcases List.mem_cons.mp hw with rfl | hw
  · rfl
  · exact h w hw

theorem NoU.tail {w : SFrame} {ws : List SFrame} (h : NoU (w :: ws)) : NoU ws :=
  fun x hx => h x (List.mem_cons_of_mem _ hx)

/-- The frames of an unwinding frame in place of it. -/
def stripW : SFrame → List SFrame
  | .unwind fs _ _ _ _ => fs
  | w => [w]

/-- The list of frames with the frames of each unwinding frame in place of it (U5f.4): the
code frames whose cells the unwinding finishes. -/
def unwList (ws : List SFrame) : List SFrame := ws.flatMap stripW

theorem unwList_of_noU {ws : List SFrame} (h : NoU ws) : unwList ws = ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    have hw := h w (List.mem_cons_self ..)
    have e : stripW w = [w] := by cases w <;> first | rfl | simp [isUnwind] at hw
    simp only [unwList, List.flatMap_cons] at ih ⊢
    rw [e, ih fun x hx => h x (List.mem_cons_of_mem _ hx)]; rfl

theorem unwList_cons_unwind (fs : List SFrame) (ab : List Val) (af : After) (p : Bool)
    (k : List Nat) (rest : List SFrame) :
    unwList (.unwind fs ab af p k :: rest) = fs ++ unwList rest := by
  simp [unwList, stripW]

theorem unwList_cons_code (g : Frame) (rest : List SFrame) :
    unwList (.code g :: rest) = .code g :: unwList rest := by
  simp [unwList, stripW]

/-- Each cell of frame `f` has a value with no linear id outside its buffers (stage U1:
a `Vec`, an owning value with `Vec` parts or a closure is allowed), or a linear value of
`LinV` (U5f.4b), or a consumed linear value of `DeadV` (U5f.4d), or a task handle
(`TskV`, stage X3); a lent cell holds no linear value and no handle. -/
def CellsU (env : Env) (s : State) (f : Frame) : Prop :=
  ∀ (l : LocalId) (a : Addr), f.cells[l]? = some (some a) →
    ∃ v, s.heap[a]? = some (some v) ∧ CellU env s v ∧
      (l ∈ f.lent → NoLinT flatDepth v)

/-- A code frame of an unwinding (M9 step D part 2): its body has light cleanup blocks,
its cells hold values with no linear id, and it owns no closure cell. -/
structure FrameU (env : Env) (s : State) (f : Frame) : Prop where
  body : ∃ bd, env.prog.bodies[f.body]? = some bd ∧ LightBody bd ∧ EnvOk bd f
  noRegion : NoRegion env f.body
  owned : f.owned = []
  cells : CellsU env s f
  distinct : ∀ (l₁ l₂ : LocalId) (a : Addr), f.cells[l₁]? = some (some a) →
    f.cells[l₂]? = some (some a) → l₁ = l₂
  /-- Only upvar locals of the body hold lent cells. -/
  lent : ∀ bd, env.prog.bodies[f.body]? = some bd → ∀ l ∈ f.lent, upvarL bd l = true
  /-- A cell of the frame that holds a continuation names a record of the running task
  when the record is fresh (stage U5g.3). -/
  kmine : ∀ (l : LocalId) (a : Addr) (k : Nat), f.cells[l]? = some (some a) →
    s.heap[a]? = some (some (.kont k)) → k < s.conts.size ∧ KMine s k

/-- The `kmine` field of `FrameU` for a frame `g` whose cells are cells of a frame `f` of
`FrameU`, when these cells keep their values and the fresh records of the running task
stay its records. -/
theorem FrameU.kmine_of {env : Env} {s s' : State} {f g : Frame} (h : FrameU env s f)
    (hsub : ∀ (l : LocalId) (a : Addr), g.cells[l]? = some (some a) → f.cells[l]? = some (some a))
    (hh : ∀ (l : LocalId) (a : Addr), g.cells[l]? = some (some a) → s'.heap[a]? = s.heap[a]?)
    (hkm : KMineUp s s') (hc : s.conts.size ≤ s'.conts.size) :
    ∀ (l : LocalId) (a : Addr) (k : Nat), g.cells[l]? = some (some a) →
      s'.heap[a]? = some (some (.kont k)) → k < s'.conts.size ∧ KMine s' k := by
  intro l a k ha hv
  obtain ⟨hlt, hm⟩ := h.kmine l a k (hsub l a ha) (by rw [← hh l a ha]; exact hv)
  exact ⟨Nat.lt_of_lt_of_le hlt hc, hkm k hlt hm⟩

/-- A local of the body that is not foreign holds no lent cell in a frame of an
unwinding. -/
theorem FrameU.notLent {env : Env} {s : State} {f : Frame} {bd : Body} {l : LocalId}
    (h : FrameU env s f) (hb : env.prog.bodies[f.body]? = some bd)
    (hfor : bd.foreign l = false) : l ∉ f.lent := fun hl => by
  have := h.lent bd hb l hl
  rw [upvarL_of_foreign hfor] at this
  cases this

/-- A mark of an unwinding: a `handle` mark, the clause mark of a continuation of the
state, a `with_timeout` mark (U5b), a `sim` mark that names a simulation of the state
and gives back worker 0 (stage X1), or the mark of a scope or of a `fork` of the running
task (stage X, stage FK). -/
def MarkU (s : State) (w : SFrame) : Prop :=
  (∃ i c o, w = .handle i c o) ∨ (∃ k r, w = .clause k ∧ s.conts[k]? = some r ∧ KMine s k) ∨
    (∃ id h, w = .timeout id h) ∨ (∃ si, w = .sim si 0 ∧ si < s.sims.size) ∨
    (∃ sid sc, w = .scope sid ∧ s.scopes[sid]? = some sc ∧ sc.owner = s.cur) ∨
    ∃ sid ts h sc, w = .fork sid ts h ∧ s.scopes[sid]? = some sc ∧ sc.owner = s.cur

/-- The frame is no mark of a scope and no `fork` mark (stage FK): `childrenIn` finds no
child in it. -/
def NoScopeW (w : SFrame) : Prop := (∀ sid, w ≠ .scope sid) ∧ ∀ sid ts h, w ≠ .fork sid ts h

/-- A code frame is no mark of a scope. -/
theorem noScopeW_code (g : Frame) : NoScopeW (.code g) :=
  ⟨fun _ e => (by cases e), fun _ _ _ e => (by cases e)⟩

/-- The simulations do not get fewer, a scope of the running task stays a scope of the
running task (stage X), and a child task after the running task stays such a task (stage
X3): then the marks of an unwinding stay marks (`MarkU`), and the task handles stay
handles (`TskV`). -/
structure MarksLe (s s' : State) : Prop where
  sims : s.sims.size ≤ s'.sims.size
  scps : ∀ (x : Nat) (sc : Weft.Sem.ScopeRec), s.scopes[x]? = some sc → sc.owner = s.cur →
    ∃ sc' : Weft.Sem.ScopeRec, s'.scopes[x]? = some sc' ∧ sc'.owner = s'.cur
  tsk : ∀ t, ResT s t → ResT s' t
  /-- A fresh record of the running task stays one of the running task (stage U5g.3). -/
  km : KMineUp s s'

theorem MarksLe.of {s s' : State} (h : ScopesKeep s s') (hz : s.sims.size ≤ s'.sims.size)
    (hkm : KMineUp s s' := by kmine) : MarksLe s s' :=
  ⟨hz, fun x sc hx ho => by
    obtain ⟨sc', h1, h2⟩ := h.2.2.1 x sc hx
    exact ⟨sc', h1, h2.1.trans (ho.trans h.2.1.symm)⟩, fun _ hr => hr.keep h, hkm⟩

theorem MarksLe.of_eq {s s' : State} (hz : s'.sims = s.sims) (hs : s'.scopes = s.scopes)
    (hc : s'.cur = s.cur) (ht : s'.tasks = s.tasks) (hkm : KMineUp s s' := by kmine) :
    MarksLe s s' :=
  ⟨by rw [hz]; exact Nat.le_refl _, fun x sc hx ho => ⟨sc, by rw [hs]; exact hx, by rw [hc]; exact ho⟩,
    fun _ h => h.keep (.of_eq hs hc (.of_eq ht)), hkm⟩

/-- `MarksLe` when the unwinder ends task handles (stage X3). -/
theorem MarksLe.of_hdl {s s' : State} (hz : s'.sims = s.sims) (hs : s'.scopes = s.scopes)
    (hc : s'.cur = s.cur) (ht : HdlAb s s'.tasks) (hkm : KMineUp s s' := by kmine) :
    MarksLe s s' :=
  ⟨by rw [hz]; exact Nat.le_refl _, fun x sc hx ho => ⟨sc, by rw [hs]; exact hx, by rw [hc]; exact ho⟩,
    fun _ h => h.keep (.of_eqT hs hc (.of_map ht.keep)), hkm⟩

/-- The default proof of `MarksLe` for the lemmas on the frames of an unwinding. -/
syntax "marks_le0" : tactic
macro_rules
  | `(tactic| marks_le0) => `(tactic| first
    | exact MarksLe.of_eq rfl rfl rfl rfl
    | assumption)

theorem MarkU.congr {s s' : State} {w : SFrame} (h : MarkU s w) (hc : s'.conts = s.conts)
    (hz : MarksLe s s' := by marks_le0) : MarkU s' w := by
  rcases h with hm | ⟨k, r, hw, hr, hkm⟩ | hm | ⟨si, hw, hs⟩ | ⟨sid, sc, hw, hs, ho⟩ |
    ⟨sid, ts, h, sc, hw, hs, ho⟩
  · exact .inl hm
  · exact .inr (.inl ⟨k, r, hw, by rw [hc]; exact hr, hz.km k (lt_of_getElem? hr) hkm⟩)
  · exact .inr (.inr (.inl hm))
  · exact .inr (.inr (.inr (.inl ⟨si, hw, Nat.lt_of_lt_of_le hs hz.sims⟩)))
  · obtain ⟨sc', h1, h2⟩ := hz.scps sid sc hs ho
    exact .inr (.inr (.inr (.inr (.inl ⟨sid, sc', hw, h1, h2⟩))))
  · obtain ⟨sc', h1, h2⟩ := hz.scps sid sc hs ho
    exact .inr (.inr (.inr (.inr (.inr ⟨sid, ts, h, sc', hw, h1, h2⟩))))

theorem MarkU.not_code {s : State} {g : Frame} (h : MarkU s (.code g)) : False := by
  rcases h with ⟨_, _, _, h⟩ | ⟨_, _, h, _⟩ | ⟨_, _, h⟩ | ⟨_, h, _⟩ | ⟨_, _, h, _⟩ |
    ⟨_, _, _, _, h, _⟩ <;> cases h

/-- A mark of an unwinding has no cell. -/
theorem MarkU.no_cell {s : State} {w : SFrame} (h : MarkU s w) (l : LocalId) :
    w.cellOf l = none := by
  rcases h with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl, _⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl, _⟩ |
    ⟨_, _, rfl, _⟩ | ⟨_, _, _, _, rfl, _⟩ <;> rfl

theorem MarkU.noU {s : State} {w : SFrame} (h : MarkU s w) : isUnwind w = false := by
  rcases h with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl, _⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl, _⟩ |
    ⟨_, _, rfl, _⟩ | ⟨_, _, _, _, rfl, _⟩ <;> rfl

end Weft.Safety
