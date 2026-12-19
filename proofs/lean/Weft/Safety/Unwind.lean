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
  refine safe_mono _ s _ _ (stmt_gen env tys bd s f hb htys blk c0 i0 hblk hbf.1 hinv hvw hvr hO
    hclo hlt hk) ?_
  rintro _ s' ⟨⟨cs, h3, hnc⟩, hfoot⟩
  exact ⟨⟨{ f with stmt := f.stmt + 1, cells := cs }, ⟨hb, hr, ⟨blk, c0, i0, hblk, hc0, hi0,
    hcl, hk, h3⟩, hch, htys⟩, hnc, rfl, ⟨rfl, rfl, rfl, Or.inl rfl, rfl⟩, rfl⟩, hfoot⟩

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
  rintro _ s' ⟨htop, hh, hk, hcp, htl, hli, hcm⟩
  refine ⟨⟨{ f with block := b, stmt := 0 }, ⟨hb, hr, ⟨bd.blocks[b], t, t',
    Array.getElem?_eq_getElem hbl, ht, ht', hbc _ (Array.getElem?_eq_getElem hbl),
    Nat.zero_le _, ?_⟩, hch, htys⟩,
    fun l a h => Or.inl ⟨l, h, id⟩, rfl, ⟨rfl, rfl, rfl, Or.inr ⟨blk, hblk, hs⟩, rfl⟩⟩,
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

/-- A statement of a cleanup block of the first cut of step D: `Dead`, or `UnwindValue`
of a whole local. -/
def lightStmt : StmtKind → Bool
  | .Dead _ => true
  | .UnwindValue p _ => p.proj.isEmpty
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
def lightBodyB (bd : Body) : Bool := bd.blocks.all (lightBlockB bd)

theorem isCleanupB_sound {bd : Body} {b : BlockId} (h : isCleanupB bd b = true) :
    ∃ blk, bd.blocks[b]? = some blk ∧ blk.cleanup = true := by
  unfold isCleanupB at h
  cases hb : bd.blocks[b]? with
  | none => rw [hb] at h; cases h
  | some blk => rw [hb] at h; exact ⟨blk, rfl, h⟩

theorem lightBodyB_sound {bd : Body} (h : lightBodyB bd = true) : LightBody bd := by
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

/-- Each cell of frame `f` has a value with no linear id outside its buffers (stage U1:
a `Vec`, an owning value with `Vec` parts or a closure is allowed). -/
def CellsNoLin (s : State) (f : Frame) : Prop :=
  ∀ (l : LocalId) (a : Addr), f.cells[l]? = some (some a) →
    ∃ v, s.heap[a]? = some (some v) ∧ NoLinT flatDepth v

/-- A code frame of an unwinding (M9 step D part 2): its body has light cleanup blocks,
its cells hold values with no linear id, and it owns no closure cell. -/
structure FrameU (env : Env) (s : State) (f : Frame) : Prop where
  body : ∃ bd, env.prog.bodies[f.body]? = some bd ∧ LightBody bd ∧ EnvOk bd f
  noRegion : NoRegion env f.body
  owned : f.owned = []
  cells : CellsNoLin s f
  distinct : ∀ (l₁ l₂ : LocalId) (a : Addr), f.cells[l₁]? = some (some a) →
    f.cells[l₂]? = some (some a) → l₁ = l₂
  /-- Only upvar locals of the body hold lent cells. -/
  lent : ∀ bd, env.prog.bodies[f.body]? = some bd → ∀ l ∈ f.lent, upvarL bd l = true

/-- A local of the body that is not foreign holds no lent cell in a frame of an
unwinding. -/
theorem FrameU.notLent {env : Env} {s : State} {f : Frame} {bd : Body} {l : LocalId}
    (h : FrameU env s f) (hb : env.prog.bodies[f.body]? = some bd)
    (hfor : bd.foreign l = false) : l ∉ f.lent := fun hl => by
  have := h.lent bd hb l hl
  rw [upvarL_of_foreign hfor] at this
  cases this

/-- A mark of an unwinding of the first cut: a `handle` mark, the clause mark of a
continuation of the state, or a `with_timeout` mark (U5b). -/
def MarkU (s : State) (w : SFrame) : Prop :=
  (∃ i c o, w = .handle i c o) ∨ (∃ k r, w = .clause k ∧ s.conts[k]? = some r) ∨
    ∃ id h, w = .timeout id h

theorem MarkU.congr {s s' : State} {w : SFrame} (h : MarkU s w) (hc : s'.conts = s.conts) :
    MarkU s' w := by
  rcases h with hm | ⟨k, r, hw, hr⟩ | hm
  · exact .inl hm
  · exact .inr (.inl ⟨k, r, hw, by rw [hc]; exact hr⟩)
  · exact .inr (.inr hm)

theorem MarkU.not_code {s : State} {g : Frame} (h : MarkU s (.code g)) : False := by
  rcases h with ⟨_, _, _, h⟩ | ⟨_, _, h, _⟩ | ⟨_, _, h⟩ <;> cases h

end Weft.Safety
