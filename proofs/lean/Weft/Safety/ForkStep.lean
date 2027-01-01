/-
Track M, stage FK: the step of a `Fork` terminator.

The parent moves the branch closures out of their locals, makes a new scope, starts one
task for each branch closure in it, pushes the `fork` mark and waits for the tuple of the
results. `fork_step` shows that this step has no UB and gives `RunBase` and `ForkTop`.
-/
import Weft.Safety.ForkRun

namespace Weft.Safety

open Weft.Sem Weft.IR

/-- A branch local of a `Fork` (stage FK): with a value in the frame invariant and the facts of
`ProgFrag.fork`, the value is a good branch closure (`ForkBr`) whose body has the result shape
`k`. -/
theorem fork_branch {env : Env} {tys : Tys} {B : BodyId → Prop} {bd : Body} {s : State}
    {f : Frame} {c i : Cells} (hinv : FrameInv tys bd s f c i) (x : LocalId) (k : Option VTy)
    (hhx : i.has x = true) (hfx : fnOf tys bd x = true)
    (hsrc : ∀ src ∈ srcsOf tys bd x, ∃ c cb_id cb, src = .clo c ∧ SrcBody env src cb_id ∧ B cb_id ∧
      EntryOk env cb_id cb ∧ parsOf cb = [] ∧ cb.kind = .Closure c ∧ capEnv tys c = true ∧
      vecEnv tys c = false ∧ RetAll env tys B cb ∧ k = kindOf tys cb cb.ret)
    (hinner : ∀ src ∈ srcsOf tys bd x, ∀ b', SrcBody env src b' → Inner env tys B b')
    (hid : ∀ p ∈ f.henv, p.2 < s.nextId) (htys : env.tys = tys) :
    ∃ (a : Addr) (v : Val), f.cells[x]? = some (some a) ∧ s.heap[a]? = some (some v) ∧
      ForkBr env tys B s v ∧ brShape env v = k := by
  obtain ⟨a, v, hax, hvx, hfv, hko⟩ := hinv.fns x hhx hfx
  refine ⟨a, v, hax, hvx, ?_⟩
  rcases hfv with ⟨fn, rfl, hm⟩ | ⟨c, cs, os, h', rfl, hm⟩
  · obtain ⟨c, _, _, e, -⟩ := hsrc _ hm
    cases e
  · obtain ⟨c', cb_id, cb, e, ⟨d, hd, hdb⟩, hBc, he, hlen, hck, hz, hvz, hra, hk⟩ := hsrc _ hm
    cases e
    have hcsS := keptOk_capEnv hko hz
    obtain ⟨hl, -, hos, hhe⟩ := hko
    subst hhe
    obtain rfl := hos hvz
    subst hdb
    have hcsz : cs.toArray.size = envSizeB tys cb := by simp [envSizeB, hck, hl]
    refine ⟨⟨c, cs, f.henv, d, cb, rfl, hd, he.body, hBc, he, hlen, hcsz, fun j hj => ?_, hid, hra,
      ?_⟩, ?_⟩
    · have hj' : j < cs.length := by simpa using hj
      obtain ⟨hc, e, he', w, hw, hwk⟩ := hcsS j hj'
      have e1 : cs.toArray[j] = cs[j] := by simp
      rw [e1]
      exact ⟨hc, e, by simp [envFieldB, hck, he'], w, hw, hwk⟩
    · exact hinner _ hm _ ⟨d, hd, rfl⟩
    · obtain ⟨k0, hk0⟩ := hra
      simp only [brShape, hd, Option.bind_some, he.body, htys, retShape_of_kindOf hk0]
      rw [hk, hk0]

end Weft.Safety

namespace Weft.Safety

open Weft.Sem Weft.IR

theorem storeMoved_only (s : State) : ∀ as : List Addr,
    storeMoved s as = { s with heap := (storeMoved s as).heap }
  | [] => rfl
  | a :: as => by
    show storeMoved (storeCell s a .moved) as = _
    rw [storeMoved_only (storeCell s a .moved) as]; rfl

theorem storeMoved_size (s : State) : ∀ as : List Addr, (storeMoved s as).heap.size = s.heap.size
  | [] => rfl
  | a :: as => (storeMoved_size (storeCell s a .moved) as).trans (storeCell_size s a .moved)

theorem storeMoved_other (s : State) : ∀ (as : List Addr) (b : Addr), b ∉ as →
    (storeMoved s as).heap[b]? = s.heap[b]?
  | [], _, _ => rfl
  | a :: as, b, hb => by
    show (storeMoved (storeCell s a .moved) as).heap[b]? = _
    rw [storeMoved_other _ as b (fun h => hb (List.mem_cons_of_mem _ h)), storeCell_heap]
    have : a ≠ b := fun e => hb (e ▸ List.mem_cons_self ..)
    simp [this]

/-- The init ops of the branch moves are the kills of the branch locals. -/
theorem run_moves : ∀ (xs : List LocalId) (I : Cells),
    I.run ((xs.map fun x => Operand.Move ⟨x, #[]⟩).flatMap Operand.initOps) =
      I.run (xs.map fun x => .kill x)
  | [], _ => rfl
  | x :: xs, I => by
    simp only [List.map_cons, List.flatMap_cons]
    rw [run_append, show CellOp.kill x :: xs.map (fun x => CellOp.kill x) =
      [CellOp.kill x] ++ xs.map (fun x => CellOp.kill x) from rfl, run_append, run_moves xs]
    rfl

/-- A map that is one to one on a list with no duplicates gives a list with no duplicates. -/
theorem nodup_map_inj {α β : Type} (g : α → β) : ∀ xs : List α, xs.Nodup →
    (∀ x ∈ xs, ∀ y ∈ xs, g x = g y → x = y) → (xs.map g).Nodup
  | [], _, _ => List.nodup_nil
  | x :: xs, hnd, hi => by
    have hnd' := List.nodup_cons.mp hnd
    refine List.nodup_cons.mpr ⟨fun hm => ?_, nodup_map_inj g xs hnd'.2 fun a ha b hb e =>
      hi a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb) e⟩
    obtain ⟨y, hy, e⟩ := List.mem_map.mp hm
    have := hi x (List.mem_cons_self ..) y (List.mem_cons_of_mem _ hy) e.symm
    subst this; exact hnd'.1 hy

/-- The cell of a local in a frame, or `0`. -/
def cellAt (f : Frame) (x : LocalId) : Addr :=
  match f.cells[x]? with
  | some (some a) => a
  | _ => 0

/-- The value at a heap cell, or `.unit`. -/
def heapVal (s : State) (a : Addr) : Val :=
  match s.heap[a]? with
  | some (some v) => v
  | _ => .unit

/-- The branch values of a `Fork` of the fragment (stage FK): each branch local has a cell
with a good branch closure (`ForkBr`), and the closure of branch `j` has the result shape
`ks[j]`. -/
theorem fork_vals {env : Env} {tys : Tys} {B : BodyId → Prop} {bd : Body} {s : State}
    {f : Frame} {c I : Cells} (hinv : FrameInv tys bd s f c I)
    (hid : ∀ p ∈ f.henv, p.2 < s.nextId) (htys : env.tys = tys)
    {b : BodyId} {j0 : BlockId} {blk : Block} (hB : B b) (hb : env.prog.bodies[b]? = some bd)
    (hblk : bd.blocks[j0]? = some blk) {sites : Array SpawnId} {branches : Array Operand}
    {dest : Place} {n : BlockId} {u : Option BlockId}
    (hkd : blk.term.kind = .Fork sites branches dest n u) (xs : List LocalId)
    (hbr : branches.toList = xs.map fun x => Operand.Move ⟨x, #[]⟩)
    (hxs : ∀ x ∈ xs, fnOf tys bd x = true ∧ I.has x = true ∧ x ≠ dest.local) (ks : List VTy)
    (hbrs : ∀ (j : Nat) (o : Operand), branches.toList[j]? = some o →
      ∃ x, o = Operand.Move ⟨x, #[]⟩ ∧
        (∀ src ∈ srcsOf tys bd x, ∃ c cb_id cb, src = .clo c ∧ SrcBody env src cb_id ∧ B cb_id ∧
          EntryOk env cb_id cb ∧ parsOf cb = [] ∧ cb.kind = .Closure c ∧ capEnv tys c = true ∧
          vecEnv tys c = false ∧ RetAll env tys B cb ∧ ks[j]? = kindOf tys cb cb.ret) ∧
        freeOf (targets tys bd) I x = true ∧ upvarL bd x = false) :
    (∀ x ∈ xs, f.cells[x]? = some (some (cellAt f x)) ∧
      s.heap[cellAt f x]? = some (some (heapVal s (cellAt f x))) ∧
      ForkBr env tys B s (heapVal s (cellAt f x))) ∧
    ∀ (j : Nat) (x : LocalId), xs[j]? = some x → brShape env (heapVal s (cellAt f x)) = ks[j]? := by
  have hfb : ∀ (j : Nat) (x : LocalId), xs[j]? = some x →
      f.cells[x]? = some (some (cellAt f x)) ∧
      s.heap[cellAt f x]? = some (some (heapVal s (cellAt f x))) ∧
      ForkBr env tys B s (heapVal s (cellAt f x)) ∧ brShape env (heapVal s (cellAt f x)) = ks[j]? := by
    intro j x hj
    have hmx : x ∈ xs := List.mem_of_getElem? hj
    obtain ⟨hfx, hhx, -⟩ := hxs x hmx
    have hoj : branches.toList[j]? = some (.Move ⟨x, #[]⟩) := by
      rw [hbr, List.getElem?_map, hj]; rfl
    obtain ⟨x', e, hsrc, -, -⟩ := hbrs j _ hoj
    injection e with e; injection e with e; subst e
    have hmem : Operand.Move ⟨x, #[]⟩ ∈ branches.toList := List.mem_of_getElem? hoj
    obtain ⟨a, v, ha, hv, hfv, hsh⟩ := fork_branch hinv x (ks[j]?) hhx hfx hsrc
      (fun src hm b' hsb => Inner.root hB hb hblk (hkd ▸ .inr (.inr (.inr
        ⟨sites, branches, dest, n, u, x, src, rfl, hmem, hm, hsb⟩)))) hid htys
    have e1 : cellAt f x = a := by simp [cellAt, ha]
    have e2 : heapVal s a = v := by simp [heapVal, hv]
    rw [e1, e2]
    exact ⟨ha, hv, hfv, hsh⟩
  refine ⟨fun x hx => ?_, fun j x hj => (hfb j x hj).2.2.2⟩
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hx
  exact (hfb j x hj).2.2.1 |> fun h => ⟨(hfb j x hj).1, (hfb j x hj).2.1, h⟩

/-- The parent state of a `Fork` after its step and before the starts of the branch tasks
(stage FK): `S1` is the state after the reads; the new scope goes on; the `fork` mark and
the frame that waits go on top. -/
def forkPar (S1 : State) (f : Frame) (ws : List SFrame) (ts : List Nat) (l : LocalId)
    (n : BlockId) : State :=
  { (forkScoped S1 f) with frames := (.fork S1.scopes.size ts f.henv ::
      .code ({ f with pending := some ⟨⟨l, #[]⟩, some n⟩ }) :: ws) }

/-- The parent of a `Fork` after its step (stage FK): the frame that waits keeps its
invariant, and the step keeps the facts that `runBase_after_step` and `ForkTop` need. -/
theorem fork_parent {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} {f : Frame} {ws : List SFrame} {bd : Body}
    {c I0 Ik : Cells} (H : Array (Option Val)) (hfr : s.frames = .code f :: ws)
    (hinv0 : FrameInv tys bd s f c I0) (hinvK : FrameInv tys bd { s with heap := H } f c Ik)
    (hftK : Foot f (fun b => ∃ a : Addr, IsCellS s a ∧ b ∈ bufsAt s.heap a) s
      { s with heap := H })
    (hHs : H.size = s.heap.size)
    (hHo : ∀ b, (∀ l, l ∉ f.lent → f.cells[l]? ≠ some (some b)) → H[b]? = s.heap[b]?)
    (hd : List.Pairwise Disj s.frames) (hc : Chain env tys B ann s f.body f.henv ws)
    (hO : Others s) (hnc : contFrames s = []) (hvw : ViewsOk tys bd s f ws) (ts : List Nat)
    (l : LocalId) (n : BlockId) :
    ViewsOk tys bd (forkPar { s with heap := H } f ws ts l n) f ws ∧
    FrameInv tys bd { (forkPar { s with heap := H } f ws ts l n) with
        frames := (.code ({ f with pending := some ⟨⟨l, #[]⟩, some n⟩ }) :: ws) }
      { f with pending := some ⟨⟨l, #[]⟩, some n⟩ } c Ik ∧
    OthersKept s (forkPar { s with heap := H } f ws ts l n) ∧
    CellsFrom s (forkPar { s with heap := H } f ws ts l n) ∧
    BgKeep s (forkPar { s with heap := H } f ws ts l n) ∧
    MarkFrom s (forkPar { s with heap := H } f ws ts l n) ∧
    Steady s (forkPar { s with heap := H } f ws ts l n) ∧
    ContsSame s (forkPar { s with heap := H } f ws ts l n) ∧
    OwnInv (forkPar { s with heap := H } f ws ts l n) ∧
    Chain env tys B ann (forkPar { s with heap := H } f ws ts l n) f.body f.henv ws ∧
    List.Pairwise Disj (forkPar { s with heap := H } f ws ts l n).frames ∧
    (∀ a, IsCell (forkPar { s with heap := H } f ws ts l n) a →
      a < (forkPar { s with heap := H } f ws ts l n).heap.size) := by
  have hcs : ContsSame s (forkPar { s with heap := H } f ws ts l n) := contsSame_of_eq rfl rfl
  have hsco : ScopesKeep s (forkPar { s with heap := H } f ws ts l n) :=
    ScopesKeep.push (r := { owner := s.cur, henv := f.henv }) rfl rfl rfl
  have hown1 : OwnInv { s with heap := H } := hinvK.own
  have hks : s.kept.size ≤ H.size := hinvK.ksz
  have hd0 := hfr ▸ hd
  -- A cell that is not an own cell of `f` keeps its value.
  have hnf_ws : ∀ w ∈ ws, ∀ (y : LocalId) (b : Addr), w.cellOf y = some b →
      ∀ x, x ∉ f.lent → f.cells[x]? ≠ some (some b) := fun w hw y b hb x hx hxb =>
    (List.pairwise_cons.mp hd0).1 w hw x y b (ownCell_code hx hxb) hb
  have hcap_nf : ∀ b, s.capture.getD b false = true → ∀ x, x ∉ f.lent → f.cells[x]? ≠ some (some b) :=
    fun b hb x _ hxb => by
      rw [hinv0.own.capC _ (isCell_top hinv0.top hxb)] at hb; cases hb
  have hkc : ∀ a : Addr, s.capture.getD a false = true →
      Keeps s (forkPar { s with heap := H } f ws ts l n) a ∧
        (forkPar { s with heap := H } f ws ts l n).capture.getD a false = true :=
    fun a ha => ⟨keeps_of_eq (hHo a (hcap_nf a ha)), ha⟩
  have hframes : (forkPar { s with heap := H } f ws ts l n).frames =
      .fork s.scopes.size ts f.henv :: .code { f with pending := some ⟨⟨l, #[]⟩, some n⟩ } :: ws := rfl
  -- The cells of the frames of the parent are cells of the frames before the step.
  have hcellP : ∀ w ∈ (forkPar { s with heap := H } f ws ts l n).frames, ∀ (y : LocalId) (b : Addr),
      w.cellOf y = some b → ∃ w0 ∈ s.frames, ∃ y0 : LocalId, w0.cellOf y0 = some b := by
    intro w hw y b hb
    rw [hframes] at hw
    rcases List.mem_cons.mp hw with rfl | hw
    · simp [SFrame.cellOf] at hb
    rcases List.mem_cons.mp hw with rfl | hw
    · exact ⟨.code f, by rw [hfr]; exact List.mem_cons_self .., y,
        (cellOf_code f y b).mpr ((cellOf_code _ y b).mp hb)⟩
    · exact ⟨w, by rw [hfr]; exact List.mem_cons_of_mem _ hw, y, hb⟩
  have hownP : OwnInv (forkPar { s with heap := H } f ws ts l n) :=
    own_sub hown1 rfl rfl rfl (fun a ⟨w, hw, y, hy⟩ => hcellP w hw y a hy) (linsUp_of_eq rfl)
      (contsSame_of_eq rfl rfl)
  -- The frame that waits.
  have hf1 : FrameInv tys bd { (forkPar { s with heap := H } f ws ts l n) with
      frames := (.code ({ f with pending := some ⟨⟨l, #[]⟩, some n⟩ }) :: ws) }
      { f with pending := some ⟨⟨l, #[]⟩, some n⟩ } c Ik := by
    have h1 := inv_keep (s' := { (forkPar { s with heap := H } f ws ts l n) with
        frames := (.code f :: ws) }) hinvK ⟨ws, rfl⟩
      (fun _ _ _ => ⟨keeps_of_eq rfl, rfl⟩) hks (by show ws = s.frames.tail; rw [hfr]; rfl)
      (fun _ _ _ _ _ => keeps_of_eq rfl)
      (own_sub hown1 rfl rfl rfl (fun a ⟨w, hw, y, hy⟩ => ⟨w, by rw [hfr]; exact hw, y, hy⟩)
        (linsUp_of_eq rfl) (contsSame_of_eq rfl rfl))
      (fun a ha => ⟨keeps_of_eq rfl, ha⟩) (fun _ _ _ => linKeepAt_of_eq rfl) (Nat.le_refl _)
      (ScopesKeep.push (r := { owner := s.cur, henv := f.henv }) rfl rfl rfl)
      (hot := fun _ => othersHold_of_heap (fun _ hb => hb.congr rfl rfl (.of_push rfl)) (fun _ _ => rfl))
    exact inv_move h1 ⟨ws, rfl⟩ rfl rfl rfl rfl rfl rfl rfl rfl (contsSame_of_eq rfl rfl) rfl
      (ScopesKeep.of_eq rfl rfl) rfl
  have hobP : OthersHoldB s (forkPar { s with heap := H } f ws ts l n) := othersHoldB_of_kept hinv0.own
    (othersKept_of_foot hfr hO (notBuf_of_own hinv0.own) hftK (fun _ _ _ => ⟨rfl, rfl⟩) rfl
      hinv0.own (notTaskBuf_of_own hinv0.own hO) (fun _ _ _ => rfl))
    (fun w hw => List.mem_append_left _ hw) fun _ hb => hb.congr rfl rfl (.of_push rfl)
  refine ⟨views_keep (hot := fun _ => hobP) hvw rfl (fun y a h => .inl ⟨y, h⟩)
    (fun w hw y b hb => keeps_of_eq (hHo b (hnf_ws w hw y b hb))) hkc,
    hf1, ?_, ?_, ?_, ?_, ?_, hcs, hownP, ?_, ?_, ?_⟩
  · exact othersKept_of_foot hfr hO (notBuf_of_own hinv0.own) hftK (fun _ _ _ => ⟨rfl, rfl⟩) rfl
      hinv0.own (notTaskBuf_of_own hinv0.own hO) (fun _ _ _ => rfl)
  · intro w hw y b hb
    rcases List.mem_append.mp hw with hw | hw
    · exact .inl (by
        obtain ⟨w0, hw0, y0, hy0⟩ := hcellP w hw y b hb
        exact ⟨w0, List.mem_append_left _ hw0, y0, hy0⟩)
    · exact .inl ⟨w, List.mem_append_right _ hw, y, hb⟩
  · exact ⟨hkc, Nat.le_refl _, Nat.le_refl _, fun _ _ h => h.keep hcs, hsco, Nat.le_refl _,
      templEq_of_conts rfl, KMineAll.of_eq rfl⟩
  · exact markFrom_codes (pre := [.fork s.scopes.size ts f.henv,
      .code { f with pending := some ⟨⟨l, #[]⟩, some n⟩ }]) hfr rfl
      (by intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl | rfl <;> rfl) rfl rfl
  · exact .of_sc (s.scopes.push { owner := s.cur, henv := f.henv }) rfl
      (.push _ _ ⟨rfl, rfl⟩ rfl) (.inl rfl)
  · exact chain_keep (hob := hobP) _ f.body f.henv hc
      (fun w hw y b hb => ⟨keeps_of_eq (hHo b (hnf_ws w hw y b hb)), rfl⟩) hkc
      (show s.kept.size ≤ H.size from hks) hownP
      (fun w hw => .inl (by rw [hframes]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw)))
      (fun _ _ _ _ _ => linKeepAt_of_eq rfl) (Nat.le_refl _) (Nat.le_refl _)
      (fun _ _ h => h.keep hcs) hsco
      (fun h => h.of_eq (rootOf_of_view
        (s := { s with scopes := (s.scopes.push ({ owner := s.cur, henv := f.henv })) }) rfl)) (Nat.le_refl _)
  · rw [hframes]
    refine List.pairwise_cons.mpr ⟨fun w _ y _ b hb _ => by simp [SFrame.ownCell] at hb,
      List.pairwise_cons.mpr ⟨fun w hw => (List.pairwise_cons.mp hd0).1 w hw,
        (List.pairwise_cons.mp hd0).2⟩⟩
  · rintro a (⟨w, hw, y, hy⟩ | ⟨w, hw, y, hy⟩)
    · show a < H.size
      rw [hHs]
      obtain ⟨w0, hw0, y0, hy0⟩ := hcellP w hw y a hy
      rw [hfr] at hw0
      rcases List.mem_cons.mp hw0 with rfl | hw0
      · exact addr_lt hinv0 ((cellOf_code f y0 a).mp hy0)
      · exact chain_lt _ f.body hc w0 hw0 y0 a hy0
    · show a < H.size
      rw [hHs]
      exact lt_park hnc hO (w := w) hw hy

/-- `ForkTop` after the starts of the branch tasks (stage FK): the parent state `Pf` grows
to `F` (`FkGrow`), and the frame that waits keeps its facts. -/
theorem fork_top {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s Pf F : State} {f : Frame} {ws : List SFrame}
    {bd : Body} {blk : Block} {c0 i0 : Cells} {sites : Array SpawnId} {branches : Array Operand}
    {l : LocalId} {n : BlockId} {u : Option BlockId} {ks : List VTy} {sid : Nat}
    {ts : List Nat} {k : Nat} (hG : FkGrow Pf F k)
    (hPfr : Pf.frames = .fork sid ts f.henv ::
      .code ({ f with pending := some ⟨⟨l, #[]⟩, some n⟩ }) :: ws)
    (hsc : ForkCur Pf sid f.henv)
    (hf1 : FrameInv tys bd { Pf with frames := (.code ({ f with pending := some ⟨⟨l, #[]⟩, some n⟩ }) :: ws) }
      { f with pending := some ⟨⟨l, #[]⟩, some n⟩ } (c0.run (stmtsOps bd blk blk.stmts.size))
      ((i0.run (stmtsInit blk blk.stmts.size)).run (branches.toList.flatMap Operand.initOps)))
    (hC : Chain env tys B ann Pf f.body f.henv ws) (hD : List.Pairwise Disj Pf.frames)
    (hid : ∀ p ∈ f.henv, p.2 < Pf.nextId) (hvw : ViewsOk tys bd Pf f ws)
    (hownP : OwnInv Pf) (hltP : ∀ a, IsCell Pf a → a < Pf.heap.size)
    (hown : OwnInv F) (hks : F.kept.size ≤ F.heap.size)
    (htk : TopKont env s f ws) (hB : B f.body) (hb : env.prog.bodies[f.body]? = some bd)
    (hblk : bd.blocks[f.block]? = some blk) (hc0 : (ann f.body).1[f.block]? = some (some c0))
    (hi0 : (ann f.body).2[f.block]? = some (some i0)) (hcl : blk.cleanup = false)
    (hst : f.stmt = blk.stmts.size)
    (hkd : blk.term.kind = .Fork sites branches ⟨l, #[]⟩ n u) (hch : f.chain = false)
    (hfo : f.owned = []) (hkl : kindOf tys bd l = some (.tuple ks))
    (hFT : ForkTasks F sid ts ks) (hcur : Pf.cur < Pf.tasks.size) (hFK : ForkKids F sid ts)
    (her : erefFree tys bd (i0.run (stmtsInit blk blk.stmts.size)) = true) :
    ForkTop env tys B ann F := by
  have hfrF : F.frames = .fork sid ts f.henv ::
      .code ({ f with pending := some ⟨⟨l, #[]⟩, some n⟩ }) :: ws := hG.frames.trans hPfr
  have hws : ∀ w ∈ ws, w ∈ Pf.frames := fun w hw => by
    rw [hPfr]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw)
  have hwsl : ∀ w ∈ ws, ∀ (y : LocalId) (b : Addr), w.cellOf y = some b → b < Pf.heap.size :=
    fun w hw y b hb => hltP b (.inl ⟨w, hws w hw, y, hb⟩)
  have hkeep : ∀ b, b < Pf.heap.size → Keeps Pf F b := fun b hb => keeps_of_eq (hG.heap b hb)
  have hkc : ∀ a : Addr, Pf.capture.getD a false = true →
      Keeps Pf F a ∧ F.capture.getD a false = true :=
    fun a ha => ⟨hkeep a (lt_of_capture hownP ha), by rw [hG.capture]; exact ha⟩
  have hsco : ScopesKeep Pf F := ⟨Nat.le_of_eq hG.ssz.symm, hG.cur, fun x sc hx =>
    let ⟨sc', h1, h2, h3, _⟩ := hG.scopes x sc hx; ⟨sc', h1, h2, h3⟩, fun t x hx =>
    ⟨x, by rw [hG.tasks t (lt_of_getElem? hx)]; exact hx, rfl, rfl⟩⟩
  have hf1l : ∀ (y : LocalId) (a : Addr), f.cells[y]? = some (some a) → a < Pf.heap.size :=
    fun y a ha => hltP a (.inl ⟨.code ({ f with pending := some ⟨⟨l, #[]⟩, some n⟩ }), by
      rw [hPfr]; exact List.mem_cons_of_mem _ List.mem_cons_self, y, (cellOf_code _ y a).mpr ha⟩)
  have hcd : ∀ j h, ClauseDone Pf j h → ClauseDone F j h := fun _ _ h => by
    obtain ⟨r, hr, h2⟩ := h; exact ⟨r, by rw [hG.conts]; exact hr, h2⟩
  have hroot : RootOf F = RootOf Pf := by unfold RootOf; rw [hG.cur, hG.tasks _ hcur]
  have hkmF : KMineUp Pf F := KMineUp.of_eq hG.conts hG.cur
  have hf1F := inv_keep (s' := { F with frames := (.code ({ f with pending := some ⟨⟨l, #[]⟩, some n⟩ }) :: ws) })
    (hkm := hkmF) hf1 ⟨ws, rfl⟩ (fun y a ha => ⟨hkeep a (hf1l y a ha), hG.kept a⟩) hks rfl
    (fun w hw y b hb => hkeep b (hwsl w hw y b hb))
    (own_sub hown rfl rfl rfl (fun a ⟨w, hw, y, hy⟩ => ⟨w, by
        rw [hfrF]; exact List.mem_cons_of_mem _ hw, y, hy⟩) (linsUp_of_eq rfl)
      (contsSame_of_eq rfl rfl))
    hkc (fun _ _ _ => linKeepAt_of_eq hG.lins) (Nat.le_of_eq (congrArg Array.size hG.conts.symm)) hsco
    (fun he => absurd he (erefFree_none (erefFree_args her _)))
    (hot := fun he => absurd he (erefFree_none (erefFree_args her _)))
  have hobF : OthersHoldB Pf F := by
    have e := othersHoldB_of_hold (s' := F) hf1.own
      (fun b hb => ForkHeld.of_tasks hb hG.cur
        (fun j x _ hx => ⟨x, by rw [hG.tasks j (lt_of_getElem? hx)]; exact hx, rfl⟩)
        fun x sc h => by
          obtain ⟨sc', h1, h2, -, -, -, h6⟩ := hG.scopes x sc h
          exact ⟨sc', h1, h2, h6⟩)
      fun y hy => hG.heap y hy
    exact e
  refine ⟨sid, ts, { f with pending := some ⟨⟨l, #[]⟩, some n⟩ }, ws, hfrF,
    ⟨fun bd' hb' => ?_, hB, hfo, ?_, fun bd' blk' c0' i0' hb' hbl' hc' hi' => by
        rw [hb] at hb'; cases hb'; rw [hblk] at hbl'; cases hbl'; rw [hc0] at hc'; cases hc'
        rw [hi0] at hi'; cases hi'; exact her, ⟨bd, blk, c0, i0, sites, branches, l, n, u, ks, hb, hblk,
      hc0, hi0, hcl, hst, hkd, rfl, hch, hkl, hFT, hf1F⟩⟩, ?_, ?_, ?_, ?_⟩
  · rw [hb] at hb'; cases hb'
    exact views_keep (hot := fun _ => hobF) hvw rfl (fun y a h => .inl ⟨y, h⟩)
      (fun w hw y b hb => hkeep b (hwsl w hw y b hb)) hkc
  · exact topKont_term (n := n) htk hb hblk (by rw [hkd]; simp [RegionTerm])
      (by rw [hkd]; simp [TermKind.succs, TermKind.normalSuccs]) rfl rfl
  · obtain ⟨sc, h1, h2, h3, h4, h5⟩ := hsc
    obtain ⟨sc', h1', h2', h3', h4', h5', -⟩ := hG.scopes sid sc h1
    exact ⟨sc', h1', by rw [h2', h2, hG.cur], by rw [h3', h3], by rw [h4', h4], by rw [h5', h5]⟩
  · exact chain_keep (hob := hobF) (hkm := hkmF) _ f.body f.henv hC (fun w hw y b hb => ⟨hkeep b (hwsl w hw y b hb), hG.kept b⟩)
      hkc hks hown (fun w hw => .inl (by
        rw [hfrF]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw)))
      (fun _ _ _ _ _ => linKeepAt_of_eq hG.lins) (Nat.le_of_eq (congrArg Array.size hG.conts.symm))
      (Nat.le_of_eq hG.nextId.symm) hcd hsco (fun h => h.of_eq hroot) (Nat.le_of_eq hG.sims.symm)
  · rw [hG.frames]; exact hD
  · exact ⟨fun p hp => by rw [hG.nextId]; exact hid p hp, hFK⟩

/-- A step at a `Fork` terminator of the fragment (stage FK): no UB; the new state has
`RunBase`, the stack invariant of a task that waits at its `fork` mark (`ForkTop`), no fresh
continuation, and the same flow. -/
theorem fork_step (env : Env) (tys : Tys) (B : BodyId → Prop)
    (ann : BodyId → CellAnn × CellAnn) (hP : ProgFrag env tys B ann) (s : State)
    (hR : RunBase env tys B ann s) (h0 : StackInv0 env tys B ann s) (hnf : NoFresh s)
    (hfk : AtFork env s) (pt : Weft.Sem.Task) (hpt : s.tasks[s.cur]? = some pt)
    (hsim : SimTo s.sims.size pt.sim) (hpw : pt.simWorker = 0) :
    Safe (step env) s fun _ s' => RunBase env tys B ann s' ∧ ForkTop env tys B ann s' ∧
      NoFresh s' ∧ s'.flow = s.flow ∧ s'.cur = s.cur := by
  have hk : SimTo s.sims.size (pSim s.frames pt) := by
    intro si e
    unfold pSim at e
    cases hs : simIn s.frames with
    | some x => rw [hs] at e; cases e; exact simIn_lt (stack_flat (.inl ⟨h0, hnf⟩)) (stackInv0_simB h0) hs
    | none => rw [hs] at e; exact hsim si e
  have hcs : s.cur < s.tasks.size := lt_of_getElem? hpt
  have hns : ¬ NoSpawnE env := hfk.not_noSpawn
  obtain ⟨f, ws, bd, hfr, hB, hb, hat, hch, hc, hd, hvw, hpm, hid, hfo, htk⟩ := h0
  obtain ⟨f', ws', bd', blk, sites, branches, dest, n, u, hfr', hb', hblk, hst, hkd⟩ := hfk
  rw [hfr] at hfr'
  have e1 := List.cons.inj hfr'
  injection e1.1 with e3
  subst e3; have e2 := e1.2; subst e2
  rw [hb] at hb'; cases hb'
  obtain ⟨-, hnr, ⟨blk', c0, i0, hblk', hc0, hi0, hcl, hle, hinv⟩, htys⟩ := hat
  rw [hblk] at hblk'; cases hblk'
  rw [hst] at hinv
  have hfrag := (frag_unique hP f.body bd hB hb).1
  have hbf := hfrag.blocks f.block blk c0 i0 hblk hc0 hi0 hcl
  have hcf : callFrag tys bd (i0.run (stmtsInit blk blk.stmts.size)) blk.term.kind = true := by
    rcases hbf.2.1 with h | h | h
    · rw [hkd] at h; cases h
    · exact h
    · rw [hkd] at h; simp [termFrag] at h
  rw [hkd] at hcf
  obtain ⟨xs, hbr, hnd, hxs, hdest, hel⟩ := forkFrag_sound (callFrag_fork hcf)
  obtain ⟨hfan, ks, hks, hkl, hun, hbrs⟩ :=
    hP.fork f.body bd hB hb f.block blk c0 i0 hblk hc0 hi0 sites branches dest n u hkd
  have hna : ¬ NoScopes env B := fun h => (h f.body bd hB hb).2.2 f.block blk sites branches dest n u hblk hkd
  generalize hI : i0.run (stmtsInit blk blk.stmts.size) = I at *
  obtain ⟨dl, dp⟩ := dest
  have hdp : dp = #[] := by cases hdest; rfl
  subst hdp
  have hnc := hnf.frames
  obtain ⟨hcx, hshx⟩ := fork_vals hinv hid htys hB hb hblk hkd xs hbr hxs ks hbrs
  have hxf : ∀ x ∈ xs, freeOf (targets tys bd) I x = true ∧ upvarL bd x = false := by
    intro x hx
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hx
    obtain ⟨x', e, -, hfe, hue⟩ := hbrs j (.Move ⟨x, #[]⟩) (by rw [hbr, List.getElem?_map, hj]; rfl)
    injection e with e; injection e with e; subst e; exact ⟨hfe, hue⟩
  obtain ⟨as, has⟩ : ∃ as : List Addr, xs.map (cellAt f) = as := ⟨_, rfl⟩
  obtain ⟨vs, hvs⟩ : ∃ vs : List Val, xs.map (fun x => heapVal s (cellAt f x)) = vs := ⟨_, rfl⟩
  have hnda : as.Nodup := by
    rw [← has]
    exact nodup_map_inj _ xs hnd fun x hx y hy e =>
      hinv.distinct x y _ (hcx x hx).1 (by rw [e]; exact (hcx y hy).1)
  -- The reads of the branch closures.
  have hread : StateT.run (ExceptT.run (branches.toList.mapM readOperand)) s =
      (.ok vs, storeMoved s as) := by
    have e1 : branches.toList = (xs.map fun x => (x, cellAt f x, heapVal s (cellAt f x))).map
        fun e => Operand.Move ⟨e.1, #[]⟩ := by rw [hbr]; simp
    have e2 : (xs.map fun x => (x, cellAt f x, heapVal s (cellAt f x))).map (·.2.2) = vs := by
      rw [← hvs]; simp
    have e3 : (xs.map fun x => (x, cellAt f x, heapVal s (cellAt f x))).map (·.2.1) = as := by
      rw [← has]; simp
    have hpl : ∀ e ∈ xs.map (fun x => (x, cellAt f x, heapVal s (cellAt f x))),
        PlainLocal f e.1 e.2.1 := fun e he => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he; exact plain_of_inv hinv (hcx x hx).1
    have hhv : ∀ e ∈ xs.map (fun x => (x, cellAt f x, heapVal s (cellAt f x))),
        s.heap[e.2.1]? = some (some e.2.2) := fun e he => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he; exact (hcx x hx).2.1
    rw [e1, run_readMoves f _ s hinv.top hpl hhv (by rw [e3]; exact hnda), e2, e3]
  -- The moves of the branch locals.
  obtain ⟨hinvK, hftK⟩ := kills_inv (O := fun b => ∃ a : Addr, IsCellS s a ∧ b ∈ bufsAt s.heap a)
    (xs.map fun x => (x, cellAt f x)) s I hinv
    (fun e he => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
      exact ⟨(hxs x hx).2.1, (hcx x hx).1, (hxf x hx).1, .inl (notFits_of_fn (hxs x hx).1),
        (hxf x hx).2⟩)
    (by
      have e : ∀ ys : List LocalId, (ys.map fun x => (x, cellAt f x)).map (·.1) = ys := by
        intro ys; induction ys with
        | nil => rfl
        | cons y ys ih => simp only [List.map_cons, ih]
      rw [e xs]; exact hnd)
  have e4 : (xs.map fun x => (x, cellAt f x)).map (·.2) = as := by rw [← has]; simp
  have e5 : (xs.map fun x => (x, cellAt f x)).map (fun e => CellOp.kill e.1) =
      xs.map fun x => CellOp.kill x := by simp
  rw [e4, e5] at hinvK
  rw [e4] at hftK
  have hH := storeMoved_only s as
  generalize hHd : (storeMoved s as).heap = H at hH
  rw [hH] at hinvK hftK hread
  have hHs : H.size = s.heap.size := by rw [← hHd]; exact storeMoved_size s as
  have hHo : ∀ b, (∀ l, l ∉ f.lent → f.cells[l]? ≠ some (some b)) → H[b]? = s.heap[b]? := by
    intro b hb
    rw [← hHd]
    refine storeMoved_other s as b fun hm => ?_
    rw [← has] at hm
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hm
    exact hb x (hinv.notLent (hxf x hx).2) (hcx x hx).1
  -- The branch closures.
  have hvsS : ∀ v ∈ vs, ForkBr env tys B s v := fun v hv => by
    rw [← hvs] at hv
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv
    exact (hcx x hx).2.2
  have hvsC : ∀ v ∈ vs, ForkClo env v := fun v hv => (hvsS v hv).clo
  have hvlen : vs.length = ks.length := by
    rw [← hvs, List.length_map, hkl, ← Array.length_toList, hbr, List.length_map]
  -- The parent after its step.
  obtain ⟨hvwP, hf1, hOK, hCF, hbg, hmf, hsd, hcsP, hownP, hCP, hDP, hltP⟩ :=
    fork_parent (env := env) (B := B) (ann := ann) H hfr hinv hinvK hftK hHs hHo hd hc hR.oth hnc
      hvw (forkIds s.tasks.size vs.length) dl n
  have hallP : AllCode (forkPar { s with heap := H } f ws (forkIds s.tasks.size vs.length) dl n).frames := by
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact .inr (.inr (.inr (.inr (.inr (.inr ⟨_, _, _, rfl⟩)))))
    rcases List.mem_cons.mp hw with rfl | hw
    · exact .inl ⟨_, rfl⟩
    · exact chain_code_nl hc (not_leaf_of_term hb hblk (by rw [hkd]; simp [OnAbT, LeafT, RootT, SleepT]))
        w hw
  have hOP := Others.step' hR.oth hOK hCF rfl
  have hRP := runBase_after_step hR hsd hOK hOP (hOP.toF' hallP.flat) hbg hmf
    (OwnInvF.of_own' hownP hallP.flat) (show s.kept.size ≤ H.size from hinvK.ksz)
  have hcap_nf : ∀ b, s.capture.getD b false = true → ∀ x, x ∉ f.lent → f.cells[x]? ≠ some (some b) :=
    fun b hb x _ hxb => by
      rw [hinv.own.capC _ (isCell_top hinv.top hxb)] at hb; cases hb
  have hvsP : ∀ v ∈ vs, ForkBr env tys B
      (forkPar { s with heap := H } f ws (forkIds s.tasks.size vs.length) dl n) v :=
    fun v hv => (hvsS v hv).keep (fun a ha => hHo a (hcap_nf a ha)) (fun _ h => h) (Nat.le_refl _)
  obtain ⟨hRF, hownF, hksF, hltF⟩ := runBase_forkSpawns hP htys s.scopes.size pt (pSim s.frames pt)
    hna hns hpw vs _ hRP (allCode_noU hallP) hownP (show s.kept.size ≤ H.size from hinvK.ksz) hltP
    ⟨{ owner := s.cur, henv := f.henv }, Array.getElem?_push_size, rfl⟩ hk hvsP
  have hG := fkGrow_spawns (env := env) s.scopes.size pt (pSim s.frames pt) vs
    (forkPar { s with heap := H } f ws (forkIds s.tasks.size vs.length) dl n) hvsC hcs
  -- The run of the terminator.
  refine (safe_congr _ _ s _ (run_step_code env s f ws bd blk hfr hb hblk)).mpr ?_
  simp only [show ¬ f.stmt < blk.stmts.size by omega, ↓reduceDIte]
  unfold Safe
  rw [hkd, run_fork env bd sites branches ⟨dl, #[]⟩ n u s (storeMoved s as) f ws vs pt (by rw [hH]; exact hread)
    (by rw [storeMoved_frames]; exact hfr) hfan hvsC (by rw [hH]; exact hpt) (by rw [hH]; exact hk)]
  have hFS : forkState env (storeMoved s as) f ws pt vs ⟨dl, #[]⟩ n =
      forkSpawns env s.scopes.size pt (pSim s.frames pt)
        (forkPar { s with heap := H } f ws (forkIds s.tasks.size vs.length) dl n) vs := by
    rw [hH]; dsimp only [forkState, forkPar]
    exact (forkSpawns_fr (env := env) s.scopes.size pt (pSim s.frames pt) vs
      (forkScoped { s with heap := H } f) _ hvsC hcs).symm
  rw [hFS]
  refine ⟨hRF, ?_, fun k r h ho => hnf k r (by rw [hG.conts] at h; exact h)
    (by rw [hG.cur] at ho; exact ho), hG.flow, hG.cur⟩
  refine fork_top hG rfl ⟨_, Array.getElem?_push_size, rfl, rfl, rfl, rfl⟩
    (by rw [hI, hbr, run_moves]; exact hf1) hCP hDP hid hvwP hownP hltP hownF hksF htk hB hb hblk
    hc0 hi0 hcl hst hkd hch hfo hks ⟨by simp [forkIds, hvlen], hun, fun j t hj => ?_⟩ hcs (by
      obtain ⟨sc', hsc', -⟩ := hG.scopes s.scopes.size { owner := s.cur, henv := f.henv }
        Array.getElem?_push_size
      refine ⟨sc', hsc', fun t ht => ?_⟩
      simp only [forkIds, List.mem_map, List.mem_range] at ht
      obtain ⟨j, hj, rfl⟩ := ht
      exact forkSpawns_kids s.scopes.size pt (pSim s.frames pt) vs
        (forkPar { s with heap := H } f ws (forkIds s.tasks.size vs.length) dl n) hvsC hcs
        ⟨_, Array.getElem?_push_size⟩ sc' hsc' j hj)
    (((hbf.2.2.2.resolve_left (by rw [hkd]; simp [flatTerm])).resolve_left (by rw [hkd]; simp [itemTerm])).resolve_right (by rw [hkd]; simp [valueTerm]))
  simp only [forkIds, List.getElem?_map] at hj
  cases hr : (List.range vs.length)[j]? with
  | none => rw [hr] at hj; cases hj
  | some j' =>
    rw [hr] at hj; cases hj
    obtain ⟨hjl, e⟩ := List.getElem?_eq_some_iff.mp hr
    rw [List.getElem_range] at e; subst e
    rw [List.length_range] at hjl
    obtain ⟨x, hx, hs, hsh⟩ := forkSpawns_new (env := env) s.scopes.size pt (pSim s.frames pt) vs
      (forkPar { s with heap := H } f ws (forkIds s.tasks.size vs.length) dl n) hvsC hcs j hjl
    refine ⟨x, hx, hs, hsh.trans ?_⟩
    have hjx : j < xs.length := by rw [← hvs, List.length_map] at hjl; exact hjl
    have hxj : xs[j]? = some xs[j] := List.getElem?_eq_getElem hjx
    rw [← hshx j _ hxj]
    congr 1
    simp only [← hvs, List.getElem_map]

end Weft.Safety
