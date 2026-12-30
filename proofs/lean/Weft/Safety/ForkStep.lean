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

end Weft.Safety
