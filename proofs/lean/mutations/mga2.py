# DESC: `WaitI` does not ask that each foreign local has a value where a frame of a template waits (`bd.foreign l = true → i.has l = true` -> `True`): a lent cell of a copy then has no `LentCell` facts from the frame invariant (`FrameInv.lentCell`, `FrameInv.toW`).
# EXPECT: error: build failed
import sys, pathlib
root = pathlib.Path(sys.argv[1])
p = root / "Weft/Safety/CopyInv.lean"
s = p.read_text()
old = "  ∀ l : LocalId, (bd.foreign l = true → i.has l = true) ∧ (i.has l = true → vrefOf tys bd l = none)"
assert s.count(old) == 1
s = s.replace(old, "  ∀ l : LocalId, (bd.foreign l = true → True) ∧ (i.has l = true → vrefOf tys bd l = none)")
p.write_text(s)
p = root / "Weft/Safety/MultiChain.lean"
s = p.read_text()
old = "    · rcases this.1 with e | e\n      · rw [hf] at e; cases e\n      · exact e\n"
assert s.count(old) == 1
s = s.replace(old, "    · trivial\n")
old = "    refine ⟨fun hf => by simp [Body.foreign, Body.localKind?, e] at hf, fun _ => ?_⟩"
assert s.count(old) == 1
s = s.replace(old, "    refine ⟨fun _ => trivial, fun _ => ?_⟩")
p.write_text(s)
