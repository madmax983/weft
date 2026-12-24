# DESC: `WaitI` lets a receiver local have a value where a frame of a template waits (`i.has l = true → vrefOf tys bd l = none` -> `True`): the copy of such a frame then needs the `vrefs` facts of a reference into the old frames (`FrameInv.toW`, `FrameInv.toF`).
# EXPECT: error: build failed
import sys, pathlib
root = pathlib.Path(sys.argv[1])
p = root / "Weft/Safety/CopyInv.lean"
s = p.read_text()
old = "  ∀ l : LocalId, (bd.foreign l = true → i.has l = true) ∧ (i.has l = true → vrefOf tys bd l = none)"
assert s.count(old) == 1
s = s.replace(old, "  ∀ l : LocalId, (bd.foreign l = true → i.has l = true) ∧ (i.has l = true → True)")
p.write_text(s)
p = root / "Weft/Safety/MultiChain.lean"
s = p.read_text()
old = "    · rcases this.2 with e | e\n      · rw [hi] at e; cases e\n      · exact e\n"
assert s.count(old) == 1
s = s.replace(old, "    · trivial\n")
old = "    refine ⟨fun hf => by simp [Body.foreign, Body.localKind?, e] at hf, fun _ => ?_⟩\n    simp [vrefOf, e]\n"
assert s.count(old) == 1
s = s.replace(old, "    exact ⟨fun hf => by simp [Body.foreign, Body.localKind?, e] at hf, fun _ => trivial⟩\n")
p.write_text(s)
