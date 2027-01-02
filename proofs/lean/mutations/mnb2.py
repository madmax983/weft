# DESC: a heavy element shape (`VTy.elemH`, stage NB) can have a linear part or a `Vec` part with heavy elements: then the unwinder can find a linear value in a heavy element of a buffer (`noLinH_vec`).
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/VTy.lean"
s = p.read_text()
old = "def VTy.elemH (k : VTy) : Prop := k.depth ≤ flatDepth ∧ k.plainOwn = true ∧ k.noVec = false\n"
assert s.count(old) == 1
p.write_text(s.replace(old, "def VTy.elemH (k : VTy) : Prop := k.depth ≤ flatDepth ∧ true = true ∧ k.noVec = false\n"))
