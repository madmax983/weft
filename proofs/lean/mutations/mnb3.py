# DESC: a read that moves the value out of a cell (`MoveOut`, stage NB) does not say that the buffers of the cell have flat tags: then the loose values of a call or an aggregate can hold heavy elements (`loose_moveOut`).
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/Loose.lean"
s = p.read_text()
old = "      s' = storeCell s c .moved ∧ TagsFlat s.heap (bufsAt s.heap c)"
assert s.count(old) == 1
p.write_text(s.replace(old, "      s' = storeCell s c .moved ∧ True"))
