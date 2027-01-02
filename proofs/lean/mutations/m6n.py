# DESC: a value moved out for a call argument keeps its buffers in its cell (the cell does not hold `.moved`).
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/Loose.lean"
s = p.read_text()
old = '      s\' = storeCell s c .moved ∧ TagsFlat s.heap (bufsAt s.heap c)'
assert s.count(old) == 1
p.write_text(s.replace(old, '      s\' = s ∧ TagsFlat s.heap (bufsAt s.heap c)'))
