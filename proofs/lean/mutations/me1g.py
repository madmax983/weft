# DESC: `l = v[i]` does not ask that the element has the shape of `l` (stage E1).
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/IxStmt.lean"
s = p.read_text()
old = "      | some k, some k' => decide (k = k')\n"
assert s.count(old) == 1
p.write_text(s.replace(old, "      | some k, some k' => decide (k = k ∧ k' = k')\n"))
