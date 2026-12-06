# DESC: a proof is `sorry` (lake build --wfail fails on the warning).
# EXPECT: declaration uses `sorry`
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Util/Assoc.lean"
s = p.read_text()
old = "    (m.set k v).get? k = some v := by\n  simp [set, get?]\n"
assert old in s
p.write_text(s.replace(old, "    (m.set k v).get? k = some v := by\n  sorry\n"))
