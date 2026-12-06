# DESC: a wrong statement: a set gives no value (the proof fails).
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Util/Assoc.lean"
s = p.read_text()
old = "    (m.set k v).get? k = some v := by"
assert old in s
p.write_text(s.replace(old, "    (m.set k v).get? k = none := by"))
