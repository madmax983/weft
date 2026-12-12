# DESC: a kept capture of a local of another kind than the field of the environment.
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/FnStmt.lean"
s = p.read_text()
old = '         | some (.val k) => kindOf tys bd x == some k\n'
assert s.count(old) == 1
p.write_text(s.replace(old, '         | some (.val k) => true\n'))
