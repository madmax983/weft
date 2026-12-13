# DESC: a kept capture of a reference local for a reference field with another target shape.
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/FnStmt.lean"
s = p.read_text()
old = "         | some (.ref k) => refKindOf tys bd x == some k\n"
assert s.count(old) == 1
p.write_text(s.replace(old, "         | some (.ref k) => (refKindOf tys bd x).isSome\n"))
