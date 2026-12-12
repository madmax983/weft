# DESC: a kept capture of a field that holds a reference to a Vec accepts any local.
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/FnStmt.lean"
s = p.read_text()
old = "         | some (.vref e) => vrefOf tys bd x == some e\n"
assert s.count(old) == 1
p.write_text(s.replace(old, "         | some (.vref _) => true\n"))
