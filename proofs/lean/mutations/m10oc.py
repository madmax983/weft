# DESC: `ownOpB` accepts a move of a whole `Vec` local into a part of any shape: the part then has no value of its shape (`ownOp_safe`).
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/OwnAgg.lean"
s = p.read_text()
old = '         | some e => decide e.flat && k == .vec e\n'
assert s.count(old) == 1
p.write_text(s.replace(old, '         | some e => true\n'))
