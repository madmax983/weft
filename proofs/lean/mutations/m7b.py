# DESC: a closure aggregate with operands goes to a function local.
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/FnStmt.lean"
s = p.read_text()
old = "    fnOf tys bd l && ops.isEmpty && (srcsOf tys bd l).contains (.clo c)\n"
assert s.count(old) == 1
p.write_text(s.replace(old, "    fnOf tys bd l && decide (ops.size ≤ 1) && (srcsOf tys bd l).contains (.clo c)\n"))
