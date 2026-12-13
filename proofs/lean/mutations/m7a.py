# DESC: a constant function goes to a function local that does not have it as a source.
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/FnStmt.lean"
s = p.read_text()
old = "  | .Use (.Const (.Fn f _)) => fnOf tys bd l && (srcsOf tys bd l).contains (.item f)\n"
assert s.count(old) == 1
p.write_text(s.replace(old, "  | .Use (.Const (.Fn _ _)) => fnOf tys bd l\n"))
