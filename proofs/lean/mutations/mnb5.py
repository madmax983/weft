# DESC: a ByMove capture can move a Vec of heavy elements into a closure (CapPre without vecFlatL, stage NB): a closure owns only Vecs with flat tags (treeBufsO), so the move into the closure cell fails.
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/FnStmt.lean"
s = p.read_text()
old = '    upvarL bd r = false ∧ vecFlatL tys bd r = true) ∨'
assert s.count(old) == 1
p.write_text(s.replace(old, '    upvarL bd r = false ∧ True) ∨'))
