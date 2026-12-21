# DESC: a ByRef capture moves a receiver that a reference with a value can point to.
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/FnStmt.lean"
s = p.read_text()
old = '      p.isEmpty && i.has r && !keptL bd r && !upvarL bd r && freeOf (targets tys bd) i r &&\n'
assert s.count(old) == 1
p.write_text(s.replace(old, '      p.isEmpty && i.has r && !keptL bd r && !upvarL bd r &&\n'))
