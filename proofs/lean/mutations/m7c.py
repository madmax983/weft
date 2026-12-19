# DESC: a move of a function local that a reference with a value can point to.
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/FnStmt.lean"
s = p.read_text()
old = '      ((targets tys bd).getD x []).all (fun y => ((targets tys bd).getD l []).contains y) &&\n      freeOf (targets tys bd) i x && !upvarL bd x\n'
assert s.count(old) == 1
p.write_text(s.replace(old, '      ((targets tys bd).getD x []).all (fun y => ((targets tys bd).getD l []).contains y) &&\n      !upvarL bd x\n'))
