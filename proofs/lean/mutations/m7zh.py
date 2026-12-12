# DESC: a ByRef capture whose targets are not targets of the function local.
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/FnStmt.lean"
s = p.read_text()
old = '         | _ => false) &&\n        ((targets tys bd).getD r []).all (fun y => ((targets tys bd).getD l []).contains y)\n'
assert s.count(old) == 1
p.write_text(s.replace(old, '         | _ => false)\n'))
