# DESC: `r = &(*r').ps` does not ask that the targets of `r'` are targets of `r`.
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/RefStmt.lean"
s = p.read_text()
old = '          ((targets tys bd).getD x []).all (fun y => ((targets tys bd).getD r []).contains y)\n'
assert s.count(old) == 1
p.write_text(s.replace(old, '          ((targets tys bd).getD x []).all (fun y => y == y)\n'))
