# DESC: `r = &x` does not ask that `x` has the target shape of `r`.
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/RefStmt.lean"
s = p.read_text()
old = '      kindOf tys bd x == refKindOf tys bd r && ((targets tys bd).getD r []).contains x)\n'
assert s.count(old) == 1
p.write_text(s.replace(old, '      ((targets tys bd).getD r []).contains x)\n'))
