# DESC: `Live x` while a local with a value can hold a closure that captures `x`.
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/Stmt.lean"
s = p.read_text()
old = '    capFree tys bd i l && !upvarL bd l\n  | .Dead l'
assert s.count(old) == 1
p.write_text(s.replace(old, '    !upvarL bd l\n  | .Dead l'))
