# DESC: `it = Iter (Elems (*r).ps)` does not ask that the targets of `r` are targets of `it` (stage E2).
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/ItrStmt.lean"
s = p.read_text()
old = '((targets tys bd).getD (elemsPlace p).local []).all ((targets tys bd).getD r []).contains &&\n'
assert s.count(old) == 1
p.write_text(s.replace(old, '((targets tys bd).getD r []).all ((targets tys bd).getD r []).contains &&\n'))
