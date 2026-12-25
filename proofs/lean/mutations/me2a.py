# DESC: `it = Iter (Elems x.ps)` does not ask that `x` is a target of `it`: a later move of `x` or a store to `x` does not see the iterator (stage E2).
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/ItrStmt.lean"
s = p.read_text()
old = '  | some k0 => decide k0.heavy && ((targets tys bd).getD r []).contains x\n'
assert s.count(old) == 1
p.write_text(s.replace(old, '  | some k0 => decide k0.heavy && ((targets tys bd).getD r []).contains r\n'))
