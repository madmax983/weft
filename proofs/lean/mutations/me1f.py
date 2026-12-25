# DESC: a binary operator on `v[i]` does not ask that its operands have one shape (stage E1).
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/IxStmt.lean"
s = p.read_text()
old = '    | some kx, some ky => if kx = ky then binKind op kx else none\n'
assert s.count(old) == 1
p.write_text(s.replace(old, '    | some kx, some ky => if ky = ky then binKind op kx else none\n'))
