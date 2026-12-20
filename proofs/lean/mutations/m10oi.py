# DESC: `cloOpsOk` accepts a `ByRef` capture of a receiver with an owning target: its reference can have a path, and the view of the field needs an empty path (`cloOpsOk_at`).
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/FnStmt.lean"
s = p.read_text()
old = '             ((targets tys bd).getD r []).all (fun y => (ownOf tys bd y).isNone)\n'
assert s.count(old) == 1
p.write_text(s.replace(old, '             true\n'))
