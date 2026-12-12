# DESC: a cleanup statement `UnwindValue` of a field of a local is light (`lightStmt`).
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/UnwindInv.lean"
s = p.read_text()
old = '  | .UnwindValue p _ => p.proj.isEmpty\n'
assert s.count(old) == 1
p.write_text(s.replace(old, '  | .UnwindValue _ _ => true\n'))
