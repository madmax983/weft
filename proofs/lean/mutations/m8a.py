# DESC: a misuse of a linear value is a fault, not UB, so Safe allows it.
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Sem/Machine.lean"
s = p.read_text()
old = 'def linFault {α} (m : String) : M α := throw (.ub (linearTag ++ m))\n'
assert s.count(old) == 1
p.write_text(s.replace(old, 'def linFault {α} (m : String) : M α := throw (.fault (linearTag ++ m))\n'))
