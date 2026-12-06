# DESC: a Variant step on an enum of another variant is UB, not a fault.
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Sem/Machine.lean"
s = p.read_text()
old = 'fault "this value is another variant: it has no such field"'
assert s.count(old) == 1
p.write_text(s.replace(old, 'ub "this value is another variant: it has no such field"'))
