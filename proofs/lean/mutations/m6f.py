# DESC: a write through a reference does not ask that the value has the shape of the part.
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/RefWrite.lean"
s = p.read_text()
old = '          | some kf => rvKindM tys bd i rv == some kf\n'
assert s.count(old) == 1
p.write_text(s.replace(old, '          | some _ => (rvKindM tys bd i rv).isSome\n'))
