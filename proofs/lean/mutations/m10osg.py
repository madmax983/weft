# DESC: the end of a range does not have to be an integer (stage O6).
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/Rv.lean"
s = p.read_text()
old = '    if opKind tys bd i x = some .int ∧ opKind tys bd i y = some .int then some .rng else none\n'
assert s.count(old) == 1
p.write_text(s.replace(old, '    if opKind tys bd i x = some .int ∧ opKind tys bd i x = some .int then some .rng else none\n'))
