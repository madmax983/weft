# DESC: the check accepts a `Switch` on an operand of any shape, not only an integer or a bool.
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/Block.lean"
s = p.read_text()
old = '  | .Switch on _ _ => keyKind (opKindM tys bd i on)\n'
assert s.count(old) == 1
p.write_text(s.replace(old, '  | .Switch on _ _ => (opKindM tys bd i on).isSome\n'))
