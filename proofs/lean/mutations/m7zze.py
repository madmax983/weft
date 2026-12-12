# DESC: print shows a field of the environment of a kind that is not flat.
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/EnvRead.lean"
s = p.read_text()
old = '  match opKindV tys bd i o with\n  | some k => k.adtsIn tys && decide k.flat\n  | none => false\n'
assert s.count(old) == 1
p.write_text(s.replace(old, '  match opKindV tys bd i o with\n  | some k => k.adtsIn tys\n  | none => false\n'))
