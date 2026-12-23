# DESC: the length of a part that is not a `Vec` (stage O6).
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/Rv.lean"
s = p.read_text()
old = '    match heavyPlace tys bd i (elemsPlace p) with\n    | some (.vec _) => some .int\n'
assert s.count(old) == 1
p.write_text(s.replace(old, '    match heavyPlace tys bd i (elemsPlace p) with\n    | some _ => some .int\n'))
