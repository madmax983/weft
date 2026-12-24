# DESC: a value `Vec` has a shape without a look at its ghost tag: the elements can have another shape (stage E1).
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/VTy.lean"
s = p.read_text()
old = '  | .vec k, .vec _ t => t = some k\n'
assert s.count(old) == 1
p.write_text(s.replace(old, '  | .vec _, .vec _ t => t.isSome\n'))
