# DESC: the result of a call can go to a linear local of another shape.
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/ProgCheck.lean"
s = p.read_text()
old = '    | some k => linOf tys bd l == some k\n'
assert s.count(old) == 1
p.write_text(s.replace(old, '    | some _ => (linOf tys bd l).isSome\n'))
