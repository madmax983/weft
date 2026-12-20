# DESC: an owning argument (linear, M8; or with `Vec` parts, stage O3) can go to a parameter of another shape.
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/ProgCheck.lean"
s = p.read_text()
old = '          | some k => ownOf tys cb l == some k\n'
assert s.count(old) == 1
p.write_text(s.replace(old, '          | some _ => true\n'))
