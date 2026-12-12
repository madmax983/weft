# DESC: a `perform` of a `multi` operation is in the fragment (its continuation is not `once`).
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/ProgCheck.lean"
s = p.read_text()
old = '          | some od => !od.multi\n'
assert s.count(old) == 1
p.write_text(s.replace(old, '          | some od => true\n'))
