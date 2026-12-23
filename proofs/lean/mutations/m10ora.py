# DESC: an argument that is a reference to a heavy shape does not ask that each target has a value: it can point to a moved value (stage O4).
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/ProgCheck.lean"
s = p.read_text()
old = '      vrefOf tys bd r == vrefOf tys cb l && ((targets tys bd).getD r []).all i.has\n'
assert s.count(old) == 1
p.write_text(s.replace(old, '      vrefOf tys bd r == vrefOf tys cb l && ((targets tys bd).getD l []).all i.has\n'))
