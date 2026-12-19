# DESC: a kept capture of a local with no value.
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/FnStmt.lean"
s = p.read_text()
old = '      p.isEmpty && i.has x && (capL bd c x && !upvarL bd x || fieldCap (envField tys c j)) &&\n'
assert s.count(old) == 1
p.write_text(s.replace(old, '      p.isEmpty && (capL bd c x && !upvarL bd x || fieldCap (envField tys c j)) &&\n'))
