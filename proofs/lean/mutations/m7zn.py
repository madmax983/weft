# DESC: a function argument that moves a function local that a reference can point to.
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/ProgCheck.lean"
s = p.read_text()
old = '    px.isEmpty && (o matches .Copy _ || (freeOf (targets tys bd) i x && !upvarL bd x)) && i.has x &&\n'
assert s.count(old) == 1
p.write_text(s.replace(old, '    px.isEmpty && (o matches .Copy _ || !upvarL bd x) && i.has x &&\n'))
