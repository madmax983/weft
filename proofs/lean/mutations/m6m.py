# DESC: a `Vec` argument of a call does not ask that no receiver with a value points to the moved local.
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/ProgCheck.lean"
s = p.read_text()
old = '       px.isEmpty && i.has x && !prot.contains x && freeOf (targets tys bd) i x &&\n         !upvarL bd x &&\n         (match vecOf tys bd x with\n'
assert s.count(old) == 1
p.write_text(s.replace(old, '       px.isEmpty && i.has x && !prot.contains x &&\n         !upvarL bd x &&\n         (match vecOf tys bd x with\n'))
