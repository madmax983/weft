# DESC: the next step of a range iterator does not ask that the local is a range iterator (stage O6).
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/Block.lean"
s = p.read_text()
old = '    px.isEmpty && i.has x && kindOf tys bd x == some .rng && !upvarL bd x &&\n'
assert s.count(old) == 1
p.write_text(s.replace(old, '    px.isEmpty && i.has x && kindOf tys bd x == kindOf tys bd x && !upvarL bd x &&\n'))
