# DESC: `r = &x` for a receiver `r` does not ask that `x` is a Vec of the element type of `r`.
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/VecMove.lean"
s = p.read_text()
old = '(vrefOf tys bd r).isSome && vecOf tys bd x == vrefOf tys bd r &&\n'
assert s.count(old) == 1
p.write_text(s.replace(old, '(vrefOf tys bd r).isSome &&\n'))
