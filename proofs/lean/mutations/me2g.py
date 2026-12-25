# DESC: `l = move x` of a `Vec` does not ask that no iterator can point to `l`: the store frees the old buffer (stage E2).
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/VecMove.lean"
s = p.read_text()
old = '!upvarL bd x && itrFree tys bd i l\n'
assert s.count(old) == 1
p.write_text(s.replace(old, '!upvarL bd x && itrFree tys bd #[] l\n'))
