# DESC: a call of a function local whose closure value can own a Vec.
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/ProgCheck.lean"
s = p.read_text()
old = '           | _ => false) && !vecEnv tys c\n'
assert s.count(old) == 1
p.write_text(s.replace(old, '           | _ => false)\n'))
