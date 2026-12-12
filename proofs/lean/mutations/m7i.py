# DESC: a callee with an upvar local.
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/ProgCheck.lean"
s = p.read_text()
old = ' && (!cb.foreign l || isEnvL cb l)) &&\n'
assert s.count(old) == 1
p.write_text(s.replace(old, ') &&\n'))
