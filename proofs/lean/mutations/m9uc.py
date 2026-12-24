# DESC: the continuation local of a clause can be an upvar local: `mkFrame` would write the continuation to a cell of the frame of the `handle` (step H2).
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/ProgCheck.lean"
s = p.read_text()
old = '  !upvarL cb kl && kontOf tys cb kl &&\n'
assert s.count(old) == 1
p.write_text(s.replace(old, '  !upvarL cb cb.ret && kontOf tys cb kl &&\n'))
