# DESC: the result local of a handled body can be an upvar local: the body would write a lent cell of the frame of the `handle` (step H1).
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/ProgCheck.lean"
s = p.read_text()
old = '  decide (cb.ret < cb.locals.size) && !upvarL cb cb.ret && decide (capL < cb.locals.size) &&\n'
assert s.count(old) == 1
p.write_text(s.replace(old, '  decide (cb.ret < cb.locals.size) && !upvarL cb capL && decide (capL < cb.locals.size) &&\n'))
