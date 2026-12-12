# DESC: the result local of a callee is its environment local.
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/ProgCheck.lean"
s = p.read_text()
old = '  decide (cb.ret < cb.locals.size) && !isEnvL cb cb.ret && noRegionB env b &&\n'
assert s.count(old) == 1
p.write_text(s.replace(old, '  decide (cb.ret < cb.locals.size) && noRegionB env b &&\n'))
