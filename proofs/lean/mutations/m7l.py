# DESC: a Live of the environment local of a closure body.
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/Stmt.lean"
s = p.read_text()
old = '  | .Live l => decide (l < i.size) && freeOf (targets tys bd) i l && !isEnvL bd l &&\n'
assert s.count(old) == 1
p.write_text(s.replace(old, '  | .Live l => decide (l < i.size) && freeOf (targets tys bd) i l &&\n'))
