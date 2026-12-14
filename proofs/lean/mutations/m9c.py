# DESC: the result of a handled body can go into an environment local.
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/Block.lean"
s = p.read_text()
old = '    | .Call _ _ d _ _ _ | .Handle _ d _ _ | .Resume _ _ d _ _ | .Perform _ _ _ d _ _\n    | .Scope _ d _ _ => !isEnvL bd d.local\n'
assert s.count(old) == 1
p.write_text(s.replace(old, '    | .Call _ _ d _ _ _ | .Resume _ _ d _ _ | .Perform _ _ _ d _ _\n    | .Scope _ d _ _ => !isEnvL bd d.local\n    | .Handle _ _ _ _ => true\n'))
