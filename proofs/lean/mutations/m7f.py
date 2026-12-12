# DESC: a call of a closure value checks the body that made the closure, not its own body.
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/ProgCheck.lean"
s = p.read_text()
old = '  | .clo c => (env.prog.closures[c]?).map (·.body)\n'
assert s.count(old) == 1
p.write_text(s.replace(old, '  | .clo c => (env.prog.closures[c]?).map (·.maker)\n'))
