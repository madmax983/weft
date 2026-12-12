# DESC: a function argument of a closure with capture cells.
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/ProgCheck.lean"
s = p.read_text()
old = '        | .clo c => envSize tys c == 0\n        | .item _ => true)\n  | _ => false\n'
assert s.count(old) == 1
p.write_text(s.replace(old, '        | .clo c => true\n        | .item _ => true)\n  | _ => false\n'))
