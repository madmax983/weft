# DESC: the check of a clause body that returns takes any terminator of the entry block (`isRetB`): a clause that does not return is not at a `Return`.
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/ProgCheck.lean"
s = p.read_text()
old = '    | .Return => true\n    | _ => false\n'
assert s.count(old) == 1
p.write_text(s.replace(old, '    | .Return => true\n    | _ => true\n'))
