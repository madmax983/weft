# DESC: the parameter of a scope body need not be a scope capability local.
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/ProgCheck.lean"
s = p.read_text()
old = '    | some LocalKind.ScopeCap => true\n    | _ => false) &&\n'
assert s.count(old) == 1
p.write_text(s.replace(old, '    | some LocalKind.ScopeCap => true\n    | _ => true) &&\n'))
