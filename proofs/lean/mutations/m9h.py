# DESC: a `perform` of an operation of a standard effect that no handler takes is not a fault.
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/ProgCheck.lean"
s = p.read_text()
old = '        | none => false) && !isStd env e &&\n'
assert s.count(old) == 1
p.write_text(s.replace(old, '        | none => false) &&\n'))
