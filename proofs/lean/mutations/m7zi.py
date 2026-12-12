# DESC: a call of a function local does not ask a value in each of its targets.
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/ProgCheck.lean"
s = p.read_text()
old = '      ((targets tys bd).getD x []).all (i.run (args.toList.flatMap Operand.initOps)).has\n'
assert s.count(old) == 1
p.write_text(s.replace(old, '      true\n'))
