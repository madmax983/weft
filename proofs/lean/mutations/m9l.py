# DESC: an argument of a `perform` need not have the shape of the parameter of the clause body.
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/ProgCheck.lean"
s = p.read_text()
old = '        decide ((parsOf cbb).map (kindOf tys cbb) = ks.map some) &&\n'
assert s.count(old) == 1
p.write_text(s.replace(old, ''))
