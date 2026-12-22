# DESC: a call of `sim.run` may take a `Bool` seed (`SimCall` and `simB` with the kind `bool` for the seed): `intOf` of the seed is UB.
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/Stack.lean"
s = p.read_text()
old = '    opKindM tys bd i sv = some .int ∧ opKindM tys bd (i.run sv.initOps) wv = some .int ∧\n'
assert s.count(old) == 1
p.write_text(s.replace(old, '    opKindM tys bd i sv = some .bool ∧ opKindM tys bd (i.run sv.initOps) wv = some .int ∧\n'))
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/ProgCheck.lean"
s = p.read_text()
old = '      decide (opKindM tys bd i sv = some .int) && '
assert s.count(old) == 1
p.write_text(s.replace(old, '      decide (opKindM tys bd i sv = some .bool) && '))
