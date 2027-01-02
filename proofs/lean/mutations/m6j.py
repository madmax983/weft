# DESC: `Vec.push` does not ask that each target of the receiver has a value.
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/ProgCheck.lean"
s = p.read_text()
old = '        ((targets tys bd).getD r []).all i.has && !keptL bd r && !upvarL bd r &&\n        erefFree tys bd i &&\n        (match vrefOf tys bd r with\n         | some (.vec e) => decide e.flat && opKindM tys bd (i.run [.kill r]) o == some e\n'
assert s.count(old) == 1
p.write_text(s.replace(old, '        ((targets tys bd).getD r []).all (fun _ => i.has r) && !keptL bd r && !upvarL bd r &&\n        erefFree tys bd i &&\n        (match vrefOf tys bd r with\n         | some (.vec e) => decide e.flat && opKindM tys bd (i.run [.kill r]) o == some e\n'))
