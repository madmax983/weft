# DESC: `Vec.push` does not ask that each target of the receiver has a value.
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/ProgCheck.lean"
s = p.read_text()
old = ('      pr.isEmpty && i.has r && freeOf (targets tys bd) i r &&\n'
       '        ((targets tys bd).getD r []).all i.has && !keptL bd r && !upvarL bd r &&\n'
       '        (match vrefOf tys bd r with\n'
       '         | some e => opKindM tys bd (i.run [.kill r]) o == some e\n')
assert s.count(old) == 1
p.write_text(s.replace(old, '      pr.isEmpty && i.has r && freeOf (targets tys bd) i r &&\n'
       '        !keptL bd r && !upvarL bd r &&\n'
       '        (match vrefOf tys bd r with\n'
       '         | some e => opKindM tys bd (i.run [.kill r]) o == some e\n'))
