# DESC: `anyB` does not ask that no other local refers to the receiver (`freeOf` -> a true test): but the move of the receiver then leaves a reference to a moved cell (stage PA).
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/ProgCheck.lean"
s = p.read_text()
old = '      pr.isEmpty && i.has r && freeOf (targets tys bd) i r &&\n        (match vrefOf tys bd r with\n         | some (.vec e) => kindOf tys bd dest.local == some e'
assert s.count(old) == 1
p.write_text(s.replace(old, '      pr.isEmpty && i.has r && (i.has r || true) &&\n        (match vrefOf tys bd r with\n         | some (.vec e) => kindOf tys bd dest.local == some e'))
