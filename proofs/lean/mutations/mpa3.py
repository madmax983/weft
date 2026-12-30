# DESC: `anyB` does not ask that the targets of the receiver have values (`all i.has` -> a true test): but the step reads the `Vec` through the receiver (stage PA).
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/ProgCheck.lean"
s = p.read_text()
old = '         | some (.vec e) => kindOf tys bd dest.local == some e\n         | _ => false) &&\n        ((targets tys bd).getD r []).all i.has &&'
assert s.count(old) == 1
p.write_text(s.replace(old, '         | some (.vec e) => kindOf tys bd dest.local == some e\n         | _ => false) &&\n        ((targets tys bd).getD r []).all (fun _ => true) &&'))
