# DESC: `anyB` accepts a destination of any kind (`== some e` -> `.isSome`): but the first element of the `Vec` has shape `e`, so the destination local can get a value of the wrong shape (stage PA).
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/ProgCheck.lean"
s = p.read_text()
old = '         | some (.vec e) => kindOf tys bd dest.local == some e\n         | _ => false) &&\n        ((targets tys bd).getD r []).all i.has && !keptL bd r && !upvarL bd r && erefFree tys bd i\n    | _ => false\n\ntheorem anyB_sound'
assert s.count(old) == 1
p.write_text(s.replace(old, '         | some (.vec e) => (kindOf tys bd dest.local).isSome\n         | _ => false) &&\n        ((targets tys bd).getD r []).all i.has && !keptL bd r && !upvarL bd r && erefFree tys bd i\n    | _ => false\n\ntheorem anyB_sound'))
