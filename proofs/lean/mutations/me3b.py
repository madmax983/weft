# DESC: The check `clearB` does not ask that the receiver is a reference to a `Vec` (`_ => false` -> `_ => true`): a clear of another value would be taken (`clearB_sound`).
# EXPECT: error: build failed
import sys, pathlib
root = pathlib.Path(sys.argv[1])
p = root / "Weft/Safety/ProgCheck.lean"
s = p.read_text()
old = "        (match vrefOf tys bd r with\n         | some (.vec e) => decide e.flat\n         | _ => false) &&\n        ((targets tys bd).getD r []).all i.has && !keptL bd r && !upvarL bd r && erefFree tys bd i\n    | _ => false\n\ntheorem clearB_sound"
assert s.count(old) == 1
s = s.replace(old, "        (match vrefOf tys bd r with\n         | some (.vec e) => decide e.flat\n         | _ => true) &&\n        ((targets tys bd).getD r []).all i.has && !keptL bd r && !upvarL bd r && erefFree tys bd i\n    | _ => false\n\ntheorem clearB_sound")
p.write_text(s)
