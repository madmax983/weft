# DESC: `appendB` accepts a moved `Vec` with any element shape (`vecOf tys bd x == some e` -> `(vecOf tys bd x).isSome`): then elements of the wrong shape go into the buffer of the receiver, so `appendB_sound` fails (stage AP).
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/ProgCheck.lean"
s = p.read_text()
old = '         | some (.vec e) => decide e.flat && vecOf tys bd x == some e\n'
assert s.count(old) == 1
p.write_text(s.replace(old, '         | some (.vec e) => decide e.flat && (vecOf tys bd x).isSome\n'))
