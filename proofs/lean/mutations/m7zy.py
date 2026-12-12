# DESC: the entry call gives a Vec field to a parameter of another element type.
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/ProgCheck.lean"
s = p.read_text()
old = '          | some (.vec e) => vecOf tys cb l0 == some e &&\n'
assert s.count(old) == 1
p.write_text(s.replace(old, '          | some (.vec e) =>\n'))
