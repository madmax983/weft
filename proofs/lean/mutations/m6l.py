# DESC: a call whose result is a `Vec` does not ask that the destination local is a `Vec`.
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/ProgCheck.lean"
s = p.read_text()
old = '    | some e => vecOf tys bd l == some e\n'
assert s.count(old) == 1
p.write_text(s.replace(old, '    | some _ => true\n'))
