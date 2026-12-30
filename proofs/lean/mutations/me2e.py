# DESC: the item of a loop over elements goes to a local of another shape (stage E2).
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/Block.lean"
s = p.read_text()
old = '    | some e => (scalarK e && kindOf tys bd d == some e) ||\n'
assert s.count(old) == 1
p.write_text(s.replace(old, '    | some e => (scalarK e && kindOf tys bd d == kindOf tys bd d) ||\n'))
