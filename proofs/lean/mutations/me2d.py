# DESC: a loop over elements that are not scalars: the machine stores a reference to the element, not a copy (stage E2).
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/Block.lean"
s = p.read_text()
old = '    | some e => (scalarK e && kindOf tys bd d == some e) ||\n'
assert s.count(old) == 1
p.write_text(s.replace(old, '    | some e => (scalarK .int && kindOf tys bd d == some e) ||\n'))
