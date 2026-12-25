# DESC: an iterator local over elements also has the value shape of a range iterator (stage E2).
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/VTy.lean"
s = p.read_text()
old = '    | some k => if k.flat ∧ iterElems bd l = false then some k else none\n'
assert s.count(old) == 1
p.write_text(s.replace(old, '    | some k => if k.flat ∧ iterElems bd l = iterElems bd l then some k else none\n'))
