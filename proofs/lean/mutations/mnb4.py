# DESC: a Vec local can have elements of any shape with a Vec part (vecOf without elemH, stage NB): then an element can hold a linear value or a Vec of heavy elements, and vecOf_spec fails.
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/VTy.lean"
s = p.read_text()
old = 'if k.flat ∨ k.elemH then some k else none'
assert s.count(old) == 1
p.write_text(s.replace(old, 'if k.flat ∨ k.noVec = false then some k else none'))
