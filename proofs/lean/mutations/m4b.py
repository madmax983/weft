# DESC: the check of a statement forgets the value typing of an assignment.
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/IR/Typed.lean"
s = p.read_text()
old = '      else if !assignOk tys bd p rv then some s!"bb{i}: typing of {repr st.kind}"\n'
assert old in s
p.write_text(s.replace(old, ""))
