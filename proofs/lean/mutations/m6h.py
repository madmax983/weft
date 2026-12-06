# DESC: a move of a value argument does not ask that the local is not a target of an earlier reference argument.
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/Entry.lean"
s = p.read_text()
old = "        (∀ y ∈ o.moved, y ∉ prot) ∧ ArgsTyped tys bd cb prot (i.run o.initOps) os ls) ∨\n"
assert s.count(old) == 1
p.write_text(s.replace(old, "        True ∧ ArgsTyped tys bd cb prot (i.run o.initOps) os ls) ∨\n"))
