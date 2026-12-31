# DESC: a reference argument does not ask that the reference local is not a target of an earlier reference argument.
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/Entry.lean"
s = p.read_text()
old = "        i.has r = true ∧ r ∉ prot ∧ erefL bd r = false ∧ refKindOf tys bd r = some k ∧\n"
assert s.count(old) == 1
p.write_text(s.replace(old, "        i.has r = true ∧ True ∧ erefL bd r = false ∧ refKindOf tys bd r = some k ∧\n"))
