# DESC: a store of a linear struct does not ask that no iterator can point to the local (stage E2).
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/Linear.lean"
s = p.read_text()
old = "k == k' && itrFree tys bd i l\n"
assert s.count(old) == 1
p.write_text(s.replace(old, "k == k' && itrFree tys bd #[] l\n"))
