# DESC: a reference argument does not ask that the parameter has the target shape of the reference.
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/ProgCheck.lean"
s = p.read_text()
old = "        refKindOf tys bd r == refKindOf tys cb l then some r else none\n"
assert s.count(old) == 2
p.write_text(s.replace(old, "        (refKindOf tys cb l).isSome then some r else none\n"))
