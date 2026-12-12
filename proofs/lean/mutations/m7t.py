# DESC: a call of an item whose body has environment fields (no capture cell for them).
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/ProgCheck.lean"
s = p.read_text()
old = "            retB tys cb bd dest.local && envSizeB tys cb == 0\n"
assert s.count(old) == 1
p.write_text(s.replace(old, "            retB tys cb bd dest.local && (envSizeB tys cb == 0 || true)\n"))
