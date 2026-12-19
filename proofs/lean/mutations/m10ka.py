# DESC: `stmtCloB` does not check that a `Cap` capture is exactly a capability field: a `Kept` copy of a capability upvar then passes `cloOpsOk` and sets a `kept` mark on a lent cell of a frame below.
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/ProgCheck.lean"
s = p.read_text()
old = "            capCap cap.mode == fieldCap (envField tys c j)\n"
assert s.count(old) == 1
p.write_text(s.replace(old, "            true\n"))
