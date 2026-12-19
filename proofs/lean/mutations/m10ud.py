# DESC: `upSiteB` accepts two upvar locals with the same source local: the child frame then has two locals with the same cell (`FrameInv.distinct`).
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/ProgCheck.lean"
s = p.read_text()
old = "        (List.range cb.locals.size).all fun l₂ => l₂ == l || upOf cb l₂ != some x\n"
assert s.count(old) == 1
p.write_text(s.replace(old, "        (List.range cb.locals.size).all fun l₂ => true\n"))
