# DESC: `vecLitOk` accepts a literal with no element (`!ops.isEmpty` -> a true test): but such a literal has no tag (`litTag [] = none`), so the new `Vec` has no shape (stage VL).
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/VecLit.lean"
s = p.read_text()
old = "    | some e => !ops.isEmpty && e.litH && e.ownOk && decide (e.depth ≤ flatDepth) &&\n"
assert s.count(old) == 1
p.write_text(s.replace(old, "    | some e => (ops.size == ops.size) && e.litH && e.ownOk && decide (e.depth ≤ flatDepth) &&\n"))
