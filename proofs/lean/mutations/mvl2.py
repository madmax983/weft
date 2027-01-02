# DESC: `vecLitOk` accepts elements of each shape (`e.litH` -> a true test): but the machine gives a tag only to a literal whose first element shows its shape (`litTag`, `valTag`), so a literal of enums gets no tag (stages VL, NB).
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/VecLit.lean"
s = p.read_text()
old = "    | some e => !ops.isEmpty && e.litH && e.ownOk && decide (e.depth ≤ flatDepth) &&\n"
assert s.count(old) == 1
p.write_text(s.replace(old, "    | some e => !ops.isEmpty && (e.litH || true) && e.ownOk && decide (e.depth ≤ flatDepth) &&\n"))
