# DESC: `vecLitOk` accepts elements of each flat shape (`e.scalar` -> a true test): but the machine gives a tag only to a literal of scalar elements (`litTag`), so a literal of structs gets no tag (stage VL).
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/VecLit.lean"
s = p.read_text()
old = "    | some e => !ops.isEmpty && e.scalar &&\n"
assert s.count(old) == 1
p.write_text(s.replace(old, "    | some e => !ops.isEmpty && (e.scalar || true) &&\n"))
