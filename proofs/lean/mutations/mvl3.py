# DESC: `vecLitOk` asks only that each operand has a shape (`opsKindM ... == some (map e)` -> `isSome`): but an element of another shape than the tag breaks the shape of the buffer (`ElemOk`, stage VL).
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/VecLit.lean"
s = p.read_text()
old = "        ((e.scalar && opsKindM tys bd i ops.toList == some (ops.toList.map fun _ => e)) ||\n"
assert s.count(old) == 1
p.write_text(s.replace(old, "        ((e.scalar && (opsKindM tys bd i ops.toList).isSome) ||\n"))
