# DESC: a shape with a linear struct counts as free of linear ids (`VTy.linFree` true for `.lin`): an owning local with a linear struct part is dropped by the unwinder (`noLinT_of_valOk`).
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/Inv.lean"
s = p.read_text()
old = '  | .lin _ _ | .tsk _ => false\n'
assert s.count(old) == 1
p.write_text(s.replace(old, '  | .tsk _ => false\n'))
