# DESC: the program check lets a linear local with fields that are not flat into an abortable body (`linAbB`): the unwinder could then abort a value that is not of `LinV` (`frameInv_U`).
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/ProgCheck.lean"
s = p.read_text()
old = "  | some (.lin a ks) => !tskOf tys bd l && decide (VTy.strct a ks).flat && onAbGoodB env a ks\n"
assert s.count(old) == 1
p.write_text(s.replace(old, "  | some (.lin a ks) => !tskOf tys bd l && onAbGoodB env a ks\n"))
