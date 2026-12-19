# DESC: `rvKindM` accepts a string interpolation of an operand whose shape names an unknown type: `showVal` has UB for it (`showVal_safe` needs `adtsIn`).
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/RvMove.lean"
s = p.read_text()
old = "    | some ks => if ks.all (fun k => k.adtsIn tys && decide k.flat) then some .str else none\n"
assert s.count(old) == 1
p.write_text(s.replace(old, "    | some ks => if ks.all (fun k => decide k.flat) then some .str else none\n"))
