# DESC: `EqD` takes a reference (`.ref _` is a scalar case): `derefVal` of a reference reads the heap, so it can be UB (`run_derefVal_eqD`).
# EXPECT: error: build failed
import sys, pathlib
root = pathlib.Path(sys.argv[1])
p = root / "Weft/Safety/Rv.lean"
s = p.read_text()
old = "  | _, .int _ | _, .bool _ | _, .unit | _, .str _ | _, .dur _ | _, .cap _ _ | _, .iter _ => True\n"
assert s.count(old) == 1
s = s.replace(old, "  | _, .int _ | _, .bool _ | _, .unit | _, .str _ | _, .dur _ | _, .cap _ _ | _, .iter _ | _, .ref _ => True\n")
p.write_text(s)
