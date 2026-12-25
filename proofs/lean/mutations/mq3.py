# DESC: `binKind` takes `<` on data values (`op = .Ne` -> `op = .Lt`): `<` of two tuples is UB in the machine (`binary_kind`).
# EXPECT: error: build failed
import sys, pathlib
root = pathlib.Path(sys.argv[1])
p = root / "Weft/Safety/Rv.lean"
s = p.read_text()
old = "    else if (op = .Eq ∨ op = .Ne) ∧ kx.flat then some .bool else none)\n"
assert s.count(old) == 1
s = s.replace(old, "    else if (op = .Eq ∨ op = .Lt) ∧ kx.flat then some .bool else none)\n")
p.write_text(s)
