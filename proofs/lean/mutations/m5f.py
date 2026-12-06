# DESC: `<` on two integers gives an integer, not a bool.
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Sem/Machine.lean"
s = p.read_text()
old = "    | .Lt => return .bool (x < y)\n    | .Le => return .bool (x ≤ y)\n    | .Gt => return .bool (x > y)\n    | .Ge => return .bool (x ≥ y)\n    | _ => ub \"a bad operator\"\n"
assert old in s
p.write_text(s.replace(old, old.replace("return .bool (x < y)", "return .int (if x < y then 1 else 0)"), 1))
