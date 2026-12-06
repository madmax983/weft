# DESC: the value typing of `Assign(p, Use o)` accepts each operand type.
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/IR/Typed.lean"
s = p.read_text()
old = "  | .Use o => fitsTy tys dest (operandTy tys bd o)\n"
assert old in s
p.write_text(s.replace(old, "  | .Use _ => true\n"))
