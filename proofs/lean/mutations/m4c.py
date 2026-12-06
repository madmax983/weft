# DESC: the check of the operands (V9) finds no broken operand.
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/IR/Typed.lean"
s = p.read_text()
old = '  os.findSome? fun o => if operandOk tys bd o then none else some s!"bb{i}: V9 operand {repr o}"\n'
assert old in s
p.write_text(s.replace(old, "  none\n"))
