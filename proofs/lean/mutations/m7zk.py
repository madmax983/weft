# DESC: closure operands that move one local twice.
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/FnStmt.lean"
s = p.read_text()
old = '  ops.size == envSize tys c && decide (ops.toList.flatMap Operand.moved).Nodup &&\n'
assert s.count(old) == 1
p.write_text(s.replace(old, '  ops.size == envSize tys c &&\n'))
