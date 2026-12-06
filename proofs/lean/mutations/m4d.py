# DESC: the check of a call terminator forgets the call typing.
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/IR/Typed.lean"
s = p.read_text()
old = '      if !callOk tys prog bd callee args dest then some s!"bb{i}: typing of a call" else none\n'
assert old in s
p.write_text(s.replace(old, "      none\n"))
