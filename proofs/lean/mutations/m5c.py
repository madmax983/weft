# DESC: a move of an operand does not end the value of the local.
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/IR/Init.lean"
s = p.read_text()
old = "  | .Move p => p.readOps ++ [.kill p.local]\n"
assert old in s
p.write_text(s.replace(old, "  | .Move p => p.readOps\n"))
