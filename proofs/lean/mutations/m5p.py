# DESC: a move of a local does not end its value in the init state.
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/IR/Init.lean"
s = p.read_text()
old = '  | .Move p => p.readOps ++ [.kill p.local]\n'
assert s.count(old) == 1
p.write_text(s.replace(old, '  | .Move p => p.readOps\n'))
