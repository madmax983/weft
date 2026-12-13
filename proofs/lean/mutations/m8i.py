# DESC: the init analysis keeps the value of a local after `Consume`.
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/IR/Init.lean"
s = p.read_text()
old = '  | .Consume p => p.readOps ++ (if p.proj.isEmpty then [.kill p.local] else [])\n'
assert s.count(old) == 1
p.write_text(s.replace(old, '  | .Consume p => p.readOps\n'))
