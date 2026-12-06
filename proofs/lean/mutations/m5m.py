# DESC: a tuple literal gives its parts in reverse order.
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Sem/Machine.lean"
s = p.read_text()
old = '    | .Tuple => return .tuple vs\n'
assert s.count(old) == 1
p.write_text(s.replace(old, '    | .Tuple => return .tuple vs.reverse\n'))
