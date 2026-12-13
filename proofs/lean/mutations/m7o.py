# DESC: the init annotation of a block can drop a captured local of a closure value.
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/Block.lean"
s = p.read_text()
old = '    | some (some i0) => keptClosed tys bd i0\n'
assert s.count(old) == 1
p.write_text(s.replace(old, '    | some (some _) => true\n'))
