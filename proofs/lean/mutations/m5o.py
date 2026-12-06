# DESC: a string interpolation gives an integer.
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Sem/Machine.lean"
s = p.read_text()
old = '    return .str acc\n'
assert s.count(old) == 1
p.write_text(s.replace(old, '    return .int acc.length\n'))
