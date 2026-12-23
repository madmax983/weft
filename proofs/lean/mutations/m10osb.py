# DESC: the counter of a range loop goes to a local of another shape (stage O6).
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/Block.lean"
s = p.read_text()
old = '      pd.isEmpty && kindOf tys bd d == some .int && !upvarL bd d && !isEnvL bd d && n != m\n'
assert s.count(old) == 1
p.write_text(s.replace(old, '      pd.isEmpty && kindOf tys bd d == kindOf tys bd d && !upvarL bd d && !isEnvL bd d && n != m\n'))
