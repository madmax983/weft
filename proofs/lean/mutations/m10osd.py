# DESC: the counter of a range loop goes to an upvar local, whose cell belongs to a frame below (stage O6).
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/Block.lean"
s = p.read_text()
old = '      pd.isEmpty && kindOf tys bd d == some .int && !upvarL bd d && !isEnvL bd d && n != m\n'
assert s.count(old) == 1
p.write_text(s.replace(old, '      pd.isEmpty && kindOf tys bd d == some .int && !upvarL bd x && !isEnvL bd d && n != m\n'))
