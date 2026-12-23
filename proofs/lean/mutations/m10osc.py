# DESC: a range loop whose body is also the block after the loop: the block can start with no counter (stage O6).
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/Block.lean"
s = p.read_text()
old = '      pd.isEmpty && kindOf tys bd d == some .int && !upvarL bd d && !isEnvL bd d && n != m\n'
assert s.count(old) == 1
p.write_text(s.replace(old, '      pd.isEmpty && kindOf tys bd d == some .int && !upvarL bd d && !isEnvL bd d && n == n\n'))
