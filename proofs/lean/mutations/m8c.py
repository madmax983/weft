# DESC: a linear local can have a Vec field, so its value is not data.
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/Linear.lean"
s = p.read_text()
old = '  | some (.lin a ks) => if noVecs ks then some (.lin a ks) else none\n'
assert s.count(old) == 1
p.write_text(s.replace(old, '  | some (.lin a ks) => some (.lin a ks)\n'))
