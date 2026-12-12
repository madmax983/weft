# DESC: the capability local of a handled body can have the type of another effect.
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/ProgCheck.lean"
s = p.read_text()
old = '    | some (.cap e) => decide (e = hd.effect)\n'
assert s.count(old) == 1
p.write_text(s.replace(old, '    | some (.cap _) => true\n'))
