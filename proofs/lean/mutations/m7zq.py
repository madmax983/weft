# DESC: a function argument whose capture cell can point to a Vec local with no value.
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/ProgCheck.lean"
s = p.read_text()
old = '      ((targets tys bd).getD x []).all i.has &&\n      (List.range i.size).all'
assert s.count(old) == 1
p.write_text(s.replace(old, '      (List.range i.size).all'))
