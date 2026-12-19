# DESC: Vec.push moves a kept receiver (a closure value keeps its cell).
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/ProgCheck.lean"
s = p.read_text()
old = "        ((targets tys bd).getD r []).all i.has && !keptL bd r && !upvarL bd r &&\n"
assert s.count(old) == 1
p.write_text(s.replace(old, "        ((targets tys bd).getD r []).all i.has && !upvarL bd r &&\n"))
