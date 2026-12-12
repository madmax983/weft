# DESC: a function argument that moves a local that an earlier argument protects.
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/ProgCheck.lean"
s = p.read_text()
old = '      !(prot ++ fnProt tys bd i x).contains x && fnOf tys bd x && fnOf tys cb l &&\n'
assert s.count(old) == 1
p.write_text(s.replace(old, '      fnOf tys bd x && fnOf tys cb l &&\n'))
