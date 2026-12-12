# DESC: a function argument whose closure value can own a Vec.
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/ProgCheck.lean"
s = p.read_text()
old = '        ((targets tys bd).getD y []).all i.has) &&\n      noVecSrcs tys ((fnSrcs tys bd).getD x [])\n  | _ => false\n'
assert s.count(old) == 1
p.write_text(s.replace(old, '        ((targets tys bd).getD y []).all i.has)\n  | _ => false\n'))
