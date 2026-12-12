# DESC: a function argument whose sources are not sources of the parameter.
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/ProgCheck.lean"
s = p.read_text()
old = '      ((fnSrcs tys bd).getD x []).all (fun y => ((fnSrcs tys cb).getD l []).contains y) &&\n      ((fnSrcs tys bd).getD x []).all (fun y => match y with\n'
assert s.count(old) == 1
p.write_text(s.replace(old, '      ((fnSrcs tys bd).getD x []).all (fun y => match y with\n'))
