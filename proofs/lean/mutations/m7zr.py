# DESC: a function argument whose kept receiver can point to a Vec local with no value.
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/ProgCheck.lean"
s = p.read_text()
old = '      ((targets tys bd).getD x []).all i.has &&\n      (List.range i.size).all (fun y => !(keptL bd y && (vrefOf tys bd y).isSome) ||\n        ((targets tys bd).getD y []).all i.has) &&\n      noVecSrcs tys ((fnSrcs tys bd).getD x [])\n  | _ => false\n'
assert s.count(old) == 1
p.write_text(s.replace(old, '      ((targets tys bd).getD x []).all i.has &&\n      noVecSrcs tys ((fnSrcs tys bd).getD x [])\n  | _ => false\n'))
