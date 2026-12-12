# DESC: a copy of a function local whose targets are not targets of the destination.
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/FnStmt.lean"
s = p.read_text()
old = '      (srcsOf tys bd x).all (fun y => (srcsOf tys bd l).contains y) &&\n      ((targets tys bd).getD x []).all (fun y => ((targets tys bd).getD l []).contains y) &&\n      noVecSrcs tys (srcsOf tys bd x)\n  | .Use (.Move'
assert s.count(old) == 1
p.write_text(s.replace(old, '      (srcsOf tys bd x).all (fun y => (srcsOf tys bd l).contains y) &&\n      noVecSrcs tys (srcsOf tys bd x)\n  | .Use (.Move'))
