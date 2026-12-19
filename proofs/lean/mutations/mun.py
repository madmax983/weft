# DESC: the check of a `with_timeout` call does not check `TmOk` (`timeoutB` without `tmOkB`): the `fail` of a timeout could go to a handler of the program, or unwind a body that can not abort (U5d).
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/ProgCheck.lean"
s = p.read_text()
old = "      ((fnSrcs tys bd).getD x []).all (tmoSrcB env tys bs bd dest.local) && tmOkB env tys bs\n"
assert s.count(old) == 1
p.write_text(s.replace(old, "      ((fnSrcs tys bd).getD x []).all (tmoSrcB env tys bs bd dest.local)\n"))
