# DESC: the check of a `with_timeout` call does not check the closures that the body local can hold (`timeoutB` without `tmoSrcB`): the call could run a body out of the fragment, or one whose result does not fit the destination (U5d).
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/ProgCheck.lean"
s = p.read_text()
old = "      ((fnSrcs tys bd).getD x []).all (tmoSrcB env tys bs bd dest.local) && tmOkB env tys bs\n"
assert s.count(old) == 1
p.write_text(s.replace(old, "      tmOkB env tys bs\n"))
