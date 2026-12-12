# DESC: the result of a clause body can go into a `handle` destination that it does not fit.
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/ProgCheck.lean"
s = p.read_text()
old = '          resumesB env tys hd cb && clauseRetsB env tys hd bd dest.local\n'
assert s.count(old) == 1
p.write_text(s.replace(old, '          resumesB env tys hd cb\n'))
