# DESC: a call of the value of a function local whose item gives a result of another kind.
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/ProgCheck.lean"
s = p.read_text()
old = "            argsTypedB tys bd cb [] i args.toList cb.params.toList && retB tys cb bd dest.local\n"
assert s.count(old) == 1
p.write_text(s.replace(old, "            argsTypedB tys bd cb [] i args.toList cb.params.toList\n"))
