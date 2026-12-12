# DESC: a receiver from a field of the environment that does not hold a reference to a Vec.
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/EnvRead.lean"
s = p.read_text()
old = "        (envVRefB tys bd j).isSome && (vrefOf tys bd r).isSome\n"
assert s.count(old) == 1
p.write_text(s.replace(old, "        (envFieldB tys bd j).isSome && (vrefOf tys bd r).isSome\n"))
