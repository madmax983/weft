# DESC: a read through a reference field of the environment with the target shape, not the shape of the part.
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/EnvRead.lean"
s = p.read_text()
old = "        | some k, some js => pathKind k js\n"
assert s.count(old) == 1
p.write_text(s.replace(old, "        | some k, some js => some k\n"))
