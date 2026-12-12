# DESC: a read of a field of a local that is not an environment local, as a read through a view.
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/EnvRead.lean"
s = p.read_text()
old = "    if isEnvL bd e then\n"
assert s.count(old) == 1
p.write_text(s.replace(old, "    if isEnvL bd e || true then\n"))
