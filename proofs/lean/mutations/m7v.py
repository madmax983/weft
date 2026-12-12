# DESC: a read of environment field j with the kind of field 0.
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/EnvRead.lean"
s = p.read_text()
old = "      | [.Field j] => envKindB tys bd j\n"
assert s.count(old) == 1
p.write_text(s.replace(old, "      | [.Field _] => envKindB tys bd 0\n"))
