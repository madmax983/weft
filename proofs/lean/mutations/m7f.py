# DESC: a call of the value of a function local whose sources include a closure.
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/ProgCheck.lean"
s = p.read_text()
old = "  | .clo _ => false\n"
assert s.count(old) == 1
p.write_text(s.replace(old, "  | .clo _ => true\n"))
