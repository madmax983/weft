# DESC: a call of a closure value that runs a body of another closure (the capture cells do not fit its environment).
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/ProgCheck.lean"
s = p.read_text()
old = "         | .clo c => (match cb.kind with\n           | .Closure c' => c' == c\n"
assert s.count(old) == 1
p.write_text(s.replace(old, "         | .clo c => (match cb.kind with\n           | .Closure _ => true\n"))
