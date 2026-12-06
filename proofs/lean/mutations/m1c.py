# DESC: the V17 check forgets that a dropped place needs a Deref.
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/IR/Wf.lean"
s = p.read_text()
old = "      | .Drop pl => pl.hasDeref &&\n"
assert old in s
p.write_text(s.replace(old, "      | .Drop pl => true &&\n"))
