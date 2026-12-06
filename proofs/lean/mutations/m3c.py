# DESC: the fixpoint stops after one round with no check that the round adds nothing.
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Spec/Datalog.lean"
s = p.read_text()
old = "    if S.hasAll ts then some S else fix L rs n (S.addAll ts)\n"
assert old in s
p.write_text(s.replace(old, "    if S.hasAll ts then some S else some (S.addAll ts)\n"))
