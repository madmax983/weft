# DESC: matching a bound variable forgets to compare its value.
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Spec/Datalog.lean"
s = p.read_text()
old = "    | some w => if w = v then some σ else none\n"
assert old in s
p.write_text(s.replace(old, "    | some _ => some σ\n"))
