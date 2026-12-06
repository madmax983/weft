# DESC: a negated atom does not read the lower relations.
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Spec/Datalog.lean"
s = p.read_text()
old = "    | some t => !(L.rel a.rel).contains t\n"
assert old in s
p.write_text(s.replace(old, "    | some _ => true\n"))
