# DESC: a value that comes back to a caller frame leaves its `pending` set.
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Sem/Machine.lean"
s = p.read_text()
old = "            setTop { f with pending := none }\n"
assert s.count(old) == 1
p.write_text(s.replace(old, "            setTop f\n"))
