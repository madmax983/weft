# DESC: a `Goto` enters its block at the second statement, not the first.
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Sem/Machine.lean"
s = p.read_text()
old = "  let f := { f with block := b, stmt := 0 }\n"
assert old in s
p.write_text(s.replace(old, "  let f := { f with block := b, stmt := 1 }\n", 1))
