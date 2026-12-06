# DESC: T-READ asks for no read of the place of an operand.
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Facts/FactsOf.lean"
s = p.read_text()
old = "        if hasDeref q || !reads then []\n"
assert old in s
p.write_text(s.replace(old, "        if true then []\n"))
