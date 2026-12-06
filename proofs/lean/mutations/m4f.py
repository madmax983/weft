# DESC: T-NEXT asks for no edge to the next statement.
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Facts/FactsOf.lean"
s = p.read_text()
old = "  let succ := fr.allAt b blk nextAt\n"
assert old in s
p.write_text(s.replace(old, "  let succ : List Nat := []\n"))
