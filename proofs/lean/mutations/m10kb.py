# DESC: `stmtCloB` accepts a `Cap` capture of any operand: the machine has UB for a `Cap` capture of a move.
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/ProgCheck.lean"
s = p.read_text()
old = "        | .Cap, .Copy q => q.proj.isEmpty\n"
assert s.count(old) == 1
p.write_text(s.replace(old, "        | .Cap, _ => true\n"))
