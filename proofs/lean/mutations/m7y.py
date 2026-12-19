# DESC: a move of a kept reference local as an argument (its cell is a view cell of a closure).
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/ProgCheck.lean"
s = p.read_text()
old = "    if keptL bd r || upvarL bd r then none else\n"
assert s.count(old) == 1
p.write_text(s.replace(old, "    if (keptL bd r && false) || upvarL bd r then none else\n"))
