# DESC: a call of a closure value with an argument that moves a captured local (a view cell with no value).
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/ProgCheck.lean"
s = p.read_text()
old = "      (args.toList.flatMap Operand.moved).all (fun y => !keptL bd y) &&\n"
assert s.count(old) == 1
p.write_text(s.replace(old, "      (args.toList.flatMap Operand.moved).all (fun y => true || !keptL bd y) &&\n"))
