# DESC: the scheduler loop of the machine is a `repeat` loop again.
# EXPECT: error: a repeat or while loop in the semantics
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Sem/Machine.lean"
s = p.read_text()
old = '  for _ in [0:schedRounds fuel] do\n'
assert s.count(old) == 1
p.write_text(s.replace(old, '  repeat\n'))
