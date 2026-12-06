# DESC: the result of the last frame is UB, not the end of the task.
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Sem/Machine.lean"
s = p.read_text()
old = '      | [] => endTask env v\n'
assert s.count(old) == 1
p.write_text(s.replace(old, '      | [] => ub "a value with no frame"\n'))
