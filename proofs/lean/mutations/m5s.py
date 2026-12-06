# DESC: a preempted task is not put back in its run queue; the scheduler then sees a deadlock.
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Sem/Machine.lean"
s = p.read_text()
old = '      setTask t fun x => { x with st := .ready }\n      enqueue t\n'
assert s.count(old) == 1
p.write_text(s.replace(old, '      setTask t fun x => { x with st := .ready }\n'))
