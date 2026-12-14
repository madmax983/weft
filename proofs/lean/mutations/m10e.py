# DESC: A preempted task does not go back to its run queue: it is ready, but no queue holds it, so it never runs again and the scheduler can reach a deadlock (UB). `sched_preempt` fails (`QInv.cover`).
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Sem/Machine.lean"
s = p.read_text()
old = '''      setTask t fun x => { x with st := .ready }
      enqueue t
    return true
'''
assert s.count(old) == 1
p.write_text(s.replace(old, '''      setTask t fun x => { x with st := .ready }
    return true
'''))
