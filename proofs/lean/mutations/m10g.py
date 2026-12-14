# DESC: `wake` makes a blocked task ready but does not put it in a run queue: the task never runs again, and the scheduler can reach a deadlock (UB). `sched_wake` fails (`QInv.cover`).
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Sem/Machine.lean"
s = p.read_text()
old = '''    st := .ready, wait := none, waitSeq := x.waitSeq + 1, wake := v.orElse fun _ => x.wake }
  enqueue t

/-- Blocks the current task (`block`). -/
'''
assert s.count(old) == 1
p.write_text(s.replace(old, '''    st := .ready, wait := none, waitSeq := x.waitSeq + 1, wake := v.orElse fun _ => x.wake }
  pure ()

/-- Blocks the current task (`block`). -/
'''))
