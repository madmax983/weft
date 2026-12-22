# DESC: a task may be a child of a scope in a program where each body can abort (`TaskOkN` without the `AllAbort` premise): a `Fail` could end a child.
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/Sched.lean"
s = p.read_text()
old = '  t.handle ≠ .aborted ∧ t.cancel = false ∧ (SimTo n t.sim ∧ t.simWorker = 0) ∧\n    (t.scope = none ∨ ¬ AllAbort env tys B) ∧\n'
assert s.count(old) == 1
p.write_text(s.replace(old, '  t.handle ≠ .aborted ∧ t.cancel = false ∧ (SimTo n t.sim ∧ t.simWorker = 0) ∧\n    True ∧\n'))
