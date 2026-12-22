# DESC: a task may be a child of a scope in a program with no scope (`TaskOkN` without the `NoScopes` premise): the rule `InnerOk` says nothing about the body of the child.
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/Sched.lean"
s = p.read_text()
old = '    (SimTo n t.sim ∧ t.simWorker = 0) ∧ (t.scope = none ∨ (¬ NoScopes env B ∧ ¬ NoSpawnE env)) ∧\n'
assert s.count(old) == 1
p.write_text(s.replace(old, '    (SimTo n t.sim ∧ t.simWorker = 0) ∧ True ∧\n'))
