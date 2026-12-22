# DESC: a task record may name any simulation (`TaskOkN` without the bound on `t.sim`): `enqueue` of a task that a body of `sim.run` spawns could read a simulation that is not there.
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/Sched.lean"
s = p.read_text()
old = '  t.handle ≠ .aborted ∧ t.cancel = false ∧ (SimTo n t.sim ∧ t.simWorker = 0) ∧\n'
assert s.count(old) == 1
p.write_text(s.replace(old, '  t.handle ≠ .aborted ∧ t.cancel = false ∧ (True ∧ t.simWorker = 0) ∧\n'))
