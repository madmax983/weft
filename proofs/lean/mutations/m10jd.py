# DESC: the scheduler invariant does not keep the order of a join wait (no `i < j` in `WaitHeld.join`): the proof of no deadlock cannot find the task with the largest id that is not done.
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/RunN.lean"
s = p.read_text()
old = "    i < j ∧ ∃ tj : Weft.Sem.Task, s.tasks[j]? = some tj ∧ tj.st ≠ .done\n"
assert s.count(old) == 1
p.write_text(s.replace(old, "    True ∧ ∃ tj : Weft.Sem.Task, s.tasks[j]? = some tj ∧ tj.st ≠ .done\n"))
