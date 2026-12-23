# DESC: a task handle in an unwinding can name the running task (`ResT` with `s.cur ≤ t`): the unwinder could end the handle of the running task, or wait for this task (stage X3).
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/Inv.lean"
s = p.read_text()
old = '  s.cur < t ∧ ∃ x : Weft.Sem.Task, s.tasks[t]? = some x ∧ x.scope ≠ none\n'
assert s.count(old) == 1
p.write_text(s.replace(old, '  s.cur ≤ t ∧ ∃ x : Weft.Sem.Task, s.tasks[t]? = some x ∧ x.scope ≠ none\n'))
