# DESC: the end of the unwinding of a dropped continuation does not ask that the task is not cancelled (`unwD_end`): `checkInterrupt` may abort the task.
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/ClauseRet.lean"
s = p.read_text()
old = '    (ht : s.tasks[s.cur]? = some t) (hcn : t.cancel = false) (hex : s.expired = []) :\n    Safe (step env) s fun _ s\' => (StackInv0 env tys B ann s\' ∧ NoFresh s\') ∧ Steady s s\' := by\n'
assert s.count(old) == 1
p.write_text(s.replace(old, '    (ht : s.tasks[s.cur]? = some t) (hcn : True) (hex : s.expired = []) :\n    Safe (step env) s fun _ s\' => (StackInv0 env tys B ann s\' ∧ NoFresh s\') ∧ Steady s s\' := by\n'))
