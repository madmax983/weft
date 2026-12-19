# DESC: the record of a task that a preempt stopped in the unwinding after a timeout keeps no `TmOk` (`UnwTS`): when the task runs again, the scheduler cannot show that each body aborts and that no handler of the program gets the `fail` (U5b.2a).
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/Sched.lean"
s = p.read_text()
old = '  ∃ h rest, UnwInvRS env (.fail "timeout" h) rest s ∧ TmOk env tys B ∧\n'
assert s.count(old) == 1
p.write_text(s.replace(old, '  ∃ h rest, UnwInvRS env (.fail "timeout" h) rest s ∧\n'))
