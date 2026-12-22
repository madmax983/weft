# DESC: the record of a task that a preempt stopped in the unwinding after a timeout keeps no `TmOk` (`AfterG`): when the task runs again, the scheduler cannot show that each body aborts and that each handler of `fail` can not resume (U5b.2a).
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/Sched.lean"
s = p.read_text()
old = '  (after = .fail "timeout" g.henv ∧ AtTimeout env g ∧ TmOk env tys B)\n'
assert s.count(old) == 1
p.write_text(s.replace(old, '  (after = .fail "timeout" g.henv ∧ AtTimeout env g ∧ AllAbort env tys B)\n'))
