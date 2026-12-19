# DESC: a ready task that is suspended may have an unwinding on its stack (`TaskSt`): the timers fire while it waits in the queue, and its unwinding gets more expired ids (`taskSt_exp`).
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/Sched.lean"
s = p.read_text()
old = "      (t.suspended = true → ∀ w ∈ S.frames, isUnwind w = false)) ∨\n"
assert s.count(old) == 1
p.write_text(s.replace(old, "      (t.suspended = true → True)) ∨\n"))
